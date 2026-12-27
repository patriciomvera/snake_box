import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841401) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1116999921515298860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567481) (lf 112160789856286) (lf 70922862567481) (lf 70922862567481)) (node (lf 1013431976714764496) (lf 828737102253850632) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92918464454791) (lf 3490073) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 5829855753602429288464) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 9150593961442522431532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 107756703416332) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140973577) (lf 3391829) (lf 1140973577) (lf 1140973577)) (node (lf 12416606373) (lf 138548129792016) (lf 12416606373) (lf 12416606373)) (node (lf 114912858317001) (lf 123158187999296) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 765703200144965670) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410069) (lf 3441023) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399027) (lf 112160387203096) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 122606552743972) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 8560172056890246201400) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1204363) (lf 141304224751841) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 1144021520219095098) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 139648580960286) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 9002947931467330224136) (lf 1876131) (lf 1876131))) (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477755949) (lf 9297870661063897497616) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162635) (lf 105565330604086) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150634525732254580904) (lf 738668408241160206) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731948680) (lf 3375457) (lf 9731948680) (lf 9731948680)) (node (lf 34638441930791) (lf 6862945483724127797272) (lf 34638441930791) (lf 34638441930791)) (node (lf 942163) (lf 113263388508236) (lf 942163) (lf 942163)) (node (lf 13724936103172250566740) (lf 93462515286058) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3959676955) (lf 1116999919636250640) (lf 3959676955) (lf 3959676955)) (node (lf 68723839311931) (lf 138548666662936) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007709) (lf 127557509644348) (lf 1007709) (lf 1007709)) (node (lf 17114833147) (lf 1071971067906097212) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 954875284275494988) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 7822284270745919422504) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 90163980304396) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3195187) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583339) (lf 7084369458605781860368) (lf 16040583339) (lf 16040583339)) (node (lf 990906280989769924) (lf 9298167919530025418806) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846250155) (lf 747678906030800916) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981044251920580612) (lf 3244397) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 9371720692151699734552) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 9150593983432754987092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800691) (lf 855785088431358000) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302559) (lf 10939990040) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 9150359766565317345310) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 855758700151930888) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419772) (lf 9445831951809099235396) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134610055) (lf 3260685) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 15033172035) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 138549740404776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1153014971685486604) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671497359) (lf 3178821) (lf 10671497359) (lf 10671497359)) (node (lf 1369129474381414440) (lf 9298023783451228373008) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8781650092566125297862) (lf 123157785346106) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 90163980402724) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691192343) (lf 3408249) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 7379562404179991855128) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023635) (lf 122604673794056) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 1153049056546455600) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 4362280977) (lf 13087522846) (lf 4362280977) (lf 4362280977)) (node (lf 17114325179) (lf 9150422816960100646942) (lf 17114325179) (lf 17114325179)) (node (lf 1810645) (lf 747672308155727880) (lf 1810645) (lf 1810645)) (lf 70927023726655)))) (node (node (node (node (lf 155655) (lf 70927023808577) (lf 155655) (lf 155655)) (node (lf 15369314469) (lf 918841538581725238) (lf 15369314469) (lf 15369314469)) (node (lf 4362543153) (lf 113260301500446) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 936823494652952584) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3440927) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131661) (lf 7084234350616960499728) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 138550008840236) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 130849266171916) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44533509398543) (lf 3539285) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443138213) (lf 6346391613663047041048) (lf 16443138213) (lf 16443138213)) (node (lf 114912858284177) (lf 136352327729216) (lf 114912858284177) (lf 114912858284177)) (node (lf 7986896947) (lf 1044926379994775590) (lf 7986896947) (lf 7986896947))) (node (node (lf 84122774184073) (lf 878288798419763216) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624059232299) (lf 113259898847256) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368585) (lf 122606955397162) (lf 14564368585) (lf 14564368585)) (node (lf 141303956185273) (lf 9445831945212029468728) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 1157564759124410592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 9150359772062875484200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 9445831918823750402056) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3162411) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 7527028265980833103888) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 109963377180726) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 78069352497166) (lf 7449976939) (lf 7449976939))) (node (node (lf 13959831688) (lf 3490145) (lf 13959831688) (lf 13959831688)) (node (lf 101717107957927) (lf 7822176175558769311768) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 9371954907919625748556) (lf 1728659) (lf 1728659)) (node (lf 16980549875) (lf 1062942977795948586) (lf 16980549875) (lf 16980549875))) (node (node (lf 1532059) (lf 774708756306296856) (lf 1532059) (lf 1532059)) (node (lf 11658900736126696767532) (lf 6715371534432717832222) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1007691) (lf 129757338239036) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 1153049056546455612) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 1135019269370642508) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 9371810772940340330536) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1153011673150554124) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3178809) (lf 1171471) (lf 1171471)) (node (lf 16040386703) (lf 8264979093723850162192) (lf 16040386703) (lf 16040386703)) (node (lf 1062970472298815684) (lf 139650191573046) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68726792478797) (lf 1062930883168141332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220755) (lf 3162479) (lf 1220755) (lf 1220755)) (node (lf 66524279136297) (lf 7822239225953552613400) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002017000365523092) (lf 138552693194836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 1153022668266995760) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572064459407374) (lf 1135014318682636312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691405471) (lf 7822239229252087496734) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 639585917098639368) (lf 6510321749) (lf 6510321749)) (lf 141304224768245))) (node (node (node (lf 13356032135) (lf 3211535) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 1144037463741677664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 9150404810258172526636) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 107756703318028) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124955787) (lf 3342661) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 9298059812248247402512) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 109964048269376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930401964) (lf 1098968476816900132) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 8265006119719660945432) (lf 12953526441) (lf 12953526441)) (node (lf 2023623) (lf 1004417075240370184) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445950943288) (lf 1153055653616320560) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 303139) (lf 1144021518340046878) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 7600923336363444011038) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 765686706665242632) (lf 794719) (lf 794719)) (lf 115457138711701987074490430)))) (node (node (node (node (lf 1138821) (lf 70926889394241) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 12215148598) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 9298113863140357341214) (lf 141300197744825) (lf 141300197744825)) (node (lf 876647) (lf 1098953083654209544) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3178789) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964965) (lf 9150269686876188377104) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 9372080991117006307372) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 1062957271447273484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288473613) (lf 3473751) (lf 3288473613) (lf 3288473613)) (node (lf 16443187349) (lf 7526983234382605828120) (lf 16443187349) (lf 16443187349)) (node (lf 123709085556881) (lf 113263120072776) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056519836713138) (lf 8560118003799113007142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007061) (lf 864770297587589136) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911276715) (lf 116558433779736) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 14965768240) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360888) (lf 936856480001851452) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483101701) (lf 1157563659344150720) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 13087801408) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 100066832859176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 1062927584632881164) (lf 1597603) (lf 1597603))) (node (node (lf 10403045515) (lf 3326251) (lf 10403045515) (lf 10403045515)) (node (lf 11611226276) (lf 6862963493724590800912) (lf 11611226276) (lf 11611226276)) (node (lf 100344827939109294114947140) (lf 9371864823832450269238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 1152999578522746894) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 6715389545532692463640) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995510293) (lf 9372062994310682837068) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 936842186350624810) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627475) (lf 878307490654584856) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 8264898036627138740254) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 140751649374268) (lf 1810635) (lf 1810635)) (node (lf 9372081034555501134010) (lf 1099009158747635772) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 1135020368882270286) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 112161460944936) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1153012772662198284) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593097067841052682) (lf 3178813) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130853293572238) (lf 9371783738148436525072) (lf 130853293572238) (lf 130853293572238)) (node (lf 43435743043599) (lf 9150449853951027707962) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429720636300764741676) (lf 747687702123823140) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295441557) (lf 3482023) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023577) (lf 9297978751853001097240) (lf 66524816023577) (lf 66524816023577)) (node (lf 974931) (lf 136354475212896) (lf 974931) (lf 974931)) (node (lf 17114783975) (lf 127550328635440) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552427150) (lf 878304192522305566) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117047) (lf 9297978755151535980574) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 9445372551661757775880) (lf 8389369941) (lf 8389369941)) (lf 139104664527069))) (node (node (node (lf 40134926016521) (lf 3227925) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 16912769148) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119310502109321) (lf 109962706092076) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 134148203610124) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706439) (lf 3457353) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 113259361976336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523155985) (lf 9150503900445091135552) (lf 44535523155985) (lf 44535523155985)) (node (lf 1648386740300103782) (lf 882795691481989156) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 12282159251) (lf 3375485) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 9371810764144247308312) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 14965669900) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 855785088431390776) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1351843) (lf 878307491996762156) (lf 1351843) (lf 1351843)) (node (lf 35738356260913) (lf 9150449838557864919070) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843423) (lf 74770817613832) (lf 1843423) (lf 1843423)) (lf 141304358887615)))) (node (node (node (node (lf 1138823) (lf 141304359002305) (lf 1138823) (lf 1138823)) (node (lf 12282306727) (lf 954870335869190202) (lf 12282306727) (lf 12282306727)) (node (lf 17181450430) (lf 9298167906335885885470) (lf 17181450430) (lf 17181450430)) (node (lf 1892581) (lf 8560172030501967134728) (lf 1892581) (lf 1892581))) (node (node (lf 110512261177481) (lf 3309861) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538393350181) (lf 7084261372214724771856) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 9150422830154240180278) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 1153049056546455564) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5435957257) (lf 3440987) (lf 5435957257) (lf 5435957257)) (node (lf 134152767963284) (lf 9150296712871999160344) (lf 134152767963284) (lf 134152767963284)) (node (lf 1008921229322190992) (lf 136352864600136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528306045013) (lf 1062940778772791334) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7969822186296669536392) (lf 918841536031588368) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998078634) (lf 9150593950447406153752) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711884953) (lf 1062950674377629752) (lf 16711884953) (lf 16711884953)) (node (lf 9445854496202495295672) (lf 1098986069003108412) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 4630618117) (lf 3227907) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 954873085252239432) (lf 31338833174537) (lf 31338833174537)) (node (lf 6912811079) (lf 9371783751342576058408) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 81367887151116) (lf 7852597349) (lf 7852597349))) (node (node (lf 909820593553129611) (lf 3244337) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12819194023) (lf 8264916043329066860560) (lf 12819194023) (lf 12819194023)) (node (lf 130305886871749) (lf 116560447045686) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1062927584633257998) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3309929) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7600833261072361553944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 136353267253326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513108) (lf 1153014971685634090) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14765211796) (lf 954870333587488792) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956063) (lf 6862963501421172195358) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 765686706262343688) (lf 1826971) (lf 1826971)) (node (lf 70926889558077) (lf 9002893917958615629886) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 14228676692) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 116559507521576) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 882798990016725004) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 3326269) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941055115281) (lf 7822284257551779889168) (lf 26941055115281) (lf 26941055115281)) (node (lf 100948774286038799349235726) (lf 9371864826031473524794) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 765702100633337892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408773) (lf 3277173) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 8264979098121896673304) (lf 12416639145) (lf 12416639145)) (node (lf 1777875) (lf 138555109113976) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 140746078781488) (lf 2039929) (lf 2039929))) (node (node (lf 6509813785) (lf 918841536971112478) (lf 6509813785) (lf 6509813785)) (node (lf 12819325111) (lf 7527109338470707314718) (lf 12819325111) (lf 12819325111)) (node (lf 16980386013) (lf 738665108900970504) (lf 16980386013) (lf 16980386013)) (lf 1153060609606910172))) (node (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 17047249022) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 113261241024556) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1044936275599491084) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3359055) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550824083) (lf 123154966773776) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 116561118134336) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 1098968476816998436) (lf 17114718443) (lf 17114718443))) (node (node (lf 6715326495144419672198) (lf 3506557) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184537) (lf 9150485864056349065240) (lf 136902151184537) (lf 136902151184537)) (node (lf 5973385241) (lf 129756532932620) (lf 5973385241) (lf 5973385241)) (node (lf 141303956300009) (lf 1062950674377441336) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351717) (lf 11544059948) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 9150485867354883948574) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1062924286098276360) (lf 1843297) (lf 1843297)) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 90117) (lf 70927023841377) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 1144008874291871788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575921) (lf 9150503881753393463326) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564942040) (lf 7231952413996934955016) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110510650499207) (lf 3522841) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 6346364587667236257808) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 9298167914032467279916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004680) (lf 114354578489356) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 26939175854089) (lf 3424597) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416606357) (lf 139647641436176) (lf 12416606357) (lf 12416606357)) (node (lf 123709085573325) (lf 9150593972437638709312) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696983758) (lf 828753594659766310) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 31337759285257) (lf 3473791) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399019) (lf 9150503878454858579992) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 116009483075620) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238713) (lf 9002893914660080746552) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335435) (lf 141304224751809) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 918841539252813888) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 9372062969021915398174) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 9445669789237164769288) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3260711) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 9371657637358869921808) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 9150449851752004452406) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129196200) (lf 9445471634152094990350) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 114358941237384) (lf 3408225) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638307680295) (lf 7084306412609045069848) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 8265096220299510841420) (lf 1745107) (lf 1745107)) (node (lf 139104933028083) (lf 882798990016774186) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1302683) (lf 1135014318145765392) (lf 1302683) (lf 1302683)) (node (lf 68723570860077) (lf 139648178307096) (lf 68723570860077) (lf 68723570860077)) (node (lf 761883) (lf 129749620514876) (lf 761883) (lf 761883)) (node (lf 16980599027) (lf 1153035862406725692) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 1008918479804039244) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 8265006128515753967656) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 1044925280483049484) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270329483274) (lf 3227955) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16040419471) (lf 8264961079325340647440) (lf 16040419471) (lf 16040419471)) (node (lf 1062963875027697860) (lf 9371954895824997842998) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15772246187) (lf 765693303735009300) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678052057092) (lf 3260781) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558553) (lf 6863008534118911098904) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 9298167936022699835476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 1044936275599491120) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080563215) (lf 10201096216) (lf 2080563215) (lf 2080563215)) (node (lf 11732417495893935570974) (lf 9371720695450234617886) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1663131) (lf 936823494652559368) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658288700) (lf 9445831971600308535400) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 15033983072) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 139649252048936) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 101158828245004) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 3227973) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369121227708629008) (lf 9371810759746200797200) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8191291231262545068174) (lf 136351925076026) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930598604) (lf 855774093315014692) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3691241495) (lf 3424633) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184567) (lf 7527136356769936703512) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728663) (lf 936823494854443016) (lf 1728663) (lf 1728663)) (node (lf 70926621024313) (lf 1071986461069115440) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6509764625) (lf 1116999920575774750) (lf 6509764625) (lf 6509764625)) (node (lf 140200551866527) (lf 9371783745845017919518) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353229) (lf 747672308961034248) (lf 16980353229) (lf 16980353229)) (lf 115457138711704186634747998)))) (node (node (node (node (lf 155659) (lf 70927023611969) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 954870335600754742) (lf 11611185285) (lf 11611185285)) (node (lf 70922862534705) (lf 8265096195010743402526) (lf 70922862534705) (lf 70922862534705)) (node (lf 876645) (lf 1044909887320457224) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3473695) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416811) (lf 7526956208386795044880) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 139649520484396) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757367775272) (lf 134148203708428) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1140957193) (lf 3359063) (lf 1140957193) (lf 1140957193)) (node (lf 16443138197) (lf 6862900447727854010392) (lf 16443138197) (lf 16443138197)) (node (lf 123709085573265) (lf 138551351017536) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 1062940778772693030) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 878294295977984016) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115755) (lf 9150512885654113337368) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 122606955495466) (lf 16711885013) (lf 16711885013)) (node (lf 141303956054201) (lf 1062953972912341052) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1089541) (lf 1157564759124410560) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 12885426211) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 7084369471799921393704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 78068546912268) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3195179) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 7600815242275805528080) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 8265060179407863906358) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 936826793187737614) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 8264898033328603856920) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 136353133035596) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 1153014971685535786) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671579283) (lf 878296495538143256) (lf 10671579283) (lf 10671579283)) (node (lf 1423205656265465900) (lf 6862945487022662680606) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 104576584825608356753915930) (lf 134154579509308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 1071986461069115452) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 57728186064937) (lf 1144026466477916236) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 109962437656616) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 91262686642188) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789811215) (lf 3211577) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583311) (lf 102264245534736) (lf 16040583311) (lf 16040583311)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 68726792429645) (lf 1153002877057728532) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14295408787) (lf 3211631) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136281) (lf 8264961083723387158552) (lf 66524279136281) (lf 66524279136281)) (node (lf 778329) (lf 139652204838996) (lf 778329) (lf 778329)) (node (lf 16712130743) (lf 104457765879856) (lf 16712130743) (lf 16712130743))) (node (node (lf 999886538786652302) (lf 1144021517937393688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117051) (lf 8264961087021922041886) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 639585917903945736) (lf 6510321741) (lf 6510321741)) (lf 141304224768237))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 16644333688) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035269) (lf 9371765739143089799212) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 114354578391052) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706443) (lf 3375433) (lf 13892706443) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 8265060158517142978576) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712209) (lf 9150485886046581620800) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1153011673150652452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893319) (lf 3539321) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 105563317338136) (lf 12953526425) (lf 12953526425)) (node (lf 1630359) (lf 122606552645644) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950812216) (lf 1062947375842558002) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 319523) (lf 1008913530189774888) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 7822284265248361283614) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 765686707470549000) (lf 778319) (lf 778319)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1204357) (lf 70926620958785) (lf 1204357) (lf 1204357)) (node (lf 10846928731713944436742) (lf 13087719478) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953567416) (lf 9371900839435329765406) (lf 12953567416) (lf 12953567416)) (node (lf 942183) (lf 1152996279987961864) (lf 942183) (lf 942183))) (node (node (lf 110512261111941) (lf 3195173) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538124898317) (lf 9297843639466133225488) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772262603) (lf 7084387493895012302902) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 1153029265336860684) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435957261) (lf 3490135) (lf 5435957261) (lf 5435957261)) (node (lf 16443023509) (lf 7822131139562495524888) (lf 16443023509) (lf 16443023509)) (node (lf 123709085524113) (lf 8265096218100487585864) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 882796790993616934) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 864770297789153296) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911211163) (lf 9150539907251877609496) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 129756532932656) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812229816) (lf 1044942872669356092) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 1116999922857476160) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 9150404808059149271080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1152999578522468364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3375405) (lf 11476787339) (lf 11476787339)) (node (lf 15839109290) (lf 7379472327789397770256) (lf 15839109290) (lf 15839109290)) (node (lf 100344827939109294114947084) (lf 113261912113206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 9002839848374808018958) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403111059) (lf 3178857) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 6862963498122637312024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 9372081008709192351820) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114389) (lf 1044928579018129450) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627467) (lf 900827138058944536) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956091) (lf 92369580261406) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 140746079068220) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 1153052355081388092) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3211529) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 1008922875703066708) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 8265069178910537269288) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 93461709930508) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593097067773902854) (lf 3195197) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130854635782286) (lf 7379562399781945344016) (lf 130854635782286) (lf 130854635782286)) (node (lf 61028197556239) (lf 9371810782835944980538) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788191944442740780) (lf 8560036937906308562980) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10268876933) (lf 3178869) (lf 10268876933) (lf 10268876933)) (node (lf 66524279021593) (lf 7084387477402337886232) (lf 66524279021593) (lf 66524279021593)) (node (lf 581655) (lf 138553498501216) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 129749620326448) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 864780749256523806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 9371765731446508404766) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 666607515668217864) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345131228))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 16912449603) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595131529) (lf 7822338316140471222316) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 140746078683148) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892837519) (lf 3375437) (lf 13892837519) (lf 13892837519)) (node (lf 12550856883) (lf 9150512881256066826256) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 9298077853035035983936) (lf 53331750412361) (lf 53331750412361)) (node (lf 1648378493627318350) (lf 936838887815741476) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10671546503) (lf 3391869) (lf 10671546503) (lf 10671546503)) (node (lf 16711622809) (lf 7822320290746845429784) (lf 16711622809) (lf 16711622809)) (node (lf 6510288981) (lf 116010825220108) (lf 6510288981) (lf 6510288981)) (node (lf 141303956300021) (lf 882806686598266936) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368227) (lf 900827139401121836) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 9371810767442782191646) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 855758700152225800) (lf 1827023) (lf 1827023)) (lf 140204578824383)))) (node (node (node (node (lf 1204359) (lf 141304358969569) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 1008913531397734458) (lf 11342766215) (lf 11342766215)) (node (lf 17181450424) (lf 9371954882630858309662) (lf 17181450424) (lf 17181450424)) (node (lf 1925349) (lf 8560226073697495678984) (lf 1925349) (lf 1925349))) (node (node (lf 110512261243017) (lf 3326245) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055082509) (lf 8264852992934283558928) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 9371783759039157452854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129425608) (lf 1099008059235991564) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44533509398537) (lf 3490139) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 9297870665461944008728) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 138551887888456) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724936103172250681444) (lf 1098969576328626214) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 972878684850667656) (lf 1008913528579162128) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998078618) (lf 9298167903037351002136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9150593986187708924056) (lf 104459175182396) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523849851) (lf 1153029265336860732) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 1008916280780783688) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528711) (lf 7379562412976084877352) (lf 4899528711) (lf 4899528711)) (node (lf 7047258181) (lf 1062930883167813644) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3309873) (lf 42334217707533) (lf 42334217707533)) (node (lf 11476983951) (lf 94567664025616) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323589) (lf 9150539923744552026166) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 1152999578522845198) (lf 16846282987) (lf 16846282987))) (node (node (lf 46730922074131) (lf 3342697) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 8264916047727113371672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 138552290541646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 97860561813552) (lf 2023543) (lf 2023543))) (node (node (lf 1802394) (lf 1008895936929988632) (lf 1802394) (lf 1802394)) (node (lf 34638576148511) (lf 7379472335485979164702) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 74770012012552) (lf 1728715) (lf 1728715)) (node (lf 68727329366077) (lf 8560226103384309628990) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134560903) (lf 3178765) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 1135023667417153620) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 9298113868637915480104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 936842186350477324) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3162431) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 8265006115321614434320) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929432590) (lf 113262180548666) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 8707628904894762926116) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1745045) (lf 3309941) (lf 1745045) (lf 1745045)) (node (lf 12416639129) (lf 102264782405656) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 139654620758136) (lf 1777863) (lf 1777863)) (node (lf 70926621139061) (lf 1062957271447273520) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 4362330129) (lf 954870333990141982) (lf 4362330129) (lf 4362330129)) (node (lf 105015911309471) (lf 7822257243650597011486) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 738665109706276872) (lf 1843421) (lf 1843421)) (lf 1139548161054703836))) (node (node (node (lf 79791760605869320014209030) (lf 3408153) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772000427) (lf 1135043458626453624) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 9150512896649229615148) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1062950674377408524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973581) (lf 3408207) (lf 1140973581) (lf 1140973581)) (node (lf 16308986035) (lf 9150593946049359642640) (lf 16308986035) (lf 16308986035)) (node (lf 44535388905489) (lf 9150539929242110165056) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 1153011673150750756) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 136901614182553) (lf 9371846792941266337816) (lf 136901614182553) (lf 136901614182553)) (node (lf 6510288969) (lf 140751649374220) (lf 6510288969) (lf 6510288969)) (node (lf 136905775456441) (lf 1071957873766400056) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 55528088969221) (lf 11543273516) (lf 55528088969221) (lf 55528088969221)) (node (lf 70922862583857) (lf 9298059819944828796958) (lf 70922862583857) (lf 70922862583857)) (node (lf 106390194929471084095537232) (lf 1152996279987863560) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 155653) (lf 155653)) (node (lf 11611218085) (lf 1144021519279570988) (lf 11611218085) (lf 11611218085)) (node (lf 70922862567473) (lf 9371864810638310735902) (lf 70922862567473) (lf 70922862567473)) (node (lf 1153045214564942032) (lf 7674674271766769500168) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 92919001325703) (lf 3359007) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131685) (lf 6715299469142098378768) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 9371954890327439704108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196222757368004648) (lf 127550328635404) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361898505) (lf 3473749) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443187379) (lf 9372062961325334003728) (lf 16443187379) (lf 16443187379)) (node (lf 114912858316945) (lf 9298167925027583557696) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 91263492030502) (lf 1990771) (lf 1990771))) (node (node (lf 3825410057) (lf 3506559) (lf 3825410057) (lf 3825410057)) (node (lf 33539064487979) (lf 9371864807339775852568) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 122606552842276) (lf 8120901657) (lf 8120901657)) (node (lf 136905641107641) (lf 9445615772429915291704) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597579) (lf 141304224555201) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 954868685058244672) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 7822194198753371848744) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9003056017858387312648) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3309863) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124849165) (lf 6715371526736136437776) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 9298023804341949300790) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020815994978472) (lf 747675607495917582) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 114358941237384) (lf 3440993) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 7379454317788934766616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 116561923440716) (lf 1728707) (lf 1728707)) (node (lf 136905641320661) (lf 936842186350526506) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269907) (lf 878288798956634136) (lf 1269907) (lf 1269907)) (node (lf 68723839311917) (lf 9372062965723380514840) (lf 68723839311917) (lf 68723839311917)) (node (lf 680011) (lf 129756532932668) (lf 680011) (lf 680011)) (node (lf 16980599019) (lf 1062977062656868412) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 13691543628) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 105564391079976) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 1062939679260966924) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270128132100) (lf 3408183) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819161231) (lf 100065222246416) (lf 12819161231) (lf 12819161231)) (node (lf 1062970472298815690) (lf 136351656640566) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9224444023324234301610) (lf 81367887380500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243039678253408260) (lf 3309933) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524816023607) (lf 7084369463003828371480) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 9371954912317672259668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130803) (lf 1062950674377408560) (lf 16712130803) (lf 16712130803))) (node (node (lf 4228112407) (lf 13087473688) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 6863008537417445982238) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 1062924286097981448) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672121417788) (lf 9445831973799331790956) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355835527) (lf 3326221) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 1117015865977405536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035271) (lf 7527091331768779194412) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 4026925068) (lf 7449927751) (lf 7449927751))) (node (node (lf 13892722831) (lf 3260741) (lf 13892722831) (lf 13892722831)) (node (lf 1369129474381414416) (lf 109960827043856) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8781650092566125297806) (lf 138550948364346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 1044925280483147812) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107875993) (lf 7600923333064909127704) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023647) (lf 950373879711924232) (lf 2023647) (lf 2023647)) (node (lf 66527500640313) (lf 1099008059235991600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6510092313) (lf 1134996726899245086) (lf 6510092313) (lf 6510092313)) (node (lf 12819292319) (lf 7379562407478526738462) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 7674593206973476683784) (lf 1810637) (lf 1810637)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889590881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 1008906383028650038) (lf 15369347237) (lf 15369347237)) (node (lf 8657575993) (lf 116558836432926) (lf 8657575993) (lf 8657575993)) (node (lf 942181) (lf 1062924286098374664) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3490079) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898341) (lf 8264825971336519286800) (lf 33538124898341) (lf 33538124898341)) (node (lf 7181279307) (lf 9298276000423524368428) (lf 7181279307) (lf 7181279307)) (node (lf 13282196222757233557544) (lf 140746078781452) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 26939175837705) (lf 3408215) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416491669) (lf 7084261376612771282968) (lf 12416491669) (lf 12416491669)) (node (lf 123709085556937) (lf 139650862661696) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 801731997163995174) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 774698305241579536) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 9371873814539030609944) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368537) (lf 116010825220144) (lf 14564368537) (lf 14564368537)) (node (lf 136904835801273) (lf 1098982770468175932) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 872488965) (lf 1157564759124213952) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 12886237248) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 7822239234749645635624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 78069352218636) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3244331) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 92368640737296) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 112162400469046) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 1062927584633159694) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 3162467) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 92369177608216) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610133) (lf 138552156323916) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028053) (lf 828755793951522858) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671579275) (lf 837759151089598488) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 7084306415907579953182) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 134155384815676) (lf 1827037) (lf 1827037)) (node (lf 17114816699) (lf 1099008059235991612) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 1008919579315667022) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 9150485872852442087464) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 91263491948556) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961376916589078724614) (lf 3359035) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 104465014505614) (lf 9150422809263519252496) (lf 104465014505614) (lf 104465014505614)) (node (lf 44535523106831) (lf 8265006138411358617658) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 747687701318516772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876933) (lf 3285391) (lf 10268876933) (lf 10268876933)) (node (lf 35737953443865) (lf 100065759117336) (lf 35737953443865) (lf 35737953443865)) (node (lf 974937) (lf 9372062998708729348180) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 107756703416368) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552459926) (lf 774708756708950046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 100066161770526) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 7674485120582419595272) (lf 8389402717) (lf 8389402717)) (lf 139105067245805))) (node (node (node (lf 22541666230281) (lf 3293455) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962452104) (lf 16644595832) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455598217) (lf 102266124582956) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 127550328537100) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 3408201) (lf 10671480967) (lf 10671480967)) (node (lf 11289920815357227327522) (lf 112159850332176) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535523156041) (lf 8265060184905422045248) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413527748780) (lf 8560118002699601379364) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12282175639) (lf 3187075) (lf 12282175639) (lf 12282175639)) (node (lf 16711688377) (lf 9150449835259330035736) (lf 16711688377) (lf 16711688377)) (node (lf 2023575) (lf 122606955347980) (lf 2023575) (lf 2023575)) (node (lf 113643491687329514818043960) (lf 1153019369732145202) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 352291) (lf 13087604776) (lf 352291) (lf 352291)) (node (lf 9371810785588751548574) (lf 8265006123018195828766) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1040479) (lf 7674611221371986198536) (lf 1040479) (lf 1040479)) (lf 141304358953199)))) (node (node (node (node (lf 1335429) (lf 141304359002361) (lf 1335429) (lf 1335429)) (node (lf 10847144912192706764834) (lf 878307492936286266) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140750441922744) (lf 123155906297886) (lf 140750441922744) (lf 140750441922744)) (node (lf 942187) (lf 7674701293364533772296) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3227941) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723179) (lf 6346391609265000529936) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758980235) (lf 8264979114614571089974) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 1062977062656868364) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398541) (lf 3359067) (lf 44533509398541) (lf 44533509398541)) (node (lf 134152768077988) (lf 8264852997332330070040) (lf 134152768077988) (lf 134152768077988)) (node (lf 1008921229322191048) (lf 116561655005256) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 66528306159701) (lf 936839987327369254) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 828746454143238280) (lf 878307490117713936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528610987) (lf 9371900836136794882072) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 140751649374256) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 1062957271447273532) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1135014321366990912) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 7084387486198430908456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 765693303332175884) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3178801) (lf 11476885643) (lf 11476885643)) (node (lf 129753983303844) (lf 7527046280379342618640) (lf 129753983303844) (lf 129753983303844)) (node (lf 100344827939109294114897932) (lf 9150512902146787754038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 936826793187835918) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 3211625) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 7379472332187444281368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 116562057658446) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 1062942977796046890) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261716) (lf 918841536568459288) (lf 1261716) (lf 1261716)) (node (lf 35738356211743) (lf 9371702681051725103134) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 140752454680636) (lf 1810587) (lf 1810587)) (node (lf 68727732084797) (lf 1153055653616320572) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402149) (lf 1008922877850550356) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 113260972589096) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 828755793682972684) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 3244349) (lf 87420906365067) (lf 87420906365067)) (node (lf 130854635749518) (lf 7527136352371890192400) (lf 130854635749518) (lf 130854635749518)) (node (lf 61028197523471) (lf 109963645616186) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 9445480653445977653284) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295441557) (lf 3195253) (lf 14295441557) (lf 14295441557)) (node (lf 11511056563710617518104) (lf 7527109335172172431384) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974871) (lf 139653010145376) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 130849266171952) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080579601) (lf 878307491057238046) (lf 2080579601) (lf 2080579601)) (node (lf 17114341567) (lf 7084387480700872769566) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 7674512142180183867400) (lf 15101305045) (lf 15101305045)) (lf 1153060609606975724))) (node (node (node (lf 79790579942186610048679940) (lf 3293461) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736873683535806474) (lf 16913031292) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668971721) (lf 112161729380396) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 1153019369732063244) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600770206283894702214) (lf 3457357) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282388627) (lf 116557896908816) (lf 12282388627) (lf 12282388627)) (node (lf 44535523123217) (lf 113262583201856) (lf 44535523123217) (lf 44535523123217)) (node (lf 1648386740300103758) (lf 1044925280483246116) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 12282224791) (lf 3416479) (lf 12282224791) (lf 12282224791)) (node (lf 106115288604825) (lf 8265042148516679974936) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973385289) (lf 14160461836) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 936849882932019256) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1400995) (lf 918841537910636588) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 8265042151815214858270) (lf 35738356228145) (lf 35738356228145)) (node (lf 2089183) (lf 936823494652854280) (lf 2089183) (lf 2089183)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 13087752250) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 136350046027806) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 8707800026287440527368) (lf 1990885) (lf 1990885))) (node (node (lf 6198790635083801870468) (lf 3162407) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 86871082516496) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 7822284278442500816950) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425576) (lf 1153051255569743884) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5436219409) (lf 3539291) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930803) (lf 9371657641756916432920) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229187940496) (lf 139651399532616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724918087124272316500) (lf 1153012772662378534) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 972878684850651272) (lf 9664225296) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126004372998013082) (lf 9371954879332323426328) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778333) (lf 116011630624828) (lf 778333) (lf 778333)) (node (lf 8389615675) (lf 1044949469739221052) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630683653) (lf 3260675) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 13423370312) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 7527136365566029725736) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 765702099425329164) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887652990688889487364) (lf 3326257) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040419495) (lf 9150359758868735950864) (lf 16040419495) (lf 16040419495)) (node (lf 130306960662733) (lf 123157516910646) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 9003056021156922195982) (lf 16040943819) (lf 16040943819))) (node (node (lf 46730922074117) (lf 3178861) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 94568200896536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 139651802185806) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 1153019369732063280) (lf 8523817079) (lf 8523817079))) (node (node (lf 14765211796) (lf 1008913529116033048) (lf 14765211796) (lf 14765211796)) (node (lf 69823216705591) (lf 7527046288075924013086) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 828737101985054728) (lf 2056403) (lf 2056403)) (node (lf 68727329235005) (lf 9003056050843736145988) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208302727) (lf 3195149) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 15033172003) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 123156577386536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1044928579017981964) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956871) (lf 3350935) (lf 9731956871) (lf 9731956871)) (node (lf 35737416572945) (lf 105562780467216) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858300559) (lf 8265096210403906191418) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590573) (lf 9445498667844487168036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9150422813661565763608) (lf 16711622839) (lf 16711622839)) (node (lf 2023641) (lf 139654889193596) (lf 2023641) (lf 2023641)) (node (lf 70926621122665) (lf 1062977062656868400) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6509813777) (lf 1008913529518686238) (lf 6509813777) (lf 6509813777)) (node (lf 140200551866551) (lf 8264979101420431556638) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832804045) (lf 7674584199774221926408) (lf 14832804045) (lf 14832804045)) (lf 1153060609204256988))) (node (node (node (lf 79791760605869320014209028) (lf 3424537) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102815948431499) (lf 1144050657881211000) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769540) (lf 116559775957036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1098979471933243404) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3457359) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 9298167898639304491024) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 9298113881832055013440) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 9445615761434799013924) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301653) (lf 3383707) (lf 31337759301653) (lf 31337759301653)) (node (lf 9150449853405433495704) (lf 7822338305145354944536) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 8120967257) (lf 116008409333780) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283625) (lf 1098979471933276216) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10773096719422698307588) (lf 13087637548) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738222010417) (lf 9371846796239801221150) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345441489) (lf 801715504489578504) (lf 141302345441489) (lf 141302345441489)) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 90119) (lf 70927023808609) (lf 90119) (lf 90119)) (node (lf 11342749829) (lf 878304194132918326) (lf 11342749829) (lf 11342749829)) (node (lf 8657575997) (lf 8265069173412979130398) (lf 8657575997) (lf 8657575997)) (node (lf 1153045214564909264) (lf 882780298319200264) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110511187370119) (lf 3408159) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350187) (lf 6862873421732043227152) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443753096) (lf 136350985551916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 129749620326412) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288473615) (lf 3490133) (lf 3288473615) (lf 3288473615)) (node (lf 12013838485) (lf 6198817661073102192664) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573321) (lf 9371954901322555981888) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 855775192826642470) (lf 7852679219) (lf 7852679219))) (node (node (lf 84628054252196339615170568) (lf 878285499884830736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064422427) (lf 8265069170114444247064) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272277) (lf 1153037514090479652) (lf 15101272277) (lf 15101272277)) (node (lf 141303956185305) (lf 9445795916415010439224) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597587) (lf 141303956119745) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 94569274638376) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 9445777875628221857800) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3326247) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 7084306408210998558736) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551710733) (lf 9371810780636921724982) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 9445480641351349747726) (lf 1925227) (lf 1925227))) (node (node (lf 13959831694) (lf 3473761) (lf 13959831694) (lf 13959831694)) (node (lf 93696104730989123407757334) (lf 7527028270378879615000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 123158993305676) (lf 1990867) (lf 1990867)) (node (lf 16712114419) (lf 1044928579018031146) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269899) (lf 878294296514854936) (lf 1269899) (lf 1269899)) (node (lf 1423172670715281452) (lf 9372080980121890029592) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1007699) (lf 129749620613180) (lf 1007699) (lf 1007699)) (node (lf 16980598971) (lf 1099005860212703292) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 13691805772) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 9150449844055423057960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 1098968476816801804) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797121270329483268) (lf 3424567) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040583335) (lf 7084387473004291375120) (lf 16040583335) (lf 16040583335)) (node (lf 1062970472097464516) (lf 138550679928886) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 1062930883168043028) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 3342701) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 7527091320773662916632) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 136353669906516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 1098979471933243440) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228112399) (lf 1116999920173121560) (lf 4228112399) (lf 4228112399)) (node (lf 12953575611) (lf 7084369466302363254814) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956932425629850) (lf 1152996279987568648) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 114852675792886373586534460))) (node (node (node (lf 11208417415) (lf 3162383) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468516) (lf 1135030264486920288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614601) (lf 100067101294636) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 104457765781516) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 3293509) (lf 10671480971) (lf 10671480971)) (node (lf 1369129474381381648) (lf 9150485859658302554128) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8781650092566125265038) (lf 139650460008506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 1062939679261065252) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893331) (lf 3473785) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 7822284261949826400280) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826967) (lf 936823495659749384) (lf 1826967) (lf 1826967)) (node (lf 113643749955258445950943320) (lf 1153051255569743920) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6510092305) (lf 1135014319085289502) (lf 6510092305) (lf 6510092305)) (node (lf 17114325175) (lf 7527136360068471586846) (lf 17114325175) (lf 17114325175)) (node (lf 2072797) (lf 8560036922513145774088) (lf 2072797) (lf 2072797)) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1106053) (lf 70926889590849) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1008913531129298998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8657575985) (lf 9150539910550412492830) (lf 8657575985) (lf 8657575985)) (node (lf 827427) (lf 1071931485487333384) (lf 827427) (lf 827427))) (node (node (lf 110510650499205) (lf 3522847) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 83572547584016) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 9372062976718496792620) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915977) (lf 936856480001851404) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361882121) (lf 3424599) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443187365) (lf 7379409281792660979736) (lf 16443187365) (lf 16443187365)) (node (lf 114912724066449) (lf 112163608428616) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846315699) (lf 828753594928267302) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094446217) (lf 878304191582781456) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 8265096191712208519192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 14160461872) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812360920) (lf 1153025966801928252) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1409359877) (lf 1157564758855778496) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 12885450816) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 8264961092519480180776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 936826793187459084) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3309867) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 6715389541134645952528) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 9150503894947532996662) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266859) (lf 1098956382188994574) (lf 8255266859) (lf 8255266859))) (node (node (lf 10403094675) (lf 3228003) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9150341748868272947224) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045637) (lf 139651667968076) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 882798990016872490) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550660251) (lf 878304192119652376) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 7379454321087469649950) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 140746078969916) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 1153051255569743932) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 13826023502) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 8265060171711282511912) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 1062940778772611084) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593089371192508422) (lf 3391803) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130854635782310) (lf 9297996761853464100880) (lf 130854635782310) (lf 130854635782310)) (node (lf 61028331806735) (lf 105565599039546) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590572) (lf 6789149506826970382372) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253525) (lf 3342703) (lf 1253525) (lf 1253525)) (node (lf 66524816023593) (lf 9150404799263056248856) (lf 66524816023593) (lf 66524816023593)) (node (lf 680007) (lf 9372081013107238862932) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 114354578489392) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459918) (lf 878296495940796446) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691372703) (lf 9150404802561591132190) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 9002650693891923230728) (lf 6241820749) (lf 6241820749)) (lf 141304224719085))) (node (node (node (lf 40133852274697) (lf 3178773) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 16912449571) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 105564659515436) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 129749620228108) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 3424585) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920813158002606098) (lf 9298077826646756917264) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412365) (lf 112163071557696) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 9445561718239270469668) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (node (lf 12416524441) (lf 9298023787849274884120) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002143725928598) (lf 14160363532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445145505848) (lf 8560226096787239862322) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 417827) (lf 819749701120606252) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 105563719991326) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 828737101985349640) (lf 778271) (lf 778271)) (lf 141304358953151)))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 900827140340645946) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140750441922744) (lf 9150593953745941037086) (lf 140750441922744) (lf 140750441922744)) (node (lf 106994141370981130044981282) (lf 7674728314962298044424) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3260709) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 6862900443329807499280) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 102266795671606) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 1099005860212703244) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288473609) (lf 3391835) (lf 3288473609) (lf 3288473609)) (node (lf 134152768077972) (lf 86871619387416) (lf 134152768077972) (lf 134152768077972)) (node (lf 941365585509941392) (lf 123158724870216) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727597867093) (lf 1044926379994873894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878684850667668) (lf 900827137522073616) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 855786745484361882) (lf 123155503644696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 101160640282680) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302006923448) (lf 1071964470836232252) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 1144021520621748288) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 102265856147496) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 81367081844748) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3211569) (lf 13624500363) (lf 13624500363)) (node (lf 15839109284) (lf 7600833256674315042832) (lf 15839109284) (lf 15839109284)) (node (lf 130306155323595) (lf 8265096208204882935862) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 1044913185855340558) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7527046284777389129752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 123159127523406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549845) (lf 1071950177185005610) (lf 16980549845) (lf 16980549845))) (node (node (lf 14765211796) (lf 954852741401444376) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956087) (lf 6715389548831227346974) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 639585914816921608) (lf 2056415) (lf 2056415)) (node (lf 70926889558125) (lf 8560172060188781084734) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 14228414548) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 8265096200508301541416) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 93462515236876) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956875) (lf 3277117) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605737) (lf 7600923328666862616592) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465414) (lf 112162668904506) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 765702099828031524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220741) (lf 3228021) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 7822257240352062128152) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038938879508502) (lf 9372063005305799114848) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9372063017957968363702) (lf 134148203708464) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 4362330137) (lf 900827138461597726) (lf 4362330137) (lf 4362330137)) (node (lf 140200686117023) (lf 7379535385880762466334) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 6125057697579801018376) (lf 15101305037) (lf 15101305037)) (lf 1153060609606975708))) (node (node (node (lf 79791760605864921497911300) (lf 3277079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550774955) (lf 17046986878) (lf 12550774955) (lf 12550774955)) (node (lf 119311039013001) (lf 9150503889449974857772) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 101159096745996) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3490125) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 9298113855443775946768) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412305) (lf 8265096213702441074752) (lf 53331750412305) (lf 53331750412305)) (node (lf 1648386740300070990) (lf 1062939679261163556) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 12282159239) (lf 3441021) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 109961363914776) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120901717) (lf 14965768204) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554745) (lf 1044936275599523896) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1466531) (lf 1008913530458210348) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 109961766567966) (lf 4362592313) (lf 4362592313)) (node (lf 1826975) (lf 1044909887320358920) (lf 1826975) (lf 1826975)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1597575) (lf 141304358772929) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 1135014320964337722) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 138549069316126) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 8781587002582412951560) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350157) (lf 9150296708473952649232) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921925) (lf 8265006136212335362102) (lf 44535388921925) (lf 44535388921925)) (node (lf 1049465172316979368) (lf 1153055653616320524) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697059465) (lf 3318163) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 6715371531134182948888) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 9372062992111659581512) (lf 696403) (lf 696403)) (node (lf 13724936101522781798484) (lf 828755793683021866) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 13087408144) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 136349643374616) (lf 35738222026797) (lf 35738222026797)) (node (lf 761931) (lf 122608700391484) (lf 761931) (lf 761931)) (node (lf 8523833403) (lf 1062963868517138492) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 1135017070347386952) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 7600923341861002149928) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 90163174998028) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797105876965343236) (lf 3162419) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819193999) (lf 9371720687753653223440) (lf 12819193999) (lf 12819193999)) (node (lf 8707854109071898132676) (lf 9150593966940080570422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 9445831922122285285390) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243006692703223812) (lf 3195245) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515577) (lf 9150359763266782461976) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 101159096746032) (lf 8121147447) (lf 8121147447))) (node (node (lf 1802388) (lf 10200834072) (lf 1802388) (lf 1802388)) (node (lf 69823216705567) (lf 94568603549726) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 74770817318920) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658419804) (lf 9445777908613570691140) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355786375) (lf 3244301) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 15033720928) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 136350717116456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1062942977795899404) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431687) (lf 3547567) (lf 113809185431687) (lf 113809185431687)) (node (lf 11215908654132547092496) (lf 9150449830861283524624) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405666967695) (lf 116560715481146) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 828752495148138532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080579607) (lf 3375481) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719529) (lf 9371783742546483036184) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777815) (lf 116007604027400) (lf 1777815) (lf 1777815)) (node (lf 70926621122617) (lf 1099005860212703280) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6510092319) (lf 10940039198) (lf 6510092319) (lf 6510092319)) (node (lf 12819325087) (lf 102265185058846) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 8560027915313891016712) (lf 16980353237) (lf 16980353237)) (lf 2089087))) (node (node (node (lf 84122371432583) (lf 3473689) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772115115) (lf 1144052856904466556) (lf 15772115115) (lf 15772115115)) (node (lf 7969930299079227113608) (lf 123156845821996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500755017) (lf 1153022668266995724) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 44531361898509) (lf 3375445) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061901273685835922) (lf 136349106503696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750363153) (lf 9371900858127027437632) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 9445777891021384646692) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677893641) (lf 3408255) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 8265060162915189489688) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 122605479100436) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283577) (lf 1153022668267028536) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10773348923201055662114) (lf 1116987276527599660) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362575929) (lf 8265060166213724373022) (lf 4362575929) (lf 4362575929)) (node (lf 9445746397716005191888) (lf 7674647250169005228040) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 2105473))))))
set_option maxRecDepth 524288 in
private def p31262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c146ea81411c0a38245528e211c3a18fc3dd87211c3629cc6448a6f14ea0c041068dff0e0e04ac3678e1f0e3a22fc419893d12a61b4c38f849d0f791c7617883850e391b3e35486610d9d1c865528e211c1238743dd863f0282381432887890d3a0c0432f866b1bfe387c0f787070d5229cc367c6cf0c2e24f44b6892c8e3b0e046f682c11c291c160a0830d1c09183e1638e148a5b1f542d987dc828338245528e2103e235946b48dc31286195c0a0860b0c1a183c31c86451c36385c80482af1bda02b413a88a9115a20cc41d885b11860cc46ea83071bfe31cc1c287b905da388c18d831f109e3792198cdc3015a37d401a87e6828335946fa8aa51c4214b40238dd50096385c29a88611c36382420e802b002e1c843dc8e230f66250c32b83fd03e235a446b82331bca213c338869f0d3a11243ac842b11c623940a0883b107e37fc46a895906620e9c38e8e150e0a0e0c31986b91bd9235e023804b0416309437485dd0a912186023804b04961d8410588e08a5b38244a18df507fa30a41578ded03da14b41838dff070a40f4454883311a20e9a427c671044e1a740338069108f1e1c3bc856e8a5b370c4a18c29055e37b405681ed1c1237d41fe8dd5006a40bc1c183870a5a09d4454883310b61f9e08880bc8f7b14ac29a84351c2d1ed6032856e8a5b38546e18dd5006a38240568aa51c421c843dc8e230f7a1ed43d989430cae37d41fe833f1ace358c35386ad0d62387c2d587f1122a245c371884f108e1274490897f018a1f9c42f883b10e240a47118d670a5a1c5c2fd8d0d1aaa209c6ad47219286195c6e18df51c120ff45528e2118e61c8461482af060e37b46ea81ed015a00d41d588d111aa235c419883b107e22a44ab886104ea031430a849d0e3e14ac29a8e17203b107c21a47219bea38241fe8aa51c4200ac02580471c2e375420e85350756235441d88e312ae10ac80e872098e70cfc5528dff18e630a4023831698e707bc4a18df51c120ff4157902d1bd9250e828804b083e37d470483fd154a388470e87bb18e6083431f8943093a10d4815852b0b1241541838dff0e0e408c38f50559aca403a4a1cdf51c120ff45528e211c3a1eec31f83ab1286235a829caa51c42382470e87bb0c7e1b4a828ce09154a388470e87bb0c7e370c70b84af20a2250e41f89430da5414670e8aa51c4237d470483fd0f764142639ce09154a38848048c291c2e011c6ea853518e540b61c2903d205a0ea2828c8d70755408e4ab883b11aa0eaa7ffc6cf05c2413449f4c299bea07c410786511c36092c61348e1984a408c614414182561c1c0f788e111ca20cc41f88bf10e62564177871d06960502552ce091b862a946fa8313061e0c246ea8e051bfe00d41fe81ef02560e9c46888d311aa20cc41b883b117e22dc438903105c20d1c09f4aa59ffe370c6fa830f061238146ff83fd0702385415f82b91b9a04946f280fd04660c7c55283cd154d413e42e904d92de22da7fdcdc31c2e37d40f8837f07020a0470a86b9057e38742618ffa9fff37d46f681ed061e0c247028dff1c12370c1fe8385205d251e7ff8274908b21144a3504b92da22727fdc4af1ff5412608880c0a08f20ec45050458d5609ca821c6e320831ad435b85c6a07b40f46fa503f913a25b445a503d9b8640ee056828904e140e644f903792de22aa81ac3851c1140ce1c18e08a06304ac175502f815a0a4c1d38271205b407c468502b883e012c32e8430a0533f340a250278fe220ba812c41f0096197421950238b16151a810c89d106624cc342487583d60852421c84310e931ce6e18e171aca387426184af055631cc2f08548a03f25b4454501d8eb21d8422486a31c35406e44f901992de230280bc1ef00120134177831b044d132600482ee898713242d884c2a02b3fac0de5013928a218e48f8862a0231624807c5e10a893ffe7ff88a8a01b217c805c95d11c53ffe4198ffea01307c4025865d041d401e0568dc2a00b2504801c95d1129400636180b705013ffe42d80c4925f20ec49786169ffb1b44454896d12793fee6e18dcd024a03f455a46ed8baa161c30046e98dd2186c3764ff983da014c10b488592fa22127fbcff91fee2bb42768af09ff32b9468784f11a212c7e1a7834506a22c7a5a2c34906a62d127fbc4fb09ea3482478c75d11e13fd60288663042d259e6308c5f0e2e3162478c7b71ab1212e13582650ca21a6a424c36908351a963528bf68aa7259c4b48849109623c4440845f0aa6061a7f9c95111e13fc62f8858f0a2618027f7c0db1fc11a965d9868118391a8e35286190d45377e11b822b1bbd3fb62f885030922138a7f0c1a3039511be2f98fe088c711bc231856e8d771aec3814487835a00a2240c4870ab6120235ec41f0a7e196421a46bb8d7a1aec2e34feb834a069c0144fe98b2e066a7f3c9230d1b25d4480468b8d1a18243454fe5835a02e27f1c5f3087a124428084e29fc310f42734fdf887a17c428384e29fbb1eb43fc4fdb8be214342eb85fe9fb31e9c3ed43998bce06fa0cec88d125626120cac19d0abe06521cbc3990b8a0e5a7ebc64d0d353f5636a86db0c653f4e36b86dd0c653f460d781cc8b3b16141a5876a8a97147c2a5859d0a753f3e0d181cc9f9b37540c08e049f97172c2f484fd0afe17ea7e4c1ed070609ca7e3c1e90401) (ReplayFast.packedGroup 6 0x1543d987b91c4614cc41bce1f0fcf199c35688608a6710443f8882b05961e246e68e1b0cc63fe202ac1411bba07a401d81fd112e25344ac86471ace358c80382750c2218543588215042e1c6c38f80550e7e14cc19285ab118a25d448b47dd828237740f48df51c120a6401d81fd112a257442f889312de22dc6e187dd1c2a0fc417047dd828237746fa8e09053200ec3f387bb815603f405e47998536370a1d4c8a9113a09cc1388611000e085a1c8c37f028237740f490451bda0e4470a8e0907e21eec1d44721828237741418285050237b2387c8950d9f257446a83a68d4f07a4142827087fb07a431e8202870b01a411342fd80921af20a0c141040a38240a082fd04a2381410582291bea0ff417086cf1bda37d40a082fd04a238141fe870f1c2a0e0c1c286ab1c3a195c353820b116e20dc469872107511c3e17e86cf1bda0e1435682c71c3d0e160a082fd04aa386c1c286611c3e382438787dd1c291e463c8855d0f310e16704814105fa095470d82511c0a082c1148df507fa0e141848e210c721d841708685106722e43f9c95d126d1f7616382fc8e1f1b3c6f690330e1d0e163678ded1bfe0e14387c1411bea0bf41288e0507fa1b3c6f681ed041608a4139886f11510cc635986e4836706cc0d8802885fb0bf41808dff028208a419888a9106622d41058df505c604446e143319bca050417e825f1c36198c3678ded041608a481a81ed04e609c430a80070016085c80d82f085fb1b3c6f28ded03da082c0a082291c0a0bf41988dff063e085444f88371156230470483850fba1854139433185fa38143678de51bda07b40a08229066238541908215113e20dc455903320790cc67028df511060bf43678de51bda082c0a082291c120c2471083311c3a1aac3dd892d10c10cc66b481f1028209ac32883310cd61acc42186e50fe61b9c2f1870f10761f5a3f9c5c10f461fcc319870308420b2c271483b84d619ac3f888230e060b2c7f1884a8e1f210c0a0826b0662194435986e70dca178c10586cf0cd60bf46f28ded045207c44f8863305960bec17b870f1b9a1f5c05780531ff21fc445083ed0e0620ec0e084cb10d6034a198ce1f0d9e050410582291bda379417e86ad066221860f6889d1152085c42ec00704e913264b7885c85fb05041028e091bca199c70f86110d9e37b40f6820b05fa09cc13a9033015e218470a435583aa0d5217ecdf51c0a0ff417e81411bca1b3c6f681ed045222a44558833106e232444f83550426001c2648dff060e3f3217ec1f1028209ac3288de50cce387c32f86110c12381410582291bea0c7c6ff83091c1238841fe88e1004e0bf431986b311ae3872496c83311a20eaa470c6cf1c0a18446f286671c3e0c8470a8ded03da082c4708833115209d4057886091cb178c3eb48e19c0a050413586511bca0c7c6ff8e090612388418d88d11bea0ff410581f1074e0eac1bf87bb05fe3874314872091b3387c430c2cb1b990cc6419885b060e0cc46ea44c98d9e37946f681ed0416050411486110c26198c13a8e1b115622b412f88371076381444f88c3063e132410946cf9bea1b3c702886111070ff4704486190c2385444182b91bc9235e3dd8ffe910707ac4308e150d9e38141058141045237d415f8dcd0da62274437c833116a0b82430c6cf1c0a050411488611066227443787bd1bc921be15d8dc31086082c6fa8dcd024a03f455d4861916a082c0a0822905c237d2421c20502811f760f5831f05d91b4e3de80531c2a1f7410b46cf8d9e1afc36946cf828209446f281eb04be386c1058e1f040a0c3c1808e091c4237fc31c87070da61ae470e87bb13f61b3a369ce090da60c046ff83811c2a0c346ea812b028208141bf825f1c3609446f2866303d6082c1148df503e20a0441f82bf0152227c6e681251b8620dc02980fd131a00d441ac83500191b4e42186d2909b195c372484390862132427c5e70fb521360a082511bca07ac187830d1c423754383812b05e1210e0a0822904a2379412f8e1b0cc6230441b889f107f07ac10a82170646014c70a87e7857e3732105c20b1be91f7633387dc8f7b07ac19082150426199c0298e1f05863732390c7b30dc91c764ae89408e0b40fc1734405820e37320a0cdf50282082e6e1829f1c1105065528e21028238143de8405008e37545528e210096385c29a8e09005600440a08e0504160c046ff81ef0256050c4378833117e0bc41c28ffb1bd910d64268882880b05047028e09154a38846fa87051baa1c7470e863f0f7610d4711852d080a0c046ff870702561f9c6e1803507561f5446c88450e411f9e1068c88886b2a9471081411c0a10d43dec7070da510d60a08e05086a1b4e1808dfe886b1c743698aa51c42382470e87bb0c7e1c146ea81ef02561ef441988bf05e20e141c08ded1c2a10d4328865d1c36385c20e86cf0fbb0b0470f44359c121c146ea812b154a388438e8e1d0f7618fc6e180350faa14ac29a8e17083e10d42f187db0b8213123eac71f0286210c4ad47218e3a1c146ea8aa51c4214ac29a8e17083e1c823decaa51c42382438e8e1d0f7618fc3828dd5127a254c38f852b0a6a385c20f865d0e4310d424e90528e3b1c146ea81411c0a38245528e2103e2195c10782af060237b46ff81ed070a1c1c09582f1207a230c4ae88ac8da7)) (q (ReplayFast.packedGroup 6 0x53c0dc47e182a206e23dec5ed0e860f043f247b9829a051c014431d8be20c723ccc5db0c051c3e21e84848ddb25d44b946cf92061f0c4b289768d7b176c41386028d4f118433cc90112ea23b21c8c59906f20e42309c96512050f6e1ed81751fa10bae2f6879b100a0bac3f2840592e60fc64ba897e878724044ba887a87531eb43a385f5103a0f2c3fb431d8b220c721c8c169032d0e2633587f4870b05b40cb43558e461cac31943239256223218ec5d91042180a178c929125625a2175c80504e71e6c3e1421582d23f42105c5f10dd908063a387330b161e4a01fc03f0401080e03b889d12da21420fdc6790cee15ba02ac7ad00771d4c3fb400b8c721d74342400983e619e41c24005828237746fa8799042a37d402a8dff028237740f4820b001237940028e1b04860ea4448896d115222fc01d82f100161a9c18e403b9bea05046ee80051c36090c1d4889112da22a40048de5041608540f4861504e60c72002c1411bba07a419180050c6a193c101803f1c2d001619182eb1c0a085401d8dd503f601546ff81411bba07a41c482f1000a080c3238354871301546ff870706ab0c4471041fb9bea07ec70a8e0907e2085436788c280770c8c0048de505d6381412c8671028237740f4803b07210c8e0fd8e151bea38241f882150e1d0c766f682bb08090bae0fd8e151bea38241f8820b042a01546ff81411bba0c7411f82ea85db24ac44042eb87522244449896d12de236c46583550785082e6fa81fb1c2a0fe410540099bea05046ee822b00aa37fc0fd8e15064608540f483a9112225b444e88bf04260024175420b842a37d40fd8e1500aa37fc0a08ddd03d20e246e6820b1bca0b2415d8e1f1bda1ab413988ab12de22dc172420b864608ac16f88b912ba0bb410543899bea07ec70a80551bfe05046ee81e907123794191822b00a60b7c81f821287131af470286131c461ee44ae83888f7337d445c82e48da7192c34e4389842a37d402a8dff028237740f4889511860ea41218e1b0ce21b4c3c483a904520e2235ecdf50282377411f82df112e0ea2309c2151bea07ec70a80551bfe05046ee86131c3e0af46f680af0d4e22ac4b788b70d791b4e71086470e0e080c00282f08c2707a43f082e5117222d44ae896d112a230c4a486d30406001417886150c261bc2369c6090c161bc235ec2e51be90e26326869c842b07ec70a8055042a37fa176c60d03d2230c1764215870238220ffc1e907160a4482241fb828237740ff8ded108607ea0ffc1ff0282377415c8df5045637920fdc1ff028237740f481fb12ba22b46fa822b1bca0b1c16287b883f707ec44a81411bba07a41c441fb918601546ff81411bba07a430681fb1baa04ac81a82f083f705046ee86471c42192470b81ff03f6182c0f480490d7a12746e180ad128d07fe0a08ddd03d207fc6f282b9058e0b146fa8ded1c3e37341428533115a257444a83a8841707a444a88a10402000410941ff842a082c6f681411bba0ea40ff88911b9a25b41658836842b082c6f6814110863772105c0551bfe05046ee82c11bea387c333883f113a25b44488799075101560a08ddd03d201547028df5047e082c441889112da227441d8de5042a38543de8ded057e1b4c6e647bd842a385441d8de50416220c448896d00aa38140a08ddd1bea08fc3f381ff11b1085641d8de50416220c448896d1152227402a8e05028237746fa823f03d20c843de8215042637b4308885c907720ec70a820b110622444b688a9028237740f482b9058e0b143dc8dec907701547028df507ea20ec6f682bb1b9a370c02a8e05028237746fa823f118120ee02a8e051bea0fd40a08ddd047e0a144418891112625b44b788a9116e0b7c41d82c9080920ee6fa81411bba0a140f48e1f0d5a20ea462c8b705c1230614d80fd11060b7c44bd04d1125220e02a8e05028237746fa823f075121be3b0868490d702d42e348618b2a15ba421c28f1b850e261c482029077401c13a47b99c3e3734299c6ad0f710ea60a08ddd03d20ea20ffc05303d220ec10b86090c2207fc29987b8907707a444e889f12da25bc44888ab03fe182c3dc43a9875207f23eec0610add1ee605782748e4317542a2460f8bce1f5a299d01f1121110648f88e687231a743c18e210c8e080a1c3c1e904050e0e2d881ba860b1104014405583ee05046ee81e91aca35a46fa8055045208ac1218de51c360ca433882270032006c034806707060bfc18183050c3a18a43868dd51c421c842b7803b0c8e080c3c688990d42247c224846311ce385c20e853508550e0e6fa81411bba01541158de504520ca40fb82431c3619c411380631b9a007c0f4837f05f60c0c1828dd51c12388401d864707060a646f6820304fe224444a863312da257432588a911aa0e4470e438383d20a140578271115a257444a820280ab37d402a85331bda38240a08ddd050a0e1c448896d11520e0c0578dcd05920b1470f8e150d5a3f22299cdf500aa05046ee82b91c2a382414c838707e2224c82682e0870705046ee829903d209d435386ad0706183c70f40559bea01544b688911c120e1e0a08ddd05320e1c1828e20875305046ee8389806e370a1c3c1e90c8e07fa02acde51bea0cfc17481411bba07a444e88a906060c146ea8e091c420a643ee8ded07520e241c183871c2a) (ReplayFast.packedGroup 6 0x1b1c262497d84320cca4bac4b70b8d25be1048207203925b644c8863018d259602f856e92c717542ff495d82e200a24aac4b109ae23e447949518d661b9a2a9c5830aa5253e0f99016929b2064612403f8c9200fa4a4c34f168924fe11a8dde927707bc8184931847a3fd2495c1ed2075084e0f5821285df07bc177421783d6085a13ac1ed04e909c60f6827088531074214442b883a10aa29ec51f0a7913662f584d88a77147c29d45378a3e14da2fdc5e90bf51f962f687e4839317bc0e447e38bda1f8a3f5c5ed0fd5136e2f584da89af17ac26b41fd83d207f2489c92b122521de49588769073257441c487192ba21c242ac95d10a920d64b78834923f25bc4aa489392de224a48ec96f127d23d64a888f4921b2594486491b92ca258a487c975121d24464be8910919b25f446648dd91ba253a48cc8dd127523a646e88e890db247c4364857923e215a0b2c94d02c921ce4a68872922f25b44a4486792da219a30bc9310c2d16ae48e85aa922b24642d54913923616aa488c9150b55243e48b85aa8aaf24442ab490d921e155a43bc9130aad20f6486855682cb21dc0b2400d907a003241cc8390019415e0d1816903991fa62f687e88b3b1cfc2ce43898bea0e224a0c5f112810e162cc905686cf0d9c1c249f18bea27c2552c5f1154914ce0f6853290bb17dc42e4fe18bee3f827eec5f51fb910b620f842c8867107c21947118a4e1c4209bc529026d083e0f8820e844f07cc11346058be21812300c5f10c0117fe2f885fe8a93148c2a445438a46150a2a3c5230a8d126e211849a885f107c2174431883e10c2271c5f309c5181e2f88606888f1084223428183ea0a02272c5f309c913862f984e089cf17cc27344e98be613a23fec5f50ff91fd62fa87f48ff317d43fc42ff83ee0bfa0e8c5f703a1072e2fb81ca839b17dc0e647f78bea1fda3fdc5f50ff5238e2c788e29e0f1e847834d6587a2359246dc74d11b540060fa90009fb7163c7ed50938bb6180e2f8858f0c0542463ff8798a11f17c42c88602a11b22743c841d38bee074a7e7c5f71f9d15162c58544a117179c2ca872f0f261e443eb87490d2a41922a2c5e10a46056c2a250898b6606e2843c5e5036d421621e8509090915163998544a107068c0db508190a200a283fc0e1035e0f7c0e7c5f7039d41f62fa817507d23f3a1c4c751071141ee2f081ba9ff31784291815b1ff141c62f9843d0add065e0cb81950ada01ac3ca867d08c121462fb885088d311a42b748e38be241c238ec6d10e3a238a47bc92b11ed41e64838978a0ef194434f50758cf2116a839cfc90ed9036e06a80db005141c62eb850d0c0141be2d588eb12fa2452836c3350f8541ae2eb8503097d41a64b08766a00f0d6c80350678e5e1e4a832c7a50f4618ca831c5b520c317143ed48ef92ca23ba82fc63306aa1d143c74ab380e62aca82ec76f12be25ee4be85ed12f61f924c6c5f11319230e4ae88c2a0b71d2c397835d0f2541663cf85ed077a1d0c3f250578e960d9c3cb50558e5e0dcc3c848d78bee10f428488d6a0a70d24828c73f0edd00ee2fb83e9007514e628f8538a09b17c430150458d0231c281ec4271f7d40d621b845ea06707c418a502f8e8e1e4a420c00d123e210202ac5f500a921fe7f9887e920f24ac483502d8be2164c30148f992fa23e2814c7a70e5e1f5a811c6810b0201c421b84f508bd3c1e2fa88150e8e1fda10ac3e30bea0852771cdf31e0e08bc7714fd18bee3f424b9c76b066b0cd44b9501b9f921daa808c14902ae00a2807c4910b8d0cd64ba896086670ccc2b683349acb1d4c6b2500782a205b42c681969acb17d440c8d649fff16cc2da839a9ff7147c38b853a9ff31cdc2a243db8bee0f6a02ac3dd00a93fbe2c9894782da0d6c4a34fcd812e3fa27e4c68d12c1388e045807f005138862919010919f25d44674e1f8a3e109c29b4e1d8bb606ea70dc79b0f791f862f087e08df31be46f24e17862206e270ac5e7029e06fa702c1a91acd37fe2f388809beb20fc4af4ded886e242e4be890b0aad37963a687510c6537763eb87d90d66194c3734dd58bb622026e6c523201d370e09c81b89ad3053c6b3c5e7037123f64a888fc9acb1e843fb4d638e6e177c3eb4c7380de37ba614c36b032930961e58418954b20944c649fb8bee0f8c7e849f1902e26362ec860292b70f1420943cf83460f3a4acc6710d3d255e020807f1fd606ea4a9c0e70051251e0a781968f3317c42c88798928717dc4a145658aca15b44a1c3c91fa1237e0728fe28e43148c390488f91be223a4a0c5d70a221802463c965118d24de492887d92ca21f2496c7490e8a18ca494c5e71201240e2ec89018f4e1f5a476c5f507ae1fdc2e281cc91cf17d41eb8fce91c31eac3d4863291b7149c3d4871091b317d43d683e30ff9235e07184e28bbb148c2ee854491a7148c2a248cb8bca141424884c09193192c37245418a461502460c92b1251029e2f387d2814b029400780a6917f17643eb48ab8cd622a6325869e91431be437e8632913b1c9c3988632912f1e741d087c2912b179c3ec488d85e60e6a441c599032d0f3e2fb83cf02ea07321c2c599070922060d181ba90bb05cc7f74851835a03540e548438bb606e21f8c3f112011af62f885910d7920fe4be897a90770bcc19b48378bda1d0c1db87e48fcf))) (q (q (ReplayFast.packedGroup 6 0x17542c3904ca3f32a3c27e8b80a3ef012401451f59d161d7474247f98ff21fec3a888e0a1331cf484c51f38b9617ea8f8c3d701b5222e2f085408b4b222c47e88890bde032c21b890d0b4a13628f7c437121947b60d481baa14321e441f87e292a7471c8508fcf0346073c0ac817312a547ae2d985b5073947a62b5817309c6479e24c8028889f113c48551e58c461a6a0dfc5e102b206fa06dd1c701b5478e3258268890f3fac83d40db81b607468e381d1039e05cc24351e19bca1fea06bc0d701ba00a28efc1a7034a47760468081005106d60da85b5037d476e3ce87c2a3b3068c0da51d78a1e04a28eac8e10df31fdc37c87f8a3a7038c09351d19232226a8e7c79f12f5457e2f3915f0fad47360d781cea397157c2b58482a393110c06f84e296172c2c0ee8a86a2fb1cf48be51c7835605bc0e6509d835642728e2c76b066a1f1a8e1c5e7210547063438077237f215c49c45658f5a15943fb51bd89be14628ddc277072d46e62e087f88897112c29b516782c2459a858c173216146de1e48418a36b03840e751a78bae469a8d9c50b0c092dce2bb858116e546be40f91aea3630f4c07081d0a35f439c82688ed8aba157c476511da23a1dba8d6d1ad1605439e2da85b307ae439c8d551ad90022c028d5c3d70fed37b62f58deca353163c289860688bf17ac21b845ea0e715dc839853aa34f144430251a581e6073a8d1c79b0cf1468631486e6a33f069424d85c689b7136c0e4519d835206e225ac5cf084e12d25a8c1d916a1466e0f18aa09227244c4bc51998e7e45828cbc28105861eac3fe5195a006217a8c9c6cd0f893b5e76b919523263c841528e52a32b0a1414d82991cad464e146828f1cc93b5e8c98ee11c7e0a4c76b5193a32638f414f8ed8a3270a241438e40a31b04b40bc514596ba07645f0496b8afa4632226c51f089a23fc484868d121610d44b0818708a21db22a5c885024203240e4453d8092407217ac43705e9113628f854b0a7a11340c38879086a242c4b59144889b113422b890b12be1db28c8c16302c22c628c7c1c909ab13543f5518d8aee16145c7446588ea11942b7518b8cde19b42b751898b9214ea6a0cb930afe35028c3cb9722f230528c2c1d91839460e5d1918183b230828bfcbc103b22cfa86cc64d21b145f6403916aa2f714042604bdd851a0a64795497b92f617ea564cbdd16b20754564517983aa2be28b5c5c921e145a68b59168a2ef147c21b911aa2eb1cf48b04ebf9ed2041c75f5173884e14e28b8d07904e545be1f88e1aa2db1dac178c2f10bf545ae8b58b1903ba2e628b5c1e303aa305a8b4ca91153e076457d516782be2f3a138c0af04e1459613b839ca2c717940dd51618aee1c5c2e890f0a2bf17140dc50898b8a42228aec59d1bea416281bd037116d456e199830704c9452e8a5847ca2b32114368497b92f62482559c06d1565455e38b876aa2ab004404f5153879a105285ec575217945460598028a29f1cbc3c850d98c9614b2426c6b91099136e86c84daa29b16c42ff514b808a40728a4c4230b8d451e1b4826aa28b112c3b651438a6e450621284c0a27f1a44832513d884e3e4289dc3d50e021fea89cc66b11c144de47087f49077157c2ae83c5107522361e281a90f4e223289ac8190f42183a899c6b30c6544c61ea87f6a25b06a4896512f802242fa896c2f30f5a0e6a895d00d085144a634c8796a24f17942e351258b264482891c6550861111e223856ea243176c82650cb92e21efa85cc0cb219512d629b90b909693f267e48766a23f1e74488511d90ee25a288dc1631c3644663a1890d1301445e1b78194a22b1eb43fe5113887a1382888c48b1221443e2e184c4a21b1964219510b886e3fd285bc5c90ae613e421390b6a2131794465849101db10cc32a84c481cf039c0768028a0c3179c8308d66a0a71a048295107812a0652882c16910a221743dc5103902a1e84880c7470fe943fe2f29082a15b1d0c85646978d2e18ca87ec65d203943ee0b48fe0a1f310f428c50f78ad213a287ac3e9039943ce2c38ff88d4f109c2e786a70a7143c680d853aa1df179c0dd50ed82b606da875c15b0a8543a683c87bea1cf15b40e650e58e2614da871c5c1098d4386022809ea1ab06a43d390d4a1bf016404f50dd87c6436e3d687f6a1b323f444550d7a0ca171a86ac7d90fae171c32986b70dcd434e24185690f2d43463a782f70e21117e2ab8ff308bd258e2c389628cf31ef46fa859c83a706bc0e946258082027a230c64d1fae189439c417188c219e429b413782e204da828c34b20a1433e21e84e2a19b41943eb50cb886e1362864c045085d431e32986e4a18b176c7f8495d82ee2572861c591104217fa860c79b0f7d3f9e7f38536a17f179480a50bd884e14e485dc4b1217323d448250b78a721a3449185faa0eb173c21390750a7142d64898984a167176c80a50b182de00a2857c73d215b1e6c3f242f5921a26043f5413785ea04da855c6590861154e2a9876ea1533f2429b50a78bb61802852c15b2141428e2e4880d0e2e17ec7f3853aa143068c84fc5e1036d42760b78136a1371524815831890831e843fc46179082185a84cc79f0fc940ee40b903aa12f1afc1405095901a1c5c2ce503b8ea640c63d087f6a02f1e843fa4ff58916135a6efc2f3066530960248430968b) (ReplayFast.packedGroup 6 0x284c10c83cd05a9373e4cf849d0a2e3abc08b8dcf08f2026c75e89ed04960dac7594a3b8d7a0624967841f0c5a187c2f78a3b0ffe207c51f8dd722ee293c5368a47147a29d453c84370e7a174c2c08a510e72296428f8717084e446c29b8a1311fe0f3448581c51f7117562c385d50a8145de21184210a1603942714dd7883e108c2eb8511097d294620f8a4d8b0e17548754a3f883e1084313861f0b1e144c23e847f01321a7251dd1fb234e46a430f86270d3618b439c841f14da291c51e8a7514b2109c38b8fbd1f821a043b189ed06d23e0a51cc7b10b8d062630f862b259e1b8c20f84230bca06d426081890a224b0c0a789c483134b340c445558e2e43a20c4c41f259e18ac30f86e30bca108c26084eb037617140da81890aaa232c92589c91472271c4de81392146056c4dc4a398c4e1d1c40e8dd68aab15540da4189a59e06d40c48555829e48920c4c41f0c56187c37185e50846130427581b51196143c95581bb0b7206d495c81890ffe106c1bc89c4831306ec0d48a3f0b72067c0da8525084228e44908885107e1ef451d873b0aaa29341df81c9019204844e28599031215ba526c9af254e281a51fc79f0f36287a51dc7e50f7a0eb41df841306c6281a51cc41f0bde4b444d392a71472299c5268a3b14aa283c2ba9176947328e45288a3f14b617242bd4a398b9a484c9508a38a5a327244de921313654ae631686271052106c95c89c4a59f4b144128e15240d4b360ec8a62a597107c21184c6a5931cf48e752c78a1e130295cc19125714b162f392ad0bce1f5c1cc831108354b0e0ea899ea5831cfc1a5844ca44b48944cd81d5137948960ec81dd130d37de2e287d89bcf4ab43ec4dd7a44a1fd249fcdd71bee24fc76982411bcd1e1620f84210b2e120a3bbc52508421e143bb856ea40f481c53152bf90464ac295ec5c50c1d4aee0fc828f054e0a321c9c3930b8d4ae6292842106c2062c3ab856ea56f1e9c3ec52b586ee106a959c5e70846149453ec1a90f4e171a4d3c58d134d249e3d085f5084614942f381a30b8d23d647a8926946f28dc409880b14f928de5198807146d44f6276913c9bef375c6fb8ee5045e3c22958c72f255f179c3eb92ad8b8a06ea955c14f13954aa60ec89c8a54f166429284210e9605b42b752a583ba265224cc3c70831036606c849909c54a8e91086e30d6a1fd2950c5730bf543a62e890e90a75150e2ea8542906f08641ec833a8a7f14fc21947c7900a20da34bc6910d2d1f063e085a10f8d428e2be90a29b5b1ffc20d4a8983ba2a226cfc4bb205535fe6bf8dad0a6a367a564c3a315914a7e23984c098872eb462181d916454a766a88d591006356a81fc053207d24c60f58930a537017404e4d8583ea0a0431580289b0307945844d6b9b0235c46bb82991ad5360694d8d81053e361294dc29b054a3642648cc831016324294cc65104c24a5e021820ea4fb096c93e5295922e24ca949c85711314a4631186e6a51f0c3c3eb523b851248ea946cd5d1016354a945c05d251319d41135287875a104a942c3cd08254a0e3239195806e02ac8ca8386a50319c4113527f80ba01641684beb97d6109c5f24aa395460ec4568526ba4d62fca649c3bf192549f6338805d044d49ee187841aa4f31aa4368522d86da48b293bd00303f949d61dc83b707662f128cad195017949ce43180bc98930efc624527187662ed2937c3c1077a2f52936c05124b149ae1dd8cd2a4d30c8443a5267815e09d2932c6ad04e9498e3308686a4c3014c92c525f86d2099a92ec36908252ea61de83bf175130e61dc8c38a4b719ac2f985f50d661c0a92cc667042d40de0579036a4af014c3318216a4ab201c6a9525390aa22e2928c919114d493e02c80f4a49b2eac0ec8b20a497053c0da5249862606e20fec03703f9491e2dc85ad037549162cc8796a48716542cc80a2a48306248c6523f807210a480680bea47b00c47e350058c8648e480286d0a47702b481b5239806e3f1a91bc46d205540de35682e3206e09d291ac05324690306171904f018148d6331903f85c640fc10b52338c1218443685231815a09d2917c3d3236948b64119066a457164c4a05229886e13cc26c52278ada1fd416387f6a44b18ac8988702a447488c68784f31a41488e27784f91a21488635986e2a43f1384274921d823e147290dc05b03120a42857c801215d435e2f190d6a43311cc3278045086512d62ba84b4a42f192c329878e8af715ec27985faa42b04bc0588028a42715ec2e685faa3fb399477082a91ea5460e022864f08e610c26f0c6b90cae0abc37349eba30635524d3c1510a85262e4c589eb03c6269a6ecc6550cb214b26ebcdd9048608dc1268dd69bb3376412382311bc137668fe8dd8a4233bac1528e72a08b3ba41528e709db7390c77a8e8505363d42721cedb1cda0a647214edb854a0a7c7724ed98bc61b6c3ec4319984e411464342918082028a098c31902620bfa147c28f1db2395c1488e409db30a5c76c428f9d0e3bdc1478f34851b0a3414982a51db50a3672f828d1c89483e32b852ca41b08c411b8ee0a4171e8444a520994c62784903c1d9138948160ec8bb2803b007400f8de4a40723548018386a4030da420a4b0b90321062564cac91616078c0ec8a96a3ff436434e4ed985523b62178c2f10edd47f611e8ecca3f7)) (q (ReplayFast.packedGroup 6 0x2b9209ec13d093f0d5c942448d89d604a221ccfeb21dd04f621c813d064a303458b928717be2f3424f834b02c21cfc2c29059077a25fc4c0868d123621f4463859d20a20c9c38a871f087704e41cc4439827a10e421d8b97169a4a1c5ad848d093f12144f5448f867e106a246c3bb0342058c39f857d0b9617bc82c879f12fe26144bd8323064a13ac27781c917222e2406481c3087a1224271443b887204f40af903103b232f49438ce108763554242c3d5161510ee1dd81a10bde41643cf843a887317bc09e8d65111a10e40af903103b227ac670873d03420efc3cf87e5087725fc4c283230392032421d81c3064a34fa21dc4890916433c69b4439911a35942f7813d172e2e8c5ad85cb0afa1cf40d083bf0f3e1f944bd897f0d1a0c945c881c3093e10d697e8538864b16247fc42e98106121209ec13d162e30545fb85850b9613e42fd8921124a20fc48d82e9179a16743899135184241649438bde85d304f458b8585182a172c5fb84f90bf6249448d8921107e1d646b28c210e7a22345ef879f0fca0eb4209833f06be1a943b7413d827a10e42c2843503b2345c6708cbd05d2355440c91350f42358c3898d3f0b3a173c21390a885d30d2c39f83bb1a2e057c2c2849d20b21e7c4bf89810cf21a3448d88c70e264144192868105d231741b4909b062e34fc09c92e4886b04f421c815f0b0a179c4a689eb03b24674876873d1a2e32f409c8d3f06960f042e784270a7223fc484868d0b4e10d44b0818708a2414221ccb9716ee172c2be84f90bf6248c3468439262e206489a87a11ac61c4c70f8b9088732e5c2f3919d21da04e485b8b90827b17bc24e83571aca223498b858502be27ac0ec873d1a2e298452e8ce103420efc3cf87e512fe2604346909b1a7e147c2e78427027714e409e813b0386243429b848d091e10ec21c87190e2a185a84dc5e702b61cdc84d531797461cf45cb8b7716b6172c2be84f924eb0efc8e75031a30e07640ee8a8e8a9b0cd42a64c9ba62610ba5f1c3b50762326a3b8d2750ee22f8a387c58f0a0e1c3a6efc5db102e1e843ec860f0dae1b743948de511421fd21ecc3d91bbd2f9640b903096c30cd43df4ad395a62d840ea8be4a62b0f843d69314a607053c981531583524592989c15703692fa60d381ba96cb26540ea89d495af2b5c5b281d517d14c4621085250add467e0108529233d4c3e5b58bef03aa2b725eacb5317aa07545634bf397e62dc40ea8ae292df25bc13653098aee4c22986c6d30c964a42980c9a70b1a42ac980530b9ce214d471b4fbf884e1a047df52df83ee07cc19c4f4b8bce4ab2762cf4d1eae14d47624f419e820ffc2048f589e833d242018f7e87ef3d041ff83f708123d2a7a0d2df1e82100c7b852df87f20fcc79f4785812e41ac3c2477187624b7a3b4c48508fe193c80e41c38a3e173c487407d8e7a23e40e185a680f701ec000807c8a9b1da42a68770a61342a43b8511f8342447a04ac16d012a0d940cd45558aee1552983c36f220d27964f289e700514c160d487e6a167022c03f90b2a607026c88b530182a23732175c3b307420baa7e8c3df1fa14bfe85192fd827206d2876c5e1035243b297dc0e5219f142486752f98bde122c21b845b11d623e448581c383861362175c73d0b9e1c5c17552f79b86458297ac58f0a0e1802979c6cd177d4bc62e9842720354bbe38988d38bb6234a976c5d30e2e109c44b90790a6d4bae28592eb0ab61802975c0e50e02139a469c58702b6234a1f2c17507ca3f3a974ca8303b62c2238fc71f047a061a2d3c5ed107e242c2d392daa5cf142c300855b0abe138c2e181ca8e3f18e433181871262227c453891f12321c7c34392e58b9e45ca096c173025a00a296fc3af07662f4a546d2df03b6077c54652df962a079c54040dd81ba020409050058552401291ac237246945f62be917ca32f02cc8cb46a78aea1a9a83ac57520e949be1db926ea5430a24918456587c615926a0c96b1a8141462c29050a483202496f51b38bb646ca32cc5c9254114fe32c853e8f8f1e6c3e3512d8cd61b4a87ac05b24812dce2c28b7290770d5c41d43dd87ba44b20f4c17521e900fe0f4803ea5c705a44a145438b0e150a970c5931549430e2ec90c2a5bf1e7c1d992daa5bb0bec46d52db8e7a1f928f3c4e709ca110c8f3501b8e2e406c29b49738e7a25cc13949558916255296cc1af039543ae20f85e121d528d651a8811101a28ca51aca35102629ea96bcf791cee12bc7b951b5834646d296ac1a3245d48262f392d31102492c90452d3904a106a968c82523f54b3e09392cd82424b0e04c8514939f07644e752b990464aae397852ca50f179c8f6506b8c4e187c34e4fbd8c56187c7dcc6e51bad3af62b985d10e2e2034367853a9d67162c4454eaf948e1b344fe4dd78bca4b2a1b3c14f06cd373e4bf86ed0f7d269e2f089a694a3107c211906a947728ec35e92cf083e18b4313861f133e29b453a8a5103aa176c39c8a59138a17442bb8717205a164c40f860114f2373c28385030d3628f452384271f7a14dc34088ff13da20fc1b49287215d373e51d85db133e07544e2902d103e29e42c986010ffe4b3c53a86bd14da294452c87170aee147c30f862d0e7218ac0128627003e17bc0e080f5149e1c0c0658dcf148e238c34d8a3d1d7a10dc340911b13da) (ReplayFast.packedGroup 6 0x4cfc633871712ce0d5c5c88cb90e7e21e440f86050c0613ac2a98d1490f31cfc0af8d4b1c360f044c088791236231c46a4c67874e056c1f780df067e04e41ab91a312b7207c43dc3d50831154e34080730aa50e9e1f780df269a0fbc06f85db23da0e9a228c1d517210e9e0ad83ef01be4cfc09c85d3074e1c5c66f8d4b172206841df815f03aa21e48578af51302261486288ef064634540e480c9024e0484275850b00d634d40c3876120690e9e1d3815b265204e42e98c6702ae114443d835306924a145a6487b8ba60fbc06f8c670d8e4cdc2ed85ef056e06ec2098205033e0eb463190f118b111461f780df08a221ec0ea8b9122ea2e8a43dcaf522ea2c0a228c49d26a239f42578f82874f056c99483ef01be04e43d9849d0dd20e9c40f841707a20f2c43d84510e2e31f45c886cd06963e1a228c49d0f661ba47c48fc506961b3459e43a782720fbc06f815b267e12743d986e90ba617bc860837f2646057c9a0871712b631f46a58cb9263a0e9c36683c11c36366443c8981130a075443b818712362bd43b790c508a234529a0c13902b64c8c1f790c106fe256c1d391a2a6472e8c3cd9322a183174c9a0871718fa337c8608d4aa6a71b3463e5351a18a4d3e218902b0caa0ada994c3ef01be0c44994934d903e4d2e1ea841690f721ec3ce8c96a6932ca41a48b48a6531d643d9815b06261c4c09c849d26520adc9a443a7869632e41d38cc8a3474c748b08b911a96468c65c534987de037c2ed91ed2683174c2f7933718ce1b346458c6d03424d02633d3370aaa352c66f83bf1b9d21ee65c887b18cd4c8e5c88b3d10f71b342aa487990f221ec41f868d215e3fec6a552df8abe157419c92df26454d1e06584d8a68b016404e4dcf8f36373a9a0c3bf26814d0e0ea8af4a683322c8788c7c8c53186c3148738a67f15dc2c28b90a63b1cfc98e533d83023b2299dc1d515594ce639e92f0a6534cbc99453378f3a1e6c673533583aa2cb238cc5e1061e1c62999c7530ff5432e3ce911f2195373e6e790aea66330bc5a5834916554cbe30e86290dc530be1a58353185d4cb659d83a316b1447e2f7911ea65715dc2c08d129c4313bc8f948d5a0a2061c11e832691a325ac7fd8b8e8ccb2d843b542f3878a06a41798fff03750e9e3cd873d0ba6057c2c285ef0a3e1c5c7fd91610aaa23fc346861306a61b2c36686c9107e242c4b089770fc619943b38273074e235446887f3122e1a1c21b86f28e33388438c53298ca61ce276ecf391e560a6476e4443888613a2993c7a10fb14c960ea8afca1830efc86044b58d8e12d2991c21f00514c8605982d4a63f03c401452f78bc215227eec3cb1fb947664b8883f1c35470e0c08ebca1e31c7c4bf90aea12b1e7484a4137834a04da860d0af0f36101484a509f877e426284ac3a32325295e38b86cd21811f0636680bb0965037e92580df03461f046808b6b14ae328439f834b23b2037c3e08b6b1a0243c46748a57194215f42e584f90bf6249448d81a31ace342c84a909ea1e3037c3e08d0116d6068c8788ca10e7e0d2c8e191d98272056c8778cf922c2342a8e1c1a31ace342c8e1909fa13e33e28e1c34b0e7e15f40d1909503c625a456e88c123e613bc67a92f70b62235a878c0df0f8234045b58a5782ea172c0f183db1f9e3f8456e8ccf01c6295c7e5c4ef19e9295e2be83ad07d24b2468647c1879e3f2c52b8b97197a345c2c2834b21e20f3c65e873f0f8143c61e78cbd0e7e068c8e18d5325e2427c69f4a57a1e2476452b81a302b643bc6a44a57a3b243c42be85cb02b6055c5c88a5714b234540f184f915ea17ec06d8921075a0f5c41f90af1a954c7639e8cc8a1e30f3c0d191d9027242dc5bb8ca906961cfc8b090ef1a353f2e7e58b97079e32f439f834b036a1f063e08dff1aa53f2e7e581b502b62e440f192d515e93f2e7e58717036a055c0a490f11bfe1cfc2be85cb03462e8453a8a7103c62c0442e80db00520eb41eb83c901aa357467281bb0f3e16c44bd90cf09de34ea878c3cf1bfe331a7e5c3cf21e23f2c440531b81c63f827e5c57d0b6217845c88cb90b3a25a446091f31f9613bc57a88d71a6943c66ff857d0b960f3c0d1931b1742331c1a5873f0b3a43c44b48139118247cc7e581b909de2c042d888d71a754c6e2be85cb036a04e47fd90a30d1a13ac27e84ef12c21d640ab814926361cfc2ce876b13822714547848f01b60f5c414531b879e28445098ac51966038c8f48fe0a633078c56250f9890643e42405317887642da8adc79b12f5037e92580df1a022fbc0ec8b6aa1b7157486d40dfa496037a4a3c597128d30a60a78c288a7b195429e4ff9887a036230bc73d0c2d3f9e02e80a08e3f1bb434685d30aee1c5c29b871f038504f627c84271fce17ea06fc0df1ff22f3409e87b30eb2426e1ab909b215320a420d509b86ae40c61e884129ff32c5c09e834b0e7e27ac6b2cc0d14c3056c0da49eba5fa458206fc0df093e27aa52ec4e509d210f428e49eb972e04f465e873f069606d43e0c13902b6458469f41238d9a1f0206fc13d03b240c44e089c5036a04e40ab814902b62e4485190b709d613bc5bb8b89087a0364014808301be048a4a6c21922b51c7e25187be827b04f460f871f1213492c5d0471f83b2354a38cd02b0a9104f670a813c8c2f13e44bd45a789f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2646687868118a123ee0b1911c8d8b140c30044938a26082a13fc49304fe1b1247bc1a922c5234e2be916c919b1d4c7c4415182a206d2421c3c119251cd67fa87348ed3109c39ac5770b9e14da38fce731bf603e475846cb85ba3172216c65508591b0e39f91c48cff109c7cc44d7887a14243b443a78ba60e948c9407da4960e9c9b084d700f914ce39a87290c65135e0ed871e82771224487407d874e4d8433f813b0d8601f454740a7a08e217a03ec5330276176c862807d0f42205c4f891fb0c0a15742b884eb0fea1bbc5bb8b891722122c21b85cf084e135c4aa88fb0d8e1a3487280a680fb04ec03e85328d9310dc83a407da18a2ddc5c48ba30b02122c2768437077201f48628b7709da122c2c088f311fe43cc5c885cf084e45cc258853702721b1c38990608d8704ec547813b0a661b0c9438b5a8d8743145bb936b1722173c8d9881717462dcc920897f0d1a4d5233fc3a70e3e4d822a7c58f0a0e17fa299c52102762e82290c71f03b6148224dc6c309351486290813b218a2a3a290c71f03b61c7c09d8a8f16ee234c5c8820b09d6142c5c4852110862d6a290d2ef0916270c4df88f70d9a1b24365879d07420ec40d08437091616042e985ef112e25c44bb88cd11f2447c2a7891b071e13642a885210a661d9c456867f125d23de3ce83a10ba61f144bc88f70962109452648d38b024bb41d58b5a908706a4387471f82762daa182c4210609048e1d2812282770eac09d43d986b208641ec470f82b6210a1d5c1a91c3904ee0eb813a843f141c21e858f22961c3a09dcccf043e0eac09d871f0bb6205c3d087d70fb20d2c1a9833f0be212748d991210aba1fd4359919f036a4c4c5f4830b188a328451892de8757087c24e813b07561c7e0e0930e8757205c3d0860f0e6a176c3ec90f30f6643148908ce50aba1fd435986e7050606d418983111cfe3bbc7bf8f8500723e1c1d5413b843e176c879871f027606842f781c103aa2fcc97a8ad90f3e0efc61b8ad6827707040ea8bf315a6264c4c8813b15b11c7e87990c5145628bc6868cf9027633a2253c4c910a5087e0eb821e89471d4c1f387fc843f087c685413b884e173c28f81a102be16142f7873d027512863a987f4843f0704469871f261e06041a583530bb612748628a2518de06d49898be91936052410f8ccf0ba63e0c47f851f0f3a447c2aa848b0946129c2508cf50a163a3a512c1810d9a33e42aa879d199d087e5138a251882327410f80288e3f0704469871f261e057c2ed85ef218a2f5467485db037606d409c931319a642aa865c50b239142ae2e98585146228b467c8feb084e4b049848ca10d02087c6224bd58b0a31bc66783a317aa334e38b8cf897ab1b3497590ca8e3f07040ea88d319a642ac5ea8bf30e3e2b62855c1c111a616148628d0d19f24ce467448d3a61e127452688d3218a06fc855536b8a16082a865c5d3238a154467a848b2196333a38fc71f077e25fc96d4285850a3bea669c79b0f3a334a3b5c73f068a1daa9b4c64b0d35087e1ac8205043d234609c815b171e234438b86cea6c34d845cb53678916070a84ac5d3212924c61dc83b51985080e498805104054d860eb9360a6cb1c5c3e153638e6a1ca44505361874e34029a9c50908dd4cee0d385c69feb23f4482454f891623e4488854f1fe94ca609484df02414c460408128a1fb075c5cb50b583ae34127dfd3531a9107ee0fd82268aa718642a947578c4e18b43ab9310947318b4315842314713ede30f86270d35389e8c5869a94df039428a43a7a4960e9a38fc5ef03421e7438f43a7874e2984537935e9bb30da4969496f88da11ac4b74cdf809643f262cc30d036910be09c919c84db10bc216902b008a193c1364a7383aa2b92537c49d0eb229bc5d08aa5104a4b4c2c7836919ca2e445398b76986f147c2e78cde94e72cb43518fbe94df29bc1b48a7318b22a94412858f014a0da43ac86a32676075461b8ae499bf122c85a92da98b329cc9914c378d0201cc7134a7394de0da419f815f0b0a17bc24e8759218a1a8c5398825250e46cc67291351bb21cf41ab8c3719be3efc66a8ca91a2206843cf90590916070c4bf4c378bde30dc62c8c55189606843cf851f0b9e122c21b8915921a245266fccdf1a2a1a049ae4dd98eb21a8c6318d1d1f7e352a672cdd9085929ce3ac8369218a1a8c24e8d4918c2346c213868106ae326c6638fbf103e10446ae83c11f6d29be53792d3265129be969815f0b0a176c2f790c514de35245398d1b0a3e173c9a684271aba1cf48f68ce5034204ee3cf83bf25b625fc4c0868d02754d7e1f780dea6bb1cf43cf83bf20b947fe1c491fea6b70c449575359834e43ba89ad13526af0c440da5355887645ca9a8c4790d454d2618987da826304c418a53418c9609b23aac7550e9e3f4a390c15b0e414cde0d382808e43161c39090ab0a854ca65d0932383aa2c0298ec58502be061a8d0c61d2341480e35c8280843f020410f8264a34707c40fa82b0a2eb15742af8338a1b7207c1e590db209930b69a48353069630b2878c41b08260f2c41450c1840a0ada7c4c22106793e1e32492029f0715dc7fd43a7874e06d26ccc79d0aa9319e32585530da5259e148812091ab1ae437148798c961a6c2a9c6230dc50e9e09c85d30f660fbc3ac80df0bb6056c1d3833f06d2) (ReplayFast.packedGroup 6 0x17762c585dc985f055c0de4c2d8cae08143734be58a123fe20ccc597239606625f1c52522912df61498f2a96cf17343e24b579fd6171a41bc365106d139624884e496ab17cc80740eb81d64c7a29cd1410a710cee4ae833a826f052409b4b538bca1b7c15b865d098d2d1e248850122250d7e1e6835f08292d1606b812094a7294c4bf4b2b9f9214ea048c36f012106760ce81c89643462c34e4aef884a04e429c4665a4961992529c8cf071d28962798cf4935b195480e466580d20ba42f3887f262626b42fc866513e3431451249ad80d23a3c5b547d3857e0ac2367c38926d23f5c3e9406980d21b3c0ef807d05d2179c0eb89ad089221fc98989f0944b14448b185c301d914fe024853e93e32e048b185c301da14445cb49bb91ba229a4a5c3b11871247603e8c4e869f1cf482e4069a496075c59681d7135a0ba40349287069e1a042c08ba326ba2d6a47dc91d129501a61748069102e469c2fc81d7088b01f45c0406993e226b42c0844905d217bc0eb81df00fa2cac4de89bb0bce21fc9898a250d020d3c4b49359171e28348b1851f036a2e1c2df843700d223ec5a540698f4217d43a9895d0ade01a42228a5306160c4419c4a53a1a23f543ed4a0d8a0a44224f8c2e90eb226b4224887f0b3527ae39d856e937f048409480c909d613624dbc3b917c526b692581d715de0ba42ec8ff116ed25de4f8855d17c9233611a926c82ef05dc4664969a62610e24a0c1f703ea0e5a43fc15b07310ba666982e91a151b3e0a7930685d321fc17486cf19a62daa174d22b05d1234621b84ed08b921fe6698cef05d217e403e47dd80c6089a2a0c6550ca61502367ccd30d9e342a3b3c18710fe40d2367c7670fba0ba428888e30bae334c47b85850d9d1f7617487671282161c6698cf88ecf334c0ec86648d9f1c5c2e88ccf0f3a2bdc0da8c6f02720e8c3678ffa8ccb01f4677454b8b0a0d2c39f911c87e3188c37243dd9302246c3b342e9a4960ba21e2d0af07e2289a182c5c303750bb6041812085d3334c3ac82e9067e0bb418288f71a2643c45b1430585da0ba4669875916d60c145ac879d036a04e40ad88d1171e4cb42aa909b0d8e4304998430585d20bb4689830514c206d409c815707ba1e742a585e522c6170c1e289b922c626dc61680dd1fd5184e03287dc8a971e745a38b7d06923af42aa8b2707461b1c8608b3687bb26b45ab89af16862d54851834922c613ac59093111fd50c1666982e905da0c145b543c5a14615542758b4485db0ba43ac834b078a23dc7c183dd05da076465543dd91ee334c6fd43c585d2057c1a5833f1f063bbc53081d9060a32ac64a8c2f036a32dc5068a0f22c6068409c8157144e3fac20988ff01020eb42a54305867e4a12174ccd30eb20ba418288f721da344c5b18b7d05da0f72182c2e919a61d64689830514c20f145c781b50272458439f909b16950f161748d1314c225ac2e683c51fea17948b181b50b8604e45c88717214645ac51384eb0e7e184c2628b4312ee1b1c3ce87be87bb27ac5a343c599a60ba4689849f060b2d4c5b48b630f3a15f42f28a6116ce3e6418283a3036a31bc09c8af709d6428a182d2fd1d790ba6669875905d223dc8768f831bf607647c382ed87ba0f141ab8829082d0ba63328f831f12076453081b5027205240ab8cdd22c6069c17491610e7e32f2174cccd0342057c65b83bb05d2257c4b4888505da072498e80c900d60482174ca5514a600a465b90510cfa037462b89bf0a1e0c141744f8999a6076424f8d009a471e741d187c28ccb334c53086651a463e2447b8d131feb2d1c4f58b7c9f1315c406f8f89171e27ac5a54f898b9a2e4428f8717036a04e48b590a3144e1cfc27588ff0c262d0c5a3911f12ee1e742f28489168a1efa691c66514c2348c47b8f8303b23e1e97e8cdc9a4719943ac8a610b363e0c0ec81b5027233343ce8f8719bb32ac8cc8d22999b32548cc8cdc93d71cfc4f5466594c215c46698ccd1f120f7447b883b16e22da45b18b670e7a1e6c2e687172036234c25486649f1333343ac8a610b3615c46698d131fea2e3c5bf8f8916b13fd62b887590b363e641ab81b502722d6c3ce8ff50bca143c8b185c3098a1b1c2aa8b909feb2df438b917d20622e127cccb5316c62d9c7c4c79d0bca143c38b81b5027243a4363910f22c533366698ccd11ee20ec7c18dfa999b1d64530859b0ae2334c7c1849f19993e1e2f2850f22c6170c26286c70aaa34fa666c1b5027207646768ccd19ee1794287879d0a3e174438b8a2721d223fc363911f091213127c1c1d900f93bbe6698e8f83b234026fdc1d919d9344e06f8cd3a49614840eb8ba0993b15dc8ab4c93a4962bba56bc58125e114869258520937f4cac65b90531a25148657781d703b60fbc2908a8f15de2b5c47b81d70bb626fa61bc7170ed523460ad88d10ba22e3a4dfc5111282082c2b889be95ef06d498981bb02b6170c26284c10dbe10ca577c1df21f92ba613b82b082a72bdc574842715dd03b607684c0812302440a9819497e714441054bd58e2e225a56cc4910a0a131256bc1d717012b4e2ed9304937f2d6c5c88717137d29362ed919c945f04e48b04735884e1cd4515c4ed2215289e2e88f82944b077c4e1c1d716fd26fe2e8851f112e25c44bc911f120e12248a148fb8e7e23ea4c9c5d1112d)) (q (ReplayFast.packedGroup 6 0x15f439e85a90b3e25ea618c5db210528ae47f88f914552d368dc8e8e958b1ccc2ee4a278bae140c2604a13904a1812413c827211d28468c5869e920f0a8c70648158e5e14b430791a5227e1e423adc72f0f422054307417182e232843ad81a3179a075c483475b8eb6331c6b48b4d02e232845088a1303ae2f3415381e1158925e60ad8dcc8eb71d6c65e8979158a289c5a681711942284450981df179a44140da475b8eb6325c5138ad31699289e0b88ca10eb6325c0f283ab197925e60b88ca10eb6325c0f081e7169a2b4c65e475b8eb633144bc8171194228445098a27179a077c0eb8cbd169a053c1b990b30329289e0b88ca1034647a45a681e51c3a32f24bcc75b198a05c46508ac503c2076c5a691e917991d6e3ad8907a4962d323adc171194214845e681a30eb630c465c8717132625e44838a270272079465e85db03c22b147f8908719521da46564c3182e2328429090a517991d6e0b88ca1102220144078cbd199233f46624171a4962d3498c8bcd02e2076465e444b867e105a0b8d321158a4c645e6924b169a17e435e85db1fe2331465485850896331c41291a723f646cc3028cad1972376465984eb0b9e01f4213851f18621a0403992f90eb605c2225d321158a176c7f88ca90d7a331498c8bcd0896332486d9031103e325c65c91a72366147c2e88717195a32cc3b4848b223e23fa225d24b169a1af4662858526422b142ed8ff1195217e498c8bcd02be17bc39e931f00fa32b447b8bf3192e32e484f851f0ba21c5c4bf898107ba1a34225890ca6434c645e6924b03aa2d3298fc803100232f435e8cc4a633492c5a68dd5197a4c641e98a1114264c4c06d531d90261992988c5e5060a131a7fcc5e71ff12c863288b20866707dc0f98332a61f201c62e4f898c763e221cec1af0f5a0f8c1ce5309821602f28a4c6670d5a4522810d021042d4c1e32586e2993334244068d0a90d7400435c886b05010ed61da83b119314c162d281c8a5eb29d44f0852114d94bc66438521177d4bbe16d899ea5db2bfc54e852116014ba616c8adca22f053c88b500da01a0312973c10101f636ea4e9c1a313aa274c7f552e599f6109c67552df82d6259296cc9911a554b0605881a301e90fc630c83f0a56f37240858e2aa527098c35144638cda462c23184330b161a8a430c69f0d3a1d2c43045df8b16177c7f443dd8e7a0f7484f4fa7a5261d8c3af8fa6a5273ed43b08fa8a3ff1e848ff5269884e05c226dc43709ea032c26d51298b320dec89446c582d24b62153c85d12d107362eb86c4825b06bc0e682a702ae04b40dd80b323d5499e2ae904ca1cf439c44052538bca220290ac3d3082547f601d85c503d1099e1b882050d2e099a8f9c593214d47a60b4814f11070dcc44151c982ea3f3a7f4c7d70f221e4c3369064810f05ac0438fe8a06b061481a4de78bce379a8e2cde5202d4696398864b0f213fd627791f31fea24828cfc2e11172411c9305193878e0a028c4c7470ff5325664a8d00a2fb1aac933517385061b9a197c55f065e019a87bc81118fd43a687490f680cf002411380670add45b651a916b9452299c4078a64a2af11cc3274ef18cce08ac81f4521901e148271ec2af253121ce00c801101390a3e0c781b4851b0a3c14682ab052a38f20c9cf4d1de208ac7894143832611ec052400d801a21cc0a144758f1a11d435150d18066434403b5153802209e4107514b914e22c48a4c217000e09d2327c64f0d41450e289858f0bfd023e0948127037606d40478083242945061e991a4a23b14444f89163036a170c02484c0a23723fc79549f197e627c23dcc7b9210544561eb8b0a835706ac0e54f99834635a2586c50b1f312a5697481e103ae2a5209fc12b027d2a3687e90f90a392a265468b0d15122da2885ce1308ae3e6a884c43f090543f62ca85910a39125e24b84e8a1ef34246a8880b1ab543a68748d0d100e3402874c80910263552872cc5d18be203463050d5a4a601ea868d293007d0bc62be82f0a18320344008d54a15f3d843b08f68a15706840b183bb0391334e027802d01f201da152c2a519a52d5e99082808d8308cc93445678d820a020a6c195033605342b1856702d62d5a830c1dd13c141762fb81a317c5414e0a681b4a0a30d5c20b5031903e47ea77bc5910c0d3bb62cc87929dcf090c91c4edf80a6085a722c05d04a6028a71fcedf1dda08dc76742a78346073a152c2a7054a0a6414d8e86854b0a9c73782a523f90a9e15382a9053a3992669ce4519a638fc15591fc99a70a846694e459dce391414f8ef6a01f1e842ec88170fad0c9e3a183269ff7179c95b4ff9a1121f627fac5eb0b9644427ebc743101625ea7e4c7530ff93e6607192e70b6216d4271856b03953e2622b84289beb164440d904c9a9f207c20b4cff9bea1f1a67ec5911036448261cc0f118711a5634a868f11c126de4db880b1022353a4dbccfd100633fa3b8c9b70ee13e1e2b991889f0715f49954f2b8aea4b92226c58308993bbe2f390d48b4b13d42d24487837e121a0b7c16f23d13aae2f6911a82e315d40b84e8fa1ee1fea717c36322a537ee56e880b1605344e37f84e899bb0f8488a4cd385463902666c277056532de3cd87c4995738bc0868eaa992b34344018d0a98af200c5b74c4f9746200c5d04c398922110a512ca2519d1) (ReplayFast.packedGroup 6 0x425c531511983b6266a882c99f2456291a87bc31d1391434e2c885f70a4a176c0d19121063a206c51c5097a0a242460ef89e0a0bb079c57a50518f6247a44e249e78a8a29523d8c7b103ae27823d8d0970c5a0dfc31589e70f661ec482e85db2121279e84b837f0c5618b40eb90d313ce1ec482e85db20a1434e18e9090a167058488c9058897f107c21185e5097d425e67e909183ca298a828c1e514cd40ee3d68be38be2176c0d48be2a0430d4439e8c9c9ebf06a41f649938dda264a2c6c5f7035e2f8a0aac58d02a937de20f89a68def16d46fb46f58dea184437b43b18762339a7a1cf430ebe3d7a73ece7d0ec63a5a7a3c7631e8d3f462578e8c9f9b1aac95044b38bd6122c48884b2878715d41e18f2a9f330c3c3c74f119be226fe0838dca8aaf17ac21b851f084e242c2ab88eb11fa26fa22dc75d08b53c0e187920f041d33266ed82351da10c6e1b6841a835b0f4c18d85f701c241fc91791b1199216fc0d6855f0ada019c311867505020b4a664c0e120fe48bc16682d5035a425a646cc8d18dd0fa664485a507d12a561a18345167d16962ec888087d332241f4831d177e321c18e85f90076199441291a71e050fa664483e925c231bc55d81db177d0fa66448f11152a31bc55d8825224215c42ec8605063a2ad46648b3f16122cc41b7873f07d2140c9438b391666032c2d246cf8f421b3a788cc891fde2cf478881d718de20947c4c3cd20a13c0e01d8f029e230f945df422d845a3d0a781cc8700fa31d2749c4271d2505560aa85469d1f176c86d4e1780761af46438c7500fa38566ea8bbe896723cc2594ab5a4962ad2663c1691fa12ad655a8c70957b0fac8da46c38aee1c5c3614ab5956a31bc59e90c503c22aea55acc711baa2efc47183e9157a43140ea8ab4957b238c1f485f900761af4862807d22250fa62fc803b166e1af403e8b3e807700ec55e85d907d21ffc3018c70957b2af46458cc7100232221f4cabd1916331c4048c6f10020fa401d87ff224a176c59e8abb110233260ea8bbe87d31ffc01d85db0c0a47ec8928449198e1d648d38c7d1912376418c83e8937f234403589be998f331c64347c181961f02641c48b1222446a55eccc719922af46418c6e8b4b16948554ddd8bae40b2664ccc9090a31ba664c7a1007617643ff8cc9224215748d38ddd202d33266ff803b0ffe40ea663d0910075323e86c869e967711e428e403ba49600ea326c5d1167500ee326803b18fe32244018c8a807731fc01d8c6f0c9a202c74748e58f4623948d048ed81564c2201dc03b0ffe23b439792b90c1e46942e287a522c61b9a476c64d21a5059e04b8fcd010e06540b391f68c9b19344768c6f222a31fc5df8c851c2a1932476c64d18fe00ec3ff8813190e1d1c4768eed191b079459e48ed90261cbc643464d8c9a3222353c0331f111936353803b0ffe1d1c63f881118de32346478bbf23560f5c8c4866b13f227f4470864d11da40ba647cc6f0e8e00ec3ff879711da2efa646cc7f249632160ec8b3c99030f4420b4c7b9e22090c7814b3b8aea14ea55ec03b1b592abe28784c48ecf1d1c8c491390fed00ee01d876719fa2aba559c5c51c2d2abe557803b06da43dc6374aaf80761d6c3b349cd935207644e647678ffe1d9c3cc803a8ecf1d9c6378c85155e2acc4058b411f32077c5e14ab3955e00ec1b98b3a955f31fc3b381e518dd254e1e989528ecf0db401dc03b204200ec882803b21a644541b58b3d007642ca353cc87101a31fa1b7cb3102c62c2201dc7ff23f600ec1b78c27067e44942ed91210c0618142b884eb063205c46388c7d0a3e2abc8d385030d4e2cfc55e8c7b02c22acc3b3813903aa43fc5e04aaf8ffe47ec63e85db0c0631c418c8605224a0fa66138b3d18ea01cc1f449ff83aa2aba353c73f167a31e40b0807308bd0fa627592fd0d4d0d6e2138e1880770d5c01d8c6f10260d6c63f8cc9167a32341f481d7177d00ee89e87ff06ae31bc4ff8b3f224a323c64087a10076331a4ffd13d06ae31bc50089ff03c2075c55e82a7178144f6641835718dd444e0ea8abc87870f0c0c3503ba24a2a52664cc8320763232648c1d718dd320e6648c8886df0dbc8488c8286df0dbc643836918de203c644436f86d231bc1b78c8d990e2024645436f99060dbc4bb4c8398fe444c1b78c831e0e32346488c6ea22732346378371191d3236641836f06ee2c2c8694c8386e232346408c83101e444a646c371227a3234889513d9022444e1b48c6ea1ef43dc6445105990e31fc4068c88a1a7321c63f8807191542ce63f81d9177d421e6ff8c88a107176c302502198de31fc648c813190d32366418813191932166488811100a32121b7c37106dd3a3e0f28b40998f077c5e04c8f998e323c4098c84998f20244058c8086df0da41b78c8718de2024663436f86d20dbc6378dcd83ae2cf2664c80f190d331e5df83eb19153316224842d22791aee027845700ee46fc34540798b8e1e8435d402f830600bc03c418d80b6063404e4cbda24a147265cc663204132ce0229122995b14d401e87d582561c1c3ea47e183461f82654c0e121f520de0b688369943163c283914d2225325e2ca90d2945728ac79549bf886e122c4df47c182c61d0c1e093048b53122c3e045a1900e15f427985a9245223e447e8921130617ec2d092da8b53))) (q (q (ReplayFast.packedGroup 6 0x1cfc1a590eb14aa06d409c91610ffe20042b28a68824716240f489e10bee4acc53387b1249626f42c28759145245ac1a885a1141e1cfc350854914aa1c5c64e895f12c220fc37687c714d216045218123262a27da2a4c5f72566299c20f85e10a92163438987ad0ed633fc53446a1937a283c39f8a2906a21d648b58a67027245840ad8a548b430f6c4f0458993c206bc70e457b901e202453f41e993c207a49258095143a0f242c483db0af61ec400b801f013e1d64313861f08260da411386a10b4224fc18091bb041d16862fc898a8b1306bc917457b8f6216842bd83c9239a250c2af847d0eb2189c30f925d0d3911f620f842108fa047c241457b8f0a1c4c20f85890b4215ec3c287b10bee078c57a871711cd15ee3c285a10f6217dc2bd89b90e2e4acc4e44785a27216842fb87b1149e4acc3c289c9137223dc4da84ef25fd1e162d085f725660f3c51b87b1149e1e145058a5b0e7e0d2c2e688d309de27ea3c2c5a10f620f3c51b8a4f0b9215f497e853b0d1a2584491859d1c4223dc50445a1812a26bc0f192d5131d15ee389841f0b1107a64f080950f0a28547b7809513c21e1450a8a370f6215f4527841f02d2068c4d390571fc228641d680c90b9223cc50b857b0b422494510891b124e07a450f8c37140d23ce4f085970f621d641f289928f0b1e1447949fb91ee2902479c3df236a415c479478587be46d482b878491b327ec46c4a378f621d6404a87ff10263eec50a8a3721ba27ee2b689fa9f771ec4403880d012a3eec50f911514413eee3ff91b6938f491c959482783ca27523d8c7b113c241442ed89c7146229b44139050938f025450e905115a6075c4e247b1938e02548308a1b0f62331c4de47b1938e3eec830899b03c21ec2830c7b11f7629b4869899f198e07844e247b194da1ec4828c9c714c53eee4e38a6d012a41fc8698a1a9edf07944d749c79396271c83f89e103b241426fbc3c7082528fe0ec89b8938f271c830899e9397025450e49c7812a28744cf8cc72235239e95989a28b031eb42fa84230a4a06a489344d583be28ca17fc5351d91025626a8a6d24960bfc90382ff1476025225fca3d0d0227b21ebca590e2e29d21c0c1e313b90bfe17f85db1102278217fc9e1012a492c2c083d724ba02542c083d70832135430f86270d3a02542c08927138e0f5c473837f004e18b41e782ff07de107c00b801f0ffe272c04e91cb0a3612fc7fb8a3f1f763dbc1c08f9c947f037c4c849cba5aa02524e3c62b0c3e494c37145819bfe1602445d30f18c5160604a84d5105210641e9809482ab0f4c7e7409589aa28c40aa8095111616040f089c713ba26f41f285971325271e51884d502aa025444589e109aa05542c78a310b0207841f289931389160626a8155012a1602445c1db0b03267c51f8a62812b055451884d5012a16043c28597132645323c2c1e5138d16062c0857d1462204c0aa84d5149e19944f3878511163884523488b911644e48d0488b924220fc92089230dda204c2e48bd503ca222a3c2c097222e1e1204aca3102aa13540f289cb012a27124e5c3e52299271e0f38986932717dc0b4905707d61d5a0aec15d17a9222e4d289c9124e272a2c4c5891115175638b9068812b165c04a878482bb0cd464e4155946213540ae85d502aa29946fb89c682ab175420f89a7146205740aa8a63149e135444b857d132638840f281df136a494c4d24993924220fc92081e51396077c49389a4912f29b44098a628bab296451e815d146205542c08f83149e175440985c909e617ec490883f2482225c4938a78912f28c484885d582ba298a2c0c4d514d905560ae84d51462293c0aa8a3d14da298c53a8a5909e6204c32c87171326248a0aac4d5149e107c51e8a6d14c629d427988130b9a484c49186ed112e1c4c0aa854b83ca271226cc1610a95057651891b9241e068c26a8a4f0bd6107c51e8a6d14f210dc2c0880924821cf44c08983130a246c47e9163148e122c27684d901920f947f0817102ba1dac43b87130a3e175452c520fa37217e451884d513c229b453c880900fa291c0eb89c52456076c4cf51b989aa28c46ea91b912ee4bd28dcca312372176c30f920f0f42205c4c691a70aba405c16087d912a24abc1cc83130561483e51884d51baa4bd28fbc2cb024146e692589c503c2267a8d5c98703b626924e3c1e5138d46860f289b8a27b44f457a514d83be079c4c4513f9e723d641458faea27b056c97b48f391e6265289cc58921d5150e2a183130ba941a63e186ed20d1447e0f18a2891e7078c4d844d591e6492c26a911b83c62712882c3cf263104f62b9813c91e723cc53145378e263aca26ac53709aa29e440e887aa1ef44046ebc5c522c514de29b8a3093cf107c21185e5258d135629b84d51461221e0708fe089ab13544cf92d513c1135682888f3149e425c87b81d90312290c4f3848b0e86057c1df81a10f3e17ac28f85790386221c4bf883d09aa42aa0c4c1891bad43de47981d9141d425e1b19284a0a3492c4e2428da5760a32479c5370f631af451845378a6e425c3d8924b21ed14de3d889c5212e14dc2f892a702e114de84b905113c2293c29b81db220914de3ce81a10bd6122c29b81c312fe1f1c892881b14f114de20f89a714b112c62e9851f084e15d488f88f311fe12c43db8536a12f) (ReplayFast.packedGroup 6 0x202c660419b99962044661416b974e20445ce407f82d601fc0cd41ab97ae109c5ec408d82423f9404691dd216206aa043c087005120de3a58836835f06bc1ef91648d8b03cc3624fd7a2e214ea7ddd28d102220146aa4bf9884e2fe276cc5e30f423b643ec87d70daa4d8c8e247298e524b727b7c43709da41d2134cf8f07ea3dfa049c09304d13d266c88f589e6f405c36b8de49337266c0f2898691431c0404a88a09e6b23848804f298b2a1e3a791c7470e621c9c45087fd05aa3c2610e88e09e0309a4947826a8e9f08ac77943378e9e0cda2cbc597012e135a774c7472275001627d80049dcf485c9514a5d94ba1462772c5c10b860e6a76ec4e9190316c42e087d6833b06843cf83bf03390d8e1b1881d19013b4e2d985c109812d3e2748094964b09ec1594a13812e2d3a390c5d9142506560ca8b2489274c4c2498bf30e413b3e8ef81ba9d9b01f45d94c578b2a027a5b8ce131df6091c7d449ef835a27ba5b4cb7118ae2da2723c9b719ed0a667238ecd05320a6c7454ecda08a3d5a723cef91dd20a7c723437586ea441a73dc2370e0a495a734c0510cc6470272fc6390eba2942729c55b0aba19ea71bce371b76060c7314e45a15e3d2235dc0330d7502e62d885b5017138fe7a68e6905263c8a419c83305cd387e6f58f37119a3c026e7cdbf1d1223347264d8b84aa362a6c8cd911e720a7c7304d9185120a1c7464d8b8ce21f725eec86d11750a1676e8bdd050a3d625eecbdd050e3baa270c4210846138404a4c07980e362c73182a11cf5362e155829f1e89301e79f8e7705463de25facc07086e2fd26c4c5670fb135de1b6914e936b173c4da4d718e0a21d26b6cd6d24220a6414f8e489adb3a3477d829b1eb10a5e2f59366852b0a546c88d710526362214ac2951b160a7c6b6429585120a1c6bb428b852a0a2c6e78289052d373e1458f35053e397a145c2a105460a2c72b4d4181ce074267fc92d0f25178624585e0995b046c0818caa888f006c099844698f7194434e4baf8dfa1d4466e41e983d226323d4c06f175d1c2e3d4870b0ff928463258a1098d301f462f4bed82c20f0a594c4830a2d2c9e3a387f69617317c4458b0b21c9065659384271651022e045819497c31804302859110552f3e2188546969f165c842419d89c2138c37780c9033a1faa597c3b71fad2c7e28185d70c092a562e8879b100a0d4439e871720da32721dac3b5179e0ebc5f04a8995122cbc54a81e303aa2fb254aca8903c22cba1a0c9f7163e0d0251bca37152a31a21a0c34d06822d3a623c53318674194307488382d2220a615c59906e6419a597ca89165e07940eb8a9a965f2b6c0ec8a989647190401c842893ef27dc5918b1f165d27de4fb8c2b0696311a4fbc343163e30ca429c9f710a530de30c929097c71c8c3884203805a080a595c31303692bde2f184c094ff02548ea870292d735044b585730af22e623d5c7a90f5622848f0438b9f1e3db41c58f388027004c0504a69849a384a533c6370d521a1452bd2950de129561588ed7007529460298cb8949f195c8f1423d9be208f47a84a439fde05c2520cd0d1a1620046844a3f81fa0b8a4d3c809134d28ee82782e294730a8c6d24a3786a22a545984a3590c6044406346d18d5212bc3684a29846e495a510c237014e495a437c6610c72092c43748758cce21d250fc233063e21d2458c6ad24ca198445888dd0de1286e9329273115d28663568275115e218c82448e991d2219406349ad808a26b250bc077142b001c05e4a0f8cd6149c292864b2265282e2df85af036d2826027810300ed281e2df89fb8b5e06ea4fbc4c9017d27c6333926113761bca4e5c4cf139349844dcc8a510da033a14bc2871d0d0a564dc82971ca60a54732429785560a5c79049b99cde3ca41498f52936b15d470f49af9ab6269e4028d589347179407643958d5a49b481c827487270e541c94993805a043c03b4769a61639a238cc7170ed10cbe2b6832e8d43200438c42e98ba21a8208cc11905d116062e98580931f1914656498b85ae4ba24b7c29b1dcd25862eb89f0827b172c09e4023804a008a4a6c28b22f92136157884c92871acc464414384c6050a479c0431c8905de1f3817691cf45dc04a449b816e126a421ca5101291ec62bb8b2a8f0b0d644a6476b8bca2bda38cc5d314ad1a862bb901a84db25bc13646098a4a28e22fbc8011b9d17862e790bc8047008c89745a98772210a2d0c15b0e3116763a48671248909162f285e1203908c63218fc6845b08c41168e3f046608ec7724231846231ec11f82451e1108c67678ecd04963b4a116c22b046208b22c6c01105011626321923c8b0313c42d445659116317a174c117021639aa0c4c22b020e0b7c45c9003208e3f1c3048ede82470f2407191cc812b0ba404a8189139643b43d880950246492c4e58565149e16049548717147d1606954857d101a160452089b91c42249448d859d05e6282a2c0d2fd214613bc0ec89b48247048c531457b80fa290a174ca310b02159404a87b105d2148453342e98aca272c04a87b117c61eb42bd82e903b614844d145818f621d642b28a35012a19940ef92a48acb4a1c4e54549a54a28a20f4c55d202d048e51d809593c202540f481231baa286a091d24b03d227842fb87b10b1226f49598a6702460f3c4a18a0f0abe)) (q (ReplayFast.packedGroup 6 0x13c4265828301363aec16582c51f663c74356866722962374379409b9eb21b2c04d81ab15b60dec7a0409b8212040c04d46cb95f21b2c68049319262341c1e08c9e81373e8c709809b0a390e0e6d88db51dde270a0e7c3030369062691a8f1c811b06240d18e1d011905a609b8028811b06240d1808d09e2217404a8a5f036a06ec87789c32626052401480d5017309e405c408d8312068c534885d2636038c0e7856b02d20e0c86784e914be298c160808d12ce06d2534ca6915f2340407990fb03c22e5a534c31b14d113c628c8fa31a4e2be42788d369523349c06f8d5094d3349c9af8d508f531ea45878071160d1ea603687a8931b34a403e8d5692ef33b403e8d02923b16cc95646cf9eb204447464587923a317a0d5cafb032b01f457541898312492c0ca8a69063a0624925819514d21b3c0d5858703ae2a422c3cb1303aa161c6758ade8b0f01f43328ad4835725dc6a285d9131a47ec3018b110ae233947cd858703562d8c1a88a951efd2d8e6018bf9181d06ae0d58bda952b0ecc3cf834f06b21a924bbc5d923f6180c6728c688d9f0624925819514d21b3c4bb81d70312492c0ca8a690d9e2a54626866519e125de53489770d9d2c4e5b1807d16d925de4bb8a9183b62a443328b7895232a4403e8a8a92ef2a545b146cf962217643d087d9201e194c0f491fb12ee180c4a88ce50d9e3e6c7d48beb0d4a078454e91b321de02548d191df23ed2c462ec91fb0c0633945884a69982a2e5c0eb8d0090f3468c4504195831221e418e818910f2492c0ca4587980a304c2138bfc832b424c890858719361c845898b71032a0754969836908ea02947d4910b15c9065684991210b0e326c7cd872125a6161c1b484751eb202940ca8a691f512dc696990671eb12c4e39092d32242424c1b4847520e921e60c492bf182a354403e8d268313492c0c48b1316e221e460a4b719626062443c8d2700fa0c6c6a849c38dd23f647d74879a126448435e855d20d2270c7d7887925463044424865716e1304643c884920d92f5e28e8fa2968b1d1c87e8ee6962706245eb8cfb168a3052588cf9b16222c4c2138b0e968b46a48fd8c9b1f3630045a28fd11f5d2fee5fd842718212d168d98095224215742ed8df5235221e49518fa90c4206ec35281a523be4c4c5a2454d8e2e153267dccfb17ae19940eb8b79172d33ee5eb8cfb1a012f5e0c48a89189a2f5c2ed8df525da078458b4bd783ae076c5eb8cfd1521313654491fb189a424c64d8c68989b0bac54ad1fb0bb6424c64d8df51f3601f497242eb96c6075456a41898312313417591fb19f641e489085911842303460e8c1f152a2c5a83cc66503ae2de68d491fb2242326c2c88f9b16f22e0c2138b9299f746a48fd8c9b19d63e6c3328bea99d746a48fd9121193616447cd8ceb19e2109c67d4a9787662a5a634cbeb1f35302e2e98cb6876331a460583b11a1941d63528fa898d32fbc61083b317bd302e1dc83bf199d0bae626818923f6176c8268591181631a45f78c21183e30745ef82eb181931a603e8d0903ae2e7a5b8cfa9014a1a945b88c68a0db4b647d44c4d83123134834cf590836419e1b491a90bb6448435e860508ea3ea435292d900fa317c1268243046e384c77d88f31e3931360c489c31f5e3d648fd884921261af464d8879014a3ea470986a525b2442c126807d1899302e5c08c0103aa2bb24e1d1fb1092424c35e8c9b0d463e6c7d48fd125b106264e18c0b0dd2106c20c83ef036a0c347468f5905063bec1588037057e0ae475d81891e39302e4e18faf18163f62830c07d1aa13f667ec8d529817106c62c82b693872a244e18a610dd20a0c07b8e8d1eb2302c29e8f9b0072286c1588efb0d724c1c7d4824312de22644498863116e1eec16f8ebb07f233de15f8f8e98173a343748ecb006a286c15886b90dc6194c32a8fb51f3614d467b8c0b03ae2e3a50dc6e90506378432b8f39244202b450d8fb293873ebc8308fd914c2270a5ffc1d71829270e7d78e8d056e337c7cd84af19da270c5ff4fd99fb231fa830cb9b216a3062828c6cd1a5d175639e879b0ba92fae5f58be69fb31b34693471997421b345c046a18d4241e438c4baf9a161b34677472999d2109c677427f8e522ebc2f18fd51fb24d8c13f8532a09f1ab4824c0510cce085c4dd86f0a08b203c6a95043886e2bc2810c6a31ea112d638984b49f77195c9104ee98e7e05762e8815c8de7199c37947af89c2479a13fc7af04fd2f5631b927886830fbc1a045638ba22f52197c563065d32567dd8c94998b0afc8cb4be3903a3ba20f4c81703d12c8e2578b228e8b1d145f1496f8c7a25ba011c0190045250624e8cc488c7186423145df8e5a177a096c94102590576407815c8d8717443614167883e059a40ac37110292f564078bd49ba3200481048e591ca14b2034c3ef00d12f5e549852115012f3e07e8dd08aa315445eb47ab8842108c5a746f98f561be22a8c5510fc917762ee8bce9c47388c5a247498f261e443a4869e9a8b0fb43b88f8e9a874b7466ec8a119b926de6a289b7100a350a81cc811160115063a5835d0f29148e2918541208535164db8d44a03b349c4088d2ca037138c04a4f718dc24aaa665c1f303ea0b32661d0410dc9330604a80d697af17ac8884ba788163dc203dc68b237e01ea0cdc19b100a) (q (ReplayFast.packedGroup 6 0x22e445a87f3203e09d430586110d0d06be12581ae815f3bec6b680071f3600ac8c18fa91d1a052c2368fa31eb20454121896f112622dc171402b800e3e6c0228655029600ac66f8f5903fa3644746814b008a001c7cd86550056012c66f81fd1e7202b47098f5903da043412281f1005a107c22480af1f4611ac7d480bd10be215429e80770c7201347da82fd202907f635c82af064a1baa057ce130056001c7cd8cdf1eb202bc0f6c249035f16847bf40af9c263a347ac810d0296112405788bb05c500ae7468e13005a052c2248efb1eb235b4086824100563bec0fe8e8c815f00b44318857085a02f203cc02d11da129c5044045800e3e6c20f814b1d1a3ebc03c846d008a06bc7d180af03e2197466f82451eb20454576808304e102be7d78e8d1df60aa415b8c7480f33ebc0038f9b083e052c2248e8d1c2600b403c81f10096197466f82451eb2043415180af1d7607b47d1846b1f52093431b8e69071907b67098e8d0296001c7cd8faf00f23d64151810d19be00b40f6438d9e3a018c138c15b202902be0038f9b19be3a3401680af11d907b625680c7015f217c438852b0b42056c7bf80af1d9501e6709802d08923bec1548f59021a09042c4802b9132218c42b8a16800f052c74680070cd23d641b28faf00f2052c00384490cd23a347ac83651f5e169c23c8fa90c7613ac01c841d005617e46f08f3903da02b42ab85cb04e23aec08f91bd1f661ab43309265116222b43f9900b125e498c341842b0e82092c38a88d284e318ec0568557094a172c01c8daf1b661eec42f885b208e402c80f8a29085609d493282711e3a19643578fb312420b1c488838d1f1d169e7ac8e8d1f4601e4220c4ab022a00e42d380c70c1618ec42d8fa9203e38f49188f3886cb11240d7864116460a8c27884410b4e155c07e89451f4602b475d83651e711b167d986b181a63ce2334c0071d1a00e40a58449005617e477d86491eb235b42d38fa308f23ea44b782431132226c43189190f76498c75d8fb3023e46f22d3c039022a12ac89580c68aaf00e4806842886cb11e41618fa917aa3eca003c14b08923a347098f59021a0d942788faf000e01e66f08f48800f3a340a584491eb2384c086803900f23ea4126863b0a7a217c3dd80bd1d76001c05680771e722164161891924c63eca29ec24d0fe62154931807714123ecc291c0511d760b2478e40799d1a052c7ac84491c260d9429184eb021a13c47d7865703e200e40158db11b5e36cc6da8de114363ce42f380ad017a217c42d900b203e48c4932860b0d5e1ac47d98429085619ac2e585730cb2248449189110d1a067c0de81390a761c4c3eb85c120ca01e4284899e8a471124709810d09e23ebc01c8fa30956031c42f885b2016407c214860b2462378479c44f180720a8c25788e916450d967468f59021a00e477d8d6d048200fc8688899000e49ca0e9c0470369052e7468f5902960d947cd902b219201148c18efb1ada4c047d4803712de226443187bb03a63aec7d1811f21bd12360558a2900a626e2238c11f01410e0e79c80ad24c90dee77d864900720e1a1b2c3831d1a00e40a58f59005617e42388de11e7236441bd8fa30a3a03dc50d836503690dee0568039022a074c1bd885b1f52407c0df92651f6511c674680391eb200ac2fc8efb1ada11c444c88630f763aec0e9921d1f45074e08a81d3018d11c601f896f045208ac7d48f1d0c9625621c1c3831f463a347d784af0c823d641518039029600ac2fc851d01ee047c0638ebb10be216c4329003203e21144a686d11e723ecc23881bf1f5248d415e8f1c837f19ac0df44719d1a3d647d782a3070e3bea1c1ce8d1f5e12bc3208f59054600e40a5811506fe031c7d9885f20162c8c2298fa90cd631d415b81bf84c241da0a5c4711f3606fc7098f5908e23e6c8158efb048235b420f83831d1a00b40868faf0b12226443187bb017a3aec0568f39036a326c0fa80490296035a238ce8d1eb2384c238848d1f5e3e8c1c1802d021a00ac2fc8515099613c46f08f391b2202b405e885b203e219c9328fb309be3aec02780ce89e33a34709802d1eb23bec6b682410c923f1c44c88630f76039475d448d9f4600b4086802b0bf20a8c32084af018e216c4328867108a1b447d985150996137c75d804f0156033a238c48d070510b600389928707384c01585f907062f5a1fec24d021a48ec79c802d08ae18ec9318e6912723c7442b8cd305763aea1c1cf591d1a04342d38aec860b16c4182437b88a60dea1bfc0c7202649e21bdc4ab0c7648fa1b2c313255d06fe21681bf2245074e25684ab1f5e32cc7cd41af895a12bc7d1817388da3e6a0a2c77b00cd034e1618eba815f060c0a2408d8ce241da015c08d075600ac04683db011a00ac83f838309e2132c14181c103520dfc0d783df0d8a03cc13b85b303a63aec79c817304e202bc61788ad115e400c43680d30002013c0298e131e3a49f404e8fa9040a0ff477d40578cd2015c10b41ab8aea155a04dcebb01fa3a32015c08d03520dfc6da83830506026c07b8e8d1eb209dc6668ae91e72195c056892b115e218c05e802b006a00b401c8ecb1c263e6c61282fd0a7a11c412289290a45026e0468383262a3d6424c8a890d96305404d8f8f126220dc1b2826912ed026e7ac86cb045202341c182771e72) (ReplayFast.packedGroup 6 0x12ec7cd8e8d0072015c021865701520a0c6c89299041e3ea41298f1d018a3ecc1618ebb015603f405f8a28818b00bc02b80310cae010c0548283041e094c78e8229000e3a3425d8f9b00723d6424e80c51d7602ac07e9261017f029c05f40c5805e015c0188657008602a4141820f04ba3dfc1298f1d1eb2364408f80b30836480c15f83d91f1e09a419086cf158102a601880570cae00bc02180071d1a12ec7cd80391eb212740548fb30d6607f47d4863b03da3ce405680c50aae217c224904703fe3c745148ebb023e137c86f8ddd0a3507fe02181f100ba094c33a80a1058e141453f41ed805e015c0548fb303fa3ea401886570086001c74684bb1f3600e47ac82af0586083c75d82530f76288478e40a98062015c32b802f0086001c74684bb1f3600e425e84b71eb212746d88db500ea3ce435c82af041e08a412e81ed07260a0415f80a91d7603f40604075815a286202bc031000e35b474684bb1f3600e47ac849d06f628d444c40319eb2001c24e8faf03fe3ea431b80311f463a34151811504263ecc02b8f1d046e198c91a80750d61084e31b8bd506fe2514001817390c6030a02bcfaf1eb20b2475d82bd1e7244fc02b40319f5e07fc7d486371eb200c40178007093a3a34151817304263ecc10b8f1d046e198c03a8f3905863aec07e9234842f0174129928911e60e1418c82bd0565084e7d78007005e00c40ff8e8d02e63d641518fa9093a1aa43308bd5127a2514422904b203e245c43188bd04263c7411b8a29229221d437882e11d763ce41db8cf68427010c003849d00ba094c10180a11d7603dc05580c282e700bc7ac836502e507fe01881f1005e001c328929904c20acc0ff866b03fa1afc261841f2432455c3198725158a162c496830d0f2507fe018802f04c2194402180071b6236d47d981ff09864864239869f0d46118c90d8ac483ff3ebc7ac8e8d005e00c494c828304c219440218007093a11e40ff8f1d0cce080c75d80ab01fa40fc061823310ca3dfc422830f24f218fc7da420380b211c20ffc47912b107f623c81be81a73ea403cce8d022a00dc4b6896e80eb1aac8ac914a80af1aac7fe894c80633ebc7ac8efb000e127474682b700623c7402b8fa90486401435486ab1f660af479c4031806e3d6414e8643000e127411582311122226444d901f10c621147e6803080af00bc77d80371eb20a743218007093a49f412d8c27047e3dfc19583291f1e3db41c388911132226c80f8863108a07fc018c7bb24f21b12017cf59000e12747098031005e01e40698fa302363a346c880571f52093422c80751d760aec1018f1c80eb00b4055885319a5015e70980071eb200c401780790506034c7d18e8d005a364408d849d1b5e36cc33e81fd1e3a014411a82171f66250c1618ebb024a02ac05f885f10b6411c42a886700ae084c4c98075019e13642798aff21862be210bc23500a2001c746802d02361274466889f114a412c2648857116a02fc4c982e70156115475d8f9b057e402412f826883fb1ae432b81f10ce2095414291532012138490182b90c660bec7728fff0981034e141865703e2001c24e84bb1f363a346c88033021a1ae40698fb305863aec02780ab017e217c42d900b10ce1a9c7d4866b019e132c1608a7e81a71ae40038e8d021a12ec7cd8033097a12741fe8fa91192034c78e8051046a233444f88a50992215c05f807700ea02a422492030f4e1f5c1898ecb03063dfc12f87830d45034e35c88c90cae19c412a86d322a640a49014079805e00c47098f59000e12740698fa302363a3401680c710be216c8238855203e07f410b8fa9049a11644c980790a45085e0038031005e3d6470980d31d1a00b424e8fa30236031c42f904710b6407c0fe82451e7248c430882851e3a014411a8216850b19ac359865703e20b2412a88ab04eb3f8c138c2c714fd0916017800700623d6470980d31d1a00b424e8fa30236031c42f904710b6407c0fe8867055e0b0c4268ebb024a0af43d9804f01563c741f48235157201e427980ce83fb3a347098f591f66233478e83831f663d647098fa302360abc15d8ebb024a13942678ab681a7001c24e84bb1f363a34019810d018e217c42d8863208e402c42a901f11761a9c7d480d31e3a014411a88cd1f66091479c92310c22085a069ce8d09763e6c0f8849d0ce2095445486d30892140421480950c1619149188fb51e721ae444e402f8062384c7ac8007093a3ebc746802d05460434063885f10b6219443188c3208e215480f884511763f3479c81fd098619740178e8d054600b4003849d021a031c432884510b6217c823901f1f9a3ce491982bd1e3a08d476f80d2805f3ebc7ac8fb324f223345ea860d0c7e3c747d48fb50ce20954187831306121a7c7bf8ecb1eda1124124894f005d07f624e82a303fa3ecc122c867021a00b41618ebb009e02ac15e8f1d046a01d416f81d7019907f693c88cd17aa190431f8f1d1f523e6c7da867104aa012c235864f0e6644320f6cf5904d2105463740319c263d64003849d1df600c41208e8d1ada0434063927710bd06be6b18cde829711ac81540af9eb23ce41429036808b00cc31d8a09237e498a015c8cd13761bca003ce8d029611240038f9b008a195401589ad08da460c7d18fa9015e07f479c80ad1eb204540d78f4905c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c34c81b104be095401980f70ca2001c0f88393218a1424235809502a601d420582de83db06c412f841b000e00cc07b81b104aa097c8158153081619440f881ed0d2228c479a80750f323252100cff9094d07b6003803301ee06c412a825f2056054c20586510cfa1a6c6778ce90cda0e4c27581b5027207b48d991fb19ea1b2467c41eda1d2405c16f41539c0239dc6038f7b25ae3c3c053c02d119a029c063403383623164019407980f236fc7068e0f0856381c6f186a90c821bcc47d86d08067106c1ec81b1000e11840198221012a054c224859504021e0c186852d03da25e466f41ed85ba151c1208af5155a2b7411a81ed0572130a120c213021a0aec7458e4d07f608d46304201889219440f8824119be14f4100424185ba0e340868e77047f102c1248c4482a700cc1ec81b1000e40ac1fe87830f1a0c34296854704822bd40a98d7f047e130c11a8aac89873c6c78985351d810906815830d0f1a1e0c2a3852d04810ff60d8902b07b2001c230838d20561394003422180660f640d8800708c2132c1108ca107fa1e0c186852d094f3254844910087fb19440f884a7083e337c100c2010bbe3252110c5f30996118481584a70f061e34186852d0a8e130c0a9823f07fa2ab458082350f6e3c620a9ce070442054a11fc7830f1a151c57a823f06ba0512261c4cb2056129c1868240894f129c1c6c38d1b7e38347008e07081612bc56a438d89b2102c1c682b90985129e10982bb00f2129a019c3d90362194400386a30d3a19c4279853d0a460c3c2968033064914f666f846b12c5148e231811708e113ce1b284f1a3fe43a216ecdbf1c1a383c2158e0716461aa425786410e39090608b8dbf1c1a381c1208221095e0b7467944e584260aec08b84a689b32a9c56a824925ad130e78792d7046a2aa2253cdbf1c1a378c7008e070466102c2578c3c894b40ac28e84a515da2b9457c84f91d063e7c2578f90894b01e4246cdbf022a0502238caed15ba102c96b44639b7e38347008e07081612bc6774079821a3a2474380791c990f660d8825f08360f62230c2b3051600ea1c9c2e504be001c22085db0bfe258c2c78461040a00ec603839308161d7c684444185be102c80e8e771ef212b47ba43d983620b9400381b104be081401d8c070856102c56e8baf07b110b608684f08857241c6df44298ab613a21fecfad1f621aa47088fb100563c6a1fdc2210f6e0f660868e86873707c41898629202a467400c828087273a2c1518fac871b0fec5d3438ba24a0e1e84980a487070d5449687970ab619ea1bdc4e106f63bdc64a91010e8e16f434a837f814202942cc92de86f71a8c23d860706cb439412282dd05bd0c966308c45101e317a17dc41b081e2ebc6848fa50ec63de2172c6f70a5a0c4c6b342df99323402154c24d046a3c5a14ec06101e900ce0198de31c0e08cc700830f061a0c041108e111ba6263c6fe4033846a092478c8f131e1e00cc320830f061a0c0478d8ec11e1a14d43db87d4850b0c3c296427595f22bfc4038b0284d34a7486092551ab909165808af9101a2bfa120cdd304423844703853518b508fe6d58d9d0a6a35f2118cdeb1c1e378c17088b9116a411c80f9148844338343db8e1082d308840b441ed85ba0fec0f68b00842f085c70582491eed085e126824b1c01084e08b89be83ff200c63141ed9f1a1edc7c541458ce21e340a241b18152001a0c4c2b9083105ce0b98ddb049a3bd20b9c2430482382a08eccc9048208ac6f140d3823a3e7a068c2570835033e20588c4818b32f404f40bf88422d3a022c457008902be08d81031d6902a615282b7007501e6354802a80eb419444a405782060b8a01bc0b522c500c60278105019d00be2f28b54800f3d64017803100ae3e8c03a80370086195c03c8fa9000e0a0c107822904a6097478e8e8d1b2204541618ebb1452412c45a82e7058209a2003cf5900ae3e8c03c8fa9006e01d4018802f000e1274746811501523ce405680c310b6218c80f88bb12560b8c114823704963c747bf805d25120b1c194838a8153195c02182af0586083c75d8253031101e601b807500ae3e8c018802f1eb24a64130828311563a34224847308823e6a01bcd6d1df63d6401b8fa900ae3e8c003849d00f100de77d8d6d1eb2001c017803100ea02a478e822b00ae3e8c24e8036815319ac32586b303e6096c45582c904e901d602b8fa3006200bc7ac8fb309c201d41418d6d1e92195c021820f04a63c7494c8fa903e22134746811501523aec267848c815301640598029240606c417c87a7057e0e6a03ac0571f463d647d98007093a02a402b8fb300ea02bc0188657005e010c0f884e1000e36c46da82af109a083c2f1881504ba321c7bf8fa70f9a0c4c702886a815f015c7d18031005e3d64003849d1c7a02a679c86ad1d1a48c408a80ad02e622ba03ac0571f463d64003849d1df6034c77d80571f463d647d980751d7604240548ef11e3902a602b8fa31eb23bec03a8ebb02123ecc017927d015202bc169823f06563dfa054cfb31eb23aec02b8fa3099e0424003849d05723e3c74680ab0186216c4318867122e22ec06886f507720b9203ac0571f463d64003849d00ea3c7411580379d1a00dc08a8a3b018d01d67d98f59000e127415d8f391d1a00dc03a4057806200bc7ac8007093a) (ReplayFast.packedGroup 6 0x8bc11a82331c0108be6f882391e7d01de08e822f1dc10146028807689e713cc3ec45239a56349c4038d2e89e716cc87144e59a5e33bc4058d2689b316d488744ad8bca2b621e8c3d10ea612b2261c59d0f2e12be2ca80a4895b24743fb44a79a5e349c4018d2c894b3ffc8f6448d951e11ee0ee8b1688e32e845cb880d173d02fe3168423114202fa231ca5f145a202c53b446194e2297c4088a2c888311047c984591c0d110622984551c1510b67168ea51d6e1034750442b936e391a206c6630c7a1a148e8923887fb0b0437c43fb857a3c149068a5087db3cfc20a823b058e3c121ecc30111b508be1178df08737041475443938e0202540fa82c10ecd0dce00c8011014502a60d8848c8067001c01982e50151031e20d90e88143028411582371de9028676882431e2d00ce1b980c70066001c05484610e0202540f8874705821fdc37c86510cb602843c8438d83e242340f881bf08f62274817438783b22a3a1bdcaf920722b721b9c0c70066001c054846106e6176c89081bb0aba171416087f686e707b40a540c78066001c05480c70f3207b464a40c788c2031c16e43659f321e5a192d0b11fc109060838eb7046e3a9211fc2cb083106c608d810d1d05031e1608418815f02bc70481091b9501d67688ea11dea397c77c4033818e01d42eb8007036200cc84782e51fb63d4c1208849047d09061929020847f3d4c7aa82dd0fbe08a411f8f5111e23d5c1b2866114cd08fe11487df1ea63d54354826104aa37c48248f0480eb031c00381b1047e0c6c95585e5192a44043a385c100ea0dec187878f0b2a162c81284c6847f001c0d881ed0481031e00380c70f324aac11f4339946229e44058a6285bf010c94d423f847e0db420d823e850b311462e881118c1031e0198f53000e06c40638f5105be0dcc8928325050a3cfc9698763070e317a192d12511e23d5c93d832506720e1e3b18d09069a2e7a1b9cf5304820dcc142841a86e723c493d8f5685bf3d447a982df0a5a0c3c4248f511e7e1d8c2068d0885bf23c47ab82df06cb1d8c19cc30f1e7d0b7e6958d590d9a081401d4241a1d2482c0a5c2df048235444088d58818f052c06390930d45031e0a5912500663d4c0d8825f10923cfc73280c71a562e041a88cee829700cc7a980070362399417280c71a56349c4068d2c818f12bc2568f4d02963d3a061c25f083500ce0d88c590065000e0618003018d03d607a829d0f6900ce20d803285fb2c0c053cb0110062be2019c033000e029c3cc8dd71fb60bf416e85e524ce1fd217ec5e50a5a3fe43ec853f21c5029e019800703621274053837321d21f7c90582df0816301c7bb8f7b1ef22f543548661127a245c378424190264112053c033000e06c4053807505ca325203ac6510bca4b2c0f891010d2a01d2053c1b10ca2001c01984610bca1274874920b05be102c6038f7b014e1a741b286a30712170455740a7800e43a490582df081639dc32881f104c209541208e011e1e03dc05342098ac216f43fa420195ba2c0c4028b0080f34bbc51840758bca170484484c7008e056c2194033800e06c4019807900e903161ea918880f3010c03c80c5224a176c1009121218a15742af80a311e606d48f681bb00b2217418385c5061a0ce43fa841b07da0b52100c0c5224a01e41c340c580f207b417282fd018a325417d924b06f90316186820080f307c412e807908360e348d985db012a3b3a03cc043072603143cc8de700f1031600f809509c2141c06240798726212416e85db04ba094c021846103e208241028079007617fc6039237081611c42a18cef1a120e6c05d91f48727097420d838d84ba379c17ec2fd06e70dcc10042fd85be1104205901d246e4b5a03ac033000e06c403a81ed05f907fe63081ff18b90bf617282fd224a1e641c642fd85ca0bf4100830d042e1e446308c5d0626200c844910118c50e3616e8325042e0df4186908909410d961b2920b21d10dee8808373211101de016807680eb01d401981b1228e094420d4075800e01d46f38799047d0dce189879080eb379c003807508c20b741b991210aba048415f87fa86e7001c17ec40f05bd0bee1f3933280f3156c2ae867b226d01d603a8033036207c400380790b2a0bec296872b0e5a1c8c2f387d919be16dc3d28c972212472c3bb863285f7424c2ca8201192a43e43a382fd0f1d01e603a8033000e06c403c8de708c21e642658c95094a0ae48c4407583620824003846100ea06c40f8909304810b7652089a7135e203c6ae4241a1d2482c122916d04260afc37c4075800e00cc0d88079099640ac1728205007601d417d4079a0563fdc28b8f9d1f223a0c7cf814108ae10b203ac25100f22b7457f880f160100ce0d8803303da01d20a9c18d083501d6003807502a64aac1308651036a0c4c186824108f643148178c9484831d242c8823f992a088648e910082a7098400393510ca21a7435190c521d247fc1c4844101430c348444075a48e0984021800703e201d495580a108f20dea050d24704c2010c328869f01420294336805b06e61664776918b0626282a03ad3510d4613cc23d8606806706c40f68075006603dc0d88007036a0c340ad8cdf08c608fc0a941ed98b2106a0a9ce77180e38047bd8f7925ae3dcc01680c70c82219442286d080eb06c412f841b03da)) (q (ReplayFast.packedGroup 6 0xfc92f839b0066002c35c847d007e02842348565073600cc00581f50d7227b40ff80c306f2190c445803b048e24b4319867b024210fc0674469807e15941cd8033001607d435c89ed03fe030c1bc8aad08d211f6059854288d31ae4080887323260b521cdc03f0066002c35c81f521d2325419c80c306e20e6a123cedb0c6a194c14c824700ea3c145288ea880eb0a6c03a431b81fa0c6a231ce6502123a0a21cc03b0dce139432980bb081b091c14c439b992a00cc12780a100a20abc0218f0283db15b40f640c3a34a030a1c1c30f061a457a1b2c01922a90c6e0508f051dc210347a842479c9a397c716423986da4692067c373019d07b62af856b0c7e1e3a08fc4dd093504762f38a7c81870e0c3c8403f801600cc01f864b023a21342f1811f0186064e15786b9041e00448c99203082a0c3c480411f909a0abc32586b921d20aa4348820f2052163208ec00b0066378401fc239007e155c1cd8033007e0474370831b04d104761cd8033001608e401f864b0d721b8c0c9811d06ca11e428a811f1152106c33787831db904768c193510239064e11c91830066192c00586b90dc600fc0fa8b3b03da04762b28523048e04742558192873708e401f85570066192c00586b90dce1b942f18239007e00ec1c48d6b03ea0e6c0678019002202dc05a85c721ae1f3421c92430d1e1d241bc8372887318f4351439b8c4e02545a3869e872b045407e8eb486cb10643e98126846339947448e4d048e467c71640cf8d72150a01fc2390066192c00586b903ea43a464a83650dc200fc06782630d321a441ca8515023e08c21cac691192a00cc32584e106ef0d5461940cf807e08e464a803306ca1b848c1864b049e064c12380cf08f2145408f869f0cde13a42e190ee819f047425584e4807f08e464a803306ca1b848c1800b0506192c35c8b3b09c219141bb811d1de63d3c7c8824f007e098c44980cf1ee90dde2728c9509fa118a1b2c0330016325435c8265a1de4a1c99b42479cca39341158e40847308e41b2824706ee0992123c36500ee08e40ff824708350e266c18d8f053635d21b2c339001600cc325823900ee093c34882650f0632540fa8c328553325435c81f50dce190c19c8fd4847343a403b86690ac906c611c82a91e9e06c470442a9821e04546f842399cca06c46df41ed96761384496922d185612ba005ca5503da002a118c7ab20ca0d5449687d70f2616c4214422f86da08ba102c747040a00ae021859c801700cc52a802b0cae002c64a91010b8a1d1c8b192a28147010c32b81f1041e490c36b905506ca4d14051847d125901e6054864480a308e41548f0480574ac4005ca5503da01e411887df00a2295401580430066195c0f882d102960b6408f87a1202e083c27084a10ad21d343a88de50452097404c8d631faa1adc005921f081e33d46778ce9128233e203cc2310d0e08c43ef805114aa00ac02180330cae07c40a5927f0f42128416c803b041e08a412e800b00f210e2005cf051e423d5479f86ad001605c47ab831f06123cea16cc14b03e213ec056c897146101460158a550066098436986a326a211cc11891ff07123b4c633402b80a21a1c01580510fbe02b4154814b0bbe1e842f38f00815b3c147908f551be208e48274051805643a40568051055308e415440ada1d23c1411c8051a28e1592015ca55005608c40568051018611a2028ca55005608c4056805101ee07c4019814b0bbe1e8412f838910960e6c2848095081e13ec353803a815b00cc11486d30d4647fc8eb855280a308c401580f70066295432b81f11e0a3c847aa8df11cca02b416c8229072a49b414188a510ae014422493690c4619b480b88c885b341ac16c423194aa031e0f690e88057031c52a80c30055031e06387df14aa00ac12f82290d26190434a810d1bd63804144840b04610e6e80b874d0ad215743d081f109c211fc7ea81ae818f2954015825f018d00ae0198a550cae07c4835802b05b347fc3fc83d5029500ae13a80a90aca09a413a839b05b200ec37085190996044401542a98552378a355c1ed14a91aa671c8e810a6a3a2a353c2e71172411c6e782891c3d08be1178de31e1e0924782469d8d3a3c5c1258f0e8d3b08cc11b8f7680573a247268e571b7e1ab401540a9815237c4732810f1e9d1a567448e4d1cae413c6df46938d263c12005cf051eaa3d443338a5700151a4e7908f55209e37c2343c3d5059d1a0e02f84e88cd30da4132464fa31221040a546459bf62be2321c72311c9190656e8aff10262be231fc67b06a918f69a8929e8c532e7c4038ba28c230d547f4411d9e9e1d3c78a40a181423c149068f5080ef01dc08e8f0489f71b7479b4463a1d2118c27284fb0bce345c347860b86aa4332303cc952312052a2efcc4518ba204c62f424f988a31744058c62848f1e0c9574217842e3d4479f824f1be105ce0b98ee11be2091c7a845b384b2106a109cdf11d523cfc7a68f510ec61aea057c0af042637c22d3c25508f2010c7f345a18ca221822ced24306c9162638288cc8ac30f54134455784c6106a2a1d193083104060808f10873714f46f8421387363d3a080c21302023aa20c6c05b12c9050e0a1818d231514f60858e6488d343948ff8564847b1dd43c0823c86ff1dec3c6818d047b11a41bf4239847a08dc11a8e0a845f) (ReplayFast.packedGroup 6 0x1d474040c39ef639dc91d8f2c80eb3e5c91d8f2e808b002c061804503661eac03a800b03e600cc20d814b2202469478441afa34a3cd2022c0750366002c42082b9047a00cc00580750366405c33b81f30f561d347ea84fb0ad215743d084a1108203dc15c83e104e21b9c24b8a550452002c12a8253035e120c10981ff0a2a38247c88eb51f3a01147d042718cae194c09842678cea07cc3808270847b094452a41b3836601d2110c72919f106ce005867500661c0415e82c7036506fe4968355044102862ad8569242d01d6005821d03e600cc03a8a550d720af415c87ab240243a464a80a1002a030e12b81208143096c0904075801601461298120802b0d543c8400b80a2002c0198075115606fc06180a106f6005411e8241807e11e408040a18482014600a80c3037e052c3a38075050a1184019800b0d660284028865700561b9400f86fd10f20e3444e83d88483002c019807511561acc0df93070a1e030c4a18015029619ac32586b30e0208f41c98879012a049452a838d0f060f620dfc07501860054019800b0d6606fc27885df014207c432b87010dfa02546234075802a002c0198075047b1c0437e82cb058606ce0498a5480eb06cc01f80c300ea0dec09381b3818601d40a580150066002c359823d04ce0aa486381b304810aa611e8033002a01d4061814b168a1b7c11e801500ea030c0a5874700161c0411782cd0a360fac8948a8884cf005403a80c30296002c34c82418e02146a11ec0c300ea052c019800b0d6608f43728371234908f6061807508c200cc090823d0dbe12f428284b7012a00542fa800b0dfa2284470852723be171a11ec0c300ea052c230803300161acc371932f0c3e099a117c701012a07d41fe41ffa446345c69384ed1a6d02a62f381a50b8d01d60618015001600cc38086fd037e01d432081ff0a3202a401f82cb012507fe37e87010d661b6c0ff809314fe07d452a41ff8e0202541608a5503e23b6203ac00b002a1c0404a86fd0f4200cc35981ff045e1fdc049874d14aa07d41618a7f1fa643643298075007508be165812683ff002c00a86fd0e0200cc35981ff14aa07d41608a7f0db64b0c52741ff8016005438080950dfa00cc0f8865701260b2c0ff8ed912a107fe37092cc837f002c00a8701012a1bf401986b31e0e0b0452a81f10cae0dda0d9c7471e51030e43d801481532954161803e81271acc0f8865714fd005600a80c306e202a464a8093047902a606192b50029024e0618015256a3254019800b0d6619ac00a80c30c96024c1308a5503ea07fc3168376812700cc00580930d6619ac99487028127030c00a92b501860054019800b0d6632543228093058629540f886570152016412e804304c21e443e8822f0ce61e5c9228c5681531acc05484df237a1c0c28d84bb0cd6165488440938c8a3254061803300161acc080803f01261b7437091a3167643f428c86ff0672417a049c645007e040464a80c3002a00cc00586b3007606fc131825d14aa0e246b581f50482178c36d84b7045e189c37f86730a36024c04485950f1e1f342e381b310d5090600a8645020200cc00580c3037e097401d82631db608a43598438837f32548d2914f0cd61a640df82a914a908fe1aa8cfe847b453c061422f992a0ce430541ff86721a5a061c015109243a200ac00b002a08fc06140c79f3a382422b8f9081870054061800b0066325412780c703fe014402c80a283ff00cc32b81f1192a1acc335870301ca03c426f86450362010c04e8c2b067224b2063c2c314a90056061801503fe031c12741ff802a030c00580a103fe325439783830f21088683287111fa501de04a8515125a3ca200ac015018600cc00586b30c9619ac455870311be142486789510dc6064c2d891a30c1500560618077002a031c00a80770186002c0ffc36d0481031e6bb81fe802b01dc061803300161acc325925b0cd622ac381843d1fc61b8c00a822f0066002c35980c300ee496c3358703115610f47f1864b0dc600540808aac802b192c59d819309c616c42dd85c10c161f5c00a8153047901de061803300161acc64a824f0c8a01dc050805103e2195c0218221041e3dc4397905521fa1e3c04e801f125901de322800b00ee04040fe803e80ef00cc00586b30cd61c0c4558fe30c8a093c03b8b3b007d030e019800b225a159406380a0807f00fc1ca80c284831a741f68f50844300fc12080c280eb3b6c76b80a104420a6403a875d0c720fec754424785123a0a118cf3305123a12110c0a1081a3b6a0f6c1a31ebd064e2108423203500fe2318e2c801700cc00586b9007e064c7ee81ed055e03141ea934b0ff61d441b48b0b0da602820f6c3d516ad064e01f82090bea002c0198193055e193c6f0884d0bc61e841f0886a832700fc005864f057e00fc019800b03da064c110814a832708a43d586b903ea405c27d8de5007643640c941ed807e00cc00586b903da0a140a580a121ee4c1a0f6c03f220613c405085de83273b6c32982470eba0a62067c1f5057e1fe2061cea901fe3d3a01fc033001600fc32b839b109a37842f1819306d2106c1cd403f8736030c01f925e818700fc1cd80cf0066002c05081ff03ea1ae44f6856501860de459681ed04620afc20c42318142222c62e828307de10b4118831b155a46c490240cf8736))) (q (q (ReplayFast.packedGroup 6 0x5ec4a48347194500ae2a6802a844b42c47e7422384464b9c95b4223822e041c0888db6843b186c8f2421780e60f0a085c10b0222045c6e04213975a312461a410b9cce042c6f941f383e6044408b8dbc84131e7c529420585d62f9a0c4c18924d6329a0fdcae30127024c54c41898b5206220f9cdef0216398a0dfc2c3239906ce3328bee835f471c6a04189a4de2f1a0b9cba5077e2d720a9c3b9152d051659f8521161102be0578b9e821f075c61040d1962e14845cf40c795fe01f454e40c3818e030c58b40c783ae076c54740c583ae3072061c1d703c22a72057c445162d028e60f807d1a5902864b8827281270efc56340798ba6349203bc5770e2e17447eb4075821204546db4067821e38aa019c94913ed00ae2e89364802b174438b857712e5002e2bb85d4800f001c004c00b00120aec52a800b001200ac16282c90c0e005401980750086002c004802b00c6019c051924320b6362a03ac00b00120aec0d982c914aa01d411182fb192a00cc0d9801521d2093c1ae8657042e1a7c2ca905a80eb002c004801500c64a0401982bb14aa195c0f982c50fba189c37c8c590366005410b824e808b110406340158012002c15d80750016002416282c9036601dc1b8800b00120aec52a800b04aa1e4400482c9058a46240d98045043a07cc0198c9506721cb43918fd5002a01e2022c00b00120aec11e804480ef193c87440458016002415d807501ca025416281f30066011437c865726810116005800900560114874407584a62952022c00b00120b141649189005601d40228c9480eb002c00482bb047901160058009229e086415d8d8b14a900ae1628418802b09b45464009802a01140a58009002a011432081010056019e005803321d201dc32b92970dae099c16c4045802a011443d8268808b002c0158015090a002413a8101008a01d401f805d0066195c0c4804305a63f9c0a9820f079a11dc92386e1018607ea022c05d057a0b1c9448a55082a0d8416f402b802a00ac0a5800b01a200ac00a800902020912015c00b0056094c00a804521d2295415e82b91081011600580d1005700540048145002a0024242810104e9005600a800b0012011403380930056028464a402b815e01748c48747057200ac52a40c38b76297200ac0330016002402280670126030c05787ab00ba295435c8015051e027402081b4802b07cc8d28015125a130a061d05505bd02be02e82bd25120e1416f8a548143002c049805d00ce011471782270cee00ac03a4093815e002406180a10125030e08080af018a0114033800900662ab457c82fd02e6085c1bc82cd151e0b4c1e981d9153902be00582bd00661acc02280090202295432b82670c8a35dc17e4067808a002c03382570066094c10e81f3015e030c3d581af192a005435c8a54818746940f986b304ce084c64a40af80160344033d2b50012024c03380a1a20602ba049c00902020dea033c00b058e4ad40048f07015d01160198093001619c4369864b0d3e00240f98067008a1eac79a82410c89011633886d30c961a7c2ca81f30d66283c92d8267058e29fc19c892d192a41c4197804480cf002c0f980330c9619c404986d31c5e4a0400f80671e6a49f400480a102020bf2050c6710da638bc033927d0ce21b4c080836d0461019e940801f0ce21b4c325869f0b2a07cc3598a0f24b624b403340938126002c12d80090142030c0a2c1010c81030e3d5800b04b600cc3258671001207cc79a80af82021912050c0930016096c12c80330c9619c400481f30d66099c19c90e9192a191411f860b015e178c87e40938b66002a03bc5f5001612143d0922700ee082417d9103202e177c278855d02e601740fd40778f42121400580330d660b1c1338f070fee43642ef8753251605ca03ac18914a901160f986710d3e165411f40098366024c022800b0066002432782fb0572295403a807705b2052c7819017001e19dc11340778cae0bec10485f50f5607cc79a9103028a188c11286e5040a048203ac0330016024c0d980090c9e0ae452a865705f61eac02280f703e601d427d82d9050a06bc3a382250ce200ac10b40098366024c3d58045001607cc01990e9192a093c121827105521ae416681730012190c03b82230e960d543198fd5242e3204050859509d21454061407780ba089c33b8c370bc61cbc814878f24060044921400980661ae43d5827103e61b8436e800904460ca40df400983e60024093872f190213a403b42cd9bc20abc2f1872f1e061f5c81480110acd0aa6019800b008a024c3d581b321d23254121827114aa0b4c195812100ba089c33b802a84e307cc338864b0d3e1dec3c190650fae16b42d7832f08ca049a121c1b3008a3254874809301ee002c0198231229d030e06184e703fd08c68d287ab03e619c434f8595047e1b5c35c905b00e906ce00581890d55030e7a78ef304863e7203aca550076083c804800f00864a0410b80748127002c02282bd0cea00cc35981f314aa195c061809304ce43a464a83390bc6182a049c2bd14aa195c33a86b303e648844a88267012643a419c8301037d024e32b86750d6607cc1638267012643a40d988ab04270ce400a41b38a12433c2ca81930b621842061c00b058e106203ac213046201d40618763081620cc31d868b0d0a115c3308e0e80eb) (ReplayFast.packedGroup 6 0x54c03690a884231c5c2fb419180da4d320c5d1ad15fd054e03683d5082501b61b6836900da06d49ad806d1032209420887ff02a6139487781a50b7206d409c91a30bce2fa46ff8397061a062c0c88ce106ae0bb423e8465067e05c443f816112d60d5482c898110fa231c0c3832700d6084411a8ee285db263460d419182a606d403685e717d2468c87785b9034a20642df8397031613942e18dff06ae206441284110ffe0cfc1f7887f26260644178859b25f602544b480d705d90bc6178801f231a1d5a178c87f12d604e44b480d70242049c03590f50106017402f84eb05aa15bc377873b06b60bc4926836117521e7c0ec86a5069d0d860ec8bb486b745148b384450f3e42840c342f192d64604178879f0fc6260448d876f03b21a92178c41503b20bc42e58bd8832321fc4e280d70322048409384770b35064643f896b12d2035c090812721ea017c275856f0e76110458c9145174a2e0c2e5927483170d84829819103161d5c711415380da37fc0a943298b961724692415386da0da41b5806d09ca054c19492d1154a1c84412858f08ea0e2c67286a5153a1ea470c8bf71802109c606432982a6305426d84e502a60dac20583ef22d2065606f8c0082a713941b5806d02a606549688aa50e4220942c7847507164cd40368ce5085a07545c08b9116ee01c4340835a832b0dac26d815309ca077419481d50941054e1b5806d032a17e49688aa50e4220942728af50b1e11d4275838b19ca2bfc5568a8f15da054c572807d0eba01cc1ad419589b60dac2728387032a2bea272c06d09871b848b184c30731136e89a806c832b09d40ca8a9a8987418c18982b686370c6c26d432983aa11f2036c36d00d909a62e6857f065101b6036931304d229ac53681ae84d301b46ea806d25aa130c036925307de13943ff90e704d1139606f8aed03c6349a261c06d24a60dac1f78471088101b61ab806c88d307545ef446181be335a223c44708c211a2223ca93088e2e6a259c1e3153901b6530836b067e0da4261806d096606d49898b9f09ce459c2728cbe89cf2e7c8c88d5109cb04e4862896118be138e6a38d19042e34aa26fc5e50a1e023a258c4b1183912ce0368c1d00da0dac258caff085b07545cf406d82e210b4036836b036a04e49898369067e12cc3ff8419096243144b083d504b2099c0b18c611a9234b410b8d1a896710b40369313098612c44b080a2896310b42618d52885b05c40da8139067e10b425987ff10f6099a216c06d26260e5c21687ff100210642b090c512c246cc1ea82571a9634bc67382731a3910b619f84c300da4c4c0da8139233201f469289611a7d01b60b884b109860dac2168c1f0ffe0da454e8c0d182a2ecc58b806d0e2e176c826860521260e2c23a86a526ae3892216c4b106d6130c39f842d264612c40da813906d6130c39f842d0ffe0cfc9a181630bde1cfc38b9179089a424c539415395da2b94340807302a510b61b4833f036a04e45d087ff17221c5c2e88b97165a41cc849842c896305c41b584b1036a04e460f873f067e458460644b1867e12c40da813903aa2bd48cc8b0089630cfc0da81390961130e1b584c3183a13760ec8b9e898717e41b58397067e06d409c830d056e130c406846308e1130e36384c309ba137c5e88d991791137e5a8879d03b215545a444dd968607645e244c38962076460f84b3a3323032258cba123322e42257c1d5183d12ae024934e894318a45cb44978e7a20048b0447d97322c5403e8b7e88d34c9460c44658b0e2ec21cbc3c704ee47ac1cb83032339118e0ec8c1e88c307648cd444783ba2c6a222cd1f1a9a42dc698444181be2e0221fc73d0f36200438b8b61193910e64838df0885b1a045bb4421812a039405f44158d023352206c40d056d102e2058c208027006c009440d841a2c94319440b900e307205fc61f017d07de0fb9032835f0f4c0d743fd959a2b441e28ace87f707dc31081f10c5e1ce418a4385870a2e021f6c803194d0cde1f181be85ef0bdc19b43d99cfe1d8474f43939f4e3dfa0dfc8d9037e0e7212cc259173d054e2e792688127054c04941938b720e4a0b7c19302dd0a162768284844f0d3411340159002005203bc80100ed02a629480a88787208c6bb42df84a60b7a1cdc7a30e890e566658f22872714a4223438f846e2942073c0f3012a039a1c6ced724060a921c2c4ef17110e0e1b6826886f7104c20c836d105100260048f5886ef1ffc00442f58aea0bd21aac3bd077e2f2a19cc3bf0f36174417ac1630e86147c2f682f50637058c28f81a10aea10dc48689151112134c85542fd85fa079418d42fd85fa2dba19ac79b1006470c00a432f9d8e3d6c29a8f6486571d1c66e87271a850ca60c389370bf50c6e0f18ae085fb079c54942fb9736078457e42eb8a3e174448742d98e7e0d2c8b042d391ea1602166c6a300762ad418c903c85930fac38080f316990a1621385cf05090b1636684b285532f3c6e34285886e2552139c48b09da12c2138c8011a5909b60ea8c1c84cf307460f88011841096e38b85d1193a0cd48ed41898ee2062212ccba110022e8a12bcd3b100234f2127d0e10981091602f8fec80f3174403c424382b62bd2063c0c715d903460688ba0818b03145cf42418d9a300211fc79f071d08f62f690b284632dac1a58170844f)) (q (ReplayFast.packedGroup 6 0x2ee41d0879d00563dfc1ac8c270d022ad218dccfd18fd0bb60a282cd192105161668c6f18fe0bb492585db07d237d40a242eda496176c1f4833723fa2ccc59891fb1bea31f459f8a371dd10b3663f83e905da1e748188c7d0ba2207c8418ab5235e1af4925803b07a20b34584836f167e2cc42f7807d03420eec39f8b37234e140c541831b16710b3663f881f091e31fc40f9093206231f455a91af0d7a00ec1998bc1068e31dc64d84271f0a0da41664347a34e444a199cc7f103e0f448d7803b06662edc03e8c65234e27fa199cc7f07d240c463e881f224215742ed803b233204e40dc85c522610bb663f85db21b631b209bd31310ba05d409b908085d71c5c8ae429786b631ba134cd69191108261df8209213108f62e6915a830f2174243415394c231f2086c6c71f7e12b469240d78bb64472065c4f519d101b61558f668093032c95f80cb021a012403683ef08361ffc2618a90809301b46d6804900da4a12024c187047a17e4065804900da054c923924b2412106c2f381b51bfe2fa40dd887f2626052441184132346451480885bf12d6035c1d684c3024e048419484eb21ea020c02f91cf0b3627aa0a9c187019601b41348153083637fc4118c2284d3061c065924b02a6076403683331749061e036928500da36b40a9924b248e15f43ac85f90196012403683ef2412179c0da8dff0826130c0c38be9037621fc8d183ad06521bbc16590110b7e049c090805f09d643d404185fb0b3624842b7883f0e761fa461081d9088105362208b9e819701b490a80cb0d7a0534134818780920c148d181b5262605240728127024202e43d5818720221a0c28a4269829a01b420982c105663eec15841878a12020c04a9010817302e45f4414d847a492c0a6804900da104c1d681b50272468c065841b103a1ffc35e85e506c2458c1aa876b17d2067c2df85b90b8604bc98985450a0a40445a9843326221b64496928501ca0374090806b21ea017c2b785711aa609a46aa85ed02e21d0c69f8161215a147c0c3898117ea24320c3c51f02be1e6c2f68e1b1d5625fc4c0898505d621f4191818703920d1c2688c5284d32d6458a8b9d171e2d2c5ba8339170d05360a6924b08c62e820a6c04900da104c1d681b50272468c065841b103a1ffc2e6823d24964c4c2a28149052e4a140728127024213ac176857f03b217ec490883f029a01ac6028bd31826058485b826917fa0d1c04c8bb485db049c27585cd05da2d6c0b88b910e8615cc93a8b1685db2d7c5ca8b85163a1e740d0851f0ae642dc7fa8b7b0a122e3214bc049036a05242a29313248e17340368413075a468c20d881d0ffe17941b0916306aa1dac5f485bf0b8600a42758b5308664c4436c892d250a039406e81212436017c2b785710bf6248441f829703b205346104297829a2e8a11ec06d1bed03960728cc0829b42b40b840cb809201b420d81b50826468c065814d047a124c862881f11ce176c5f481bb24964c4c0a49011033e16fc2e1896121964a1447385f1075a04e43ff80d701ba048409390f500be17f46ad856f0e76338c3cf87e512fe0bb414b916718be0d1c2714297997632d414b8cae85db2e4c5c18297171508f60a6924b183a13746a8414d8092468c0da82ed11ce176c5f4901101ba012417690c509264c4c4b08c9b0bb606ec2e1806d0836207c47381b523462fa480885c5029a04bc2df8413250a4314351896116e6239c2f885f9075a04e43ff80d70242049c87a805f0bfa15bc39d823d00fa2f346108bb30d4a0d241a78f810f362fea11ec9911a4a028c03c823c829b176c2c9895702990d864f384de86ab107c4658094819701b41d590f08093032c02442f19e861d747a3426d8ffe278462340c78bb21c84301851680930124063806d06650126024806d018e0bc413692d31bfe305a136c0c705e2012403692d307de3054929826c85e301241788c1d018e012417884c307de17e40ca433b9bfe2a72024c06d018e0124199c8230835021e83190ee8093031c03692d3010e3544063806d25a60122043c1dd0665012619980c70bce2fa40e0806d07de07741368a5f14c61b848b18f4b07321f6c988812f0a7e012404391868667031c199810d904a0432199c35515f1031e0369285018d05a6199816906750d6e40e841684db037c693424397460f145c84191a49605ce8c3848d03b212ca063c17106b6176c4408173018e12bc0638b0082e72424063c0c701971ffc08640c786b6031c06586bd04da031c065834b036a04e48cc81d502b63032065c35b0d7a06440b9835b01961af42fc924b015d032e1ad86bd0322032c0b9c7ff224a0962065c35b018e06448b185c3033e06d447b88e30d7a492c5d18243163205cc8c88e1b130a0c8c989815b0392268c06585031715090e03681b5174604e420983ad078a056c5c8423d8e2e1ec2063c35b0d7a17e411e81910316031a11ec36100da0d6c35e9163036a170c15483870316090c20983ad0272238c0ad931315ea268c28f83fd0af20f14281823d15e610dc573424382722c1439f834b22c2090a1c3c19106b50d861d5835b85e20d6c60a835b22f20c9c1adc35b05e212cc1b0436b827214e21b0d24b162d0d6e0ee835583b20aa2193d24b172d0aa69258a8e821b01b420d41038e3e0aa4081810d1c650bc6036921485db) (q (ReplayFast.packedGroup 6 0x9b405681c513c627544e889e913b2275c7c1879f0766185a176c1c511ce20ba166c3551bfe02b447389c5052e0ad441342b383c226ca136c26d090a02b404a8017124e0acc1aa8297056a27544ed89d903ca26942cb931713ad0ad60e2866509a90ace3d080950be6149421185e70b8e249c1368485002e007c0a2854913a506b60d68f48852f0714532857b13b909b604a870103d102b63ff81c5012a107c31586310c4e187c0568a6d148e232c4cf828b14c6201c53c892703ba09b2145cb1f012902b624e80ad0ffe02545318a590bb2153c51e84270c3e189c0e2869b14da1ffc04a841f002e007c8d99125133e027c4e2806f1c321d8c25f8e0306d2078451840ad8ffe0714315861f0bf202b45368049100e1b9c9058a78838b492c0e2426984d2100c2048f7884d33d4c1ff8f44838b07141348a310a96298a0cec20f033909a647382970516492c13489b1130e37540f389bc852f0a2c9258269235626c2145c28b0bb637d414585db012a17cc14b81a3063a47b4304429784d22d940f081d713110a3604a841f084617948bd428b84d2492c145899b13290a2e13481e1223d09a635e924b138a298c0f1899e847b48944c483811349071695f86bd009202543158025038a065c8c98be306f5071695f80490c56187c37241ad9b222df473941539312054c4ea419d854a00aa0cbc28b056600aa0b7c095083e108c5134145828a26240a9c1e713b905168a69118827b101c1bb4123802e009c31880e721f501562e185b50a1a130201dc2b5051a00ae015803b0246492c59e403b82de492c0158055007631bc0f281df135626a459f8b09066e41f485282a7166628dc5988c7d1dd2322201dc055090a29846448055262605bc925802b007631f40a2813d06aa458c47b91f1036a06b409c90a309d6136436385550f3a31b20a2c16f24960fec0cb836906ae27ba09ecc7d2626492c015803b028a054c0ce813d0e2e28048f881ac833b27d48f8819c82a700ac59a89f303b247c45dd4145a496054c0a241ada2fe00aa0cec02b166e07645de41538056108c04a89ab11ae273a0a2c145262647c45df405581ee05bc9258055005617e45028a03168207640f28bc302a631bc1538c6b035a0da4854416fa4960154645802b02de32320cbc9cd005505be1b683ef07aa0a5a072c0e50241058e2f2850f060a0dac0da415380aa28145018abf026e2f0a077c1a3228202544a9405580aa054a074c57d259101560da815701de03a41ed924b03520154637802b0ae600ec0f281e7135626a45988a83076e1d0c42e90872022458c11e885101aa2cdc27584ef02de2ce2074d24b01d201546378d81005503be074805518de00ac0f281e701de2ee45998ca9156103be3cf924b0056015463781e703ca03a42b985c9135626a45848a8303464c4c09b91631662221c59b8b2f0ad642c427784eb01b22ce2074c055059a31ba02ac05501de03a401581d9032d03a60b1894701d1058e0778145990a00aa077c0e9079e2efa074c03b02e203bc490883f028a03a470d92d5177d03a60749287191105160778921107e05c407481a9005600ec0a281d903ba386c1348a82828b2efc07492e3167a00ac091c1e3157503be07488f7005603bc0f18abb005603bc0ec80e90ae600ac01d8bbf18ea048c0b140ef81d201540778b3d005615cc295803b18e22aec47b814518ea058e7108c78828b414c2cb40ef805607745df92e3167903a60748171005615cc2e4851f0bd200ec3a180ef18da41641de8985239e13bc09d8c7524a62efa077c02b0ae6172401d80ef0bf6248441f905918d903be02a802b0b92147c2f4803b09d631c46368c7920b210f44bf80ef23a62efa077c79f0e8603ba074cc6d02e21d0c01585730b9200ec1de91cf01d213dc55d413b8646058c0d081c9099a21da074c0e9157503be0b181a102760672074c02b03c603a49258b3881d300ac2e485730e8600ec1de91cf09fa078c0ee8055028a17940cb8fe313f227f45df8b3d01de03a43dc4197a4962cd20a2d24b166d022e0da8aef119501fe1e6837a80ab015409c807f177e00ec01590b724a631d203fc02b028a015602a8c87005615cc2e4803b00fe31d427c8427027a17ec389892511de022c5df81c5167a16641bc8196838b0764015408b8056172401d857300aa321c03f8c7509f217ec490851f034644141c88743167a05846f6914118f101fe03f90ff177d01fe4fe89f9005607640ee8b3d157616641bc808b00fe42fa02ac1b5005601545df8145829e321202ad0870eb21f7c01585f90f6620a402a8bbf028a04e41e28497075a112a0a2c02b0bf20fbc01d80df21fe31d202ac717005617e41f7803b01be31d42f28759089215cc02a8139233a31b40ec81dd07ba2cf455d83750631015638b873d0ae6172428f85e91f0e0f143d890a3038a113c47f402b98fe0fa40a28c6f00aa054c0da813900560f1424b83ad067e104a02ac1b518fe051463786bd00aa053c59f405598fe051463786bd00aa2f040ea82ed18fe051470b8c6e85db31fc06b8aba828b0514166d24b1b99051670a8c7e80ab375463f402b991631fc1668c6f0056206c6ea92f107d100ae63f85db110205141668c6f18fe0fa401d82ed06362f040a9835100562edc39f919902ba04e45268bb880570fa40a9803b00aa) (ReplayFast.packedGroup 6 0x4d8a11ec01712d108ee00b8754842f005c6ef4211802e25720e8c01703a1071600b90be8387005c83241ab802e422a0cac0171139043600b8fea81b7005c7e940a1802e18ca014c0170051027e6d784111b2d01ce03980798eb2458c0d381b511ee002c024802b071a0c348544073802e002c9258049005601cc5c28a4b1a6634a44068079180a0f3c658873f06964c4c85280db1a4a0f2466c83a304b501e60058d29249607645c240739a5a002c6938073001601e404f80171002012401583ef2626429469283350746291423083c901b5027e40083ef032901e60ec8073a4962e02005cdd5218a1af406b84930be217e49258049001617ac0398bf71a2a34745bb8d191a1e01f40af851f0af21cf42e7848b0ffe20048908d1b0ab23bbc66a83bf0f3e06842d581c3122a223c4bf918e80e7002c2f58dd50926431406b8c9b0bb61af42f8924b009201e46ad8b9f1a5630746a385830b9e122c213851f013e2a944128dd90ab2317c777807319c623443cf81a120dd027e69584ed1a8e012401586e91ab20434366809f1b86178203cc00b1baa431406b84930bf2492c024802b16e60714108851f035601e438b821709d613b485390831a5e2e0460087ff0e7a057c11d8ded014106ae024802b0bf2124c06b8dd5038a0844005924b1aba34b460f8ba10e7a057c0d54217809200ac2fc849301ae37540e282110016492c03c8717042e34bc5c08c0104e21e6c33c849f02e1085e24589b5084e1b3485d42119a9234946a58801042107162ed80d70be201240158aa5104a4d642ac8eef036a06ec95e83130719002e00581c51baa30220e2c0d70d7a07140058d21092634d469c924b171217e403e815f04ae376462a835325fa085a005c0d70d7a071400585db092617e492580490056142c58691b3214e1c843ff80af047635646ad809f1a5630746a383a30372338c09c883b1e5645bc0b8423b809200ac05183a3042234946978c0119ae1c5c3cd883b0cf205c2108c07d181a1a8461041c5a18a17e46888d191a1e2c348d98bf70ffe01f2005c493218a035c64d86bd2496002c0e2850b1a6a34f462a8b891a4234e42138dd906d23dcc10f8d3a838b002c24990c501ae326c35e924b009200ac85387212106157c37487ff021a071498d8c31220a34d45c48d3b02720b620e2c0490056124c06b86bd218a326c39086e9021a420c3ff85f9249602bc051821106d2104c1d681c51a4a34bc112c015043f060403b41c580fa1b3460681c5184108467668c508017124c86280d719361af42fc924b04521a8c108850b161a46cc00587ff015d084669a8d211a72109c3408f928017431435e82290d46124c06b8c9b0bf20124015872121061ba43ff8211161a043434080a3001641447d2410d9ab234ac6a384270d9a3e52005c6e90d02028c7d2807900160432108cd351a7a348469c8d3b0b9e1b341a9843e838b1744108419d80c609aa0b7d059080a4252091cf4502463d720a2cf5d1ea20aac736412384763c2a079c0170449031e1208c1e817f313c5cb40ada24210a4063409f9ab20e8c0d48ce2812b3c9c72e829f1e65009e0fa81f123463b5c0154025802e07d48a8401f802e14b48d285d90b223fa200bca61038a051400b819d101e29b200bc0f3012a02fc01291b3224a005c00f85db0a9e027c30f8627038a1a6c0a2862d015a1ce420f8fc31c523f0422b82b3132d009601280bf0c3e02b4315816f0dc5009605f81c5108600940918fb6804b02fc421861f012a087c51e80bf108605141f780ad038a20ac52387ff207600940a28a1d074218b40e2861f015a1ce420f8a5901e619fa012c0bf0bf202b40e28017004e009400f8a7b149201f46ea89e4828b06740798145047a291c05f80ad012a18ac30f85d71086140c372804917c108f605f816f047a051405f862d038a187c05687390c56288c3718049103e3abc7e2423d828a1ffc523828b017d051624e862d038a187c05687390c561b8c518804900563abc7d68e9b053e3d92091c61f015a18ac37180bf012a108c2838fdf09c20b0c0cb40bf817e28c40ce823d14c605140e280ad017e45b4316861f0e72025420f862b0dc620c45368a5901e6291c2be85211f823f1425485fb13c224941648123123629e46e889c4847b071400b84230bca0a3407684eb01e629b40e280ad017e45b453181450afa17ec491868d0dda28c453a8a59147a158c326842f1439051605685c90b9a296a05fc049015a067405f8fbd1d5d02fe05f80490c56187c05686e5028a0714318826d084220a205fc0490c56187c05686e5033a05140e280bf105208f4757826c847b18ac30f80ad1f7103ce05681c507ae29b205fc0950c6202fc079823c84db01240158e9d1f5e0a7c7b3419d815a29d20a9c0bb1d2505160568a6314ea07144068a6c815b054c0a285f904da067405681c5012a0a5c519899500fa075451189b10a0647ca14bc153028a067405681db0bf2071404a89a100fa266428181d723e6261a0a9cdff13c10516136819d1bfe054c136819d0a9206746ff814484db06746ff801f004e271c012801700923614136816f047b492c11e426d809218ac30f86e7032d067600b862b0c3e0d54136804924121b9c1b4819c84db0d544e385e71bfe09b40568095002e0b342cb82ed205a0a5c15a83291bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x345200ac5db009200ac05685030192375460f8c2118121cf400a8a61181a147c2e88717025a01dc1d191ed17bd04b62c18049005604e40be919d1bda2f7c4b88d22802b1cf42ed8049005629846069161002a04e41d1919d17bd032635e80ba815b1af405680bb9baa3072056c5db0c02157c056820b009200ac0aa8c21181a02ec0b8883b17be0e8c11240bb86960bac1999198815b055460f407f83aa01a403f91f300f21af45cf8ba3015a2e8203fc07903aa2424034807900fe0754056924b174502b60da813914c2053c12183c1077e05c41798b5a80ff1af46ac8d5b00fe338c569842c80ff1e6c35e84eb009200ac0d081d5173e05446a3851f0ba201fc68c850d0a0e34ac69c80bb058901fe35e81511a8e01240158a430ba2164c1df879b0f7a0bd44bf8d390dda073484a8d2a80f301a435e800b25c237fc258806900164a1c6ff92e100f22b2c2348b5a80f301a435e882525a21c84552807f1bfe13ac2b892e1015a04b403c80af17462e4458b8503213e2e244bf8983086e1a3447e93470b3e0322096c06900fe02b400592d10e422a946ff857125c22c0c5478af5153a147c05cc73d0bda01a403e815f213e2bb44c085032086243203cc06900fe02b40ea882521264b442ed8049005601e44408c9b1802054c60640ad904a424c97085db00162b945bb81d511022fda03fc069104a424c970807f015a02e40ea8b76817301a4056807f25a24b842288069015a01fc97086bd085a02b403f81d500fe02b409681ab154a15c441292e1019224147f980b902c24a1c0d08b5a81731c842758825009202e401541ab91f21c8427592e10b3e173c0ea8b810a0642e45c4412d815a01fc475812d0b46173c0ea8161815a01fc55285710e4220949708ba31702140c5c490230f822cb41af8170825b23fc5528571104a03260648713255d032697e853a815b01fc3908aa50ae21564412909325a24b8435e800b009217c45818a8f15fe2bd4572873d02be147c0968eef15da2b2c2e7879f03420efc05688ff08763caa056c5ef104a221441f891103921fac24480c90dde02b2096c51f02be1cf42f784eb0a064a1c5788acb086e37b43cf81a1077e243441e895f11d622244c081c90fd6134c487812d02c21d8c226817f0a6211720b0d0350ed904b6297845a80ff002c19d872109d6209484992d10bb60124015807f110230046068bf7017302ec87786f7096a4af203fcaa50abe4b8403c8155162d01e6552855f0d7a01e40aa8c1c80f337fc55288250e42140c275857121264b4435e8c21181a2fdc604873d0a3e01bc7c4817102c2117c6ec86a480d301a403c817101720d8c09e807e817301a409e8079213605c203cc069017230540d1807915f204f46a98049005606d48b18d270dd23f6405d8e87074633841e4812c8173492c5cb917900f301a409e8d53009200ac03c83a319c202e43ff8498817301a4024802b027a354c03c83a319c223dc69383ef01be35441b68df680f306ac60a806924962e5c09e8d5300920ddc03c86c71fb212b447b85e51a6e33841829311155e109468b858304723544003881d1aaa0ce405c4239827a354c9258b970e7e0d2c17482e480f30ddc0d58c1500d204f46a982391a4e23dc67081b50f3a0eec09c80791aaa0a646a8855505cb298469f4299903a0f547c7407980d204f46a987df1c3601e44bf8d510dda151465b85d11a7d08e61bb813d1aa601a402483ef093a037c3748d51041220746aa91d9181506ae96a8068830f012413892b907860db40d58c37191d04f62f38069027a01240158881182a061c19382e51ada0ddc034813d009200ac1528d6d0d721b9c86c86531c860a643ae82391aa10b966f082e4864f179c4408c15030e43bc95e8069009200ac5958ed6830f04f469380690ffe208c830413da496178c44088f719c22e5c0348a5f182a17bc0af813d0ffe208c40c8d511aaa161439e909f036a461c4c0815702b60d8469f8d17141a147c8f78d36827b23dc0348049005604f41b4808726b20e3209ec41b00d102e62a28d3e80d3492c5cb80690056340452f81d703c2305457c81b510ba0b2406a80b880d3340409e8d01064e30540c380691aa1061e0c3833506ce2e5a19acd0117fe0c9e1f281879a020c9c60a8187068e33820c3c327182a068c0b882831a02297c1cf8377066a2af46aa9163030e41646938d3f12fe43bc2e786ed1aa63f6465b43359a02492c19a434787be415c8da8335866a2e5a193cd0103ae0c9a034c1db00d22be219ac1e115f10cce2178bde865f075c5fb43258ce231ea0c1c18306370c6c14f82871b71060e0c1829f05260c920c1ce37050e39540c18e348653480c6c443259e3e060c76143239cda0a4c793431b9b760a4c6f442d985b20c6c14f82a11d223a6c29a8e3a86370cbc155876886333f6c3734087809206d40ab8313041e195c04342ed829a0bb406f91851aa10bb660081d91a4d0b6676286a905463b247ca85351f5908261bb8fae826f06841044017802e04da0c3c017030d05a600b8168859b005c20640eb802e03aa0d7c017035d033e00b80ce8593005c80842b5802e0c9213fc01704fd0ace00b8e22854f005c27d4297802e0e52146c017188d0a2e00b892c84e3005c40a426d802e14ca12bc017054d04b600b812c811f005c0474241802e) (ReplayFast.packedGroup 6 0x207c01580791742176c81891211722436c2ae871716b60e8c1dd83d51a9e1fdc5598f8c81b303a40ee86bd00d101e60398ba300f21d6c5cf8b6b01b21bbc0768a8f01de4c7403440ef80e62e8c3ad8b9f0bce205c80790f3228646cc8d3871317222ddc5c48735170103b603c80e983b62daa06cc073174601e45b581df03d201a203cc073090a2e8a039c07316d6036458b87df01d217e403c40e980e62dac06c8c93162d036606f80d916b641fc03980bf16d50366989807316d6037c40592530346270407481cb056a15ac0ba817120b22614460907b1722079c32c8a8f09d603641c240e981be01cc5b580e1017d037e6ea8068817f079c54740738fbe02fc5d080df24a62c5c039808b94c22e42039c7df002a02fc5d080ed01be4afc5cf807302e20774547862916b641644bf868d130a0ef42be873d0bda147c2e480e90276022c5c440df9382037c411818681db02fc9438ba081bf00542fc83ef0c52053205fc0bf11ee02fc3ef8015100617343cd802b16b60e8c039817120b20ef44bf88cf0dda1f143639253162e068411f826f032d01ce1e78b17212e01ca05fc7df002a200c2fc83ef029a02fc84b8170817f2e043ef8015100600ac06f80bf02de2d6a06fc7df002a200c2fc83ef029a1ecc0158719170217343cd89c101be0e1427c8b770b2a2f9496a8b171c3625fc376854506da4c4c84a87bf09ae2d6c3898083059200a417c831681bf1f7c00a88030bf20fbc0a680df25aa2c5a06fc743100617343cd83c112f615cc2a28b90817f1f7c00a8a8f08f61f7c00a91f917022a3c40181a900562704077914117222e24169865880f3076c051407383822e7c03987ff00f20fbc33280c280f301cc3ff8b9f0e7a01e4295933f0fbe2dac00a85f90b9220a40a685e7111a2d6c0ee83bf239e427c54784eb12fe1a34989830502c603b2039cb9f0fbe02fc5b580150bf218a406f81dd151e4b1403940bf973e0fbc40481db0cca2a3a03cc7df017e01a400a8fef16d6028c07b8078817f0ac405f924b172102fe80387df0a8a2e7c05f82af151d02fe2fc80bf13822e8400b8b170a42199406f80728563492c43f8b90855f11ec92583cf03ce2daa154ccef01be3422141c28306310a9e141832885330a0c198404985060e32015c04900550a0614183f084fb0a0c94b42658506099213dc2831fb109e61418cc284ef0a9c0154267850630da12cc28310d5090e14188c884770a0c901423985062542112c2832325087e1418566842f08ec015420f85064c32106c217005508061419298839b0a0c66241c9850640220d5c2832001036e06d802a833f1b64015418b855e00aa0c0c27b0055058613c802a82bf0a0c107415985061ba20aac2830dd5054e141828082a30adc015412d8dba00aa087c20d00550326158802a818b0a0c37240bb84ee00aa05cc27d005502b6370802a81470054034807701461ffc3cc8dd5183a2fbc4048c2081471ffc0518d0d224a075c5d140a381462b741008809063a2bfa051c7ff0f32035c86291fb23660b742ed87ff0c0a13ac70e81b50dee04e436380a3101234ac68c8d470bc234e2051ccef19d233d42f08cf880ef005403480770b22028c92585db01ae431418e90a70a1602b46868cef19d2342c67a8dd50ba61e6c70e91ed036a067c1d88139017223fc795854519f102b6051831d01762e8c5d080ad07720c745d080d71702174c3cd8591214e142c5c490c516ee176c70e91ed036a067c5ad813901720e8447f89711e5642543e18b9100561c4c0ac934f1d6502ee05d8dd5021d02ee051831d03ae02b46ea8c1e815b17b42c890a70a160c7486280d70bb61e6c6ea8e1d23da06d45fb8c091802067c5ef83b10272174c24583a1015a12ac05c88ff12e23cac3e18537181902e641f8550815b174c01586e925e60e9c6d1891281472b7404fd24b00f337540614077802a01a403b807924962b7454781d70b4a2a7203cc07700d2005403c407d859a00aa03cc5d91fe2035c03c8d091ab6346469585ed00fa307470e9287036a067c67181390f3e075c5cf91f302a2142c6a38d390a3e173c641407d94d6095a03ccdff0cca01e48798c0c80f3035c60085d91fe22fdc4ef823d060a432c60481b501ba04e43528f6e80ef0054034882b00ee2c046ac91a71baa028a03bc82b00f201f403b86651baa308203ecd0924963754062407780fa199403b407d8e7a46a48d3866500fa37545fb8bef18020d4456b407da3f63754606407990562b745818aff24961cf4547835115fe4bb48fd8c31145e2bd200ac06900161af403c80151606062c1548b0100d21af457f85db00fa082c3008af500fe1cf438b879b009200ac33c817110762b2c1d1821f04b501f60348b0100fa238c57286bd15fe1cf42ed80490056140c57884371baa2a7404f80ad159606a48ce81390e1e2bd492e916106a62ab2056c58507460efc6cd80b8813f1614024802b079a0f1c0b88acb1d560d2c1d1809e80fb01a435e8aff15da01f403fcdd51539005603c80690d7a00543ff912504b237540ea8266802b01e4034807f002a01de9258dd5162d005635e80bb0092005437485db0056375460f80c7184230043cd807723da2f7c1d1933d0302056c2aa8c0c80ef174c21f8d64802b1af447180151a322fdc68d910518620d2c09c919914c2)) (q (ReplayFast.packedGroup 6 0xac06e820101020fbc6038293028a03bc0da831302de1d8473882ab1ead05be17c82ab1c5605bc72540ef80560374100808107de0a4c925800b01ee39bc7568f0b1ec602ac0299261114a21b407780cc847f104c0a882bf078e0f4c06e822504a600ac10082290102301c150829900560fbc1498145047e0ac4015924b05490be67828ea902de3d4a158cf571e0a3aa47a9876102dd0a86595822485270a4c15182a11d0a39340838e2c85270a4c088829f1e323e9473d8eb8852738c47278e95020f041c73d42258102034206ec08101a2316406e4185852200aa06ec02b01020894603818501ba0a4a112cc2900e503760c2822501ba0a7c6e2422585420892149c4391b7d096e92582b082a302040cb40dd9bf206147a24081a496009c133802b22c6068c0d481a70092096c0e981510102209406e8172810308fc0da826722c606a401581a7009216fc2dc85e50b8a096418681d3004e054412d830514c20a4c04080b905da1a644d18c390a350a4e1339163035200ac2df85b90bca171412c81a32496009c17c80950526068217cc67d036a099c8b181a90056069c02485bf0b7217942e28259061a074c013815104b602e4176429386c205ca0eecf25052639aa04ac09503b90bb610d82ec85eb02d450385c681030204090806300ca0184423826a85e7337c471902485db49fc13542eba4e22eaa174c53515e906de08681b685cb095419242dd85ba0a8c14f8fae85bb3a741508e8c85a701cc03480ef03ca2fba117c22f0fe90846108833c859b41048b942afa01e028a153c5f901ee028a0faccfd014500ee0f881f50075032e0658cf484eb03ac2218028848f205c993421f855e091a0fdc61b02a5024e0498aa303f5079e3d3821e814f079c0f280a684e33fec153426584ca0ed45f883bb194509961da8cd083bf075c03940a783be492c54081a30b9a1e6c05383a122c62a1c1ed90ed150a2bd42b991f9165d029e0ef924b1502068c8b1924b04ca2a143e389851182029c0ef8a81034641ec57a86590ae61e6c4bf86ed16ce1a342e68a8b095210d2132c1df24960f9454041f78b7e063408640a78fbe029c32285f90fbe028a053c27506da029c13a81f7010e099495c41f784ea029c3ff872f03ee09c2053c2750d7a029a13ac7df04ea17e405142c5858a35d46bc82a11add0b161628a391b1d0b1614f82ab1b25099613386d50056099406442678056099c15bc6b9056709940ac41bda112179c70281bd0b7e0962133c0c9165603240da80270056056432b82670386183c41187ff061a4b4c6ff924b07de0bb204ac09505260a247a842b1830a01ca157ce3f05120a7c79742479c7e0a1c72c41dd9cba077474241359e62091c7a7412f826a04bc18b41d98106166c0c640c7818e1c640ec827a854b2b2422342998bce06d47a593488017207c005429183a6057a13cc6b904ca090a11fc5f9047d098e0da91630082043212dc24f0369095e3e5827882a317940a8424f8cae011c0af42458ca608e211fc81f0029089e1138e971cf21d7c74c422787b21d7473e4225855636ea0aac6b90cae05520edc1db053e0a4c19187631e3d076e0ed8e63050e39520edc1db0ec607761438e6c83b739743b18e60837f0e4c7d38f770eba3df20d0c28126d1061e35c826480db00240368e72803f208400f41758b1617720b3c2250055032676b80c882a304340dd4143821a171a047c027011d05061318142820b098c1bf40d1854a0542019c033068227dc1138b6c80eb12442eb816680e30164012401388de004c3d7406780ce050403a81051b910016038800480cf0344033407580ea32b40a0416f8c6e294203accad00e9059e12780590489046e148921b12c9042665283ed193d041608480ff1b75034608280d080cf32ac08d806682c702fc034414d897a25d20a3c12114b904ee537851c81f301a47e58cee81df01a4076c1d900e503a604b85990a1210f45098be508fe1e240b340d9828e0aca068ccad195603e473540bf83ca01ca05cc657053102be6bd829f1b2901e61bb8db080e702bc0158b6b0172176c03480bf00e62e8c03c8abd162d02e603c8881162d02be03c8b171baa01e458b80b91382095c0398ba300f22c5c05c9115015e2daa05cc073174601e458b83eb01722dac0458079162e01cc5d1907d037e494c0b88b5b02b21c641d78f8a8173022c03c8b1700e62e8c1f791af06ee494c076408b80f22c5c0398ba3011602e45d083a3074a2d6c5b583c9037d02e60458079162e01cc5d1911516d60e7c19b8b5a815f2a3c0f38068811701e458b808b1bfe2e82045c02b16d601e458b8073174627041d08b5b073a0f8c05c931301e501e60458b6b1926022c5b58079038201cc5d185db1bea0342045c0d9151e070404580e90bf21af406b80ae81db056438c814d103a0822074c079174201cc5d1806901d22d6c3ce802b074629840da8b9102723af45cf881d000d022e0748b5b011601cc5d187ff269503a61f7807900e62e8c1d488f71d1e11c40a6408b893e05c40158079174201cc5d183a30776022c0ac871907aa3e2a045c07901b22a3c06b808b06da11c2045c49f02e201e45d0802b07460cfc045836d173d022e03c8ba10e7e096c04540d983ba01a407480d902e201cc5d1881f07a1036606c8b9f00e62e8c0ee806901d2) (ReplayFast.packedGroup 6 0xc40098f5300020344377820104ba3e947bc80351f1600f475c82d104de01f201ec2bf032d00d61fa816680633d4c01280d280273d4c0128f9f002604547434013805a00345564001804a3e7c74381130002004c78c40019d0e00b47a982e3117222dc82384c924b2000450a401380260aec0cb40139d0e00947cf802d01a21bbc0068eb90156133c07f80511e32004c7068f5300ae2f74018401383e2010c1298012804b0094706803504b63de201ac0251c1a0344925807302fe00f2012cf5301a2003401283ef005608047d280351d72013416f81071e3101360059125041100d60688025008607c402c810d1c3a002c1044025832e3d4c01680d1004a3a1c0468f190cce01340478eb91dbe03f4055889f099200d2047c04304ba0c3c7d6800d04064d1423b846d031e3e54764854702220ba2046c0d11d0e010c7a9802d001a094c7f385a7089211b47d28f950c76498c48c88bd147e0aec75c404d804a3a1c7a9804d113e13240468eb901fa02ac01a408d804a013482588b51ea63de401682bf1f160fd4170404d9ea6199c7bc802d0d8249847c582bf1d71009613780d11ea608047d28661009a09741298f791e3201f475c80251f5a21bc499904b0d820afc7c5402581a2010c13782011f4a09747bc82531e3201f475c80b300b20094330800d06263b241848f6b213a287c18f924f113e229c15f84cb203223747c5897d0dea24ec1fa83bf178d01f6330802d01a207e46d18da71452014c44f88a3114e412c80c891911ba22d44378fad06263b241848f6b063e04ac49d82ef0c1a1854384838f24c627c437887630eca10dc09b807d121621dc4598985055a490407e82e680fb05f40b2404d81a2010c0af865b03923d4c026804f82223a1a026cf95005a03440068aa704d2061c89e403581a202f40018039093a48dc7ca402d9ea603440f8800d032e00b470680351ef2092c1198fa51e32080416f927d0ce20ae40b682f700f900d6068802d1c1a010c0468eb91ea63a1c07e8229001a013c18683011d923dac09581ef006a03f44ce80ab0f76217c4388839027e01340bd809c809f0c3c114800d061a072416c913c805b023475c8f531d0e03f40cb822901a200340278249049a08d40168f791f4a3c64328867105720c34047815f05ae003c940835715b9023e764808d1d723a1c05580d103e21bbc01580bb030202841808f8b001a26747b581ef025620d443480cd0382024c38588da811b02347068f5302d6065a046c0d1001a08a40218da51b523d4c0cb82bb1e3208dc1198fa51ef205040828c7a802b17e44ad80148027004c555405180a6272200bc0531395003606880171d723d4c0288f1903d6014c0468229046a08cc11b8e0d1ef23e94021830f061a194474380ab001a3e54239921902ea1a8a046c0171d72023c7d58f5324c203dc82588b505ce31641344051802e3ae47a980f71d0e02ac06c809700a2312c0468fa50132383492588f2813300b422b8f952056072424e80c080a3005c028409781b2065c15c809704aa026204bc017011e4d4c0cb8eb91f5631542678f9f0a1e144c04b849b028d03661148f5301b202347d2824d049638347bc828f11e503660cb82b91ea603642898209012e383412682491f4a3de43c482e4812f144c01d80170086025c0e8816f05a5036600b812680f705c422c807a813311247d28f5301ee026412882191c1a3de40b8807b80f60d141a590d505cd01ee03d868b068620ca047c08f1e320af40cb408f81a2005c090808f002e07f4093408f832e3e947a980171d7228a4452886d00a603dc74380ab019a071c1608f8a802f005c00581970166034401d808f036a074c15f80f301b20b4a047c01700161ffc0cb8f5301ee17e403b8cfd057e3e2c1fc8d0901c206ca00bc01701a23d4c07b82091f5e47ec2fc85110a26103c1798f950146256c1104017802e023c10582f301a1023e00b819b0016038c41788310bce1e843ed808f0a7e06d2071c19b00163e7c0718069044a289467484ad09f233ba071c19b00163e7c01d836100d20894071401783363e7c01d8017218a002c3ff8069044a4c4415480e381f2038c07482d2844b07940ffd24b00e5005e7ca819b00163e7c00b931103fe038c0d7d24b05a5005e0cd800b0ffe3e7c7a9803b01ee17e4105807719fa205c0d78ce91a2a346468d84090a421b0c5fb801702e106be22a84531c1a3e94351826101a1066e8418208807b0c34764400d883a0c0418681871ed63b24095803d0019061e187830d05fe3eb20bcc3f91f1505ae11a82bb1e31059e11983211ae105468d385d9117e0914123414b862605160c380c882470bf417d8d04810f021c0a5410996d205ac402880b173503be0cd810881bb194c06240c78bb209c2062c6b9018902de2898511086101b616e806c816b0a7c74c4087992a1ffc48e8b268103097413e400b810205bc04080d101ba00ac077827d0c36002c0a88167249621ca005c0ef01ba0544040803b00560fbc005924b01a20804021808704fa186430d8635035e05bc208816705720f3400c8021016e02cc05a837304c605e409381bb0892281c867847708ce16b4063856f0fde20a43818759052605140918f0b1d5a3d8c331868924a249820b7c0d118b2104a077c369045203740a88413044a094c15f82c1047e))) (q (q (ReplayFast.packedGroup 6 0x2b4106800a806b049c300858f0149002e18e8e1d01ba00cc0da815b000a009c020810d00be016402e80c901a21ae436385bf0352176c2e2924b060a4d4401a87cf04da0c441859093209a344c11691751ca603fc37783f7001500d62f887d70bfa063410b80bb062a1c3409840059c3a069c01381b5000a0b22012c2230025001670e81a90b8a00cc06480d1034a492c6ea8027001e0394009822305760b0c15f810b000a1874329864b127e00d467e8fc9003b02ec0984005804e387406e81a5001e03940098033019216fc0d485db0b8a088c15f810b0586375415d81a7249606d4002904d019e1574083807f06060842002c013019217c411182bf021603c416180d10d72009c00e80f50ffa16442c785fd004a00d404681b1000a0fcc08a401d803a0a2c0128107042e1b8a019ce1d01ba06942df924b0be2009c0da81d306260c1c086810f061a01340728063002607cc11182bb00ca018407180330ade009c074404d836a387406e8313021e009c0e9810d0b8a492c2fc8059009a15742c780a501ee035c09385fd257a03bc11780a281df065c910927e809b387406e81b50626043c01381d3021a16fc2ed85f1060a41340c680ef0026432c02640ef8bb6180470e85bf0be2009c0e9810d031a41340da80dd0626043c92580f7014a141c026c0e924fe065c35987ed009903a60c5906303020074145801680c7065c0da81d31c3a0374087815b05e60c34013810d060e06942df924b0bb617c418280e5002607cc111806500c2018c07180330c0215bc074801d051603c40128b21165103a62df856f034a069c311819f0d6609d416785170fde120c2d080fe8067164401940e3a496176c3cc904d006745d401940dd8352069c0da804903a6093c0af81fb032d02fe06980c10f42213a016c0f7021217e401680a2814f115c7a6409f821217e4157403b834e06a40a9861b0522027c12f81d3222e06940d1803b036a301c072801302e6088c15f810b0f0a0fdc0838cfd020a044204fc1a703a606a40a9861b052200ec086821b18b209aa022c481008a0232009c01303fd023e01385e7011d004e0098dff02f6027c0b94099815a0342009c01301de0372043c0d111aa032203fd31302d1004e06e807f00d202fc05380e3013208543f0814f1106004c0438aca814f038c04c80df03ca029c03991e90fc2004c0438cc715a101fe0e0807e81c7038c06e822520fa028a071c0e9249604dc039409983fe038c0bd81d701323754550413783ca3754561412b844a01a2091c58f011903be0068a9c813f027c06e40138246004c925807303ae03ba091cafb044a03ba012c0ad002d002e0058024822b002c1024031801600c2089c00b1885044600582648213002c1694033801600ca083c00b031100d60058034820b002c11840ff801607b207cc00b175d03ce005866481df002c56f40e980162b02071c00b15c103760058adc81b3002c67a40d3801620c2066c00b1a15032e005882c8183002c41740bd80162fba05dc00b06f902e60058d088157002c67c40a18636115c10f409d844e06fc14f8e448137002c084842b17da03ba04cc00b0245025e0ca854080db002c41881ad00da21346b64093801633ba048c1970192195c371408f8fce445c048808502190236047924b00e60cbc046408f9baa492c0b1808d801633a200fc72f06e2007a043c73f068a057482e407d801603dc03a80ca80af005403e865b00ae0a4203ecd6d019203443e780dc80af002c0138313061e081c02b807d032e1f3c05c88310efa0bb40e2407d8bca002c02b807b040e0c3c32d802700fa20c4416884d0ee61df419581cd03560a5c26384c5057210cc236826a80fb002c02b807b040e0c3c923865b004e1cbc3e787c9105e0b1413f81ab0b8e131c262843308d611b4135821b0219015e923865b0626005402b81ac80f302bc03c407b801600543998737106206b4426806c80af01b40de80c480a3002c667404f801628b200ac00b002a37fc0d7402b8a2a170c09d84e8802b492c0058087192a0fac169400b802a013c005802b11ee099c7fd841b00a2015a027c015005623dc133804e80af002c20c405382963812028c38312b60f2c015404d8ce61c0a015c04d00a200ac32b8184805703240288267005600de01b823a80a3014462c80d080a336b4027c02b001601b2026c00b1091002604d8008807b125499d40358426252c175403180e607546ea8bee805b1e8440b815103d1009661d8c3d18820a1461f400da496077a000c0011f5600b40064017801620aa009cdd5153d00367c58013001a009400b8013001a49745564025804a2b72016c2c1032d005e00b85f9002607d4006801315fe00b40158229002e492c006801300e600c41a68f7906fa176c2fc80011f56028c1238b01101e075c7d78a9d0fe24722018c00d002600b40158adc805b005c2fc8013001a028c4ad898b1ea5005e104800b041200047d58017004a3e2c81380011f56082400b80251f160b2c75c82c71e32014c1348f530eb21e243bf8fa51f5a08dc31c8cb8804b0fe47a940178026003456e4013809e3d4a000c0311ea600947cf8001005a03440068aad04a6094412a82191c1a3de403d8fa4800300b478c8f5300620004706858902f200f478c8031004a3e7c0168eb9002e02ac74340019e32) (ReplayFast.packedGroup 6 0x492c1418624803b281c14a85e7007a032432b80010086057c1298a07052a179c11c8c2d208202c41684017826a077414f82871cb5003e0b8807306860d2c05c400b800208040a24005811a0004015801309ea13fc09e924b00ea01f41cf8cda800300dc2f3801f0002124400284c5098e14040054005803e000424885f3003a1f2c05481f10056004c002806715ee012c0754005800200743e5801f140e00bc0d1802b0a060642000c02b0026088c2f38299037600ac960800f034e068c14e85c30b7216fc011801f003a00042f386570daa0134002815f0636087c00b851b260605ca00bc8210a1a17f471380170119008e00f801d000200ac00985e721de16fc2dc85c309b2001408c831a803f0a646f08295140e179c32b9173208200ac0d1924b0059007600f85e7003a378401d401d803e008c7ed801f003a008e01580130bce005402b81030fae02cc0f3401d803e00ac0098023020602cc063801d0475008e923808d003e179c0118313004a06f42794023803e000401580130a5a240c11d924b0062008c04582db08020c34639401f80aa06b400a801f0096011c0cb86570002179c8b987a50fae0c7418780390306081c10781db03322e7a00fc1ad002a065c32b81f10bce057c00f80550c0600e6024803880ab06b400a8001063600ac0098fdb011a01bc925808a80a70a64068404d8caa12ec8b94049800202348158de1014101167b080b51f5100ee37b92490a5900e632b8de122e6087404a4037828a034201ad24b021100ce60e8809017900b600980730186075405e402b8006492c01640258e6e4092001c30524a603848da88870ad6000c2748dff05821bec048400381c2068c70e9253259e000a00ec0531251005e22b8094801729848124007859206da002c657109a00e42de85b70b8a095a000c00b000a00040689311000e0a6407c4007a496001c00580d100020014988829904f6079438c4007801603440cb85db007606ea002c00b01a20014025865d003a011405b850f000e337c03d8016803b002c0688005205640945f9800b01a240ac812800700ae005e2a280be8017009406480450016367c005808d004a00ac04a801d006a115c01b400b8016009402280050192143c0ac802b004e06d400b823d061a0672015c045004a0a540648005004e00cc015850f0d6a1adc0ac80a903a60392019c045004a032432b8a07052a009c026800b00920c7400387cb0ef21e1c309805522e61adc0194055896e00ce0e9803280930114002800b009a00940648657140e0a54013821d26d21a8c8b9866d0a22001c3e5814d00aa389c099804880ab2984047859a809b011401280c9140e0a54002802702b2090c14081a1097a14442829041000e1de43c3819300160126058861303a600a2022c129000900de6df82891bd500d674082891e5d00ce2f38142804b001435c8279006601140928655016645cc062823b0972281c012403384f2001401982b7097a12ec25b850f011a00d442687cb006e0094020d24704b100de6af8d9d08ae368201ac005006600d415b83891ad6010406580370f5a06a40a640419ad612dc25e87cb0073047412c40358d72144415940338d72001407b80070bf214448b981590ca60aba015c64b0a1e45ca002c013000a045c29e8012804b491c08e4005820206c46f88d5f1ac236fc002829b051200046ed8deb0d7202cc0a9802502aa047c08e4025896e0474426401d9be2029c7a840059be20a8c6df4003802e06d40a78041000601640139345059203540028108800706d40028025036a053c0158003002e010400e8005004e0c140d182b50396458c7f2887306e6157c2b6812708f200cc036816080671e543988313010d00ae0028014800706d400b804100d600740028139004e0cfc147815b02920c3418180c900e200ac00c82b500060374024916302e612940198083006a0f840468d6d0136129a001c005002a06d418680c9002e01040a48071004e00ac00c82b50622056c923828f000a000c0b980358056005c0da8041248e0a3c00e8005004e020c06580d30e8e1e2c08d81f713f5000e02e80d1006a01340018e8d1c9200e4728404d9d4e3a8c75d80398456100c089400380b6017407e80130106013476a80550f76000c01c849d21923bf202acd8710be411c5148eff25261e34508404da32a18d4323864908663f0201aceb11ce63bac7b480fb250500ce8f685af036a0c0c252804102920c340648071004e006415a815b248e0a3c1ae832d03b205ca015c017036a0c3406480d1003a009c13182c902b20582012c14f0211005e00281b50292053c0ab800b004e039c00b401d836a053c6ff800502e606d400e8313029e37fc07b809e803b001487780dd034a069c6ff8027060a06d406880c901321ae409693130592053c00e805d00b2017c0b98127010600ac28a88ab0582344c38080db051a03041cd81cf07ee08b4089401d804e005e07281728017048401240058016387401980d1000a176c9258027036a01040868059006a013402e80c90d72021c9978553260e194c00e80550c06141c2c780170e06025c07f82d4803b38740d481a7249633f400e817707ce1d4c0e7807e80ab001492582a70149013692584bb00aa035c052400b8bb6492c0028e1d004e06d4020810d00b200d406e803301a2)) (q (ReplayFast.packedGroup 4 0x1a004c00d000302f409589df00120004106400b825602f2004cc2100121ffc00a8799006500269258073017a07840f28076800f000413b9326800b03cc009400180a6000401580130bce1ecc013800b250e001435c8153003200440598007002a006c03c80091ada011432b815f0102010400b924704521f340e18ebf0cbe18e40de8307029e18942248689126a247c38d87071cea0a7c79e401b800a4a1c35c81530356179c3e5924705e9001e00292870bce17c400387cb140e0962003c5e70056000494380050d72054c003904c802f0014943800b0bce006c05780170139006e00292870016179c3b1801b053e363400b82f080370014943800b0bce089c6b980178f9a0102003c58f0b260d92002c00b000200ac00985e701920254021801d002e00140d680150bfe258c2c78593011a437c8128453043e00fa002c0c90002010c01385e7000a006c0108006800b1f2c00e80170192195c000804302be281c14a9287004e00ac00985e7003e0164044927f007e001411c401f805200f408682cc803b032432b80010102010c0af8a07052a009c2f3801d1e96007c3e78025025e008c0144025a08205346164023800200ac0428dff0059007e7a580c90bce2cac3eb401d8192195c000802b0bce006400e85c50f4a1f2c0d680150372) (q (ReplayFast.packedGroup 3 0x4925807303c6037a000d24b0212002c0038cfd0002002405c80cd002a001400685db23da0142006c7ff0bb6413430291fb0246003400780ab01b209cc049400f8a22004a006c50b0025000e001801280170034004c007000202f460f800b02e200440348cfd24963074007880f0e7e002400990c501ae02346008ad71ac900462fc803480170024009800b218a00d2005c08d0016002400980070bb6035c60081b5123a04e497584a3181229843778a2b181900260ff81e10179001e01a85f924960044051400180020054003924b01da028a003c5e70012013c01a8817000e403a00ad24b002303dc01640078482) (ReplayFast.packedGroup 0 0x140018000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31262 : (runProg 6 (evenMask 217) (s31262,get4 s31262 0) p31262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h87 h88 h90 h94 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3265,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z4360,Z906,Z906⟩,⟨Z1638,(R (R Z5288 u56 56) u120 120),Z1638,Z1638⟩,⟨(R Z2483 u80 80),(R Z6839 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z173,Z3437,Z173,Z173⟩,⟨Z1093,Z4734,Z1093,Z1093⟩,⟨Z1886,Z5500,Z1886,Z1886⟩,⟨Z2648,(R (R Z7002 u70 70) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z358 16),Z3708,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u90 Z1335 90),(R (R Z4899 u56 56) u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2076,(R (R Z5779 u56 56) u120 120),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R Z7492 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u16 Z577 16),Z3883,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1467,(R (R Z5032 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u43 Z2250 43),(R Z6304 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3092,Z7749,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3302,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z979 87),Z4552,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5309 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6872,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z190,Z3501,Z190,Z190⟩,⟨Z1110,Z4782,Z1110,Z1110⟩,⟨Z1946,(R (R Z5668 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2678,(R Z7073 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3758,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1365,Z4941,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5819 u56 56) u120 120),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2972 u26 26),(R (R Z7569 u88 88) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),Z4040,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1523,(R (R Z5052 u56 56) u120 120),Z1523,Z1523⟩,⟨(R u45 Z2300 45),(R Z6582 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3134 109),(R Z7784 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,Z4628,Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5376,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R (R Z6937 u70 70) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3555,Z270,Z270⟩,⟨(R u87 Z1189 87),Z4839,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1991 u70 70),Z5700,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2725 113),(R Z7206 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3813,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1418,Z4965,Z1418,Z1418⟩,⟨Z2202,Z5854,Z2202,Z2202⟩,⟨(R u43 Z3011 43),(R Z7644 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z724,(R (R Z4106 u56 56) u120 120),Z724,Z724⟩,⟨Z1591,Z5219,Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R Z6723 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3180,Z7832,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3376,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,(R (R Z4695 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1863,(R (R Z5413 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z6970 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3632,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1223 u23 23) u56 56),Z4866,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2043,(R (R Z5743 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2780,(R (R Z7425 u88 88) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u43 Z522 43),Z3859,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,Z5012,Z1445,Z1445⟩,⟨(R u107 Z2233 107),(R Z5996 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,(R Z7681 u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4240 u56 56) u120 120),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u87 Z1613 87),Z5265,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6794 u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3271,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z924 90),Z4484,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u16 Z1642 16),(R (R Z5294 u56 56) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2490 49),(R Z6850 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3463,Z177,Z177⟩,⟨Z1098,Z4741,Z1098,Z1098⟩,⟨Z1890,(R (R Z5504 u56 56) u120 120),Z1890,Z1890⟩,⟨Z2652,(R (R Z7006 u70 70) u94 94),Z2652,Z2652⟩⟩,⟨⟨Z363,Z3715,Z363,Z363⟩,⟨(R u90 Z1342 90),Z4922,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2082,(R (R Z5783 u56 56) u120 120),Z2082,Z2082⟩,⟨(R u49 Z2908 49),(R Z7507 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z593,Z3984,Z593,Z593⟩,⟨Z1475,(R (R Z5038 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u107 Z2270 107),(R Z6404 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3096,Z7768,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3311 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z4572,Z989,Z989⟩,⟨Z1754,Z5324,Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6883,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3517,Z194,Z194⟩,⟨Z1114,Z4791,Z1114,Z1114⟩,⟨Z1955,(R (R Z5676 u56 56) u120 120),Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R (R Z7109 u88 88) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3762,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1388,Z4946,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5831,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2979 90),(R Z7574 u88 88),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4062,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1541 u26 26),Z5196,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2309 45),(R Z6588 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),(R Z7790 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3335,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z4644,Z1006,Z1006⟩,⟨Z1837,Z5381,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z6945 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3581,Z300,Z300⟩,⟨(R u87 Z1193 87),Z4854,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1995 u70 70),(R (R Z5704 u56 56) u120 120),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2742,(R Z7261 u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3818,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1422,Z4996,Z1422,Z1422⟩,⟨Z2206,(R (R Z5858 u56 56) u120 120),Z2206,Z2206⟩,⟨(R u107 Z3033 107),(R Z7651 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z750,Z4116,Z750,Z750⟩,⟨Z1601,Z5252,Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R Z6736 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3185⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3384,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),Z4708,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1873,Z5451,Z1873,Z1873⟩,⟨(R u49 Z2591 49),(R (R Z6975 u70 70) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z341,Z3641,Z341,Z341⟩,⟨Z1254,Z4874,Z1254,Z1254⟩,⟨Z2048,(R (R Z5757 u56 56) u120 120),Z2048,Z2048⟩,⟨(R Z2784 u120 120),(R Z7432 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3863,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1450 90),Z5016,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2238 107),Z6008,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3074,(R Z7687 u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4252,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,Z5270,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3280,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R Z4498 u56 56) u120 120),Z936,Z936⟩,⟨Z1658,Z5301,Z1658,Z1658⟩,⟨(R u49 Z2495 49),(R Z6854 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3488,Z181,Z181⟩,⟨Z1102,Z4748,Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z5508,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2663,(R Z7018 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R u16 Z367 16),Z3721,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u90 Z1349 90),Z4929,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2090,(R (R Z5798 u56 56) u120 120),Z2090,Z2090⟩,⟨Z2942,Z7526,Z2942,Z2942⟩⟩,⟨⟨Z607,Z4009,Z607,Z607⟩,⟨Z1503,(R (R Z5043 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u107 Z2274 107),(R (R Z6460 u88 88) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3100,(R Z7776 u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3316 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R (R Z4576 u56 56) u120 120),Z993,Z993⟩,⟨Z1780,(R (R Z5359 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2520 113),(R Z6897 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3525,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4802,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1964,Z5686,Z1964,Z1964⟩,⟨(R u49 Z2700 49),(R Z7117 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z4954,Z1397,Z1397⟩,⟨Z2173,Z5836,Z2173,Z2173⟩,⟨(R u90 Z2987 90),(R Z7599 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4084,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,Z5203,Z1575,Z1575⟩,⟨(R u109 Z2315 109),(R Z6598 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3153,(R Z7794 u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,Z4668,Z1017,Z1017⟩,⟨Z1847,(R (R Z5393 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R Z6958 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3598,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4858,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2009,Z5714,Z2009,Z2009⟩,⟨(R Z2757 u56 56),(R Z7402 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),Z3830,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1432,Z5000,Z1432,Z1432⟩,⟨(R u43 Z2217 43),(R (R Z5863 u56 56) u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3042 107),(R (R Z7655 u88 88) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z775 u80 80),Z4212,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1605,Z5256,Z1605,Z1605⟩,⟨(R u45 Z2335 45),Z6747,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3201⟩⟩,⟨⟨⟨Z160,Z3415,Z160,Z160⟩,⟨(R Z1063 u23 23),(R (R Z4714 u56 56) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1878,(R (R Z5477 u56 56) u120 120),Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R (R Z6980 u70 70) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3656,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1279 u26 26),(R (R Z4885 u56 56) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2053,Z5765,Z2053,Z2053⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7454 u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z554 107),Z3873,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1454 90),Z5020,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2242,(R (R Z6056 u70 70) u88 88),Z2242,Z2242⟩,⟨Z3078,(R Z7733 u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4332,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1627,Z5274,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6820 u88 88) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3294,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z967 87),Z4532,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),Z5305,(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2506 113),Z6864,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z186,Z3495,Z186,Z186⟩,⟨Z1106,Z4774,Z1106,Z1106⟩,⟨(R u109 Z1931 109),Z5660,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,(R Z7030 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u16 Z371 16),Z3737,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4934,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2099 u120 120),(R (R Z5811 u56 56) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2960,(R Z7535 u94 94),Z2960,Z2960⟩⟩,⟨⟨Z615,Z4020,Z615,Z615⟩,⟨(R Z1514 u94 94),Z5048,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2278 107),Z6553,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3104,(R Z7780 u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3321,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,Z4600,Z997,Z997⟩,⟨(R u43 Z1792 43),Z5372,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2524 49),(R (R Z6908 u70 70) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3547,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1185 87),Z4808,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1975,(R (R Z5694 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z7141 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3799,Z459,Z459⟩,⟨Z1410,Z4959,Z1410,Z1410⟩,⟨Z2177,(R (R Z5847 u56 56) u120 120),Z2177,Z2177⟩,⟨Z2993,(R Z7604 u94 94),Z2993,Z2993⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4100,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,Z5211,Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R Z6718 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3171,Z7801,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1024,(R (R Z4680 u56 56) u120 120),Z1024,Z1024⟩,⟨Z1856,(R (R Z5404 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R Z6964 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,Z3604,Z330,Z330⟩,⟨Z1213,Z4862,Z1213,Z1213⟩,⟨Z2018,Z5731,Z2018,Z2018⟩,⟨Z2770,(R Z7414 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z503 78),Z3847,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1441 90),Z5007,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2226 107),(R (R Z5869 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,(R (R Z7659 u88 88) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z784 16),Z4224,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u87 Z1609 87),Z5260,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2358 109),(R Z6781 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨Z165,Z3432,Z165,Z165⟩,⟨(R u87 Z1071 87),(R (R Z4720 u56 56) u120 120),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1882,(R (R Z5490 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z6996 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3680,Z354,Z354⟩,⟨(R u90 Z1286 90),(R (R Z4894 u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,(R (R Z5775 u56 56) u120 120),Z2060,Z2060⟩,⟨(R u87 Z2828 87),(R Z7459 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z559,Z3878,Z559,Z559⟩,⟨Z1458,Z5026,Z1458,Z1458⟩,⟨(R u43 Z2246 43),(R Z6086 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3083,(R Z7737 u94 94),Z3083,Z3083⟩⟩,⟨⟨Z883,(R (R Z4354 u56 56) u120 120),Z883,Z883⟩,⟨(R u16 Z1633 16),Z5282,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2435,(R Z6825 u88 88),Z2435,Z2435⟩,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3267,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z908 u26 26),Z4366,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1639 16),Z5289,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2484 u80 80),Z6841,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z174,Z3439,Z174,Z174⟩,⟨Z1095,Z4736,Z1095,Z1095⟩,⟨Z1887,Z5501,Z1887,Z1887⟩,⟨(R Z2649 u56 56),(R (R Z7003 u70 70) u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z359,Z3710,Z359,Z359⟩,⟨(R u90 Z1336 90),(R (R Z4900 u56 56) u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2077,Z5780,Z2077,Z2077⟩,⟨(R Z2834 u120 120),(R Z7502 u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z579,Z3884,Z579,Z579⟩,⟨Z1468,Z5033,Z1468,Z1468⟩,⟨(R u43 Z2251 43),(R Z6314 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3093,Z7752,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3303,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z980 87),Z4560,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5311,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6873,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3503,Z191,Z191⟩,⟨Z1111,Z4783,Z1111,Z1111⟩,⟨Z1949,Z5669,Z1949,Z1949⟩,⟨(R Z2679 u120 120),Z7081,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3759,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1371,Z4942,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5823,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2973,(R Z7571 u88 88),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4044,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1528,(R (R Z5053 u56 56) u120 120),Z1528,Z1528⟩,⟨(R u45 Z2301 45),(R Z6585 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3137 109),(R Z7786 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,Z4632,Z1002,Z1002⟩,⟨(R u107 Z1828 107),Z5377,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z6941 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3557,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 Z1190 87),Z4844,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1992 u70 70),Z5701,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2726 113),(R Z7215 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3814,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,Z4991,Z1419,Z1419⟩,⟨Z2203,Z5855,Z2203,Z2203⟩,⟨(R u43 Z3018 43),(R Z7647 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4107 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1593 u23 23),Z5221,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2326 109),(R Z6725 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3181,Z7848,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,(R (R Z4696 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1866,(R (R Z5414 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R (R Z6972 u70 70) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,Z3635,Z335,Z335⟩,⟨(R (R Z1224 u23 23) u56 56),Z4867,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2044,(R (R Z5747 u56 56) u120 120),Z2044,Z2044⟩,⟨(R Z2781 u120 120),(R Z7426 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3860,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1446,Z5013,Z1446,Z1446⟩,⟨(R u107 Z2234 107),Z6005,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3070,(R Z7682 u88 88),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z795 16),Z4244,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1614,Z5267,Z1614,Z1614⟩,⟨(R u109 Z2363 109),(R Z6797 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3274,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z926 90),Z4492,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1643,Z5298,Z1643,Z1643⟩,⟨(R u49 Z2491 49),(R Z6851 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3464,Z178,Z178⟩,⟨Z1099,Z4743,Z1099,Z1099⟩,⟨(R u45 Z1892 45),(R (R Z5505 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u56 56),(R (R Z7007 u70 70) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u16 Z364 16),Z3716,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u90 Z1343 90),Z4926,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2084,(R (R Z5784 u56 56) u120 120),Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R Z7508 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,Z3988,Z594,Z594⟩,⟨Z1477,Z5039,Z1477,Z1477⟩,⟨(R u107 Z2271 107),(R Z6416 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3097,(R Z7772 u94 94),Z3097,Z3097⟩⟩⟩,⟨⟨⟨Z35,(R Z3312 u120 120),Z35,Z35⟩,⟨Z990,(R (R Z4573 u56 56) u120 120),Z990,Z990⟩,⟨Z1755,Z5353,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z6889 u70 70) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3519,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1115,Z4792,Z1115,Z1115⟩,⟨Z1956,Z5682,Z1956,Z1956⟩,⟨(R u49 Z2688 49),(R Z7112 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,Z4947,Z1391,Z1391⟩,⟨Z2155,(R (R Z5832 u56 56) u120 120),Z2155,Z2155⟩,⟨Z2983,(R Z7577 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u109 Z657 109),Z4064,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5197,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2312 45),(R Z6594 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),(R Z7791 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1007,Z4646,Z1007,Z1007⟩,⟨Z1840,(R (R Z5386 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u113 Z2549 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z309,Z3582,Z309,Z309⟩,⟨(R u87 Z1194 87),(R (R Z4855 u56 56) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1996,Z5707,Z1996,Z1996⟩,⟨Z2751,(R Z7264 u94 94),Z2751,Z2751⟩⟩,⟨⟨(R u78 Z492 78),Z3820,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1423,Z4997,Z1423,Z1423⟩,⟨(R u43 Z2211 43),(R (R Z5859 u56 56) u120 120),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3035 107),(R (R Z7652 u88 88) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z772 u80 80),Z4120,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1602,Z5253,Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R Z6739 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3186⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨(R Z1040 u88 88),(R (R Z4710 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1875,Z5453,Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R (R Z6976 u70 70) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3652,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1275 u26 26),Z4878,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,Z5758,Z2049,Z2049⟩,⟨Z2785,(R Z7433 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z547 107),Z3864,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1451 90),(R (R Z5017 u56 56) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2239 107),(R Z6044 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3075,(R Z7701 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4296,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1618 87),Z5271,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6809 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3283,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z957 u23 23),(R (R Z4500 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u94 94),Z5302,(R (R (R Z1672 u80 80) u88 88) u94 94),(R (R (R Z1672 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2496 49),(R Z6855 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z183,Z3489,Z183,Z183⟩,⟨Z1103,Z4749,Z1103,Z1103⟩,⟨(R u109 Z1924 109),Z5653,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,(R Z7021 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z368 16),Z3722,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u90 Z1353 90),Z4931,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2093,Z5802,Z2093,Z2093⟩,⟨Z2946,(R Z7532 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z611,Z4011,Z611,Z611⟩,⟨Z1506,Z5044,Z1506,Z1506⟩,⟨(R u107 Z2275 107),(R Z6478 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3101,(R Z7777 u94 94),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z994,Z4580,Z994,Z994⟩,⟨Z1781,Z5360,Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R Z6900 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4804,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1967,(R (R Z5689 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z7135,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3793,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1407,Z4955,Z1407,Z1407⟩,⟨Z2174,Z5837,Z2174,Z2174⟩,⟨(R u90 Z2988 90),(R Z7600 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 Z664 109),Z4088,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1576,(R (R Z5204 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2316 109),(R Z6599 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,(R Z7795 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,Z4674,Z1018,Z1018⟩,⟨Z1849,Z5398,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3599,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4859,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2012,Z5716,Z2012,Z2012⟩,⟨(R Z2760 u56 56),Z7406,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u90 Z499 90),Z3842,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1433,Z5002,Z1433,Z1433⟩,⟨(R u43 Z2223 43),(R (R Z5864 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),(R (R Z7656 u88 88) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z776,Z4214,Z776,Z776⟩,⟨(R u87 Z1606 87),Z5257,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2337 45),(R Z6755 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3205⟩⟩,⟨⟨⟨Z161,Z3417,Z161,Z161⟩,⟨(R Z1064 u23 23),(R (R Z4715 u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,Z5482,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R (R Z6981 u70 70) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3671,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1281 90),Z4886,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2054,Z5766,Z2054,Z2054⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7455 u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z3874,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1455 90),Z5023,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2243 43),(R Z6062 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3079,(R Z7734 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4336,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1628 16),Z5276,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6821 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z968 87),Z4536,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u94 94),Z5306,(R (R (R Z1677 u80 80) u88 88) u94 94),(R (R (R Z1677 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2507 113),Z6869,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z187,Z3496,Z187,Z187⟩,⟨Z1107,Z4779,Z1107,Z1107⟩,⟨Z1939,Z5662,Z1939,Z1939⟩,⟨(R Z2675 u120 120),(R Z7032 u70 70),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z372,Z3739,Z372,Z372⟩,⟨Z1360,Z4935,Z1360,Z1360⟩,⟨(R Z2100 u120 120),(R (R Z5812 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2968 u26 26),(R Z7537 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z616 u80 80),Z4032,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1515 u94 94),Z5049,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2294,(R Z6569 u94 94),Z2294,Z2294⟩,⟨(R u45 Z3108 45),(R Z7781 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,Z4604,Z998,Z998⟩,⟨(R u43 Z1793 43),Z5373,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2525 49),(R Z6913 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3550,Z263,Z263⟩,⟨(R u87 Z1186 87),(R (R Z4809 u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1981,Z5695,Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R Z7144 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z463,Z3800,Z463,Z463⟩,⟨Z1411,Z4961,Z1411,Z1411⟩,⟨Z2178,(R (R Z5848 u56 56) u120 120),Z2178,Z2178⟩,⟨Z2999,(R (R Z7634 u88 88) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4102,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1584,Z5213,Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R (R Z6719 u70 70) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3176,Z7803,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3372,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨Z1858,Z5406,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6965 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3606,Z331,Z331⟩,⟨Z1215,Z4863,Z1215,Z1215⟩,⟨Z2021,(R (R Z5734 u56 56) u120 120),Z2021,Z2021⟩,⟨Z2777,Z7419,Z2777,Z2777⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3848,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1442 90),(R (R Z5008 u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2228 107),(R (R Z5870 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3053,(R Z7669 u88 88),Z3053,Z3053⟩⟩,⟨⟨(R u16 Z785 16),Z4232,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1610,Z5262,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6784 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨Z166,Z3433,Z166,Z166⟩,⟨(R u87 Z1072 87),Z4724,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1883,Z5491,Z1883,Z1883⟩,⟨Z2626,(R Z6997 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u16 Z355 16),Z3682,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u90 Z1287 90),Z4895,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2062,Z5776,Z2062,Z2062⟩,⟨(R u87 Z2829 87),(R Z7460 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨Z1459,Z5028,Z1459,Z1459⟩,⟨(R u43 Z2247 43),(R Z6098 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3087,(R Z7738 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z899,(R (R Z4355 u56 56) u120 120),Z899,Z899⟩,⟨Z1634,Z5283,Z1634,Z1634⟩,⟨Z2456,(R Z6828 u88 88),Z2456,Z2456⟩,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z920 90),Z4368,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1640,Z5291,Z1640,Z1640⟩,⟨(R Z2485 u80 80),Z6842,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z175,Z3460,Z175,Z175⟩,⟨Z1096,Z4739,Z1096,Z1096⟩,⟨Z1888,Z5502,Z1888,Z1888⟩,⟨(R Z2650 u56 56),(R (R Z7004 u70 70) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z360,Z3712,Z360,Z360⟩,⟨(R u90 Z1337 90),Z4902,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2079,Z5781,Z2079,Z2079⟩,⟨Z2893,(R (R Z7503 u88 88) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z582 16),Z3885,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1471,Z5035,Z1471,Z1471⟩,⟨(R u43 Z2252 43),(R Z6316 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3094,Z7753,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z981 87),Z4566,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,Z5321,Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6876,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3505,Z192,Z192⟩,⟨Z1112,Z4787,Z1112,Z1112⟩,⟨Z1950,Z5670,Z1950,Z1950⟩,⟨(R Z2680 u120 120),(R Z7086 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3760,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1383,Z4943,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5824 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2975,(R Z7572 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4056,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1534,Z5055,Z1534,Z1534⟩,⟨(R u45 Z2306 45),(R Z6586 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3139 109),(R Z7787 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z4634 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u107 Z1830 107),(R (R Z5378 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z6942 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3574,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1191 87),(R (R Z4845 u56 56) u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1993 u70 70),(R (R Z5702 u56 56) u120 120),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2731,(R (R Z7229 u88 88) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3816,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,Z4992,Z1420,Z1420⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨(R u107 Z3028 107),(R Z7648 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z730 16),(R (R Z4108 u56 56) u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1599,Z5247,Z1599,Z1599⟩,⟨(R u109 Z2327 109),(R Z6727 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3182,Z7851,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3380,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),Z4700,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1869,Z5446,Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R (R (R Z6973 u70 70) u88 88) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3637,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z4872 u56 56) u120 120),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2046,(R (R Z5748 u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2782 u120 120),(R Z7429 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z533,Z3861,Z533,Z533⟩,⟨Z1447,Z5014,Z1447,Z1447⟩,⟨(R u107 Z2236 107),Z6006,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3072,(R Z7683 u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u16 Z796 16),Z4246,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u87 Z1615 87),Z5268,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6800,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3276,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z927 90),Z4494,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1644 16),(R (R Z5299 u56 56) u120 120),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2492 49),(R Z6852 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3465,Z179,Z179⟩,⟨Z1100,Z4746,Z1100,Z1100⟩,⟨(R u45 Z1898 45),Z5506,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2654 u56 56),(R (R Z7008 u70 70) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z365,Z3718,Z365,Z365⟩,⟨(R u90 Z1347 90),Z4927,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2086,(R (R Z5785 u56 56) u120 120),Z2086,Z2086⟩,⟨(R u113 Z2934 113),(R Z7513 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,Z3991,Z599,Z599⟩,⟨Z1480,Z5041,Z1480,Z1480⟩,⟨(R u107 Z2272 107),(R Z6454 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3098,(R Z7774 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3314 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,(R (R Z4574 u56 56) u120 120),Z991,Z991⟩,⟨Z1778,Z5357,Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3521,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1120,(R (R Z4795 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1959,(R (R Z5683 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u49 Z2694 49),(R Z7114 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z4948 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2171,(R (R Z5833 u56 56) u120 120),Z2171,Z2171⟩,⟨Z2984,(R Z7588 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u109 Z659 109),Z4078,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,Z5198,Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R Z6596 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3147 109),(R Z7792 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z1008,Z4656,Z1008,Z1008⟩,⟨Z1841,Z5387,Z1841,Z1841⟩,⟨(R u113 Z2550 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3589,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4856,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2003,Z5712,Z2003,Z2003⟩,⟨Z2754,(R Z7399 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z496 78),Z3823,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1430,(R (R Z4998 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u43 Z2213 43),Z5861,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R (R Z7653 u88 88) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z773 u80 80),Z4194,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1603 87),(R (R Z5254 u56 56) u120 120),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2332 45),Z6742,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3189⟩⟩,⟨⟨⟨Z158,Z3388,Z158,Z158⟩,⟨(R Z1041 u88 88),(R (R Z4712 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1876,(R (R Z5460 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R (R Z6977 u70 70) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3653,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1276 u26 26),(R (R Z4879 u56 56) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,Z5763,Z2050,Z2050⟩,⟨(R Z2786 u120 120),Z7448,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3866,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1452 90),Z5018,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2240 107),(R Z6052 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3076,(R Z7704 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4300 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1621,Z5272,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6812,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z958 u23 23),Z4516,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5303 u56 56) u120 120),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u49 Z2499 49),Z6857,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z184,Z3491,Z184,Z184⟩,⟨Z1104,Z4769,Z1104,Z1104⟩,⟨(R u109 Z1925 109),Z5658,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2668,(R Z7027 u70 70),Z2668,Z2668⟩⟩,⟨⟨Z369,Z3733,Z369,Z369⟩,⟨(R (R u90 Z1355 90) u94 94),Z4932,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2096 u120 120),(R (R Z5803 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2949,(R Z7533 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z612 u80 80),Z4012,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1507,Z5046,Z1507,Z1507⟩,⟨(R u107 Z2276 107),(R Z6490 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3102,(R Z7778 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,Z4584,Z995,Z995⟩,⟨Z1782,Z5363,Z1782,Z1782⟩,⟨Z2522,(R Z6904 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z237 65),Z3545,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4805,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1969,Z5690,Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R Z7139 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3794,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,Z4957,Z1408,Z1408⟩,⟨Z2175,(R (R Z5839 u56 56) u120 120),Z2175,Z2175⟩,⟨(R u90 Z2990 90),(R Z7601 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4092,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1578,Z5207,Z1578,Z1578⟩,⟨(R u109 Z2317 109),(R Z6600 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3165,(R Z7796 u94 94),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1019,Z4676,Z1019,Z1019⟩,⟨Z1850,(R (R Z5399 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z6961 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z3601,Z328,Z328⟩,⟨(R (R u87 Z1199 87) u88 88),Z4860,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2015,(R (R Z5721 u56 56) u120 120),Z2015,Z2015⟩,⟨Z2768,Z7410,Z2768,Z2768⟩⟩,⟨⟨(R u90 Z501 90),Z3843,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1434 u26 26),Z5004,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2224 43),(R (R Z5865 u56 56) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),(R (R Z7657 u88 88) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z782 16),Z4216,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u87 Z1607 87),Z5258,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),Z6758,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨Z162,Z3418,Z162,Z162⟩,⟨(R Z1065 u23 23),(R (R Z4716 u56 56) u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,(R (R Z5484 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R Z6991 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z348,Z3675,Z348,Z348⟩,⟨(R u90 Z1283 90),(R (R Z4890 u56 56) u120 120),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2056,(R (R Z5770 u56 56) u120 120),Z2056,Z2056⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7456 u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z557 107),Z3875,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1456,Z5024,Z1456,Z1456⟩,⟨(R u43 Z2244 43),(R (R Z6066 u70 70) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3080,(R Z7735 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4340,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,Z5280,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6823 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z969 87),(R (R Z4540 u56 56) u120 120),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5307 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z6870,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z188,Z3498,Z188,Z188⟩,⟨Z1108,(R (R Z4780 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨(R Z2676 u120 120),(R Z7033 u70 70),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),Z3741,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1361,Z4936,Z1361,Z1361⟩,⟨(R Z2101 u120 120),(R (R Z5813 u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2970 u26 26),(R Z7538 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4035 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1516 u94 94),Z5050,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2297 45),(R Z6574 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 Z3115 45),(R Z7782 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3323,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R Z4608 u56 56) u120 120),Z999,Z999⟩,⟨(R u107 Z1815 107),Z5374,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z6933 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3551,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1187 87),Z4810,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1983,(R (R Z5698 u56 56) u120 120),Z1983,Z1983⟩,⟨(R u113 Z2719 113),Z7165,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z474,Z3810,Z474,Z474⟩,⟨Z1412,(R (R Z4962 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2179,(R (R Z5849 u56 56) u120 120),Z2179,Z2179⟩,⟨(R u43 Z3005 43),(R Z7642 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4104,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1585,Z5214,Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R Z6721 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3177,Z7825,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3373,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R (R Z4693 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1859,(R (R Z5408 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z6966 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3613,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1218,(R (R Z4864 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2026,Z5738,Z2026,Z2026⟩,⟨Z2778,Z7422,Z2778,Z2778⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨(R u90 Z1443 90),Z5009,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2229 107),(R (R Z5871 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3063,(R Z7678 u88 88),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z786 16),Z4236,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1611,Z5263,Z1611,Z1611⟩,⟨(R u109 Z2360 109),Z6787,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨Z167,Z3434,Z167,Z167⟩,⟨Z1076,Z4728,Z1076,Z1076⟩,⟨Z1884,(R (R Z5495 u56 56) u120 120),Z1884,Z1884⟩,⟨Z2628,(R Z6999 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z356,Z3684,Z356,Z356⟩,⟨(R u90 Z1290 90),Z4896,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2064,Z5777,Z2064,Z2064⟩,⟨(R u87 Z2831 87),Z7473,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z568,Z3881,Z568,Z568⟩,⟨Z1464,Z5030,Z1464,Z1464⟩,⟨(R u43 Z2248 43),(R Z6198 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3089,(R Z7739 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4356 u56 56) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1636,Z5284,Z1636,Z1636⟩,⟨Z2478,(R Z6830 u94 94),Z2478,Z2478⟩,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3270,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z923 90),Z4472,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u16 Z1641 16),Z5293,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2486 u80 80),(R Z6849 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z176,Z3462,Z176,Z176⟩,⟨Z1097,Z4740,Z1097,Z1097⟩,⟨Z1889,(R (R Z5503 u56 56) u120 120),Z1889,Z1889⟩,⟨(R Z2651 u56 56),(R (R Z7005 u70 70) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z361 16),Z3713,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u90 Z1341 90),Z4921,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2080,Z5782,Z2080,Z2080⟩,⟨(R u49 Z2902 49),(R Z7504 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z589,Z3976,Z589,Z589⟩,⟨Z1474,Z5037,Z1474,Z1474⟩,⟨(R u107 Z2269 107),Z6346,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3095,Z7765,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4568,Z986,Z986⟩,⟨Z1742,(R (R Z5323 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6877,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3506,Z193,Z193⟩,⟨Z1113,Z4789,Z1113,Z1113⟩,⟨Z1953,Z5671,Z1953,Z1953⟩,⟨Z2681,Z7094,Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3761,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1385,Z4944,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5828 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2976 90),(R Z7573 u88 88),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4060,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5056,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2307 45),(R Z6587 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3141 109),(R Z7789 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3331,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,(R (R Z4636 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1833,Z5379,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z6944 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3575,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1192 87),Z4849,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1994 u70 70),(R (R Z5703 u56 56) u120 120),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2734,(R Z7234 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z486 78),Z3817,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1421,Z4994,Z1421,Z1421⟩,⟨Z2205,(R (R Z5857 u56 56) u120 120),Z2205,Z2205⟩,⟨(R u107 Z3031 107),(R Z7650 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u16 Z732 16),Z4112,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u87 Z1600 87),Z5248,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2328 109),(R Z6730 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1037 u88 88),Z4704,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1870,(R (R Z5450 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R (R Z6974 u70 70) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3639,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1226 u23 23) u56 56),Z4873,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2047,(R (R Z5749 u56 56) u120 120),Z2047,Z2047⟩,⟨(R Z2783 u120 120),(R Z7430 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3862,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1449,Z5015,Z1449,Z1449⟩,⟨(R u107 Z2237 107),Z6007,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3073,(R Z7684 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z797 16),Z4248,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u87 Z1616 87),Z5269,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6801,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3277,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z4496,Z932,Z932⟩,⟨(R u16 Z1645 16),Z5300,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2494 49),(R Z6853 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z180,Z3467,Z180,Z180⟩,⟨Z1101,(R (R Z4747 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u45 Z1899 45),Z5507,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2662,(R Z7016 u70 70),Z2662,Z2662⟩⟩,⟨⟨Z366,Z3719,Z366,Z366⟩,⟨(R u90 Z1348 90),Z4928,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2088,(R (R Z5792 u56 56) u120 120),Z2088,Z2088⟩,⟨(R u113 Z2937 113),(R Z7522 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z605,Z4008,Z605,Z605⟩,⟨Z1490,Z5042,Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R (R Z6458 u88 88) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3099,(R Z7775 u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3315 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R (R Z4575 u56 56) u120 120),Z992,Z992⟩,⟨Z1779,Z5358,Z1779,Z1779⟩,⟨(R u113 Z2519 113),(R Z6895 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3524,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,Z4801,Z1128,Z1128⟩,⟨Z1962,Z5684,Z1962,Z1962⟩,⟨(R u49 Z2699 49),(R Z7116 u88 88),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3769,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z4949,Z1394,Z1394⟩,⟨Z2172,(R (R Z5834 u56 56) u120 120),Z2172,Z2172⟩,⟨(R u90 Z2985 90),(R Z7598 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 Z660 109),Z4080,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,Z5199,Z1573,Z1573⟩,⟨(R u109 Z2314 109),(R Z6597 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R Z7793 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1009,(R (R Z4660 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1843,Z5392,Z1843,Z1843⟩,⟨(R u113 Z2551 113),(R Z6955 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3591,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4857,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2006,(R (R Z5713 u56 56) u120 120),Z2006,Z2006⟩,⟨(R Z2756 u56 56),Z7401,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3825,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1431,Z4999,Z1431,Z1431⟩,⟨(R u43 Z2216 43),Z5862,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),(R (R Z7654 u88 88) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z774 u80 80),Z4196,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,Z5255,Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z6746,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3195⟩⟩,⟨⟨⟨Z159,Z3412,Z159,Z159⟩,⟨Z1042,(R (R Z4713 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1877,(R (R Z5469 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z3654,Z344,Z344⟩,⟨(R Z1278 u26 26),Z4881,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,(R (R Z5764 u56 56) u120 120),Z2051,Z2051⟩,⟨Z2787,Z7452,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),Z3868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1453 90),Z5019,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2241 107),(R (R Z6054 u70 70) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,Z7718,Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4322,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,(R (R Z5273 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6819 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z959 u23 23),Z4520,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1674 u80 80) u94 94),Z5304,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2505 49),Z6863,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3493,Z185,Z185⟩,⟨Z1105,Z4773,Z1105,Z1105⟩,⟨(R u109 Z1930 109),(R (R Z5659 u56 56) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,(R Z7029 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u16 Z370 16),Z3735,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4933 u56 56) u120 120),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2098 u120 120),(R (R Z5807 u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2958,(R Z7534 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z614 u80 80),Z4016,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1513 u94 94),(R (R Z5047 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6533 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3103,(R Z7779 u94 94),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,Z4588,Z996,Z996⟩,⟨(R u43 Z1789 43),(R (R Z5369 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R (R Z6905 u70 70) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3546,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z4806,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z1972,Z5693,Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z7140 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3795,Z455,Z455⟩,⟨Z1409,Z4958,Z1409,Z1409⟩,⟨Z2176,(R (R Z5843 u56 56) u120 120),Z2176,Z2176⟩,⟨(R u90 Z2991 90),(R Z7602 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4098,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1579,Z5210,Z1579,Z1579⟩,⟨(R u109 Z2320 109),(R Z6713 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3169,Z7798,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z4678 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1853,Z5403,Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R (R Z6962 u70 70) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3602,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1212,Z4861,Z1212,Z1212⟩,⟨Z2017,(R (R Z5728 u56 56) u120 120),Z2017,Z2017⟩,⟨Z2769,(R Z7411 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3845,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),Z5006,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2225 43),Z5867,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3047,(R (R Z7658 u88 88) u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u16 Z783 16),Z4220,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1608,Z5259,Z1608,Z1608⟩,⟨(R u109 Z2357 109),Z6779,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨Z164,Z3427,Z164,Z164⟩,⟨(R u87 Z1070 87),(R (R Z4718 u56 56) u120 120),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1881,Z5485,Z1881,Z1881⟩,⟨(R u113 Z2616 113),(R (R Z6992 u70 70) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3677,Z353,Z353⟩,⟨(R u90 Z1284 90),Z4892,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2058,Z5774,Z2058,Z2058⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7457 u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3876,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1457,(R (R Z5025 u56 56) u120 120),Z1457,Z1457⟩,⟨(R u43 Z2245 43),(R (R Z6068 u70 70) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3082,(R Z7736 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4352,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1631 16),(R (R Z5281 u56 56) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6824 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3300,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z4548,Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5308 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6871,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3500,Z189,Z189⟩,⟨Z1109,Z4781,Z1109,Z1109⟩,⟨Z1944,Z5667,Z1944,Z1944⟩,⟨(R Z2677 u120 120),(R Z7036 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨Z1362,Z4940,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5815,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2971 u26 26),(R Z7568 u88 88),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,(R (R Z4036 u56 56) u120 120),Z618,Z618⟩,⟨Z1521,(R (R Z5051 u56 56) u120 120),Z1521,Z1521⟩,⟨(R u45 Z2299 45),(R Z6576 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3121 45),(R Z7783 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,Z4616,Z1000,Z1000⟩,⟨(R u107 Z1818 107),Z5375,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R (R Z6934 u70 70) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3553,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1188 87),Z4812,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1990,Z5699,Z1990,Z1990⟩,⟨(R u113 Z2720 113),Z7172,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3811,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,Z4963,Z1413,Z1413⟩,⟨Z2201,(R (R Z5853 u56 56) u120 120),Z2201,Z2201⟩,⟨(R u43 Z3009 43),(R (R Z7643 u88 88) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R Z4105 u56 56) u120 120),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1588,(R (R Z5218 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R (R Z6722 u70 70) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3179,Z7826,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,(R (R Z4694 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1862,(R (R Z5412 u56 56) u120 120),Z1862,Z1862⟩,⟨Z2575,(R Z6967 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z333,Z3620,Z333,Z333⟩,⟨(R Z1222 u23 23),Z4865,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2032,(R (R Z5739 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2779,(R Z7424 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z519 43),Z3858,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1444,Z5011,Z1444,Z1444⟩,⟨(R u107 Z2230 107),(R Z5994 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3065,(R Z7680 u88 88),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4238 u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u87 Z1612 87),(R (R Z5264 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2361 109),Z6788,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3211⟩⟩,⟨⟨⟨Z172,Z3436,Z172,Z172⟩,⟨(R u87 Z1083 87),Z4732,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,(R (R Z5499 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2636,(R Z7000 u70 70),Z2636,Z2636⟩⟩,⟨⟨Z357,Z3707,Z357,Z357⟩,⟨Z1306,(R (R Z4898 u56 56) u120 120),Z1306,Z1306⟩,⟨Z2067,Z5778,Z2067,Z2067⟩,⟨(R u87 Z2832 87),Z7482,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u16 Z576 16),Z3882,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1466,Z5031,Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R Z6200 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3091,(R Z7740 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z905 u26 26),Z4358,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u16 Z1637 16),Z5287,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2482,Z6833,Z2482,Z2482⟩,Z3264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31262 ok31262)

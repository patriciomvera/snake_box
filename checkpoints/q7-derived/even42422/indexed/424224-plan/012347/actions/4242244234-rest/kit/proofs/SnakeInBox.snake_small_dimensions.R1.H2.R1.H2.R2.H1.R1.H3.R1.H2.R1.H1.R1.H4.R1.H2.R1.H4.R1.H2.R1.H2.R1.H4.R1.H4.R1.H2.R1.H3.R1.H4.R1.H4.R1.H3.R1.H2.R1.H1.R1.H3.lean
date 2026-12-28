import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s29299 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220433) (lf 3589) (lf 3589)) (node (lf 14642600485) (lf 27400359960) (lf 14642600485) (lf 14642600485)) (node (lf 28641168005) (lf 14523736024072) (lf 28641168005) (lf 28641168005)) (node (lf 62245541) (lf 7331016079339558) (lf 62245541) (lf 62245541))) (node (node (lf 71179) (lf 212309) (lf 71179) (lf 71179)) (node (lf 12869165) (lf 17070915889176) (lf 12869165) (lf 12869165)) (node (lf 54893259) (lf 28374507580) (lf 54893259) (lf 54893259)) (node (lf 31871310509) (lf 8598067143015472) (lf 31871310509) (lf 31871310509))) (node (node (lf 77335) (lf 51138584) (lf 77335) (lf 77335)) (node (lf 24878343847) (lf 13768878748712) (lf 24878343847) (lf 24878343847)) (node (lf 43603) (lf 7330599735944200) (lf 43603) (lf 43603)) (node (lf 32408707761) (lf 8601235755161704) (lf 32408707761) (lf 32408707761))) (node (node (lf 15691169481860) (lf 17068651507770) (lf 15691169481860) (lf 15691169481860)) (node (lf 11126791401141292) (lf 8458842287417398) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 113245) (lf 8315626333429780) (lf 113245) (lf 113245)) (lf 66451187))) (node (node (node (lf 83591) (lf 200999) (lf 83591) (lf 83591)) (node (lf 89647) (lf 12530312829976) (lf 89647) (lf 89647)) (node (lf 14114132549) (lf 14522132745252) (lf 14114132549) (lf 14114132549)) (node (lf 119401) (lf 6697148158074922) (lf 119401) (lf 119401))) (node (node (lf 105133) (lf 220075) (lf 105133) (lf 105133)) (node (lf 29655601) (lf 17338547064862) (lf 29655601) (lf 29655601)) (node (lf 6020685853485732878) (lf 5780013451320328) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195756079) (lf 8177091893829682) (lf 15195756079) (lf 15195756079))) (node (node (lf 81563) (lf 32263430168) (lf 81563) (lf 81563)) (node (lf 8668436978551958) (lf 16520084232232) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8600133718083732) (lf 7331424369671176) (lf 8600133718083732) (lf 8600133718083732)) (lf 13096848487663700)) (node (node (lf 8104935922943110) (lf 17343530989632) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25954186935) (lf 7472856570040384) (lf 25954186935) (lf 25954186935)) (node (lf 49759) (lf 6485628801799204) (lf 49759) (lf 49759)) (lf 66451189))) (node (node (node (lf 51712645) (lf 205107) (lf 51712645) (lf 51712645)) (node (lf 14910510607) (lf 17341768297496) (lf 14910510607) (lf 14910510607)) (node (lf 28104297097) (lf 14524550246442) (lf 28104297097) (lf 28104297097)) (node (lf 17073763371208) (lf 16240641865770) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 14177456166022) (lf 203119) (lf 14177456166022) (lf 14177456166022)) (node (lf 10774259677545490) (lf 7894514719031326) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 13040393801) (lf 6696318960945160) (lf 13040393801) (lf 13040393801)) (node (lf 62758575) (lf 8601366751665208) (lf 62758575) (lf 62758575))) (node (node (lf 25677344399) (lf 17343522076702) (lf 25677344399) (lf 25677344399)) (node (lf 10985779033821208) (lf 8738941534502956) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 16934037458070) (lf 7329638468569102) (lf 16934037458070) (lf 16934037458070)) (lf 65400563)) (node (node (lf 14103628297) (lf 16520374444110) (lf 14103628297) (lf 14103628297)) (node (lf 25683648159) (lf 8458843629594688) (lf 25683648159) (lf 25683648159)) (node (lf 120549) (lf 12666411184164) (lf 120549) (lf 120549)) (lf 129761))) (node (node (node (lf 43851399) (lf 198981) (lf 43851399) (lf 43851399)) (node (lf 32123999911) (lf 17068231524376) (lf 32123999911) (lf 32123999911)) (node (lf 54368971) (lf 16246162642992) (lf 54368971) (lf 54368971)) (node (lf 8812479994762410) (lf 7331017421516848) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 39660179) (lf 213369) (lf 39660179) (lf 39660179)) (node (lf 64320149) (lf 8882975679766558) (lf 64320149) (lf 64320149)) (node (lf 28105874121) (lf 6204150064894984) (lf 28105874121) (lf 28105874121)) (node (lf 12955628752379952) (lf 16799258171452) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 18979) (lf 16518892544046) (lf 18979) (lf 18979)) (node (lf 33738815155) (lf 7895341500241966) (lf 33738815155) (lf 33738815155)) (node (lf 65385161) (lf 16236883769358) (lf 65385161) (lf 65385161)) (lf 13237654558650424)) (node (node (lf 31586604683) (lf 11978407427096) (lf 31586604683) (lf 31586604683)) (node (lf 25954185905) (lf 7895482965728332) (lf 25954185905) (lf 25954185905)) (node (lf 28627557) (lf 8319476771639332) (lf 28627557) (lf 28627557)) (lf 197891)))) (node (node (node (node (lf 5639) (lf 205077) (lf 5639) (lf 5639)) (node (lf 10562741395806756) (lf 33855393816) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 8036632260609156) (lf 28355622920) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118375) (lf 14315952306214) (lf 118375) (lf 118375))) (node (node (lf 73355) (lf 210263) (lf 73355) (lf 73355)) (node (lf 15179472425) (lf 17347405463576) (lf 15179472425) (lf 15179472425)) (node (lf 31864494789) (lf 32804497468) (lf 31864494789) (lf 31864494789)) (node (lf 32408705709) (lf 8598479459878960) (lf 32408705709) (lf 32408705709))) (node (node (lf 48049811) (lf 26221245464) (lf 48049811) (lf 48049811)) (node (lf 33201943223) (lf 14044563013672) (lf 33201943223) (lf 33201943223)) (node (lf 108179) (lf 6908799584595976) (lf 108179) (lf 108179)) (lf 63283889)) (node (node (lf 5299825684777029154) (lf 14044585826368) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740697655) (lf 7261199774810170) (lf 8740697655) (lf 8740697655)) (node (lf 24422989) (lf 16237689075732) (lf 24422989) (lf 24422989)) (lf 128747))) (node (node (node (lf 99979) (lf 197931) (lf 99979) (lf 99979)) (node (lf 14911036971) (lf 15416541862936) (lf 14911036971) (lf 14911036971)) (node (lf 14114132489) (lf 14527769911332) (lf 14114132489) (lf 14114132489)) (node (lf 16267907625) (lf 8315629286219818) (lf 16267907625) (lf 16267907625))) (node (node (lf 12336655) (lf 199017) (lf 12336655) (lf 12336655)) (node (lf 32397157039) (lf 6767377853209630) (lf 32397157039) (lf 32397157039)) (node (lf 32132931215) (lf 8313288260590600) (lf 32132931215) (lf 32132931215)) (node (lf 12885122300288046) (lf 15967641958456) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 41760403) (lf 33874049048) (lf 41760403) (lf 41760403)) (node (lf 8739122713) (lf 17072526508072) (lf 8739122713) (lf 8739122713)) (node (lf 36375) (lf 8316999112361992) (lf 36375) (lf 36375)) (lf 65399539)) (node (node (lf 14103629349) (lf 15420057501768) (lf 14103629349) (lf 14103629349)) (node (lf 25954184879) (lf 8880231464079424) (lf 25954184879) (lf 25954184879)) (node (lf 12391577405141072) (lf 8315216164049956) (lf 12391577405141072) (lf 12391577405141072)) (lf 66443997))) (node (node (node (lf 43330181) (lf 207161) (lf 43330181) (lf 43330181)) (node (lf 23802500775) (lf 14181197181976) (lf 23802500775) (lf 23802500775)) (node (lf 31329723081) (lf 14527771484202) (lf 31329723081) (lf 31329723081)) (node (lf 29153899) (lf 8316591358901290) (lf 29153899) (lf 29153899))) (node (node (lf 7689) (lf 213361) (lf 7689) (lf 7689)) (node (lf 49112723) (lf 7472852006637598) (lf 49112723) (lf 49112723)) (node (lf 25469519) (lf 8314800089090056) (lf 25469519) (lf 25469519)) (node (lf 15195757137) (lf 16793084132412) (lf 15195757137) (lf 15195757137))) (node (node (lf 25543126158) (lf 27700010024) (lf 25543126158) (lf 25543126158)) (node (lf 33336423094) (lf 8881053413451820) (lf 33336423094) (lf 33336423094)) (node (lf 23374361) (lf 7330050785432590) (lf 23374361) (lf 23374361)) (lf 126707)) (node (node (lf 14107824649) (lf 16521179750484) (lf 14107824649) (lf 14107824649)) (node (lf 6768549873409182) (lf 8741143242129472) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 120551) (lf 8316178236731428) (lf 120551) (lf 120551)) (lf 127681))) (node (node (node (lf 6977933276680327) (lf 209221) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25681546895) (lf 16519547359256) (lf 25681546895) (lf 25681546895)) (node (lf 54367883) (lf 14526162962482) (lf 54367883) (lf 54367883)) (node (lf 15195216429) (lf 8597654826151984) (lf 15195216429) (lf 15195216429))) (node (node (lf 7400970914441363) (lf 219513) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32797451412) (lf 15416273426472) (lf 32797451412) (lf 32797451412)) (node (lf 32401366729) (lf 7330049980126216) (lf 32401366729) (lf 32401366729)) (node (lf 32409246385) (lf 8317830993846334) (lf 32409246385) (lf 32409246385))) (node (node (lf 84643) (lf 15419383005238) (lf 84643) (lf 84643)) (node (lf 33737762475) (lf 7894105623393334) (lf 33737762475) (lf 33737762475)) (node (lf 6237280849675981850) (lf 8388193296097294) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 33485083321)) (node (node (lf 8245948290520738) (lf 13765120637976) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 25953923248) (lf 8881882342146124) (lf 25953923248) (lf 25953923248)) (node (lf 30726757) (lf 8174478943081510) (lf 30726757) (lf 30726757)) (lf 205711)))) (node (node (node (node (lf 4650039322884967428) (lf 213279) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 45438629) (lf 13217241782296) (lf 45438629) (lf 45438629)) (node (lf 54366919) (lf 15971274248200) (lf 54366919) (lf 54366919)) (node (lf 62771943) (lf 8175853332626470) (lf 62771943) (lf 62771943))) (node (node (lf 44899979) (lf 212315) (lf 44899979) (lf 44899979)) (node (lf 12868137) (lf 12803044298782) (lf 12868137) (lf 12868137)) (node (lf 31867640517) (lf 14527778299972) (lf 31867640517) (lf 31867640517)) (node (lf 8882986311862476) (lf 8319478382252080) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 12528190825606) (lf 26894700568) (lf 12528190825606) (lf 12528190825606)) (node (lf 25683650199) (lf 16518473613352) (lf 25683650199) (lf 25683650199)) (node (lf 6128138514200037396) (lf 8386543223336968) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64875251)) (node (node (lf 24607805063) (lf 14182435036224) (lf 24607805063) (lf 24607805063)) (node (lf 8740695583) (lf 8879680902955066) (lf 8740695583) (lf 8740695583)) (node (lf 59095757) (lf 6485353923890212) (lf 59095757) (lf 59095757)) (lf 129661))) (node (node (node (lf 9703941) (lf 208171) (lf 9703941) (lf 9703941)) (node (lf 8468585999) (lf 12806265531416) (lf 8468585999) (lf 8468585999)) (node (lf 28104298181) (lf 14523475451942) (lf 28104298181) (lf 28104298181)) (node (lf 6489412817325690920) (lf 8315766725174314) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 23529856651) (lf 209257) (lf 23529856651) (lf 23529856651)) (node (lf 16518490709164) (lf 7893827524258846) (lf 16518490709164) (lf 16518490709164)) (node (lf 16383207117966) (lf 10188751906824) (lf 16383207117966) (lf 16383207117966)) (node (lf 32409243311) (lf 8177092699136056) (lf 32409243311) (lf 32409243311))) (node (node (lf 49100427) (lf 13216058474526) (lf 49100427) (lf 49100427)) (node (lf 16255315481) (lf 7893829403307052) (lf 16255315481) (lf 16255315481)) (node (lf 126681) (lf 8317823746088968) (lf 126681) (lf 126681)) (lf 65399525)) (node (node (lf 7661178377) (lf 14183643782220) (lf 7661178377) (lf 7661178377)) (node (lf 50691759) (lf 8739768852584512) (lf 50691759) (lf 50691759)) (node (lf 52837) (lf 12116655366180) (lf 52837) (lf 52837)) (lf 128703))) (node (node (node (lf 10228231) (lf 205117) (lf 10228231) (lf 10228231)) (node (lf 25682075303) (lf 17067426214936) (lf 25682075303) (lf 25682075303)) (node (lf 8177645701663940) (lf 16795916888106) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65919723) (lf 8177090820087850) (lf 65919723) (lf 65919723))) (node (node (lf 21258767) (lf 219505) (lf 21258767) (lf 21258767)) (node (lf 48588453) (lf 7895339352758302) (lf 48588453) (lf 48588453)) (node (lf 21273161) (lf 6485350165793800) (lf 21273161) (lf 21273161)) (node (lf 15195742769) (lf 16793889441852) (lf 15195742769) (lf 15195742769))) (node (node (lf 25443865) (lf 33337176104) (lf 25443865) (lf 25443865)) (node (lf 16525326907) (lf 6556823522405422) (lf 16525326907) (lf 16525326907)) (node (lf 31765065) (lf 7330463102296078) (lf 31765065) (lf 31765065)) (lf 64868023)) (node (node (lf 5372024291182269986) (lf 17072537792608) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17071677) (lf 8883529998987328) (lf 17071677) (lf 17071677)) (node (lf 124651) (lf 16239836559396) (lf 124651) (lf 124651)) (lf 66450161))) (node (node (node (lf 19157513) (lf 212301) (lf 19157513) (lf 19157513)) (node (lf 6697148857535630) (lf 15420568410136) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14651005509) (lf 16383602121778) (lf 14651005509) (lf 14651005509)) (node (lf 6561189211801688108) (lf 15966568216624) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 18977855382532) (lf 212349) (lf 18977855382532) (lf 18977855382532)) (node (lf 8470687283) (lf 13217510218792) (lf 8470687283) (lf 8470687283)) (node (lf 32405562061) (lf 12112897269768) (lf 32405562061) (lf 32405562061)) (node (lf 63299281) (lf 8390123883911230) (lf 63299281) (lf 63299281))) (node (node (lf 84517) (lf 13426116558906) (lf 84517) (lf 84517)) (node (lf 17205419660442) (lf 7261199237939254) (lf 17205419660442) (lf 17205419660442)) (node (lf 113307) (lf 6203739358644244) (lf 113307) (lf 113307)) (lf 65393369)) (node (node (lf 88621) (lf 15414394371096) (lf 88621) (lf 88621)) (node (lf 104131) (lf 8741145926484052) (lf 104131) (lf 104131)) (node (lf 30722597) (lf 6697147621204006) (lf 30722597) (lf 30722597)) (lf 218023)))) (node (node (node (node (lf 83589) (lf 204069) (lf 83589) (lf 83589)) (node (lf 31856089765) (lf 15416273426456) (lf 31856089765) (lf 31856089765)) (node (lf 54365831) (lf 14522663851022) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 8388196517322790) (lf 62770855) (lf 62770855))) (node (node (lf 88715) (lf 213345) (lf 88715) (lf 88715)) (node (lf 29647405) (lf 14589757509662) (lf 29647405) (lf 29647405)) (node (lf 8318658068976836) (lf 16386429344872) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8882779749193900) (lf 8316180115779634) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 14955017) (lf 28505319448) (lf 14955017) (lf 14955017)) (node (lf 6697699689188502) (lf 15420031537192) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 32939281045) (lf 15961199507464) (lf 32939281045) (lf 32939281045)) (lf 8813030826419378)) (node (node (lf 12530342511750) (lf 16518487007296) (lf 12530342511750) (lf 12530342511750)) (node (lf 8471207455) (lf 8741142436823098) (lf 8471207455) (lf 8471207455)) (node (lf 113365) (lf 8174203796737060) (lf 113365) (lf 113365)) (lf 13378667733375036))) (node (node (node (lf 18106885) (lf 201009) (lf 18106885) (lf 18106885)) (node (lf 6319525391) (lf 14592978742296) (lf 6319525391) (lf 6319525391)) (node (lf 28104298121) (lf 16246160021542) (lf 28104298121) (lf 28104298121)) (node (lf 33483510473) (lf 13079533877290) (lf 33483510473) (lf 33483510473))) (node (node (lf 27824823943) (lf 204141) (lf 27824823943) (lf 27824823943)) (node (lf 15450533427) (lf 7050089782607902) (lf 15450533427) (lf 15450533427)) (node (lf 10892384841) (lf 5992631513925640) (lf 10892384841) (lf 10892384841)) (node (lf 62772943) (lf 8389848200695864) (lf 62772943) (lf 62772943))) (node (node (lf 81439) (lf 14594742986782) (lf 81439) (lf 81439)) (node (lf 16255308313) (lf 7190829151060012) (lf 16255308313) (lf 16255308313)) (node (lf 108183) (lf 8600947992350728) (lf 108183) (lf 108183)) (lf 64342741)) (node (node (lf 6587435529) (lf 17344739735628) (lf 6587435529) (lf 6587435529)) (node (lf 50165431) (lf 8458431312731200) (lf 50165431) (lf 50165431)) (node (lf 58983) (lf 8174890991509540) (lf 58983) (lf 58983)) (lf 65924847))) (node (node (node (lf 39654023) (lf 209815) (lf 39654023) (lf 39654023)) (node (lf 32128197295) (lf 14182002491416) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701663880) (lf 14525357128752) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772939) (lf 8601227433662506) (lf 62772939) (lf 62772939))) (node (node (lf 41521) (lf 205173) (lf 41521) (lf 41521)) (node (lf 64317093) (lf 8459663699918878) (lf 64317093) (lf 64317093)) (node (lf 15192072777) (lf 8174200038640648) (lf 15192072777) (lf 15192072777)) (node (lf 15194169905) (lf 16248963387452) (lf 15194169905) (lf 15194169905))) (node (node (lf 33305) (lf 13217511014446) (lf 33305) (lf 33305)) (node (lf 16524801579) (lf 7472304398303278) (lf 16524801579) (lf 16524801579)) (node (lf 56994505) (lf 6697694155796494) (lf 56994505) (lf 56994505)) (lf 13237654830239832)) (node (node (lf 25144679083) (lf 17349571573872) (lf 25144679083) (lf 25144679083)) (node (lf 17070649) (lf 7895482428857416) (lf 17070649) (lf 17070649)) (node (lf 124579) (lf 8176265381054500) (lf 124579) (lf 124579)) (lf 66437825))) (node (node (node (lf 26879528068) (lf 213327) (lf 26879528068) (lf 26879528068)) (node (lf 8386960926002318) (lf 15420836846616) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 11688643994620996) (lf 16246164740152) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 32408721101) (lf 6909217270168624) (lf 32408721101) (lf 32408721101))) (node (node (lf 76421) (lf 219517) (lf 76421) (lf 76421)) (node (lf 15986880039) (lf 15417615608872) (lf 15986880039) (lf 15986880039)) (node (lf 16522794081484) (lf 8174887233413128) (lf 16522794081484) (lf 16522794081484)) (node (lf 32408720081) (lf 8389851421921360) (lf 32408720081) (lf 32408720081))) (node (node (lf 10280713976038404) (lf 14182433463354) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 16794286651) (lf 8738942876680246) (lf 16794286651) (lf 16794286651)) (node (lf 128715) (lf 11702191019028) (lf 128715) (lf 128715)) (lf 8777846451450040)) (node (node (lf 8199099941) (lf 23097004056) (lf 8199099941) (lf 8199099941)) (node (lf 5840189336398889988) (lf 28364553770) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196997) (lf 8315628749348902) (lf 61196997) (lf 61196997)) (lf 211217))))) (node (node (node (node (node (lf 5637) (lf 198933) (lf 5637) (lf 5637)) (node (lf 14645748269) (lf 28476198936) (lf 14645748269) (lf 14645748269)) (node (lf 8036632798268098) (lf 12662659117064) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342725) (lf 8175441015762982) (lf 64342725) (lf 64342725))) (node (node (lf 11279883) (lf 214357) (lf 11279883) (lf 11279883)) (node (lf 15179472429) (lf 17345794844696) (lf 15179472429) (lf 15179472429)) (node (lf 31863445189) (lf 31193878588) (lf 31863445189) (lf 31863445189)) (node (lf 32408718029) (lf 7331842055243824) (lf 32408718029) (lf 32408718029))) (node (node (lf 14430743) (lf 26218093592) (lf 14430743) (lf 14430743)) (node (lf 33200369331) (lf 15418152481832) (lf 33200369331) (lf 33200369331)) (node (lf 109267) (lf 8597237140579336) (lf 109267) (lf 109267)) (lf 63296209)) (node (node (lf 85543) (lf 17342315427898) (lf 85543) (lf 85543)) (node (lf 21732013667372) (lf 8459666921144374) (lf 21732013667372) (lf 21732013667372)) (node (lf 25475669) (lf 12664263700500) (lf 25475669) (lf 25475669)) (lf 66451179))) (node (node (node (lf 99975) (lf 202023) (lf 99975) (lf 99975)) (node (lf 6589011495) (lf 12805191785496) (lf 6589011495) (lf 6589011495)) (node (lf 10890807817) (lf 14522669618212) (lf 10890807817) (lf 10890807817)) (node (lf 16270021193) (lf 6908254392180778) (lf 16270021193) (lf 16270021193))) (node (node (lf 27425576068) (lf 221537) (lf 27425576068) (lf 27425576068)) (node (lf 5480322201191733288) (lf 7893140329486366) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 6020685853485730830) (lf 6483700898339848) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195741743) (lf 8317829383233586) (lf 15195741743) (lf 15195741743))) (node (node (lf 79507) (lf 33328787480) (lf 79507) (lf 79507)) (node (lf 8668436843023510) (lf 15421642156072) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 61017) (lf 8175849306094600) (lf 61017) (lf 61017)) (lf 13097123365570644)) (node (node (lf 6587436581) (lf 14045667956808) (lf 6587436581) (lf 6587436581)) (node (lf 25954186927) (lf 7895069038252096) (lf 25954186927) (lf 25954186927)) (node (lf 48719) (lf 11704338502692) (lf 48719) (lf 48719)) (lf 66451181))) (node (node (node (lf 76421) (lf 210231) (lf 76421) (lf 76421)) (node (lf 8468057615) (lf 13219120837656) (lf 8468057615) (lf 8468057615)) (node (lf 31329718981) (lf 28364535850) (lf 31329718981) (lf 31329718981)) (node (lf 17074703682760) (lf 16378081343530) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 14179603649670) (lf 204143) (lf 14179603649670) (lf 14179603649670)) (node (lf 49114803) (lf 8457464676646942) (lf 49114803) (lf 49114803)) (node (lf 15187877449) (lf 6907425195051016) (lf 15187877449) (lf 15187877449)) (node (lf 8460704723606702) (lf 13494536666172) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 21381065870) (lf 25812566056) (lf 21381065870) (lf 21381065870)) (node (lf 50688695) (lf 8879679023906860) (lf 50688695) (lf 50688695)) (node (lf 25473621) (lf 8314800894396430) (lf 25473621) (lf 25473621)) (lf 127735)) (node (node (lf 7663276553) (lf 17070130262094) (lf 7663276553) (lf 7663276553)) (node (lf 50163375) (lf 8740318608402496) (lf 50163375) (lf 50163375)) (node (lf 124645) (lf 6697697108586532) (lf 124645) (lf 124645)) (lf 129729))) (node (node (node (lf 52240007) (lf 200005) (lf 52240007) (lf 52240007)) (node (lf 25681548943) (lf 17343110479896) (lf 25681548943) (lf 25681548943)) (node (lf 61709003) (lf 16383601597488) (lf 61709003) (lf 61709003)) (node (lf 121453) (lf 8175442357940272) (lf 121453) (lf 121453))) (node (node (lf 47000211) (lf 214393) (lf 47000211) (lf 47000211)) (node (lf 64309909) (lf 11980286482472) (lf 64309909) (lf 64309909)) (node (lf 30253883085) (lf 6485625043702792) (lf 30253883085) (lf 30253883085)) (node (lf 32409246441) (lf 7331843934292030) (lf 32409246441) (lf 32409246441))) (node (node (lf 20003) (lf 13425310200886) (lf 20003) (lf 20003)) (node (lf 25684694683) (lf 8459665847402542) (lf 25684694683) (lf 25684694683)) (node (lf 47691) (lf 16374323247118) (lf 47691) (lf 47691)) (lf 33485089513)) (node (node (lf 25144678027) (lf 12528165338136) (lf 25144678027) (lf 25144678027)) (node (lf 50691769) (lf 8458432923343948) (lf 50691769) (lf 50691769)) (node (lf 30724709) (lf 8390120394250276) (lf 30724709) (lf 30724709)) (lf 199555)))) (node (node (node (node (lf 9735) (lf 206101) (lf 9735) (lf 9735)) (node (lf 23801976485) (lf 11980286482456) (lf 23801976485) (lf 23801976485)) (node (lf 8036632797480068) (lf 14311926571016) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29151847) (lf 15965226039334) (lf 29151847) (lf 29151847))) (node (node (lf 79499) (lf 213335) (lf 79499) (lf 79499)) (node (lf 17064495) (lf 17074673999896) (lf 17064495) (lf 17064495)) (node (lf 54893253) (lf 15971288404030) (lf 54893253) (lf 54893253)) (node (lf 34019330765) (lf 8177091625394224) (lf 34019330765) (lf 34019330765))) (node (node (lf 41758343) (lf 25812566040) (lf 41758343) (lf 41758343)) (node (lf 24878337687) (lf 14182002491432) (lf 24878337687) (lf 24878337687)) (node (lf 109141) (lf 7331012052807688) (lf 109141) (lf 109141)) (lf 8495820645179568)) (node (node (lf 5299825134215644166) (lf 14044996081728) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740697647) (lf 7472306008916026) (lf 8740697647) (lf 8740697647)) (node (lf 32815701) (lf 8319474624155668) (lf 32815701) (lf 32815701)) (lf 128699))) (node (node (node (lf 99987) (lf 199979) (lf 99987) (lf 99987)) (node (lf 8468586023) (lf 16516057685016) (lf 8468586023) (lf 8468586023)) (node (lf 5912387943877872708) (lf 15971281588260) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489413298765219912) (lf 8385998030921770) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 20725263) (lf 201065) (lf 20725263) (lf 20725263)) (node (lf 25816292524) (lf 7893277768440862) (lf 25816292524) (lf 25816292524)) (node (lf 32132404879) (lf 8594763239398408) (lf 32132404879) (lf 32132404879)) (node (lf 63299307) (lf 16242520913976) (lf 63299307) (lf 63299307))) (node (node (lf 41760395) (lf 12528863702046) (lf 41760395) (lf 41760395)) (node (lf 16257413687) (lf 17350626701352) (lf 16257413687) (lf 16257413687)) (node (lf 6165082517612825622) (lf 8387367857063944) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34021435093)) (node (node (lf 7663276583) (lf 16519569137736) (lf 7663276583) (lf 7663276583)) (node (lf 25954184863) (lf 7473131447949376) (lf 25954184863) (lf 25954184863)) (node (lf 59095761) (lf 8385584908751908) (lf 59095761) (lf 59095761)) (lf 17419646130396))) (node (node (node (lf 51718789) (lf 198973) (lf 51718789) (lf 51718789)) (node (lf 25682075307) (lf 14593515615256) (lf 25682075307) (lf 25682075307)) (node (lf 29180138121) (lf 15971283161130) (lf 29180138121) (lf 29180138121)) (node (lf 28628523) (lf 7331841249937450) (lf 28628523) (lf 28628523))) (node (node (lf 12852745) (lf 215409) (lf 12852745) (lf 12852745)) (node (lf 63796915) (lf 7895064474849310) (lf 63796915) (lf 63796915)) (node (lf 29663823) (lf 8385168833792008) (lf 29663823) (lf 29663823)) (node (lf 15195757105) (lf 14319978842172) (lf 15195757105) (lf 15195757105))) (node (node (lf 13078081645710) (lf 30107549736) (lf 13078081645710) (lf 13078081645710)) (node (lf 95803) (lf 8459665578967084) (lf 95803) (lf 95803)) (node (lf 25473609) (lf 8315213211259918) (lf 25473609) (lf 25473609)) (lf 64874167)) (node (node (lf 87595) (lf 17070935568468) (lf 87595) (lf 87595)) (node (lf 98881) (lf 8881880731533376) (lf 98881) (lf 98881)) (node (lf 124647) (lf 8386546981433380) (lf 124647) (lf 124647)) (lf 123617))) (node (node (node (lf 70153) (lf 213321) (lf 70153) (lf 70153)) (node (lf 32128196263) (lf 17069305270296) (lf 32128196263) (lf 32128196263)) (node (lf 8247326714725514) (lf 14527773581362) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16805829165) (lf 13080339183664) (lf 16805829165) (lf 16805829165))) (node (node (lf 76309) (lf 199555) (lf 76309) (lf 76309)) (node (lf 32795871380) (lf 16515789248552) (lf 32795871380) (lf 32795871380)) (node (lf 32405562063) (lf 8174474916549640) (lf 32405562063) (lf 32405562063)) (node (lf 63299305) (lf 8388199738548286) (lf 63299305) (lf 63299305))) (node (node (lf 85667) (lf 16517144830006) (lf 85667) (lf 85667)) (node (lf 13081846043802) (lf 8879268049220662) (lf 13081846043802) (lf 13081846043802)) (node (lf 113363) (lf 8600948797657102) (lf 113363) (lf 113363)) (lf 65399529)) (node (node (lf 8245123388097674) (lf 14039999593496) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 35395) (lf 8882981853782092) (lf 35395) (lf 35395)) (node (lf 28625477) (lf 6274935152992294) (lf 28625477) (lf 28625477)) (lf 207763)))) (node (node (node (node (lf 69253) (lf 198949) (lf 69253) (lf 69253)) (node (lf 31855040165) (lf 13766999693336) (lf 31855040165) (lf 31855040165)) (node (lf 60658375) (lf 16246152157192) (lf 60658375) (lf 60658375)) (node (lf 64869095) (lf 8316590822030374) (lf 64869095) (lf 64869095))) (node (node (lf 53288587) (lf 217435) (lf 53288587) (lf 53288587)) (node (lf 15179471401) (lf 13215362732062) (lf 15179471401) (lf 15179471401)) (node (lf 58038981) (lf 15971293122640) (lf 58038981) (lf 58038981)) (node (lf 8882986311862444) (lf 8389847126954032) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 14955031) (lf 27423184920) (lf 14955031) (lf 14955031)) (node (lf 33201942195) (lf 17068231524392) (lf 33201942195) (lf 33201942195)) (node (lf 6128983214411523092) (lf 8597649457442824) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 64349875)) (node (node (lf 31052357287) (lf 14594751899712) (lf 31052357287) (lf 31052357287)) (node (lf 8740691487) (lf 7895343110854714) (lf 8740691487) (lf 8740691487)) (node (lf 115421) (lf 11429460593700) (lf 115421) (lf 115421)) (lf 16809515581))) (node (node (node (lf 18092549) (lf 212269) (lf 18092549) (lf 18092549)) (node (lf 14914708015) (lf 13218583964696) (lf 14914708015) (lf 14914708015)) (node (lf 31325523653) (lf 12116932976678) (lf 31325523653) (lf 31325523653)) (node (lf 32407670473) (lf 12667216490538) (lf 32407670473) (lf 32407670473))) (node (node (lf 27824823947) (lf 199021) (lf 27824823947) (lf 27824823947)) (node (lf 32262677166) (lf 6768202486936606) (lf 32262677166) (lf 32262677166)) (node (lf 16383207115918) (lf 7328538151626760) (lf 16383207115918) (lf 16383207115918)) (node (lf 63299279) (lf 8317830188539960) (lf 63299279) (lf 63299279))) (node (node (lf 79509) (lf 13426109218846) (lf 79509) (lf 79509)) (node (lf 8739115545) (lf 8456779360922668) (lf 8739115545) (lf 8739115545)) (node (lf 111255) (lf 8388192490790920) (lf 111255) (lf 111255)) (lf 65399509)) (node (node (lf 14107824679) (lf 15420594372684) (lf 14107824679) (lf 14107824679)) (node (lf 50691743) (lf 8880506341988416) (lf 50691743) (lf 50691743)) (node (lf 54885) (lf 6697147352768548) (lf 54885) (lf 54885)) (lf 126703))) (node (node (node (lf 10231303) (lf 197951) (lf 10231303) (lf 10231303)) (node (lf 23802498703) (lf 17342305170456) (lf 23802498703) (lf 23802498703)) (node (lf 7614145052117128) (lf 14523746509872) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248651) (lf 8317828309491754) (lf 62248651) (lf 62248651))) (node (node (lf 25097) (lf 199029) (lf 25097) (lf 25097)) (node (lf 48588437) (lf 8458289310373918) (lf 48588437) (lf 48588437)) (node (lf 15192072781) (lf 11425702497288) (lf 15192072781) (lf 15192072781)) (node (lf 15195230801) (lf 15970863194172) (lf 15195230801) (lf 15195230801))) (node (node (lf 33311) (lf 33865660456) (lf 33311) (lf 33311)) (node (lf 8202774059) (lf 6767929756511278) (lf 8202774059) (lf 8202774059)) (node (lf 23368217) (lf 8315625528123406) (lf 23368217) (lf 23368217)) (lf 127609)) (node (node (lf 5372023466279846922) (lf 17072546181216) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8740696625) (lf 7262026287585352) (lf 8740696625) (lf 8740696625)) (node (lf 120515) (lf 16789594470436) (lf 120515) (lf 120515)) (lf 66450145))) (node (node (node (lf 9808654857) (lf 216397) (lf 9808654857) (lf 9808654857)) (node (lf 8386960926004390) (lf 16520084232216) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14654151237) (lf 16795918985266) (lf 14654151237) (lf 14654151237)) (node (lf 6561611424266754092) (lf 16241447172144) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 18977856170500) (lf 213919) (lf 18977856170500) (lf 18977856170500)) (node (lf 7664854567) (lf 15416541862952) (lf 7664854567) (lf 7664854567)) (node (lf 32405562057) (lf 6697143594672136) (lf 32405562057) (lf 32405562057)) (node (lf 63299249) (lf 8317831799152708) (lf 63299249) (lf 63299249))) (node (node (lf 10276865685341188) (lf 13768902611002) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17205014647962) (lf 7472305472045110) (lf 17205014647962) (lf 17205014647962)) (node (lf 108235) (lf 11289874155540) (lf 108235) (lf 108235)) (lf 65393337)) (node (node (lf 6588487205) (lf 16513910193176) (lf 6588487205) (lf 6588487205)) (node (lf 100933) (lf 8742245438120020) (lf 100933) (lf 100933)) (node (lf 26511909) (lf 6908253855309862) (lf 26511909) (lf 26511909)) (lf 220075)))) (node (node (node (node (lf 99973) (lf 207141) (lf 99973) (lf 99973)) (node (lf 62218925) (lf 16515789248536) (lf 62218925) (lf 62218925)) (node (lf 8106588688450694) (lf 14524542906382) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64868007) (lf 8319477040074790) (lf 64868007) (lf 64868007))) (node (node (lf 105099) (lf 215393) (lf 105099) (lf 105099)) (node (lf 17064489) (lf 15414394376222) (lf 17064489) (lf 17064489)) (node (lf 106063) (lf 16798746208360) (lf 106063) (lf 106063)) (node (lf 8882986310277292) (lf 16241715607602) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 23360025) (lf 30107549720) (lf 23360025) (lf 23360025)) (node (lf 8668436978558118) (lf 17069305270312) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8600134121530564) (lf 16236078462984) (lf 8600134121530564) (lf 8600134121530564)) (lf 125557)) (node (node (lf 15829952974498) (lf 16518897262656) (lf 15829952974498) (lf 15829952974498)) (node (lf 8470158879) (lf 8881879926227002) (lf 8470158879) (lf 8470158879)) (node (lf 66435789) (lf 8314941286140964) (lf 66435789) (lf 66435789)) (lf 13378667733366844))) (node (node (node (lf 70277) (lf 197939) (lf 70277) (lf 70277)) (node (lf 14910510631) (lf 15417615608856) (lf 14910510631) (lf 14910510631)) (node (lf 31325523593) (lf 16795915839526) (lf 31325523593) (lf 31325523593)) (node (lf 8742248285587656) (lf 13491852310570) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 27829018247) (lf 209261) (lf 27829018247) (lf 27829018247)) (node (lf 10770410849977362) (lf 7190827272011806) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 13040393805) (lf 6203737748031496) (lf 13040393805) (lf 13040393805)) (node (lf 62772911) (lf 8600954434801720) (lf 62772911) (lf 62772911))) (node (node (lf 16530959) (lf 15419376713758) (lf 16530959) (lf 16530959)) (node (lf 10981929802813464) (lf 7472304129867820) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 126663) (lf 5851894829828110) (lf 126663) (lf 126663)) (lf 8883537143515348)) (node (node (lf 14105727525) (lf 14596229081166) (lf 14105727525) (lf 14105727525)) (node (lf 25684696735) (lf 8739906291539008) (lf 25684696735) (lf 25684696735)) (node (lf 58987) (lf 8315628480913444) (lf 58987) (lf 58987)) (lf 33619041470))) (node (node (node (lf 43848327) (lf 213313) (lf 43848327) (lf 43848327)) (node (lf 32124526223) (lf 14594320924696) (lf 32124526223) (lf 32124526223)) (node (lf 8177645701662856) (lf 14526162438192) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772907) (lf 8315767530480688) (lf 62772907) (lf 62772907))) (node (node (lf 18702447680520) (lf 207221) (lf 18702447680520) (lf 18702447680520)) (node (lf 64317077) (lf 8741138678726686) (lf 64317077) (lf 64317077)) (node (lf 25469513) (lf 8314937528044552) (lf 25469513) (lf 25469513)) (node (lf 12955629021876304) (lf 16386402865212) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 49689) (lf 13426113413166) (lf 49689) (lf 49689)) (node (lf 8471209515) (lf 7894516866514990) (lf 8471209515) (lf 8471209515)) (node (lf 65385173) (lf 8316175283941390) (lf 65385173) (lf 65385173)) (lf 13237654830239800)) (node (node (lf 23533541003) (lf 17350645315704) (lf 23533541003) (lf 23533541003)) (node (lf 17070641) (lf 8458432386473032) (lf 17070641) (lf 17070641)) (node (lf 100003) (lf 8177090014781476) (lf 100003) (lf 100003)) (lf 65389249))) (node (node (node (lf 26879528068) (lf 215375) (lf 26879528068) (lf 26879528068)) (node (lf 8386960790473870) (lf 17344989535256) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 11688645606021706) (lf 16383603694648) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32408721069) (lf 8175854674803760) (lf 32408721069) (lf 32408721069))) (node (node (lf 55913093) (lf 211867) (lf 55913093) (lf 55913093)) (node (lf 8470160935) (lf 17066889341992) (lf 8470160935) (lf 8470160935)) (node (lf 16522794081480) (lf 8315624722817032) (lf 16522794081480) (lf 16522794081480)) (node (lf 32408720049) (lf 8390126299830352) (lf 32408720049) (lf 32408720049))) (node (node (lf 10280714512909316) (lf 14594750326842) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 16793237037) (lf 8879680366084150) (lf 16793237037) (lf 16793237037)) (node (lf 104091) (lf 12114507882516) (lf 104091) (lf 104091)) (lf 128635)) (node (node (lf 14641550885) (lf 24441802776) (lf 14641550885) (lf 14641550885)) (node (lf 5840189336935760900) (lf 14521856968712) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196965) (lf 8315766188303398) (lf 61196965) (lf 61196965)) (lf 213265))))) (node (node (node (node (node (lf 9733) (lf 199957) (lf 9733) (lf 9733)) (node (lf 14645746213) (lf 30089957400) (lf 14645746213) (lf 14645746213)) (node (lf 7473132551373956) (lf 14524541333512) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342693) (lf 8316178505166886) (lf 64342693) (lf 64342693))) (node (node (lf 11286027) (lf 217429) (lf 11286027) (lf 11286027)) (node (lf 8737021481) (lf 16522768597016) (lf 8737021481) (lf 8737021481)) (node (lf 53843653) (lf 31730751548) (lf 53843653) (lf 53843653)) (node (lf 32408717997) (lf 8176266991667248) (lf 32408717997) (lf 32408717997))) (node (node (lf 14433815) (lf 26220194840) (lf 14433815) (lf 14433815)) (node (lf 25684176551) (lf 17342305170472) (lf 25684176551) (lf 25684176551)) (node (lf 108227) (lf 12662653087752) (lf 108227) (lf 108227)) (lf 63296177)) (node (node (lf 7394316839) (lf 17343529416762) (lf 7394316839) (lf 7394316839)) (node (lf 21732014455340) (lf 8741141899952182) (lf 21732014455340) (lf 21732014455340)) (node (lf 25475661) (lf 8316176089247764) (lf 25475661) (lf 25475661)) (lf 66451131))) (node (node (node (lf 75403) (lf 204071) (lf 75403) (lf 75403)) (node (lf 8468586027) (lf 13217510218776) (lf 8468586027) (lf 8468586027)) (node (lf 14116229701) (lf 14523474927652) (lf 14116229701) (lf 14116229701)) (node (lf 16270021161) (lf 7330466860392490) (lf 16270021161) (lf 16270021161))) (node (node (lf 73231) (lf 197987) (lf 73231) (lf 73231)) (node (lf 25950510765) (lf 6415534129699870) (lf 25950510765) (lf 25950510765)) (node (lf 32132931275) (lf 9776435043336) (lf 32132931275) (lf 32132931275)) (node (lf 12885191691914286) (lf 8388198127935538) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 79499) (lf 33337176088) (lf 79499) (lf 79499)) (node (lf 94777) (lf 17070915889192) (lf 94777) (lf 94777)) (node (lf 42567) (lf 8598061774306312) (lf 42567) (lf 42567)) (lf 13097123769010260)) (node (node (lf 7661178405) (lf 14183106911304) (lf 7661178405) (lf 7661178405)) (node (lf 25954186911) (lf 8458018995867712) (lf 25954186911) (lf 25954186911)) (node (lf 48671) (lf 7330053738222628) (lf 48671) (lf 48671)) (lf 66448109))) (node (node (node (lf 84613) (lf 201017) (lf 84613) (lf 84613)) (node (lf 14914706983) (lf 13768878748696) (lf 14914706983) (lf 14914706983)) (node (lf 29178038921) (lf 14525355555882) (lf 29178038921) (lf 29178038921)) (node (lf 17074703681736) (lf 16790399776810) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 14179607584394) (lf 205711) (lf 14179607584394) (lf 14179607584394)) (node (lf 48064147) (lf 8738939655454750) (lf 48064147) (lf 48064147)) (node (lf 21274185) (lf 7329637663262728) (lf 21274185) (lf 21274185)) (node (lf 123505) (lf 15968447265852) (lf 123505) (lf 123505))) (node (node (lf 25543128214) (lf 26222821416) (lf 25543128214) (lf 25543128214)) (node (lf 65368759) (lf 7895341231806508) (lf 65368759) (lf 65368759)) (node (lf 23374409) (lf 7329775907523598) (lf 23374409) (lf 23374409)) (lf 65400551)) (node (node (lf 14107828777) (lf 17345008171086) (lf 14107828777) (lf 14107828777)) (node (lf 50163359) (lf 8881056097806400) (lf 50163359) (lf 50163359)) (node (lf 117443) (lf 7331015810904100) (lf 117443) (lf 117443)) (lf 127729))) (node (node (node (lf 43855495) (lf 204101) (lf 43855495) (lf 43855495)) (node (lf 32128196267) (lf 14595394670616) (lf 32128196267) (lf 32128196267)) (node (lf 53843595) (lf 16795918460976) (lf 53843595) (lf 53843595)) (node (lf 16806894157) (lf 8316179847344176) (lf 16806894157) (lf 16806894157))) (node (node (lf 47001235) (lf 215971) (lf 47001235) (lf 47001235)) (node (lf 24742807700) (lf 12804923349032) (lf 24742807700) (lf 24742807700)) (node (lf 32401366733) (lf 11700580406280) (lf 32401366733) (lf 32401366733)) (node (lf 63299309) (lf 8176268870715454) (lf 63299309) (lf 63299309))) (node (node (lf 22051) (lf 13770115551286) (lf 22051) (lf 22051)) (node (lf 33738815147) (lf 8741140826210350) (lf 33738815147) (lf 33738815147)) (node (lf 63069) (lf 8177087061991438) (lf 63069) (lf 63069)) (lf 65400553)) (node (node (lf 31590276779) (lf 12803044293656) (lf 31590276779) (lf 31590276779)) (node (lf 50691761) (lf 7895895282591820) (lf 50691761) (lf 50691761)) (node (lf 27576901) (lf 8601226628356132) (lf 27576901) (lf 27576901)) (lf 201607)))) (node (node (node (node (lf 9739) (lf 213273) (lf 9739) (lf 9739)) (node (lf 46488235) (lf 12530044393496) (lf 46488235) (lf 46488235)) (node (lf 101959) (lf 14527762571272) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 16240104994854) (lf 27577895) (lf 27577895))) (node (node (lf 87691) (lf 214359) (lf 87691) (lf 87691)) (node (lf 15183667759) (lf 17349552955416) (lf 15183667759) (lf 15183667759)) (node (lf 58041037) (lf 16246166313022) (lf 58041037) (lf 58041037)) (node (lf 31869737645) (lf 8317829114798128) (lf 31869737645) (lf 31869737645))) (node (node (lf 48053911) (lf 26222821400) (lf 48053911) (lf 48053911)) (node (lf 33200369319) (lf 14594320924712) (lf 33200369319) (lf 33200369319)) (node (lf 15725791765) (lf 8175436989231112) (lf 15725791765) (lf 15725791765)) (lf 124531)) (node (node (lf 5299825683971458054) (lf 14182024780864) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740697631) (lf 7894518477127738) (lf 8740697631) (lf 8740697631)) (node (lf 32815693) (lf 5992772710976548) (lf 32815693) (lf 32815693)) (lf 65922747))) (node (node (node (lf 6836920372497540) (lf 203051) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6589009423) (lf 17065815596056) (lf 6589009423) (lf 6589009423)) (node (lf 5912387943877872648) (lf 16246159497252) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489413298765219880) (lf 8597104265027626) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 20733455) (lf 202089) (lf 20733455) (lf 20733455)) (node (lf 16518490709164) (lf 6556821374921758) (lf 16518490709164) (lf 16518490709164)) (node (lf 16383207118022) (lf 5991532002289672) (lf 16383207118022) (lf 16383207118022)) (node (lf 32409245359) (lf 7331430812122168) (lf 32409245359) (lf 32409245359))) (node (node (lf 49102491) (lf 13424767036446) (lf 49102491) (lf 49102491)) (node (lf 7664849433) (lf 6556823253969964) (lf 7664849433) (lf 7664849433)) (node (lf 111315) (lf 8598474091169800) (lf 111315) (lf 111315)) (lf 64349909)) (node (node (lf 6587436553) (lf 17069324955720) (lf 6587436553) (lf 6587436553)) (node (lf 50691767) (lf 7895343916161088) (lf 50691767) (lf 50691767)) (node (lf 59093713) (lf 6274934884556836) (lf 59093713) (lf 59093713)) (lf 128759))) (node (node (node (lf 51726981) (lf 199997) (lf 51726981) (lf 51726981)) (node (lf 23802500751) (lf 15418152481816) (lf 23802500751) (lf 23802500751)) (node (lf 31327621769) (lf 16246161070122) (lf 31327621769) (lf 31327621769)) (node (lf 29152811) (lf 8176266186360874) (lf 29152811) (lf 29152811))) (node (node (lf 25103) (lf 216433) (lf 25103) (lf 25103)) (node (lf 63792787) (lf 8458014432464926) (lf 63792787) (lf 63792787)) (node (lf 13040392777) (lf 5992768952880136) (lf 13040392777) (lf 13040392777)) (node (lf 15195755089) (lf 15969252575292) (lf 15195755089) (lf 15195755089))) (node (node (lf 15897) (lf 30115938344) (lf 15897) (lf 15897)) (node (lf 8471737907) (lf 8741140557774892) (lf 8471737907) (lf 8471737907)) (node (lf 31769177) (lf 12113702576142) (lf 31769177) (lf 31769177)) (lf 126695)) (node (node (lf 7931189803) (lf 16522781974624) (lf 7931189803) (lf 7931189803)) (node (lf 8740698681) (lf 8742242753765440) (lf 8740698681) (lf 8740698681)) (node (lf 118467) (lf 14315683870756) (lf 118467) (lf 118467)) (lf 123585))) (node (node (node (lf 10760713) (lf 214345) (lf 10760713) (lf 10760713)) (node (lf 32123997839) (lf 17344184225816) (lf 32123997839) (lf 32123997839)) (node (lf 105037) (lf 15971285258290) (lf 105037) (lf 105037)) (node (lf 6561611630829422668) (lf 13492657616944) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 18969802318852) (lf 201607) (lf 18969802318852) (lf 18969802318852)) (node (lf 32797444244) (lf 17340426115112) (lf 32797444244) (lf 32797444244)) (node (lf 30253882057) (lf 8315212405953544) (lf 30253882057) (lf 30253882057)) (node (lf 32409244369) (lf 8319480261300286) (lf 32409244369) (lf 32409244369))) (node (node (lf 87715) (lf 16518894641206) (lf 87715) (lf 87715)) (node (lf 17205419664554) (lf 7050093003833398) (lf 17205419664554) (lf 17205419664554)) (node (lf 113355) (lf 8390117441460238) (lf 113355) (lf 113355)) (lf 65399481)) (node (node (lf 8245948021818506) (lf 14177439071256) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 101059) (lf 8459670142369870) (lf 101059) (lf 101059)) (node (lf 28625445) (lf 6486041387098150) (lf 28625445) (lf 28625445)) (lf 209815)))) (node (node (node (node (lf 71301) (lf 199973) (lf 71301) (lf 71301)) (node (lf 62216875) (lf 14041878648856) (lf 62216875) (lf 62216875)) (node (lf 52792967) (lf 16383591111688) (lf 52792967) (lf 52792967)) (node (lf 61198023) (lf 8177090283216934) (lf 61198023) (lf 61198023))) (node (node (lf 44906123) (lf 207763) (lf 44906123) (lf 44906123)) (node (lf 17064493) (lf 13765120643102) (lf 17064493) (lf 17064493)) (node (lf 62233285) (lf 16246171031632) (lf 62233285) (lf 62233285)) (node (lf 8460567284127916) (lf 8390122004863024) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 6564361) (lf 27431573528) (lf 6564361) (lf 6564361)) (node (lf 24608853655) (lf 17343110479912) (lf 24608853655) (lf 24608853655)) (node (lf 32940337861) (lf 13487288907784) (lf 32940337861) (lf 32940337861)) (lf 64874163)) (node (node (lf 31050256007) (lf 15418975371328) (lf 31050256007) (lf 31050256007)) (node (lf 8471211567) (lf 7895892866672698) (lf 8471211567) (lf 8471211567)) (node (lf 58043085) (lf 6696460157996068) (lf 58043085) (lf 58043085)) (lf 16807942717))) (node (node (node (lf 9710085) (lf 219437) (lf 9710085) (lf 9710085)) (node (lf 14911036943) (lf 13768341875736) (lf 14911036943) (lf 14911036943)) (node (lf 27030030985) (lf 28363487270) (lf 27030030985) (lf 27030030985)) (node (lf 33481412297) (lf 8175441552633898) (lf 33481412297) (lf 33481412297))) (node (node (lf 27829018251) (lf 200045) (lf 27829018251) (lf 27829018251)) (node (lf 32262677164) (lf 7049677465744414) (lf 32262677164) (lf 32262677164)) (node (lf 16383071587470) (lf 8313700577454088) (lf 16383071587470) (lf 16383071587470)) (node (lf 63299247) (lf 8388198933241912) (lf 63299247) (lf 63299247))) (node (node (lf 113301) (lf 13770109259806) (lf 113301) (lf 113301)) (node (lf 16257413673) (lf 8738254339730476) (lf 16257413673) (lf 16257413673)) (node (lf 108231) (lf 8599298724896776) (lf 108231) (lf 108231)) (lf 66448101)) (node (node (lf 14103629321) (lf 16520106008652) (lf 14103629321) (lf 14103629321)) (node (lf 25684700847) (lf 7473268886903872) (lf 25684700847) (lf 25684700847)) (node (lf 58981) (lf 6908253586874404) (lf 58981) (lf 58981)) (lf 126655))) (node (node (node (lf 18632199) (lf 201023) (lf 18632199) (lf 18632199)) (node (lf 32124526247) (lf 13769684058136) (lf 32124526247) (lf 32124526247)) (node (lf 8177095005538440) (lf 14524551819312) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248619) (lf 8388197054193706) (lf 62248619) (lf 62248619))) (node (node (lf 41481) (lf 200053) (lf 41481) (lf 41481)) (node (lf 64320179) (lf 8880501778585630) (lf 64320179) (lf 64320179)) (node (lf 25469517) (lf 6696456399899656) (lf 25469517) (lf 25469517)) (node (lf 15195230769) (lf 16245742149692) (lf 15195230769) (lf 15195230769))) (node (node (lf 49695) (lf 33874049064) (lf 49695) (lf 49695)) (node (lf 8202774043) (lf 6768204634420270) (lf 8202774043) (lf 8202774043)) (node (lf 31765017) (lf 8597100506931214) (lf 31765017) (lf 31765017)) (lf 16271594041)) (node (node (lf 5372024290913567754) (lf 17347424090208) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17071665) (lf 7895344989902920) (lf 17071665) (lf 17071665)) (node (lf 120483) (lf 8175853064191012) (lf 120483) (lf 120483)) (lf 66450113))) (node (node (node (lf 4758337233296296964) (lf 218445) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8385998717799566) (lf 17069842143256) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 5984586550283113540) (lf 28368205880) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6561611630827837484) (lf 16378886649904) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 76435) (lf 215421) (lf 76435) (lf 76435)) (node (lf 8470687271) (lf 17340694551592) (lf 8470687271) (lf 8470687271)) (node (lf 15421268400328) (lf 6908249828777992) (lf 15421268400328) (lf 15421268400328)) (node (lf 32409232049) (lf 8319481066606660) (lf 32409232049) (lf 32409232049))) (node (node (lf 10280714513697314) (lf 13770116599866) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8809174868251802) (lf 7894517940256822) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128723) (lf 6204151675507732) (lf 128723) (lf 128723)) (lf 65385145)) (node (node (lf 8200149547) (lf 17063668104216) (lf 8200149547) (lf 8200149547)) (node (lf 11428729413) (lf 8742247048732768) (lf 11428729413) (lf 11428729413)) (node (lf 62247653) (lf 7330466323521574) (lf 62247653) (lf 62247653)) (lf 211867)))) (node (node (node (node (lf 71303) (lf 208165) (lf 71303) (lf 71303)) (node (lf 62216869) (lf 17065547159576) (lf 62216869) (lf 62216869)) (node (lf 102985) (lf 16246153730062) (lf 102985) (lf 102985)) (node (lf 60657319) (lf 6486041923969066) (lf 60657319) (lf 60657319))) (node (node (lf 88709) (lf 217441) (lf 88709) (lf 88709)) (node (lf 15183667753) (lf 16513910198302) (lf 15183667753) (lf 15183667753)) (node (lf 14919441935) (lf 16386966215788) (lf 14919441935) (lf 14919441935)) (node (lf 122479) (lf 8175854943239218) (lf 122479) (lf 122479))) (node (node (lf 5047131659050690568) (lf 30115938328) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8668436978558102) (lf 17344184225832) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 7755433910044820) (lf 16373517940744) (lf 7755433910044820) (lf 7755433910044820)) (lf 16808995413)) (node (node (lf 15828877395078) (lf 17068653080640) (lf 15828877395078) (lf 15828877395078)) (node (lf 5730834862954798110) (lf 8883529193680954) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 113357) (lf 8385310030842916) (lf 113357) (lf 113357)) (lf 13378667731269692))) (node (node (node (lf 39129733) (lf 199987) (lf 39129733) (lf 39129733)) (node (lf 8468059663) (lf 16517131430936) (lf 8468059663) (lf 8468059663)) (node (lf 29180138181) (lf 14523476500522) (lf 29180138181) (lf 29180138181)) (node (lf 17074703682788) (lf 14316489177130) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 27829026447) (lf 197999) (lf 27829026447) (lf 27829026447)) (node (lf 10774259678340642) (lf 7261196016713758) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 15187877453) (lf 6485212726839304) (lf 15187877453) (lf 15187877453)) (node (lf 62770895) (lf 8390123078604856) (lf 62770895) (lf 62770895))) (node (node (lf 5155429569463331854) (lf 16518888349726) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 10985779033828392) (lf 7894516598079532) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 102039) (lf 5992632319232014) (lf 102039) (lf 102039)) (lf 126583)) (node (node (lf 7661177353) (lf 15420854419534) (lf 7661177353) (lf 7661177353)) (node (lf 50165423) (lf 8880643780942912) (lf 50165423) (lf 50165423)) (node (lf 6381115388755739682) (lf 8385997225615396) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 129785))) (node (node (node (lf 52236935) (lf 215361) (lf 52236935) (lf 52236935)) (node (lf 25681548967) (lf 15418957791256) (lf 25681548967) (lf 25681548967)) (node (lf 104011) (lf 14527773057072) (lf 104011) (lf 104011)) (node (lf 65918635) (lf 12668021796912) (lf 65918635) (lf 65918635))) (node (node (lf 75283) (lf 203659) (lf 75283) (lf 75283)) (node (lf 48581269) (lf 8881876168130590) (lf 48581269) (lf 48581269)) (node (lf 29663817) (lf 8385306272746504) (lf 29663817) (lf 29663817)) (node (lf 12955629021863984) (lf 16798721298492) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 25461273) (lf 14182430317614) (lf 25461273) (lf 25461273)) (node (lf 25684698795) (lf 8738941802938414) (lf 25684698795) (lf 25684698795)) (node (lf 59093705) (lf 14312731080718) (lf 59093705) (lf 59093705)) (lf 13237654830231608)) (node (node (lf 31587130027) (lf 21216902168) (lf 31587130027) (lf 31587130027)) (node (lf 17068593) (lf 8459669337063496) (lf 17068593) (lf 17068593)) (node (lf 8530729332999330) (lf 8317827504185380) (lf 8530729332999330) (lf 8530729332999330)) (lf 63292097))) (node (node (node (lf 52499078) (lf 216399) (lf 52499078) (lf 52499078)) (node (lf 90673) (lf 15421642156056) (lf 90673) (lf 90673)) (node (lf 11688645606021700) (lf 16795920558136) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 34019333837) (lf 8316592164207664) (lf 34019333837) (lf 34019333837))) (node (node (lf 109205) (lf 26213891096) (lf 109205) (lf 109205)) (node (lf 5588619561984091158) (lf 17341768297512) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16522794080456) (lf 8597099701624840) (lf 16522794080456) (lf 16522794080456)) (node (lf 63298257) (lf 8601232533936208) (lf 63298257) (lf 63298257))) (node (node (lf 60119717) (lf 15419384053818) (lf 60119717) (lf 60119717)) (node (lf 16794286637) (lf 7895342573983798) (lf 16794286637) (lf 16794286637)) (node (lf 128667) (lf 6697145205284884) (lf 128667) (lf 128667)) (lf 32831035)) (node (node (lf 14645746219) (lf 25786601496) (lf 14645746219) (lf 14645746219)) (node (lf 28642218693) (lf 14522662278152) (lf 28642218693) (lf 28642218693)) (node (lf 64346853) (lf 12666679619622) (lf 64346853) (lf 64346853)) (lf 216337))))) (node (node (node (node (node (lf 34309) (lf 202005) (lf 34309) (lf 34309)) (node (lf 10562739784406052) (lf 33317474328) (lf 10562739784406052) (lf 10562739784406052)) (node (lf 8036082504795268) (lf 12662662262792) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 60132005) (lf 8386547249868838) (lf 60132005) (lf 60132005))) (node (node (lf 19682827) (lf 218453) (lf 19682827) (lf 19682827)) (node (lf 12869161) (lf 17072526508056) (lf 12869161) (lf 12869161)) (node (lf 62233291) (lf 31999188028) (lf 62233291) (lf 62233291)) (node (lf 34020383405) (lf 8317004481071152) (lf 34020383405) (lf 34020383405))) (node (node (lf 41758355) (lf 25007256600) (lf 41758355) (lf 41758355)) (node (lf 25684176535) (lf 13769684058152) (lf 25684176535) (lf 25684176535)) (node (lf 124627) (lf 6697693350490120) (lf 124627) (lf 124627)) (lf 32407659185)) (node (node (lf 5298136284355380230) (lf 13770118172736) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 97855) (lf 8882978900992054) (lf 97855) (lf 97855)) (node (lf 32817757) (lf 13076581087252) (lf 32817757) (lf 32817757)) (lf 128755))) (node (node (node (lf 83595) (lf 208167) (lf 83595) (lf 83595)) (node (lf 6589011471) (lf 14179586563096) (lf 6589011471) (lf 6589011471)) (node (lf 14112033289) (lf 28362962980) (lf 14112033289) (lf 14112033289)) (node (lf 15194165801) (lf 8174891796815914) (lf 15194165801) (lf 15194165801))) (node (node (lf 12328459) (lf 202083) (lf 12328459) (lf 12328459)) (node (lf 32392961709) (lf 6556271619103774) (lf 32392961709) (lf 32392961709)) (node (lf 28105873039) (lf 7328125834763272) (lf 28105873039) (lf 28105873039)) (node (lf 6597218146260130862) (lf 14318368225336) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 95899) (lf 33865660440) (lf 95899) (lf 95899)) (node (lf 8739122729) (lf 16522768597032) (lf 8739122729) (lf 8739122729)) (node (lf 60999) (lf 7331836686534664) (lf 60999) (lf 60999)) (lf 33484564181)) (node (node (lf 5513169417) (lf 14595423774792) (lf 5513169417) (lf 5513169417)) (node (lf 50691771) (lf 8739493974675520) (lf 50691771) (lf 50691771)) (node (lf 115297) (lf 8174478674646052) (lf 115297) (lf 115297)) (lf 66448093))) (node (node (node (lf 100997) (lf 205113) (lf 100997) (lf 100997)) (node (lf 14910508559) (lf 14043757704216) (lf 14910508559) (lf 14910508559)) (node (lf 31325522569) (lf 14526160865322) (lf 31325522569) (lf 31325522569)) (node (lf 120427) (lf 8175853869497386) (lf 120427) (lf 120427))) (node (node (lf 14179607584390) (lf 209263) (lf 14179607584390) (lf 14179607584390)) (node (lf 63794867) (lf 8879677144858654) (lf 63794867) (lf 63794867)) (node (lf 15192072783) (lf 8174062599686152) (lf 15192072783) (lf 15192072783)) (node (lf 15195757161) (lf 16243326221372) (lf 15195757161) (lf 15195757161))) (node (node (lf 25543128206) (lf 26894700584) (lf 25543128206) (lf 25543128206)) (node (lf 65372857) (lf 7895890987624492) (lf 65372857) (lf 65372857)) (node (lf 31765077) (lf 8314938333350926) (lf 31765077) (lf 31765077)) (lf 65400503)) (node (node (lf 14105727497) (lf 15421668114516) (lf 14105727497) (lf 14105727497)) (node (lf 50159263) (lf 8459668263321664) (lf 50159263) (lf 50159263)) (node (lf 117411) (lf 8175440747327524) (lf 117411) (lf 117411)) (lf 127713))) (node (node (node (lf 52252295) (lf 206149) (lf 52252295) (lf 52252295)) (node (lf 32123999887) (lf 15420031537176) (lf 32123999887) (lf 32123999887)) (node (lf 61710027) (lf 14524552343602) (lf 61710027) (lf 61710027)) (node (lf 16806894125) (lf 8386548592046128) (lf 16806894125) (lf 16806894125))) (node (node (lf 47003283) (lf 217465) (lf 47003283) (lf 47003283)) (node (lf 32797451428) (lf 13217241782312) (lf 32797451428) (lf 32797451428)) (node (lf 30253883081) (lf 6907837511914504) (lf 30253883081) (lf 30253883081)) (node (lf 32409246417) (lf 8177093504442430) (lf 32409246417) (lf 32409246417))) (node (node (lf 26147) (lf 14182432414774) (lf 26147) (lf 26147)) (node (lf 25145726619) (lf 6768205708162102) (lf 25145726619) (lf 25145726619)) (node (lf 63051) (lf 8317824551395342) (lf 63051) (lf 63051)) (lf 65400505)) (node (node (lf 6556273527833738) (lf 13215362726936) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 50688689) (lf 8459669873934412) (lf 50688689) (lf 50688689)) (node (lf 27576869) (lf 6204154091426854) (lf 27576869) (lf 27576869)) (lf 203659)))) (node (node (node (node (lf 34323) (lf 218393) (lf 34323) (lf 34323)) (node (lf 31856089771) (lf 12804923349016) (lf 31856089771) (lf 31856089771)) (node (lf 20746823) (lf 14311929716744) (lf 20746823) (lf 20746823)) (node (lf 29150759) (lf 7331428396203046) (lf 29150759) (lf 29150759))) (node (node (lf 104075) (lf 210267) (lf 104075) (lf 104075)) (node (lf 29647407) (lf 11978407432222) (lf 29647407) (lf 29647407)) (node (lf 62235341) (lf 16383605267518) (lf 62235341) (lf 62235341)) (node (lf 34019318445) (lf 8388197859500080) (lf 34019318445) (lf 34019318445))) (node (node (lf 48049799) (lf 26886311960) (lf 48049799) (lf 48049799)) (node (lf 25683650215) (lf 15418957791272) (lf 25683650215) (lf 25683650215)) (node (lf 6128983214411523140) (lf 8316174478635016) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 30729779)) (node (node (lf 5299825684776764422) (lf 14182002492992) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740695599) (lf 8738943413551162) (lf 8740695599) (lf 8740695599)) (node (lf 59095765) (lf 6203878945082404) (lf 59095765) (lf 59095765)) (lf 65918651))) (node (node (node (lf 68101) (lf 204075) (lf 68101) (lf 68101)) (node (lf 14911036967) (lf 17340694551576) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877871624) (lf 14522670142502) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489131342348980264) (lf 8175029235770410) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 10615537167) (lf 207209) (lf 10615537167) (lf 10615537167)) (node (lf 32258743468) (lf 6767927609027614) (lf 32258743468) (lf 32258743468)) (node (lf 14321487285390) (lf 6484113215203336) (lf 14321487285390) (lf 14321487285390)) (node (lf 32409243343) (lf 8316593237949496) (lf 32409243343) (lf 32409243343))) (node (node (lf 49100435) (lf 13425303909406) (lf 49100435) (lf 49100435)) (node (lf 16255315497) (lf 6767929488075820) (lf 16255315497) (lf 16255315497)) (node (lf 111303) (lf 8177086256685064) (lf 111303) (lf 111303)) (lf 66450165)) (node (node (lf 14105727527) (lf 17344202864712) (lf 14105727527) (lf 14105727527)) (node (lf 25954180767) (lf 8458293873776704) (lf 25954180767) (lf 25954180767)) (node (lf 30256771280) (lf 6486041118662692) (lf 30256771280) (lf 30256771280)) (lf 128751))) (node (node (node (lf 69127) (lf 203069) (lf 69127) (lf 69127)) (node (lf 32124526251) (lf 16517668303896) (lf 32124526251) (lf 32124526251)) (node (lf 31329718921) (lf 16383600024618) (lf 31329718921) (lf 31329718921)) (node (lf 62773995) (lf 8317003675764778) (lf 62773995) (lf 62773995))) (node (node (lf 41487) (lf 218023) (lf 41487) (lf 41487)) (node (lf 8527424342803602) (lf 8739489411272734) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15187876425) (lf 6203875186985992) (lf 15187876425) (lf 15187876425)) (node (lf 15195755057) (lf 16244131530812) (lf 15195755057) (lf 15195755057))) (node (node (lf 17055257) (lf 32263430184) (lf 17055257) (lf 17055257)) (node (lf 8471737899) (lf 8881878047178796) (lf 8471737899) (lf 8471737899)) (node (lf 25473561) (lf 6697144399978510) (lf 25473561) (lf 25473561)) (lf 126647)) (node (node (lf 5370334616419582986) (lf 16522790363232) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8740698673) (lf 8882980243169344) (lf 8740698673) (lf 8740698673)) (node (lf 118435) (lf 15964957603876) (lf 118435) (lf 118435)) (lf 115393))) (node (node (node (lf 19149321) (lf 216393) (lf 19149321) (lf 19149321)) (node (lf 32128196239) (lf 14595931543576) (lf 32128196239) (lf 32128196239)) (node (lf 14649955909) (lf 16246163167282) (lf 14649955909) (lf 14649955909)) (node (lf 6561611630829422636) (lf 14317294483504) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 9716662359303172) (lf 211325) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 93751) (lf 12805191785512) (lf 93751) (lf 93751)) (node (lf 32401365705) (lf 6486037360566280) (lf 32401365705) (lf 32401365705)) (node (lf 32409244337) (lf 8389849006002238) (lf 32409244337) (lf 32409244337))) (node (node (lf 91811) (lf 13219146793018) (lf 91811) (lf 91811)) (node (lf 17205419664538) (lf 7190830493237302) (lf 17205419664538) (lf 17205419664538)) (node (lf 128733) (lf 5992633124538388) (lf 128733) (lf 128733)) (lf 33484559033)) (node (node (lf 8245948290253962) (lf 14589757504536) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 102083) (lf 8459670947676244) (lf 102083) (lf 102083)) (node (lf 30722629) (lf 12116923801638) (lf 30722629) (lf 30722629)) (lf 215971)))) (node (node (node (node (lf 75397) (lf 202021) (lf 75397) (lf 75397)) (node (lf 46488229) (lf 14591636559896) (lf 46488229) (lf 46488229)) (node (lf 60661447) (lf 16795907975176) (lf 60661447) (lf 60661447)) (node (lf 61197991) (lf 8317827772620838) (lf 61197991) (lf 61197991))) (node (node (lf 53302923) (lf 211297) (lf 53302923) (lf 53302923)) (node (lf 15183667757) (lf 14177439076382) (lf 15183667757) (lf 15183667757)) (node (lf 62241485) (lf 16248990390376) (lf 62241485) (lf 62241485)) (node (lf 8882986311850156) (lf 8601228238968880) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 14955029) (lf 27700010008) (lf 14955029) (lf 14955029)) (node (lf 25683644055) (lf 14045636759592) (lf 25683644055) (lf 25683644055)) (node (lf 29181184661) (lf 14311925774344) (lf 29181184661) (lf 29181184661)) (lf 65922739)) (node (node (lf 31052353159) (lf 15419385626688) (lf 31052353159) (lf 31052353159)) (node (lf 8471211551) (lf 8459667458015290) (lf 8471211551) (lf 8471211551)) (node (lf 66435797) (lf 7329778860313636) (lf 66435797) (lf 66435797)) (lf 13378667733375068))) (node (node (node (lf 18098693) (lf 198961) (lf 18098693) (lf 18098693)) (node (lf 8468059687) (lf 14180660309016) (lf 8468059687) (lf 8468059687)) (node (lf 31327621831) (lf 14527770435622) (lf 31327621831) (lf 31327621831)) (node (lf 33481411273) (lf 8316179042037802) (lf 33481411273) (lf 33481411273))) (node (node (lf 23529856647) (lf 203117) (lf 23529856647) (lf 23529856647)) (node (lf 91699) (lf 7894102402167838) (lf 91699) (lf 91699)) (node (lf 107089) (lf 5851894024521736) (lf 107089) (lf 107089)) (node (lf 32409231023) (lf 8319479455993912) (lf 32409231023) (lf 32409231023))) (node (node (lf 57750676) (lf 14182426123294) (lf 57750676) (lf 57750676)) (node (lf 16257413657) (lf 7894104281216044) (lf 16257413657) (lf 16257413657)) (node (lf 126675) (lf 8319473013542920) (lf 126675) (lf 126675)) (lf 66448085)) (node (node (lf 7663276581) (lf 17069861826636) (lf 7663276581) (lf 7663276581)) (node (lf 25684700831) (lf 7895481355115584) (lf 25684700831) (lf 25684700831)) (node (lf 54887) (lf 7330466055086116) (lf 54887) (lf 54887)) (lf 122559))) (node (node (node (lf 37556871) (lf 203071) (lf 37556871) (lf 37556871)) (node (lf 25682075279) (lf 14044563013656) (lf 25682075279) (lf 25682075279)) (node (lf 8177644761352328) (lf 28366108720) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65920747) (lf 8319477576945706) (lf 65920747) (lf 65920747))) (node (node (lf 21258761) (lf 202101) (lf 21258761) (lf 21258761)) (node (lf 47008405) (lf 7895889108576286) (lf 47008405) (lf 47008405)) (node (lf 29663821) (lf 7329775102217224) (lf 29663821) (lf 29663821)) (node (lf 15195218481) (lf 16383181627452) (lf 15195218481) (lf 15195218481))) (node (node (lf 25461279) (lf 15419380383788) (lf 25461279) (lf 25461279)) (node (lf 8202769947) (lf 7261198164197422) (lf 8202769947) (lf 8202769947)) (node (lf 59093717) (lf 12663458394126) (lf 59093717) (lf 59093717)) (lf 16271069753)) (node (node (lf 5372024291182003210) (lf 17074693664880) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8740172337) (lf 8458294947518536) (lf 8740172337) (lf 8740172337)) (node (lf 124611) (lf 7331840444631076) (lf 124611) (lf 124611)) (lf 66446017))) (node (node (node (lf 35982468) (lf 210255) (lf 35982468) (lf 35982468)) (node (lf 8386960926004366) (lf 17344721098776) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 11687544482993220) (lf 14527775154232) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 34020383467) (lf 16791205083184) (lf 34020383467) (lf 34020383467))) (node (node (lf 55913107) (lf 217469) (lf 55913107) (lf 55913107)) (node (lf 7664848407) (lf 13218583964712) (lf 7664848407) (lf 7664848407)) (node (lf 16520780028104) (lf 7330462296989704) (lf 16520780028104) (lf 16520780028104)) (node (lf 63298281) (lf 8319482677219408) (lf 63298281) (lf 63298281))) (node (node (lf 5263725831013024772) (lf 14044994508858) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740173357) (lf 8457467897872438) (lf 8740173357) (lf 8740173357)) (node (lf 108187) (lf 6485626654315540) (lf 108187) (lf 108187)) (lf 33481405113)) (node (node (lf 14642600491) (lf 17338547059736) (lf 14642600491) (lf 14642600491)) (node (lf 5840188786643076100) (lf 8882984538136672) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64344805) (lf 8174891259944998) (lf 64344805) (lf 64344805)) (lf 206089)))) (node (node (node (node (lf 75399) (lf 197927) (lf 75399) (lf 75399)) (node (lf 16241464267940) (lf 17340426115096) (lf 16241464267940) (lf 16241464267940)) (node (lf 14112034373) (lf 14522665423892) (lf 14112034373) (lf 14112034373)) (node (lf 8671741968485542) (lf 12117460672554) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 105093) (lf 218465) (lf 105093) (lf 105093)) (node (lf 29647401) (lf 17063668109342) (lf 29647401) (lf 29647401)) (node (lf 6020121941324106766) (lf 16799283079276) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195756111) (lf 8316592432643122) (lf 15195756111) (lf 15195756111))) (node (node (lf 15482395) (lf 32255041560) (lf 15482395) (lf 15482395)) (node (lf 8668024526163094) (lf 15420568410152) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8600134121530516) (lf 6909211901459464) (lf 8600134121530516) (lf 8600134121530516)) (lf 13097123769017444)) (node (node (lf 15829951136902) (lf 17343120734272) (lf 15829951136902) (lf 15829951136902)) (node (lf 11193036840655902) (lf 7261750335934528) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 129757) (lf 6204153822991396) (lf 129757) (lf 129757)) (lf 13378666925963324))) (node (node (node (lf 43324037) (lf 202035) (lf 43324037) (lf 43324037)) (node (lf 14914706987) (lf 17066889341976) (lf 14914706987) (lf 14914706987)) (node (lf 31327621829) (lf 14523744937002) (lf 31327621829) (lf 31327621829)) (node (lf 16524007557320) (lf 15965762910250) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 11978432910470) (lf 201071) (lf 11978432910470) (lf 11978432910470)) (node (lf 10774259140674578) (lf 7472302250819614) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 21274189) (lf 11288263542792) (lf 21274189) (lf 21274189)) (node (lf 62770863) (lf 8601229312710712) (lf 62770863) (lf 62770863))) (node (node (lf 25677346447) (lf 17068644167710) (lf 25677346447) (lf 25677346447)) (node (lf 10985779033828376) (lf 8457466555695148) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 126615) (lf 6485213532145678) (lf 126615) (lf 126615)) (lf 31780407)) (node (node (lf 14107824677) (lf 15420862808142) (lf 14107824677) (lf 14107824677)) (node (lf 50165407) (lf 7895893671979072) (lf 50165407) (lf 50165407)) (node (lf 118501) (lf 8597103459721252) (lf 118501) (lf 118501)) (lf 129777))) (node (node (node (lf 39657095) (lf 222127) (lf 39657095) (lf 39657095)) (node (lf 23533014671) (lf 16518473613336) (lf 23533014671) (lf 23533014671)) (node (lf 20748875) (lf 15971284734000) (lf 20748875) (lf 20748875)) (node (lf 61707947) (lf 6697698719199280) (lf 61707947) (lf 61707947))) (node (node (lf 13380115) (lf 211321) (lf 13380115) (lf 13380115)) (node (lf 64320165) (lf 8742238190362654) (lf 64320165) (lf 64320165)) (node (lf 29672017) (lf 8596412506852360) (lf 29672017) (lf 29672017)) (node (lf 12955629020815408) (lf 16386939738172) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 49729) (lf 15419380908078) (lf 49729) (lf 49729)) (node (lf 25684698779) (lf 8879679292342318) (lf 25684698779) (lf 25684698779)) (node (lf 65389273) (lf 15962004813838) (lf 65389273) (lf 65389273)) (lf 13237654827085880)) (node (node (lf 25144153739) (lf 11840967949336) (lf 25144153739) (lf 25144153739)) (node (lf 11263474171670576) (lf 8741144315871304) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 117349) (lf 8388196248887332) (lf 117349) (lf 117349)) (lf 17350657163456))) (node (node (node (lf 52499076) (lf 218447) (lf 52499076) (lf 52499076)) (node (lf 8737021485) (lf 16521157978136) (lf 8737021485) (lf 8737021485)) (node (lf 28105348805) (lf 28371355708) (lf 28105348805) (lf 28105348805)) (node (lf 34019333805) (lf 8386960908909616) (lf 34019333805) (lf 34019333805))) (node (node (lf 55913093) (lf 42749976) (lf 55913093) (lf 55913093)) (node (lf 25684176563) (lf 13219120837672) (lf 25684176563) (lf 25684176563)) (node (lf 108115) (lf 6486174799520776) (lf 108115) (lf 108115)) (node (lf 63298225) (lf 8390129521055848) (lf 63298225) (lf 63298225))) (node (node (lf 60115589) (lf 16518895689786) (lf 60115589) (lf 60115589)) (node (lf 21723960603692) (lf 8880642438765622) (lf 21723960603692) (lf 21723960603692)) (node (lf 17209452237978) (lf 7330463907602452) (lf 17209452237978) (lf 17209452237978)) (lf 129787)) (node (node (lf 8200149541) (lf 26862440472) (lf 8200149541) (lf 8200149541)) (node (lf 30789702341) (lf 14523467587592) (lf 30789702341) (lf 30789702341)) (node (lf 62245573) (lf 6697697377021990) (lf 62245573) (lf 62245573)) (lf 218385))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x693806e1f582d20cd833a02780c2653810646a953e690861e68081be38780223908fca3f051ab1779ede6598c0a69a842e15f9ec22fd88aa4059ec66859a5e3ab8bbe43d867e690861e46a58170b4849260583022df8b827b650f710b82d20b282ce6749a0212498160c08b7e2e0833616190f5605c02600a833a2e483d55a4c42e0b4869654f99d212490f60f38b8200a830154fc69e68b50f712483d119fdede10b9ec26938fde69a9ec668582d202283022fd8c026979a623ab90f619f9a2d46ada02387953e39090763f2d1d6469467f6598a1a2f79a161e68f2a39291aa3f2908a784867d43dcc026988b7e3f79a6a15f842e7b19a160b485de0cf83360308442124994e6749a2e04183fa1e68f2a43d870154fc1be15d448711b8486674511b3f49081122c24e1b74487110848a1219ead444cc0a2f150f70e790c37b99095402c2d20c04feb78481d915fc57e69a8fdf302842e2f1c2d27bb483f16c9a0115fd9ae10b82d2402857e7bc9a5d15fc42e7b19a1617a9a4268b82c6306836615f8f223ca9a6230087ca37f8d263238c9e32a9a66674847617c994e041818e4108fca41583ae1bd83a517cc4ae15845ef1ec942115fc42e7b19a160d98c1a3ab8bc67b7996615f8c6220e901639291a63f1903e10b9ec66858eae2f19ede6598366306857e318883a4058e4a46c8fd24328c5a17c85ee430884a20f9a4d212c7da0268c0e203483f7b7996620e901610b9ec668583663ab8bc638d981e605981a1f587e601b884a20f87f629591124468fea3f7912e43d9eea7bf953e69888e63348b525a48fa65a3553f45e8d8a306981e3008d2a3238c9e32a9a66674953e0638d5222f893d7bfc42e7b19a160d99649430dede65988da4309a4e1f5806e1fd50c310b9ec668585ea69090c224a9a61430cd8e424cf6e69950172858a1a6938cdb1f6809a303881115fc42e7b19a163ab8bc617a9a4215f9a027b799660b491563f2916a46a8e4a38f8a162868b7669387da0268c0e20588da68b892a6988ce633683fa36399d2699811a1ae8496790500b66b9ede659842e7b19a167b09a4e1f58bde01b8a1a7be9a5e3ab8c1a0d99efe3928f22402903e3f190c245487f631688da3628cca34b9a61402da160d98c1a0b199660c488b611080164058d8a31691563f2900a78481dd405d966685855a1e5867a78490920778fd73f590157bfc36630682c646991aa3f18fca40f908a455831219e8c5a110879636285597bec42e7bdc2d27bccbf67bbc08a0c05eeb2cc8a417b9d1d6414457f0b19ede659842e7b19a1606f8e1e179857e41d8fc643091a67b09a4e1f58bde01b8a1a39087f23a98eae20e9a5e3828c857b7c42e0b480927b79a6230083017b8d04247690797b7c09210b9ec668582d216b85c668b9a0269a8f2a0b38e1e2f483022df8b822fd9a5e3ab8e3e4698fc640f90767b799ae7b8857a1a586a6674811a0f65ee317785e20cd84a26905edf0b3836617988b6005857d7b6c33a00e83d57b5ca661905ed32ac9ecf2cc8a3d7b1c2d27b09a4e7b1802a017809265985a216f9a0269a9a2e0b381be3878a1a07890063f1907616086961a9869a6749a427b2c4960f35ec77b09a4e0b4830216e85a216f8b822ef8c026599a0269a9a2e69881be28682ce3878f2a39191a63f1907616086961a9869a6749a4212583d17b0c2d20268c0e0c05ebf45b9ebb46e902d7adcbda01a82f57acccbe04b83d97abd94e6998122696ccb60f54d372c78aae2d74d2f34b8b8234d418f0b280a611c8315062c18a00e818d473d1ce69697ae25f97b5696c9ae26597a5566c66a195866e4fd552b197867251951cf26e89a226297c5437c0a2306831542ec7d601c87f61fb90ba2108a1a65950bb69a8842696501f04b8afd3f9ce262fb8e753f8c12232a83dd322d1c647290b9294cc8a54a959e3129599216d1ce4748fe23f990de407885a29482397aad19e4375a5766b99ee11199d154fd53e11d9a662109a5554fd9d221099cd322cc8a54f8c4654e4c8b3138c5256f4c873228b7e3215ea738485657a8ca062ab8a817a7c35e0d1998d7a6c9c6230895d7a5c2420a15e9322188662a05e8f32d8d857a2ccba0f55e871b99e833c78f1a2ee5e7f095805922dcc1a0c648ab22d8a5e22a5e7b1f68a32301881579dccb232b8afd79cc246092805979bd13279ad1e64405e67479913123bc8be23b5e6323489693d6ca823d68afd43fcfe643f5e5f20888c2270895d796cf0a795c3b21b85e532088965793cf0a3d55e4b2308931791d99e677836667c5e4332d83dd1b6c3ce0f5824e32e8cbe2bf46d71b68afa1b55e3f3258cdd78ecc163268d4d78dc20e094829578ccd7235d818578bc4da0d05e2b2fb8c75789c25a0a25e232aa86623ae5e1f3668d9276c5e1b78682be0a995b5786d58a0aa9791785c2420a25e13659822e6855e0f6999a6236599ed782cb0a2d089aa2a78b51045c1160478afd11fc2ca11f869e0e85e070b082ed) (ReplayFast.packedGroup 6 0x1809a560b7981a7e19f8200f80ce03280c2167994e2e18ba238a9a2e7d58a827d99026475905257599d212e9f7a6908eee7cf9f757e1d9ee1159f461809a560b7802266282c22e48c3230b9f566999a5e7de8d9e2f399d20ba9a2e7dd902669091d6134905265395d704195d57e0c45618082de0cf5e2f68b802266283e618082de7d99026475905257581066539e2e1349f7f6999a4211fcc9a11f5f7b69799ee1158602695802266284c212e9a666908d9e68b83fe7dddf661e79f7340a9ede1515f471809a560b7803a01281021678b9668b83427d990264759052575811a67455d7008998a0ff82c20e99f4a326869e5759a65695c2de1109a567c1c03a01283422e5859d695c4420b79a560d0803e030859e6538ba21139f45695c4422e48c320f79a6611499d1115d9ee0b799ae7c184421169a5611784566539a66690812232d86ba0f75f0767b9f06475902668b9f67008998a0ff9f6216a9a69248cbfa008998a017807201a9a4e65987da28c89217d8c2c22f882e97c1d9ae67b82de008998a0b085a616a996668b9a6a0ff9f667c199d27d8869e6908f6e6998c1e3269f217c1c02266282c267b9a2e0ff806a0b9902e46e916e2f89f7232d8caa7c19f6d7dcda2e008998a0b099ee0ff806a0b9902e46e909e45b8be204683da0f7842a6988f2a7db84ca690879e1c25f6f6989a667839f6b3248cdd7d9c02266282c267b83fe659806a0b9902e46e909e66b86967d89f5e6745f63414903e0e8839e2db80120c55f5f1a586ba690879e1bf5f5b1a5802266282c243d99d21ae9a4268b879e3ca87017d5c02266283e20f983da6745f5340b9f4f46e909e1bf5f4b0b083e60e75f470f799d17d0cd8a3485f3f3628c797cecab22a05f373b79a157ccde9231f4ec730b82d6008998a0b0981a0bd8bbe2f68be22f99a6269a9a4e38987da2ee8cf631e8c7e3b19e9218a80ca0cf5f2f0b08bce0bd5f2b033833d7c9c09679e515b46e9159098cc9e349425f098825e0165f230b2903e41483167c7c0120e95f1b0a686757c5d0926905f1369984de6535f0f41691aa0635f0b3269a657c1cf2a6985f031a586fe68b5eff09786dd469c4423f580a669091a60c55ef33899a697bbcc02349581f46e909d576cb3e3d551b70b184420c4831617d80a669084c665351a730784ca6994fd711082c617a83120c38c1e0299a66133994d3f1ccba2bf4fc3066994d33aca162869a4e2f4c7da248c92a20549071f58bde28687f5077c9222418afd008c2d207783e27bb81de00899ee3009a621019a2d077c08a077483f4759075077c83e69a81de6858bd23878ce92f4c1de6858bd233ac5a26804bd33f0883e69a9a2e6988f2a2f495da659802267b82ce15b81be33a8fc641d85821a69a423f58bf63039a5e6938daa1f59ef24244fd768b95da65981be0b3856e33a8fc641d85821a999d20b484220c04e4739181e23f591b533ac83e69a9a2e3f09a623ca8bd2576996645991a63918a162869a4e1f68c0e20588da33a4fc357699660779a1668b883e69a82d2300830210985a2674981e68082ca1a98e1e06f85823f0907e46e90597bccc923058cde2de91664759149576c1de16e9a15575c4d669051af4148fc645cd0961bf500f30b833e31e80ca0338ee23b28a813f4c7da2054ceb1f6883e69a9a2e6988f2a2f4802267b82d26068ce633a8c8e3628daa7839a5e3088bba31e8e823f3cf0e38c4faf46291b1077c02267b9a2e1eb883e69a808a3eb842210e99d26079a620b28f2a077996616b9a021a98fc24308701077c02267b9a2e1eb808a3eb843a20f9a6a6988f2a0be8bd210899d232581de2858a1a69387da20588da3398e4b45c8fd24288709077c02267b9a2e1eb808a3eb843a20f9a6a6988f2a0be8bd210899d232582ca60795d60e2835669799ae5768cde459916e3f18fce414900e46b83a63928006006867207755db30b883e69a9a2e6988f2a2f48c960b280220b48d8a7838c7a3a98e4a4698fc64148fc20e9869e0419a4265384d67ba55d720f9a6a68b9a623ca8bd2325802267b91123628daa7839a5e3088c7a3a98e4a46b8fce4278709444ccde1519ede45a4faf00899ee68b87ae20f9a6a0b483022fd8c026979a6236a838a3ca95d65738fae576483f20f84224445eeb03083397b7d1da41c5edb699994e0489e417b1c3320cd803a2e483dd7abcc2e697483f30282d27bb981e67482ca00899ee68b883e3f0905216f8fc668590961eb86fd20fd9d21a9883d607d9d200899ee695844e60780c2653581f674802267b82d21109a56114833a30c9a653f6cfda45d5693475903d54fcc223b58c7946acfce41150f732583a1405cd223f2cca23298afd3f0c3e23f0432f2ee805a0cb8bba0168ea208786413f0c3a2325843a698467f410857f4769055008c42e15f867e69084a20b480227bb467f15f90f65a4867d008dede6598c0a69a842e15f9ec22fd88aa4059ec66859a5e3ab8bbe2df981667490f6)) (q (ReplayFast.packedGroup 6 0xba8bda10d9a613b1c44e68580226629a2e46b99ae3fa841a67483e20b782c20df9a5e30b9f96690879a1a7839e416905246e91d640b90963b1870201c84366939a621f68bf23ca9ef22ee51af10699d20f8844e6858022662834a7e191ae65387c302984720b09f9e0c58b622db82ea1f09f217e7c2c240f904247591da40990560ba8b667c85f87008998a0d283e20b09a4217a9a2e7e191d64099f5f0ba9f620b98bda69a892269851af12b87ca424844e6858022662834a10699d20f88c9a11d9e32475902646b944a1ec9a2d46bc44e008998a0b09e120ba85b67d750a302f8a81427d18a4284feb0f8844e685802266284366989a2e46b99ae0d28fea177909d7c8c10611c83a5427c02266282c22f6844e68582ea40b91ba427902a476908a1ec867678485b669a8f2a1c24feb0f8841a67491ae66b84363fa9a6178cc4767c84feb008998a0b0844e6858bda0d282ea40c918a4048c8e2e882de78c869616781ba0718fe97c8cc1e7c85f9b3078d493fac022662996601a8fe978cc02266282c26859a2e2f6834a0ba9026475903e414846e69083a27dd84766998de61f2856511bc5ea11b51af1139a16008998a68b84366988bda3238b9210699d20f882c278c82f60019f96690879a1a791ae0ea5f970b784a2187833578cda2e32383e2008998a0b09026475905278c83aa1a59f9178cd026475905268b8b920f882de040810665380c212983421879a4211f9e326995f93323802266282c20ea83a61a78442690861e7cf4ec70f8844e685802266282c20bd82e62f3834a6978ec666b5f8f2c78a3d115c022662849212599ae690834a3f5444f11585861135f7b0489f797e2d1d640982f17e1d03e414846d7dac02266283f20b0847e0e79a6604184b66535f5b2db831d42ec2761ce444f008998a1139a6242e90cf1029a2d42ec44e698802266285aa69a8be211586960b09a2e3ca9f5a0089f6a66247c37b99025113c456113824e1f0444f115844e008998a0b08ca21b48f0a1b09a2e6749a4216985aa0fc996669a806a2f882f64099036475912a41490ce11f9a663748436008998a69a8be23498d2e2ff8bea2369a4e42e9a5d1f0d81a7d587c17e0d12a4335f7b12683d51f0c44e10d87c17d7cbe269a47c30b787c232a9f5e04683d57d7ccaa113802266282c21108492127849a66b9a666538c1e0298dfe34a8bbe2ff8bea6939a5e01c83520bc83167cbd69240947c3008998a67487c278bc3f268b47c37d7805e00999d2115869611382de1b887c278b9f2e40991d6414855a7ddc02266282c211084b27c283a17cbc02266282c27cb9a5e2fa8d2a2e48c7a3b79a6a2f882f578bc02266282c237d8dd26979a667cb8c9a40991d641483a2110847678b5f5f051810267484561a5844e008998a0b09a2e0fc9f5e34b8df63749a5e6998c9a0ea905a46e902e7cb9f6b01a85a66595f2f0089f2e6625f670b082f57d7c1466068b3e0455f5b0bd902e46e909e1c15f57243892e2bf5f170d499ad78bc33266b48172428afd17fc022662840a17f445711382de008998a68b8456180c3f210299d217fda620468caa3904457008998a16a9a6a2f885a6659806a68b844e0b782c20bd9026475903e4148456205859e17785fe1809a4266b846e674841a0468e420f3848632d849a699994e3078ceb029831d11bc46e1a783a20e78b6e004831d205c02266282c22f8806a0bd903246290120b781ba07381e2015802e012981a2858a1a693881633a99d1205c41a3909eb22e08cba20595d72498afd33aca1a693802266282c22f8806a0bd902e46e909e45b8cea2fc8bfe6979a623ca8706386869e7c54ceb2869a4e285805600b80226628be22058cea2369a623ca8ce73258ce546ccc262ee4e4310683d9386cd8e7da445711385a66599a2e16a9a6a1158ea616387ce1a444573868ba22e1802266282c22f8806a0bd903246291b238f8e423c88f2a2869a626938dfe24a8d21113c2de008998a0b0981a67b844e0d1837666b9a5e1808c2e0cf803a00f80ce032845616785a616a8b862e88e2a6599a6a7d58a8201a8be20bd8eee40d8c8244a883a7a490ce693900f1f58a1a1fc445767b8022662844e0d199ae18082de0dd9a5e30b833e030994e011833611082c21a5859616985aa6599a2e69a806a2f884560ff99d20bd83ca409902e2ee91d646e8bea414909e7d69a61115c2c20f981060e7905a46e902e0bd444f67b845657586967d9844240399d21139e2e008998a30c8c2e6999a5e2f39f5d403d9ee11595d67d9844218082de008998a60684c212e9a666909a2e0ff9f763629e0e3679a5e2fa900d7d9c6020b7844e0cc5f5f008998a0b083e61148c9a7d183a1113c696008998a030994e68b9f66409902e47591ba414909e7d799d211381067d25f5f008998a0ff9f5d7d1d05a46e902e0ba55d711586020b795d67d18b960cd5f470b78602167803e0cc5f3f0b78b922e8834200f859d575d9ee1159f46) (ReplayFast.packedGroup 6 0x1139a1601799ee0db8dd21809026475903e11899ae119846e690873e67484c6469994d1cfc46e690846611899ae374860240991d61139a16008998a01799ee0db9f861f09f1111bc466110846266b8dd21809026475905240f844e6858022662805e67b836e0b085ea3f583120c399d22db9f1d119c022113846266b8dd21809026475905240f9a1666282c211999d21cf9a4211b9a2d1cfc46266b8dd21809026475844e6858022662805e67b836e11999d27e19091121c0860164467119994e11899ae1218dd21809026475917a01799ee0b781223f883de7909e0e3239a661179f99119c46266b8486374860240991d640f844e6858022662805e67b836e0b782c211687c202999d20c58c1e699811a79044631218dd2180902647590520b7802266282c21189a42187873e7cf85ee11983de65399d246b9a6630c83351cfc4626908dd218090264759052008998a0b084ba13584d27df99d1119c0c20cc4463374873e68b846267484661778dd2180902647590523fa4dd301799ee008998a1e9c3fe68b473f01799ee12184661779a561139a161e98022662836e180902640a91d6476905241c85461cf99d23b1994e1368dd13b1c05e06699ed1cfc48601782de13095ca78344671139a1601799ee1e98486008998a0db82de0b0873e1108ec667484c25729a627838bda100854611982e9572ccaa046842a0f64ec71cf805e67b802266283e61809026475905237484da3f04dd367b802266283e6699847e68b473f01799ee11899d2112844e68587a6008998a0f9836e180902a476908a19d902647590a60a6873d118c44e685805e67b87a6118811a121844e6858022662805e67b836e0b783ce79083de0f88caa7839f7218044677b79029118c48601799ee0b784661189ed9121c44e6858022662805e67b86961219a421e99a2e0ff9f52180c44e6858022662805e67b836e7bc44871a5844e6858022662805e67b836e0b086ba67483e67bc902647590523db9a661148c9a0e8410304a8afd017c2de121805e1809a2d017c05e0b78ec612185fe674810268b45ff0469ec9040d5ca7bc90264759052017810217cc4b27c285f1040c10269895ca7bc902647585fe3749a663269e327d799ad374c05e3b18dd259745ff0409a6257284867bc902647590520178ec60b7802266282c265381061f099ae1879f9246b9a6630c8dd20d08d8600f80ce167895e2e1890e34a45ef0b79f05040d5ca7bc9026475905201782de008998a0b08c9617c85ee00e810204485fe0e945f3008998a0b0844212b83a6041994d17bc44e3b185ee57281460219e124fc45ef32580226628bda5729ef240b91ba45b902647590520178ec60b088da3388d8a1f285f265381060e984421584487572805e3b1844e008998a0b086961ae99d268b83f27bc902640b91d646e905245b9f761219a622f68c960ea8102041994e17b88da3388d8a597c7ca158448701786ba67480226629a2e0fc869611395ca7bc902647590527dd86be1b08ec60b0981a7d584860e7810204185ee65355cb017844e6858022662834a0df99ae7e59a5d121d81a01786c21af9f561ae99d23b1844e0b78442121803a04485ff653848211c9a6666b8c321878341121c442008998a68b83f217b848665345ef6858146009808605f874a78485ed121c482424405f12185fe008998a606824e68b840a0fc9a6267486d27d585fe3b1844e68582de008998a0b0811a68b8146102805e0239a626938caa2f983d6124845666b903e0d29f8942ec79642e55c711084927da99d117fc48616185fd42ad81e40b45ff17f8796121869642a9a2e7d49ef142ac6961139a160b78022662834a0df99ae6978c2e0cd849267490aa41491d642587967c045ff6908ec61139a1617f9a2e1e6965e573865a50850ab1139a160b7802266282c20d2837e66b9a5e30b9eae0cd994e11081060e745ff16184876908ec61139a160b7802266282c2121834a0df9f9e66b9a5e6749eae653847a0419a2e1e686021a7941e0e7865a41591da42a90b9121da423b182de12199d268b86021a795c9121c2de690848617f9a2d121cec61139a160b78486115903e47590267bc448757183ce0f4848600e8b920ce99ad7e7cec61139a160b78022662834a0df99ae6978c2e7e7460300886026625fa737d8bea30b8c797e8ce863bc5f9f12483ce00e83397e5c2de1878c2e12883357e1cc9a78c4feb0b7802266282c23fa833600f80c22e58c32167994e69986960418c9a12083ad7dfda6665391af326848204183a53b1d1ae66b8ec6129841a67483e268b9f5f0308feb3fa9ef240991d641482de0ce833230c861e7df5eaf1298c2e7ba4feb1139a160b78022662837e7ab83393b1d1ae66b841a674994e3b1847a1209f5e6904ec710699d204191ae66b83e2008998a0b09a2e3b18fea7bc902647590520e98c9a7d7da6630c9f957bcc02266282c27d74feb0f8802266282c2690869e0e7905a46e902e))) (q (q (ReplayFast.packedGroup 6 0xa2485f32a83d51f0ceda1f447a720888b11dbd1e6478473f217910247990d5180d1ca44145f31db821a789446f44091e6406446779991e10ebd13e45091d10bbc0720bb430f2ac8b3228e42f72ca87fa28e405f04684c2696401f30e8c362a0400f0b58c3a7ca400b008998a00799ee1e983ae00799ee110805e680802266282c20c399ae0029a5e0dd9ef240991d6414907600385820069f4a11b400f00799ee008998a0029a5e0dd9ef240991d645e90520c399ae0eb84420b08b762dc83a267484c26998d9e352400b008998a0b085f20028bbe2fc82f601c9a4d002c5f21199a160eb8602659800e0179a02008998a0b087c2160800a0bd8be21cf47c30179a02387873f1709a69003c01e67b800e6909a2e1e783ae7d3907d180c01e67b85f27bc853e0c399ae1199a1630b83ae110805e680802266282c201a81be7ad82f66988b622d98b6a2f8858269a90823b7918a31e91863718d4a69945f30039a4200799ee68b879e0eb9f5111bd9d212f8fc1119c00e690801e67b9a2e1e783ae110805e680802266285e20db9ef2409902a47591da429908a7c687390c3c01e67b802266283460179a020039a4217d83ae11082c27bc9026475903e41d830e0058575118c83e40944572fa8c79113cbf27a48c810ebc00e690805e17c9a01007c00e690805e68085f20179a021159a6a38780226628be20039a4211082c26068462674844e66b82d612a84a61199a6665381060eb905a46e902e41f914e15e858217785e2002801e68582f62de83f63048c16698833e6979fa603380ca3b48eee2a0444f11899d20179a021159a6a3878022662800e69084420b085f615e9082462904a417846e65384b66998c9a307844d11bc1060299f5a0eb44630179a021159a6a3878022662800e69084420b0849a124849e65399ae69985f60298c1e15e9ee20c74457008998a11b84562ef8be62f68bce6939a626978df6118841e32a892a34a446311b84560039a420179a02008998a67486b61cf994e12999ae18085f641691ba11846030039a420179a021ad844218044632da82c2118473f003873e008998a11b84562f39a5e2f69a6205284f63b59fa51cfc46e1158b620039a42110805e680802266282c212784aa12d99d266b994e1ad85f602981060c7867e0eb446f0039a42110805e680802266282c22db846666b85f611b9a6612784b6674994e1ad80a60c790424769056180df6a68b446f0179a020039a4217c8442008998a0b0846666b8b6e0179a020039a4217d8c9a674849a65380a60c79042476907a2dd8579119c49212a9f0a67444570039a42110805e680802266282c2115846617d85e266b9a1612484aa12999d2699994e1ad8c160419a5e0eb8ede4169fa646e9a6240b83f61804467304800e69084420179a02008998a0b08466699849e12a84b667499ae65386b630680a60419a5e0eb8bee377905a46e90460c3834a7cd8c79119cb720039a42110805e680802266282c230799ae12484a6674994e1ad81060eb905a46e846341f8579115c466698800e69084420179a02008998a11591da40a905641e8462674846e17cc69a68b446f008998a433805e680800e690849266b85f6008998a0b0857600282f5118c2c21ad83f643d445741084566978ed63828bee1199a620039a42110805e680802266282c231e8c2e66b85f60c78002029994e12699d20fd846268b44574108466698802266284566859a2e11b806a1709965115c00e69084420179a02008998a0b084560df99d21ad83f67d190f5119c9221199a5e11b9a2d0bcc2c20bc446f0039a420179a02008998a0b084620fc99d2126849265399ae02985f60d488b67cb82f1119c9220039a42110805e680802266282c237d9a2e1a684620fc99d2126849265399ae02985f60c7904646e90ae0f890ba15a44630179a02008998a0039a421a684420b082f640991d640f90520e895c667499ae12685f633a994d113c31e00483ad003c022662844e6749e2e003444f1138022662849612e99ee0d199ad003c44e008998a0b0800e46e905a17c99ee0d199ae13584d27df400f113805e680802266282c240b914e118846612884b266b9a660d28c9a3079a160039a6a180846e698400f0b08e1e00382f5180c02266282c21cf4467118907e40b844e008998a0b099ee0db834668599ae13584d2699994e46b906242c91761199a627db860269a873f1709eb665946033ca9a2d119c05e680802266282c21809a6a38782f60028465180c02266282c211bc9220bd446341f805e680802266282c22da846265981be119c5821a99a2d118c0226628be269a8bda6988be6693809624a9e79113c02266282c211399ae12884ba13584d267b99d2699994e0f991ae41691ba40b9ef1113da2e11399d2008998a0fc844e67480226629ef21f0902665391d61379f86699400f0038b79113c05e6808022662849613299ee6998c1e46d903e47590261e99ef1017c02266282c2) (ReplayFast.packedGroup 6 0x3c289217f4cc9e2ee5fcf09385867f2cf161b75fc719c8c4a3b05fc30f286e17efcb3a2bf5fbb009833d7eddf66434d0d240e4d7b35e8d722ee5fb32ff880d095c25605982857ebd1de3cb5fab2879eb623e48ef2c488ee7ad8a1d7e7cefa4475f9b0238a397e5cf163dd5f932088959436d12a43688557e3c8be4475f8b02388097e1c08e7dfcc062045f7b2c18a8626687ea7ac5f770a58163058816e01659af2cf99ae4225f7379c826d792c9ca7925f6f3038fd17dacad609b5f5f1728fe61765f5b79c9f532ce826d420d08244e5f4f0238fd17d2c82227c5f0334e8f75206c81a7c0473f1fa8b121cf8a217d1d02e2895f3707e8a397cac08e20350bf42f8f2d7c8c1727a55f1f04481457c6c21a7a55f1302b9e952b3c8f62b38f2d7c2c5c209b5f073a7878a3dd5f0303588ad03fc0ae03c40bf02f80fd574ce365745ef33a5858e38c5eeb04581457b8c6d22bf5edf3c58afd162cb9639d42130848589255de7625588d57b6cbfa3495ed32318afd7b1ca7a2574aa70878aa579bde6e2875eb743991097acca2279a91322d050ff43f91a17abc1fa39d5e9f08380597a2ccca36e5e432999e95788cc423bc458b16281d1573cc06203552b230895947dcabe479cb262d751db2f39e05475cb0638e8b4279b8a25472c20e07451c7290884a176519f2fc880d215c8563ac4db73328db5293ce3a66248572938855463c58618c518b025880d45ec0ba2a04aa70848059216caa621646db0b686d945ac9d257342ef2f982ed458c2da7b14e1b2f08e1917fc41a17f4e430b68e41450c2c67c850f719a9529437c35a7a74b530da90dd1fbc2ca43d457b0b09eb50b3c2ce15e45830b3858115dc2ce15d43170b183150c7c2c60c743130b183110e9c2ca0e9439f0b2839d0eac2ca0ea43a30b283a11f5c7d61fb47f31f587f11fdc7d61fd42eb0b082e924fcb4624f4a272808a25287ca022874b432d08b5109ecb4a09e49472d18945250cb4625042e70b082e53ffd1423ff50c747690c5426d1da426502b4769029452d1da45a50e746790e53fed19e3fe512b47291c5445d1e644550e347990e1419d1e6419511f47d911d42cd0b2463512742c9161434d0b24344fef44a8fed423d18a423501346290112ded1d62de512347591792ded14a2de4ad34498ad1447d11e2b451174488ad1295d1162954b2b306831b0b183192a5cb422a54a372ac8b2a28d598b39f9e210c3ca060c3490701b890546bc2ca46b58170b69f795a1c2d67ba405f0b6805d5a0c2da7a2567f0b69e41201c7da20148131f6881138cca0e38c41d328481d10cfc2d60cf43430b583410f3c2da0f3433b0b583390cdc2d60cd43330b58331290ca062904a3b2818a39235c7e2235480b1f68809203c7da20348371f788350f7c2da0f743d30b683d10f6c2da0f643d70b683d53f3c022662459f0b7859d2c8caba2c84e933a48fcd572c2da572567b0b59ead59dc2da7ac44171059815508d67a3e5942159ccb262ae89e62d754233e3968241f967e312942219c856a036853e59c80fa32199f159ccaaa2c98aba59d91c647291962c88b5e59c896e3708cca5a156773b096765a1cf825a15ecf02b80ee00a81817b2cac231c8ef17a4c24208687820a54a3f2ad8b3228181fa28f5e7b2b7826d799c20e7a54a3f3998a3d784c25a1dd828d59dce3a59d8a067845e4701d80ed78ccbee39d9e2f2e58c79784cb3238d81fa28f567b50882b659e514f2cc8a0607e914d783c8222a05a6b21d8a81699d1f243ad14243a50bf42f91f1696cbf631f4b232c889da2d75a571978e7e3ae5a4f2c889c624c4c8b32287bd3c0cf063c08bb9680cae266bcafa3d550db47290d9659ca122a0594f1978e7e3af4a232808a21607cdc247191ca465581b0b485cd0c0c5ce0c085d1574ca020758a250c0c0920c055cf2088d65443c9ba74550bf450910d400d0be40050ef47d90ed217c2da2174a372818a350bdca060bd519b4679199571c34e67753f36799be20d39b65478dbee0e49e4518dc63647850b71db90b540bd1063ae448707a848507fc1fe40b51bb096829546dcb2e3d551a735a8fbd18dd1e6470463318c8a7e18d51872b78ae21b751772808e3a289514f39b8a3d44fc952062510779a91c1440c24243ec21a1e28289435ca067b450cf01d8145421d1f6421507f41f90ce3e795d1433c2b64fc50bb0939089429ce923a68bb9424ca067b3508b2cf826d420d19e43e507f57382b24fc507b3118cca76c50771df9e2541ccaa23118ebd22dc24222d4a972a589b22d450572838afd414cc2e31f504b0588059411ca7e40fc74a7894e8b2819f8d3a0ce8a3a08bb940bc1ee0164d673598959406c7667854feb3c48f0e2ee4fcf2838fcd3f8cbea31f4fd73c5877e3dd4fc32818a3d28dc7fa28d4eef2fa8d253b7ca0628d4ec7450913d03fc82a2a040fb03e802603f4dd335d8d7e2ee4ceb3948e622ee4c1316186d52dacefa1bc8f35248c5861b748b71d5821a)) (q (ReplayFast.packedGroup 6 0x5e997b5261c98e261553f2fb953d850c37e85060f32f3a0f1810c3e6810550380d95017a2cb067a260e7308a0e589bc0b280f610f32da10d7f3c7727f342ef0b082ed17fc2da17f4a3b2ab8a392a5c5963a448d3259896220c88d126cca9626c913a7ced19a370502f2819f39255ce3a40b8a1d049cafe049895589ac5da1728e2639d62671f69f372cc9f3581ac6f281a62637299d1a0fa9da9804e01247c625f2ada0c17f2c24e1d39fc9896cc766679e01693c7da1f89a4d895caba27391e52c7caae2c78edd894c7da893caae2c79f354a7cc524a7624b349a2470508d21890ce3a42f623f77b9d163659df188bc2aa0a69239838d24a3119221667e0e24e750df667a22e4379b320dc99b11b1c6c62bf623b2cf87e2282934b0938f0a2bf498326089762669349260d362260934588dcefe1f88a0a2cf82422bf62331f887de359622f66799f26dc834e6fb622b0868641889c41e34a62231d6859d390c11a3905e8b2a18b4142fcb1642f8a253cfc9ae7a24a3b2c78a393ccc5328884acb3cc8aca3cf62233338db9475ca9a47561330488cb684c621f2048931801c11a8018746572621b009803a0514bd30238bfe2f44d5b3588d5a2ee6217589961a38e9629884c6f6806620f16b86dd882c2a24fe6207046a005880c2de0b686e52d4ccc22ee42c70b18b51160df2e0bc4463118858187fc0b603b608f022a08d87ecb8240261f704683cd87ccc2e0cd61ef2fda1eb01f9009828cc5a82882f1879cfee40d61e32e48d29871c69e80661830ee83b6871a1820cf61df30ba1db37b8455875c89a03d61d319c865e873e11680761cb1d487d1871cb9a0ca8059870cc2e0cf61bf02d80ae13a61bb04c805986dcc2e86cc0b60cf61af32583a586ad03a3f68cdd869d7960aa958d430d0c21c14e4b30c8335386ce4a38661a30308331867cc923385e3b24e9e39866c0b60ce619702d8331864c0b6863cc2e0ce618b3b58e75861df2e1234e3f2f88e1e38f61830118bb985ac0a285a617f30c833911ec47a04183a585ec8523176177247a07585ccbce3678c1682982e9123c0a6123a16985bc0b6016616b3078315340cd022ee616754982aa58761630448181857c0a63068315856c5be18f55fb17995f9855c0ae060615385395360ad93b9853c2aa0a69409852cc325a16147851837e0de9a45851dbaa0e49981850c3760e099dd84fc12212f83d584ec0627816137220884984cc4ce0f54943351898e25057b75ed97ae26097c55e9c9a65e9498725e89865ea57a726389b25e957b725d899a5ed612f3278d21357c9fa256482f357882e256612b2238bf202088117eaca8a7ea61272c38b41848c21a1d58291436caa231190d9847c11a0f7611b0208bf2223880d58ccc4a3119631845c2aa4f161134e793a64b4929a4af8c4a197830a701610f12783d5842c59e17561078409b8e6cc83626636103840834a0de99b1840da1a0d39c05836d29a480c2b64804b3746691392cbcb2e2cd8fd1667d99e0dd835e0e3996d667e0da0e0835266760db836997583fe0fe71f9b9e0f99ce183fe0fe0fa83fe6d360ff6dc83f271360fb32d9fe183dc5da071859d83cc3520ba60ef7059b320fc9bd183ac3520d79b61839cdc611560e34e98c464d452a3310804600d87da4a792a203b88ae311928d823cc024025d8b0d4835e6d95c8f72386b61a69c7d723dd8a1a99c8d806e01a0ada08d837c3ae3af60db0da9b1d835c9aa26f94e5834cb0a2d060cf2c289a62d060cb05c816601660c72e08d85830cb323b760bf2cca05d412c25282b9e16090828e07d821641260bb2b78ae21b848d323480590bdcab20bd60b732988d582ccab222c5f9b0219f996bad9c208a9ae979fc2520a4828e0859e7d82bcb3278582520908a66085828e28e8112023805982ac1120615fe726b9fe5829cc5e828d12640e5f530909f51827caf224c609b1d2825a1b76097096828d824ca6629e88ad823c2aa4f24253094820e0a2608b43487d5472c2524726087083903d820ceba18d8f3d81fcb3e81ec24209b607725489f181cc8be250606f0ec86d57a7c2167a7606b3be8cca3ce606705e828d818cba234a605f093826d7eacb121fa9fa9816c2b64fb605739fa001814c3ce0f684ce813cf123dd604b3358f39811c3e610083fe72060430fc83f6739603f070822180dca9a80d603b0258fd180dca8e2aa94f980ccb12289602f224886e2a0602b30a8c262a06027809895d540d5022a797e1809c4de2566023542829a56c55bf0a895bd0b2c2ca0f982ed42ac2ea1c2d0aa1c2601f51d829a558601b55b829a52660171fa8a21804cec62d0600f3ae83af0eb8b41802e00a4fa82aa543600b0ad829a56d600710a885d800ca8e7ffce3a2c59f4579ecafa79e5ffb0939fc9200c80207d830d7f6dfda2285ff738e8eb97fcc02a03c5fef04880597fac17a25a5fe733288f57bbccaa7bb5fe304683d57f7c0b67915fdb0208fd17f5c7e22bf49231d0824e) (ReplayFast.packedGroup 6 0x817423f16a87c67fea1c5082c8da08f820a817874e82e87d2046841a051808a176420b236a30218987965998cca08f8b4a0a694fa38e9dc2082a31210b85d92d2cf2234b843a176423f3a98f228c087965998cca18988da20c8d5e08fa05e1d39ffa2b6a0ba1f485b23f9841a046a2be843a26a01d9f962e08a6229d98160f59f4a25a849227e829a473940a58ca1026ee423f3a988da3c8883238d8cca2d2820a13e829a53e949a26b823e3be9e6e4648dc2312940909ec41a8af420b332a0362c68b4a09c87d21c387621d68f6e81296d27d3a01e08f8efa53e94520829e6e054902209e604b7329d7a806a01e3678efa39fa2c97d3c272198a01d357cc067d34833357a049189cf9e20c462318986222a060bf2cc85be89e56d352686625b45faf3be9f9e7eb5c8f10d8d2d20cc7965998cca2cca3022c688da3a988321f1a0be09b82461a19c8e87190d627e8c8658c89ae77b61c71928e3674ec272806a14e3be8c4a18d8f2d723cf223a98d2e35791c6348842a1678b921158272806a14e8078c4a1cb9c8e74e5fab3c483d95f7e31e7ea9475471cbfa2ff8a41357cb862e88d2120cc7965998cca2cca3022c68f22236a0be09b8af64718e3639c8e5a8c5813a5f7923a48d949a79c8efa26b8f2e47c90ea23d88fa22f87e653c830e35e883235757df091a22209ca31a1d687d210697de7559d5e8719c6d8c6c24616785ca108a31a8c7c66219c95f18c6e2c2806622310d843a1f4a22217263172cc91c63968e7209b824a0918afa82f827234b8146009803200d808a7e688021728a6229989fa167875a1f48f761909d9235e817e4739ace09d9dd16c2db0a08a9a1d8c4d4321bd94998c0c7963628fba5995f9f2d29f9d80cce3680c62f332a83d18afc11a05162930ef86e189ed0d68bc604b2fe8e757eac65e5025f7b20c89697b5cb322bf5e0b38e9fa95f7c672853417705d80595c3cb3229057032b68af609b4a4b292893d474cefa47456673e6820d33dccf62ee54d32989ed5084c24608452d78af9cad474c6f68124eb338ea2f5289c2aa0ad93c5255ccd623d420f8b8820e5e382b652f420f22d820e255950a5c197ba2aa866228988b65c18e7e3ac4a2722d970639f824281f97ee8a497de2cc826d255ca2625592d5289c956090826e2cc91d1255ca260759f7a2554a272a68b0a81f89562668e3a28949570ad94d1083c20e54289565f781fa4e6939e1d9a0ad255c8b65c18e7e19889563ace3023e197ed255c8b65c18e7e1988b122aa939a4e78242236a07e09b97ee2b789561f982421d9901a094828e2998a7a29f82160448f76016a0763ac420f59992d6599820e38d90d647456670838e3a3e18a254b6c2425999e15289c2b6546420f22d820e28992d9599c28e044a2794b6c24209b92d707e91d30ad94fd289cb3253f91d25c0420f2a68b0a083a07e0758a2679a91328bb420f22d820e546970e474d98a4748ec6782420f2a6820e8bb4eb301d88a5083ca9a2c288b644c91364069e6a44a82160838a1e1f98a9a23692d639f998a3ac923e490a0d6310a2f6824943601da1b94b5d2d64b689aa8bd966604ea1b97d2c8ae7d288a98bec0b603d5e6f1db9e6a2c68a8e38e8a1e8be8ec1266c99a1fa9e6e2d062e71d887d18b8e2e28b9630f258896a20889f98c2cbfa8c1e12e8138d218c0c1d607ea0025f762ff3c5901e1b84acb3358ac9471d1c63f062fb2378f2d471cab247162f71db90e22c68cd62b362f32128a418bbc9aa83462eb0b485c98b9d3e60ad95b1453cab245362e30aaa0217dcc13a7dc463718d8a45505c51a14b94158b7c7be42d8ac9465cd4646590fe36e62db26b8d4646590fe3cf5197351a0713bdccca2c6919647a8f3e3bd8f2d8b5caba27387a5607c53614a907d3afd81e3af62d31da918d8b3d0ea46862cb3ac86363cb62c76dda04271462c37559c6e1a99d31795c77a3c59a9574fd8c264b8d9e64e5d37563829a5315a970939e556a1dac26a183f26a55c637189c9274f86a67635c6374d9c821a69c6174dc6b61a79d358afdc6e3ab9cb18aeccd236e62b71158bea8785d9312a84a23dd5d872e08b923205cf30b782d618f5afb6be87aa1e89b0f7369cee2869af56bedb0e1ed9d026be8a1a73c5b0f6c39d862869d918acc8b2229a2af2fc8fd18aac0ae8a9c07603d51a71de91a67e562a309182de1678bae79c62430a982be56b4ec32808b124454eb781c90fe36f4a473ad8a463b0473f2678c461cf5f9f08f9f9d789ca8e890525b17685ca389859d495d2564968059422c776789448712190898a7cb328a6c24e8a3c1fa09b50bb42e80868a362972ae89ce2d762932c687ea255628f3c29e5a1b883c60515f0338da2853bdcef67c062872c9a2858a2c2a64fb62872ab81fa3f062830868782785627f0a993bd805cb12805627b08581c201653ff3128c464ff62770a982be4f862731f98b1d85cc37685c6053048a0517f1caaa7f1473f2a2873d889ccaa88957b7)))) (q (q (q (ReplayFast.packedGroup 6 0x1f56357041839d8d4c2b2508634f32f83d58a8c21e18e4ef73fa8ef5805c042013817d792cb0e7925f3f093a2a12a2ca8a805553f375953d6c2ccbe6c245ef18784ba1ae85ee7cf83dd860c2d686061138c4a1114a8c7de4a8606b2c6a069775c0fa0025dd37759dd23639dcd8d2c77a7e55e5f31389b1585de5e12da2fd057d5e205796158d1cbf23854f330228f318d0c7325b3633f3c5824e1b8901e83e8a6e7e55fd72829fd53cecb0e3ce633b7709c8a0fb9ced8cdc3228b462eb0b7a2e98ccc66e51850cb40490c97aaca12283859d792cefa3339ea9272c8c2272882e7928d0633c905505ddf563d5416b05a81758cbcaa619062bb14ca2b9084c1ea08462ff23089c27e450572ee9e824154d6723089ca35962f72729529697da5e6ed834e70a62bf31189b18a5cefe8ca62734208b41653cc4a65360330b782d217285ce075a031880cbfe3f45417093a2011c9d01e04a83d513fd41651584fe50d47231c88725895c20a58f61fb12da329820c35a85a50e708790e5803c2de0b686d546dce6e46d5ff72fc8c793b7cbfe2fe8edd43bcd4643b4a370bd85c228d5faf0a894ad7e7cb923495f8b29ea2b17c0cbaa3495eab1bd8f39428c0c64285e0b3828fbd768c0ae0165a572a39ff5215ce3a21556a32a38e3a695562f2459f89579c08a046842287e83d52dace3a2da47271c996a1401d006076544f2f99f6547bc4aa15651df2c9a05d442c1162354ef7374a329322cb163bd4a473228a45441cb162da50ff43f97ae314964143fcc4a311962d40bc80240b81fd43cca9a80350ef36f90fe25150e73a79105215c99e21550bb09390b9215cb121fa8c46215493f24f8afd42dc5365934f33108a2bd3acc3e27ba4aa3312820d292ce9e1dc9f95201cbfe20148572a888551efd0b61ef4a1f39fa081206c7ea768420b082881a57941530548156513481b3e08819215ca1e4429e6a7aa91c2215481b0a9881924fcf168bf86e223bccbe235481b0a68b265318b1a3e594be3329e0a29294b62808e3a206942247b94b222f81567eb91965219e56512481b38e8a8e2ae89ae14c8eb289c90f23fd91923108f3234ea2f68a594b205588ee24f81b61f98819292de0a0a694c63e594be33289ae2c690e650891ee52c88be05591965128a4a7959485292df0247790ee2929f9d47be25678250e726b8b1a0a68eb24648f3234ea2f68c890e647b91d28cb62f722e88be52c89ce7e45e0b0a694c63e594be33289ae78294a989cccca26b85323ac91923705e0b89c9e0a52d62732368e893acd0e2335a2f63ac88f238da27252d632f8a794857c0cefa7c08f2d23dd1f243a88f58b5caba20889ce2294acb1be8ac92b3d0e21db8acd465c9ae14791953a2c1fa2c98aae7e68e897f6c9ce2088aba7f6a2d58cace9e1e18f758c9c1322a9632326b8cd223d501f40786d93aece7e1958eb9579c20a0a6827289d94b9474cb1a474453b8c896c614e95e58c8c50a146964d39cc1fa39c4f3738e8f358c7ce9a3dd4e7339c909180be02e320631b1cc96b58c5de7240bcaa640b401f007833d8c4cb8a2e68c7970ddbc275b834a70d61032dfa1018b2cb8a2e68c758b0cb8e2e78c797d1ca8e7d1626b04480ae05f5f6f0269f6d853ccaa0f760f72e08b9231e60632268c857f1c2461675f3b04683d9760e0f61735d7f044817d435cb3229090d64719f29082cf9e0825d770cc8336032801d573ddc274b83fe6f24e8b2ab8e8a5738a3975ac2662bf5cd33659d696c2c12e0f7502f20a902d2b1cb8681848fb32a83d9082c20a3e19cd123cc8f22b188f9189c6266c25cd30a69511082cf9e08258170a694055cadf3a47b56671d387d1082c20a89a9815467e14e2ff8afe3c78d2145dc87e46751070c88645082cf9e0824ef72a39175082cb1a08281d6599a26a3329cd23be91063bd96071d385a67fe510780d972a526960645d91067f15cd37898f2e53e964647a912a7f14ef78b0a26a80d820a5998cca0758b1a3bd9d7e5f7a2ca7f391767899e6a3be91c25269fc65814ef78b096663628f222368ea63bd875a5f78f6e1f29d827348d9e75da3032faa1028764ef7082966636288da3c88d2e89a81d61f484fa1078ef674ec24e3c586e13bde0363328b1a74e97de3a7a2ca45d86023bd62cb53e867259162c389a820a5998cca3628f222368ea620c9e3265a85b6170a3021d6874e1d897de8b2a11e8b0630308296663328ea62368f2289a8d8a20c9e3217085b665a87d27fea2ca3909c618b2d49a5818c4a19c9d6d75edcca75e8da2759626b07e8209888c94e2bf61c720a88ad853cbfe3298d21843cbea31da1032e48d21812c54a87256671e58f9e5995f4f02b80ed79bc43a34b596b2e08ba239d420b3e78209408dd6e6e48382687462708b823265a423f7329d6e3679d79082c7965998cca189a3022c688da082981608f87ce4089d2e14fa14d408c7c66058f2234b842a2d29021605ce3a5b4c29a53e50231929d392d2e0ba) (ReplayFast.packedGroup 6 0x8388e3a6b5528b3e592895c3c2be499528b49982be4a2537f07e970d4a2d2660ac9239499d2664df932d499d28a48680da4bc933a19c804600d80ee4998b9a2e28f96440933631e86923129a19499d2660a692195c1cab2899538b38e93254bcd2f24e28f924df538b3e392f23e4932d4e1c4da06153830ad82aa47e537f0ad92194ddc8b65c1499b2a189994c8c2aa4cb52f30af82b23e392394b3e23649452930868052011a2820619e9549bc7da1f88b3a24c522f4df922e3e3938548bd37e48b92924c887da19b938249b9a4a4bca2364e291024b38e7e8939375692d37e681cf162c9824e7f5538348b92920a793214dfd22e4a493220ae937d4ddd3764d8da5638e91c21db91054aec25a7f552934a48f864e252934a4a29e3e692920938f9e4df8f924e192ba075826e2ce93624dd8e3a3c88bae2e28e762e9938234889a633289f277e52bb3e493864dd8f9e4df91d63e689be4e052934ae926e8dc92914aed22e3e782a24df52933e1938a3e493864dd8e3a2eb8b8a39da4a64b38056167922e00d8b9a01192920cf80ee0369a0666f85f60c2829a69292ba1d7926d929cf9e4df88b60aa926d928cf4a348649f2ba8a8133dcd0a33d649b1299685925cfca3bb64930249009923d9e2922c19a65243036068301915d97e0d69b256c1c34e0dca455658e48a6c18232658648b08b822a68264873e0943d920c652195943991fc2b250e64670d29cc55a7caf624c543f50fa46691f969d91ecf9e508627f2ad9091509e27e91f9425784c17a784627f3e7a47a91fa27d287c6562a38e3a287627f2c8942a2ae94222c98b5e25b8f8250f8f8e50ea27e440941a1958e7e2b3a37250b647f3e7a35191ecf9e59c94220ac943591dce8e2a064731d4a19991be46e7309c020d19b8991be46e6db83566cb646f0d2836e6fa646b67799a20d199794efc2aa0ad93bd919c2b650f51430199141918dc060dd9bd9917e292669645b0dd9b29915dbce6f786a66f564531358e49412c75e412644f0cda1a20cc8b9a0099e7d11bc686508423b11b8239912cbea3718d2545dc91645d64473bf8afd85fc4aa85f64432a0861a007481702388167ba50cb1a5859d403c06e4034907241806e28690c990fc0b203b643b22080f190dc0827ec50cb43281e5391c83a03c41bf286806e06f8e1e39162df333a2dd90cd0fa2be9f0590bde9e2a0495722f895564ccd9636a9931632d8ae3ca98c990ac0ae7915ee31b39ee15bbc1fa4244cb332c88d551ed47a5c182b25bb570751e8f9e0ad9705783cac278364271f29c3d8d6c2de0b58631450cbca8d64b730968f161df86e12dbcb720c640133078c9a11d8011063d6927b9818e2db9141725dc966cb836a6975c970b8838269759d3725884e674631f0cd8e4a8c764232fa8d21907c78e05e8f762bc8afa25a8a7a0a5641b05884c6094641759d8caa04083d923cc7ea23c6413010804e06146eb0b782da1ba5f472c49f452b3cb123329a5638e8ace47050ef05690ed903cf6e13a640b60794221488532588555b06499f5553cba2167554b39d85d51c8c722553955a1c59549553c7121c7954d8facf5e045a3ea2bf640773d9cfe3639cf9900dd8a6f863ff09092664989e711c8c71a1c8510b4428afd8fec9ce0605f9f2df9f9d8fdd96a7b6483721c80ba20d63f30b582da13a63ef5aa95521cb96a58fade7625288d58f9ce1215863e309fa221810c24e1b2901d787e0427879da63639da9810ddae76d8da676f5b476d1a0468109c3d6d1db626e883ee6d163df00b859d8a4c37a0d89b25704dc120d29b997edc0727ed87d5097c05a097a2917cac07a7d3441710587d17c3c54a1f452db07c92d9796c25a7965ed37b48bb9796c77679651c741d877e3c58a7229fa3620498f7544bc21a7854b673418bb92d1c9768348b4644b43d70f587460f640bf12da0762548b5a82a89ee3d980bd118df0e450439f0e783a2001801a2d98b761189f653f0d1c62908fc224a8ab27ca63db12f8c2e5a14b532828a0e2b98aea2d463d72fc881111ecc9611e63d323888461f547ef7b987ed34ac3e234a63cf29986168f0457b10285798f2cc960ea63c730ba3c3003833e0328a817afdebe7d9618786182f17fcc03a7fc63bf00e802a03b4ed31848ed21d88691867cd9686763bb364a19d8edc89e03e63b32f8806a0bc63af2f382f18eac34a0bc63a74139062004c31600483a58e8d40e8e896520ac8f9e58960671d7a0658e8c2b6503639f02ba0a9339c3f63394df737d8c858e6c2b289f639706f81d98e2e38a7d2df4a27e627789d93ce0aa94b98e4c05200d81458e3c04e00c81458e2cac22af89f98e1c8ce25a638300f804a06160df2a6a0dd8dfc1220f745131449be18dec1220f342c72f282c61f590c6410493f3c5893d8ddc25a3c58fd684c86e18dcc2428dbcb328a3636b0909fd5116c0a611683158d9db5e6e3835e6c86363090828d7e3ccba0f44b472d18b0a7e3635f3a78f758d6c84e)) (q (ReplayFast.packedGroup 6 0x626808e3068da63178c5a20e8eae7df98a10bac34a28182ea2818b61005ca060058b632f98bda6238bd26264017005904240a834a28182eb8ea82ea01c988e2f4831b6629885005d88a17a834a281801620f90266928b2a0c698962d8a3aa01c8062623a12a5fe5a4b0d28a0600080a28eaa3ae5fe8be6625a12a623401700598852dbd9b25fe401762285ea29b864a29c8306190834a2bb8aea2838a121b8859e61f869a15d82ce0058b6d66cc0762828a120449da1662c40a0fc9899648ca5a2bf57af30580620e0885249557ab38489f95c3d92221399255c1c9b626f97ad4e1ca067b552bf011805205f52b70a995a11b2c9ae26f97a919fce9e1e443a7326847685a867e0e946c71b286c546cce9646c52074af8f9e4ad82b2481537f2139a614afd2be0ad92054b0d2c24cd851e4ad52c315085164b0470b1c29f651c0c67a1c085de432534f044895203093854c2ca7e8f352fb1c8a3ed0b1c0660b1527b147927948ac07248a43a30fa83a1255cb1a25541bf2f781bd2f5cbd68f44ce72f68ce5266cb0a26652c71099eed4aecc9e912500f2f7900d439c78643948ef10ea08d04bc12e23b52af04ba34d4a7e232015529369380554a3c51614094214a0c4be5a18b9284f432f8d6832d49ec15a8b64eb725e8eb549cc9ae8ae5197056919549ac1fa82f4b3736f8b367a2526730ba47286d525f0c98641495e0a60b9522f2ce8b323f4522b2f9a08a0bb521b02da17d484c08e2f4892a82c9fb1136c4da8525203459916e7b99eba86b80067d951fb6e3836a6c851e30d6835691a51cf47391e26db835e6ed51e30d4834674551cf70a9bea0dd9b2d46fdd3217d9d5d421d08646f91e20e2838666c51bf42199a26f6838e701508742191be0d6835e68651bf42199de0da9cc5421c3560d9836267c4fd74218fd68d983560d99b71421d086918836e0df9bed421db226c7838a6cc4fd70d183529194b1f29c82852c0cafe29c82892b2e0d654289ae5384a472f6a139287c22a6bf495725f895525dc22e19d471f56b95ba38e95b517ed58e55f8e3a56245f32e19e2d0e8c45232686a60e8456f360a41d081d26a4ea4057015820688b454b0829365081da060158a1e0a69211015ca4628782064848aaa15292fa01582422c9a36a15b92e219b8efe43e930a89492c64bd8e7e7ff81d609b456f287854a0818f9e4be420701582061d2825a0a390462e98b9a8dd9f963e69e563614207681854a015a23a4ea8a4648e932e19b85f24b48e7e08189764e38e3a69591be47090861db877e7fe928a15b936617e8aca1c792ae79592bd25dcb323c592b917cc5f2015494728e85c22c7454b0158946287928e1d2a09617c89760148046061803603c8b4e2918ea648b8b9a2e28b0215484a61528c82480926627d89924029a5d2c0c03601180f23a98b9a2e287d20cf8c8248090de168a06e40249770ad89764a48a462c0923238ea23a49449775c192921d28a4648b803622da23a0ad925248c920a2c38e7e3f5922a25d91d643c81d6192a05e1f4827a82e4fd788e92527d481d626491d52c0ce361f69279251c05628789464a74983473934d251c25a2d38a463a987da1f7877e3c592ba2c0a23641d828e2998a7e0528fd63ef8d3a3788dd6228928a2918a9a251898289c4a4f2938fd5251d22e260a072251881e4d14a4f29f9075015ca464868a1e497922e0158036011805249d91fa88e92822939fce4954a4f2c38a9a2648b4244d912a1f68a4e662927238d937d486ca1e681925d291d21a291923a0ac970d291cf8e291570f291970e3ed8a1e68192e15c3d21a4cb8f9229152cf0e2837e65d521b4868a454b2cac2228521b0ad82be3e492194a8cac222b529f0af92e14a4ca1e4a3c2b6484528b3c587e2282824e7ef527f2869b11291ca1e4c09a0649f4a1f29192f2287927f4e982b6492526b38e938d291ca1e88b8a45287cf9e28752674998c464a7526749a9355490d39238e93b1473ce3a4d74a472918f9a28750ff7219c560ff9b552a8dc7a71283fe6d24a472878f9e29192760ad91f9291d2f22e28b9a31e8a1e88d92421d9901a29186960158bae22d859e1e587da00d804603ba09227d926e4738aa27739d421a69da52a8d0fe2a892a1490cba62e2a249441d0de8364a472878a664064a1f499970e0ac923a2918b2249982b2441928a0a991fa49f922a490a2524a486f22c68cca48c8a1e482527f4b391f949ecab283051074bc924a0ac9265291d266291910649e923a0a7a23649d527b0ae82ae88d91f949acc4a4a351072918ebb4bc928a3ef4a4749992f229192223aea2360a792693aed2224d68aaa894935e4d3829e38e910649a91ea440912a3ae92c9291d28a49992f249e929288da2520ac9252492924248c920a1bc85428388e3a1958712291527b00d804603c92f28b2922e2eb80522e281823e0a25239d9a4a0a7927e4a0927a49c80de3118e3a69c5a4b2eb8b8a39da2ca494924a47e924248c8156) (ReplayFast.packedGroup 6 0x57809f005984602498a25fe8a6a29b8a5a7b085ba402988e6208bf66258ef222b8eae0e4809d057c016611815e7bd9895057d83e00598467b0988e2868a6a29680aa31088ae5fe988e2138a0608a94c902ac15e62080166118aee2ba8a6e2b58a5a06f85c662880aa87aa1ee2df8c0216b98963bc98863d5989a61f86e63ab8f2a595973a50f83661bb869a61797a262280b686687520cf41bf005984610b983e057988200598462818a6e296a1ea87b9ec2302989662398a23bc8a1a3ab964a0d99fde617415f005984616f98a216e983e02aa1ea7b08c02168988e626988661f8f2a06f40ab005842e6114017005988202a83e20578676625855a60f85a661f9f2a7f798326178352029a0f240996921238b2a62785f63db98891c0cdfa3484683020a20119dc676156983d19dc15e281a12a6238be601c80aa0f88aee29c8ad6296807a03e80ee7d3883a22680b67d9989261790367e087d6238989a10d987a2d782860d1a151156c1d611bcaee7da42270659831057c15e089431b117a081057d7fa00598820c687ce057431b0188d8a37f989a2f68e0a625838211b903a4498de6384989e6248c1685e415f5fe8aea29b8566057806211b90265a4831a1fc446f02a83e20b9431b11084b6129989e85a985d0b0cc221a0415f0d3870102ac46e02a856a05780aa2b58a5a3848b5d08dca0608d415f0b0846e0578e3602a8aea2b58f5637f85690b0c31a005988202a846e19d98960b08dfe3ef8d2e3a9855a236879e62380aa11b879a0578be225d9f824578c6220e884e03e97f925dd1421f597fa1e9c83a03e479f02a8dfe1568d2e0b0846e1e6815e2f88bfe2448d266248c9e6278d9a828431b057989a0c68f2a621479b3068c16617989e37991ed156c46e02a8aea29b83521568703764985d0c6c31a50f46773b99e090b1c84e0b1446f02a80161f39881057d8a200598822bb8ad67c240ab61e80aa625837662183fe41f40ab62183fe02a985e0d1907d02ad8860ff8016620907e0dc97fa86d860a622879e11b4017005985e057867602a46832838a0a2fa9fd119dd87a0b5857260c81a62db457306581a25fe98920bac07602da1d502ac15e61e836e62183fe0b880aa10f907d02ac15e61e801661782d602a82ea5fe42c328180720b040ab625815e61e98860ff8a0602a884e0b0cbd2623415f005985e0b58a0e282815e6278c3248697fa018837a19d87960b08c9e2ee8bbe2fa8bfa0bc989662890323ab908e08c86810b0c6761e58016617815e627921a5fe837a01889fe621998a0b9903242382c215ca1f10b0c016617815e627921a5fe80620de8676621998a0b990323eb909e423989a1e582c22838a12625879a62387a66288eae3ca8e3e1c0987d1e9ca062968d5e02389161e99f7d1e6c016617815e627921a5fe80620de988666282e640d9f826268bd6624934e1fc467727f815e6278de615942c3005985e057989e48697fa0de806230c89fe6218aee2ba8a0e2848de63618f6e327988a1b8998a1e682e640c908e0b08976167857317786750b0caee2ba8ae62b58f9e2c0a151057c9fe2b98a6a34e82c209c85720579ea62568189057c5720b08d3a27f9886005985e2b98a6a60c896a295989630ba19a5fe837a0574a5729a8ae634e896a60c85720b089fe621837e057c7b2057457334e8aea29b8b610b0ca6a2b98d3a0b0895a27f8aea29b8b627a942c32de97fa0de8d3a27f80166178aea29b8f761f282c26258e0a87c9f06547952e35195390b0cb7a5fe837a01889fe62182c22f38c16295a3ae40987b215c4b7b34e89fe62180166178aea29ba19a8658c2e625837e3dd9f061f287b25494b631f28f7515ccc1634e8aea2838a1229b8f762d896ae4ac955234f8b7a1e28b725a9859e15c96a92d8cd3a29b8aea3dd8a0e2848d42351931e55e8b7a1e28b725b8859e5c4857315c987d19dc23219d4a572f38a065fe80628eb903a4498c5a3178eae20e884e6289f8662349ff005985e2ba8a6e7644977622879a1928a6e29c987e18e869a17896cd1fcc19260c467b628864a29b8a5a6258ef23aba3a10bad9b2066983108dc83a2138852623962e62440ab005985e85c819662784da60c409f2139635005ca062d882ea40d8fee40c909e005834a2838a12692988e01c809e17785e661f82de167869662180aa66c97fa028823612b87b208c81aa03a9892213989638386fe0f8965d08dc09e179987e0b780aa66c82275fe81a661e40ab0d282ea692988e01c9832861989e3db8015027d8860ba9a4a623807240c908e0d287b225d867a19d983e08c823608980865fe8aee29c8ad6296809e6259f4e03e82862268b5e854409f40d9f82409969219297f227f8b2a3aa809e02a80a603c8a5660c883a79a99b21f5a0321fc49771ec8975692d03a44990363fb834a281808e6939892692989684aa3d65fe883a01880a208c80e9693c08e28191762459896357880a30698a220e8eae3185a4b2818bd2))) (q (q (ReplayFast.packedGroup 6 0x27b5c0706c9da96fbc19a6b05b5b2ce86d9203c83a20341af06b9da9455c1926a6515301da43d431c49e32d841a7f847d722680f90c5c3e2402400345491565a490c60c580021f55b5710ea1ed6d4c42284c5b4701f9f4d6cfc07e87f5a5b2269a59212c87e2125a5b3769a5921ce3be051461b1868a8103de43e03d8872225a4416ccc076875570726a9705449c3e27bd44471118c1a31791268e95b1f0d4818f06390260bb5a5b3089a596c2d6ea5ad830a58749eb20e89e925dc9765e3853e587453b14e978e14796b56bbc3e2051456b0f885695ecc212016498726197b226797c16b5e2568e85a7352b820a530573b5ce820a8025a6313e8dc231292955cec29a538463738e86355a5c2b24f5568b55d8cca5634fc76c28fc5497d25e5fb973a5f4525f49796963329689693cb862e88d25692d7165c78e3a5c846df0f89e4e3d59faa54c43d723196760f586dd497ccce33597cd3a8cea2497598b662951a33594e5662ccce33494ed5d7d75e3338cd25d9575f5e78cd65d75493465949103ac06203aa1e62f54c5331497b9628ceae738531f195a331207c996311881d0bccbe60bc4b672d98931480c3f648048d354e88d14c2c78a4c74d431e58d412dacb162da517736698a13c6ca724c247f31fca051356c7de3564bd70188bd538ccf1a38c455b37285591e7cbee1e7513f023917537ac4b644f40bf37a80bd656e00e4b659370b5a44d628c48278e589f0359c95626c2da90646eb7a786e9356cb8a2eb8d59625c86a03d58934f287164f0588f00390dd2a5ca9642dcdd28d2497715090b51bac25a1dd86ea25d4e933a48dd1622de827b458873a3868a3bc4edf2818ede40551bf46f9c09620c2d60b684e161fcfca349587b2b78b5d54ad52a1734d5b35687e27fa8055617caee0a555d30c29bfd54ad5d217249c72719529615de223704d1b0e586d5340cd1a34058473a7878a88a583f1e3983315b825201594c915bc78e15b817a29f8291608cf128df57575d58f75605c78e13c57fb240891a2bf57f32e597f1374cd820158dd15fdcd7a062494305689415fccba236157cb360a349095c25605c80595d5cefe3ef50ef49ca2ce8c8481f20790ed233c8ce330573b334943d5cacc4a56657132e78baa36156d78c389f11b7caf22bd86dd5aacd9a73850ef14790ed2d9ccf22d956a72fd8c0a3bc566b3a18f75537d66a5f282b6537566b3e797560ac94dd597c4d25a156570d499a1592c12e1b156370d49bf957bcae21b9559b39fa0dd2a8caa257b83f256655ef57b9b9958bc3f2711562767883f267055fb6bd83e66bc55f7072822157bcaa20fa9b6d566dc7a0f99cdd54ec7de1f8895a01555336d1953254e83ea1019b5154edb760fe9b3d54cdb46811840a8b1552f1649efd547c11a0f550af46a90ad356cd6e0158d59540db3e1ad9b59532c16279f48f326788f108bd4ca08a822e67154cb65682326bb541b2a68b4120bc8c220b463b29c8a6e18e458b2df85893a6d2961f44d7f35f8e9a8d2507f4638a4a1618c3241f531f3a7821a190a43213682914bec9be37052b37a790194a5d1ee04e8f9e1f29e16094a0da0858fae86e5267172925a09b803e7cf51ef3e7a151457d81654c51430599e61423c9be26a964141fc3360ce8e9e8a84fef26fa0113ebd1fe0ad92953aacdfa9284e331658e3138fce3e0de83866dc4e3f73183726e34db72698db5383e27638382b60a69581383c2b289d47231c892fa383872a1cd9565383e3425574d43316959a350479b1e6a48259a4d43199864e51f44870909e9e7c8848534fc4ce02b8952318c1220614c5b31693fa566940d316cc5a57b86625894c5b194959a57d4bd72f383827814bbf2dfa1e12decab6204460f1838a812dbcbf631e4b63327a4212cacac22294b03540a0362a18a925434a5729599a5119c4663cb4a5770583826c949ff332972a81a49771dd9f75201cbda7af8ce11fcc4c68de41e708a81e51e7ca0e281a18902ac45e02a479b19ba482506467b19e83760dc982119ed7f60e3985519dcf2a64d455b3278bfa3d28d250c4ca0629a8a5a880880602088b1057c61e05742372f89f65089c60a134a1a1057cc32135834102acc1e0c4409f3ca9811005c0aa61e801661182d22ba8ad6621846e17185ae16e98a2027843a0be989a3d58f2a1e682365fe815e6258c2e2d484da08942370278016611846e16e988262180aa61e87ae2b58aea171843a3d598a26268f2a08d85ae1e68aee1b9867649998960e28679027c016611846e16e9882171988602a987a23b809e626840615645733629e6d08dc0aa61e801661182d258a838a0d58386625985e5fe99b215c9831057d7fa02a987a0059846310838e08d815e58e479b61f988202a987a29b8a72617863e0d595f919dd87e6208a6e29c988a18e85e21a696d5156c0aa61e8016611a1ee41f838a62541bf0d585e657b415f2818a6a29688ae22c89167db40ab005984610b80166118fde02a98a2) (ReplayFast.packedGroup 6 0x8d89e1625b9fbe7d38a667e252b304c92b14facc4a4b4c53e03687c61f382528d89f4e0ad92d226b97254a6c1421e594e61e5851222d8142097a3722c08aca4a6813a312853e3c3e3721f187ce094a3627859f4e2998a7a4b48f0e745a2b23214f0f1f19e1629fa36209487ce09088b627ca07615b8f7664d8ade3c3982209b859e16e9b0654093f14b4d9f267ba3128b0a0ca27c529b51883ae52645131a1851143cc20e5f54a2756e820a5f447371cd82b67f2473782c9511144cf9e8028f9e144873628995611cdc736144cf9e14490f24a695ba56c8aaa39f864a54d8c4a14f81425b095a14a6c29a14450f30ad851319290f24f893e64ee93ee26f8c4a14450f305082aa2a34acf26b8acd42fc2aa816503f2c38e7e2d38e3a43c81422b24e4b143830a6f89162392a1a27109cfe1209a9d144cb0e566425f3e18f9e097433333290bd097c5121d2a00e821a096097813a058425f1a3851222d874a0cc903e097a372411813a2e28bae4a692d248e93a6481820639d830a90f80da66f45134fa874e1a386861444a8f54393e208294e1144d6062ce825e6b596062ce8b322b7825e8c7864a3e695b6144955656e956256895ae56c850e39f8a8e31296c333289ae3af451308296fa5b085125f356fb5c2820a5be5fcb0a695b9581d6068175ad76b59535097c25e4fac7460eca0ba441c6d6169a05d097d3ea1d288b60cc825d411c13a40f8a7a29c8a66411874a803813290b425f40f874a825a00e3c58f927f28f9a1f3825e168813a7a7a42a8c491054fac6864fa564308396414fac2b64faa0b30aa93ed4fac68e0ad93e90ebcb0e0eba0b14fae152050a1162c387968a78b023e68aca2d0913644aa0b20aa93e982cd94e539c20e539425f014803a00a804a09755b759497ea56d970a5b285131f385111cdc2aa80745131cd830a144425f803825d829e20624c60a39278f7501ec07e01e85d9811c53e14795e17f0cee6437581b0b79819574c72a57454cb1d794c97a3cd8e7475c770b78b8e0b48bb239d85cd174c692174528f1df88c93cdd47e1ca9459232ca4e8118b710f5c8ca0f54987020a439199c6663cd49732618971133c4ce7a352672849c75480c3e24a3430713e8305478cbda4804c6312f8c61356cbb635651bb81792650c1c306478416305e80560584f1f3c79fc10cce1a20cc821646e5bff0a795a142dc2b60af94c5286db027438a1a74b507f6ff9b2a0de99a9394ccce26c4a973a190b63948a952cde1963f547731dc907d263c98e3518b357bcce527bc60930af9421445c2b25444a032808b16445608f0ac9499822ce7e198a0013fbcb0e3fb9e49788c2b24f45cf373ca16e78860833338cd65695ff30519eea0448a727a556f302c80ba7a850f743d80468a950f78a99ff2009804202b9e2d3cdd0f619696f118dc6363cd5aa77a79e15556d55a6a9607312e84be8d86053549829a4fe50731db8f35216c9ba31180de2169071811e13282554cb09494c980dce3a537603338d9885699c13e60f4e8b6998e89804c2a60ac93e5183c61218351c709091c5699e24e2458d3554ec2a64f249e32789292474cdca54e49574749a662555fff0ac93dd7fac2b24f65e4343d8c5969cda724f35d9b0aca2895e9cb267858a662d74f372c58f352b6cb267908b5d166c59a0744a5f0ac82a64ee496325989622978ada2d74c8320e8c81121e236121461b76697a5185c6161865fe324789f97afca062f457b710a90cd25cd7b65ee97ce25c97d971dcb3e0918afd6bcdc766bc8a1a72257a77699a2e2139d95261d7a6261534b0a18e0d1d4cb3e4d243d31d087520f450cf04690cd78ec1a60025dfb78e9bde83a9ce1725debe7259bdd768ddfa7389cba0e499e174cdd326d899e20e09ce1455e48e76891557f5c83a27e5fd306a9da97a3cc222549e8d45ec0b245e569f2b8969d7afdc967af9b611adc5e21ad96cd575c90a5754b6f30b8b6d753dba2706834a7555c137049d4d0fddc6675583f66e05fbf26e86c97c8df229179bf97c8df220d3a2926e05f2365f834a6824c630308c617b5ded67c89d520d29b9d7ecd83e3835f872df8339766df86766885268a5f87210884668c5eff7bf9db17dfd97e68d83f66725f237c89ed571edc7a76a5f6b7da9b9e65f83926e05f6b7da837a0df9a317dadd520e09a097cfc19206780097c8c3660d49b817bdc3360cc8b7e0099009295def62955eff6e783f671f5ef77bd83520da997d7bddb9e68c834e7055eef09a85d57b5dc166c9837e6fe5ed348ba28d71edc7a0fd9b997afc34e6785e6f06a99e1798dbde0da99e178ede3a0d1835e6e75e3b6c98376705581f0f883d14a3d81e4a385225785e2f7a79e950a5de9e0a55e232a9863d5ecc1427bd40137b980110c8c3225ec5dfb77e9a320e19d5177ec38e0e29a09768c1a69225a9b0679a99764c40276c57035c0896903dc0b601d80f574cdd3265f838e6e75d330dd837268c5c9791583720d199a5721c83a)) (q (ReplayFast.packedGroup 6 0x4bc80561f88516266e3127f647e33e78051145d2f24ce93264c388564cd42073e5805328292f201587e201482061458d5a4d0933a4c9931638e899a4c3916a2894fef4bca0364db4d5b0af8205145c0564708a25081d2f228280523ef91d64bc8a0a014938e4e982064cb8bae2e28e7601587da1f8854a4d98a263569206145916a4a793525ea87ea7444a274bc8a0a3ef8053282805211992f24e982060398bae2e28e760158ba62e692224758d2649b89c289644674ea80e61e680561f78cce335939e3599365051ca0a4bc92424eb40530398ba62e28a0a0148d26051879a4bc8056488926e4a2896e270846633393ae4e492fe7a28efa1bd907244c44672c38a0a4bc8a264eb93924bf92427a28efa1194a274bc8a264e58fee4c04a272c38a9a2d091321db9e4a28992e92c5ceae74b414728280524ec80e62e98b8a34992f24ed879a0158532488926e270935e3118b15014c0e600d805247581452edc6861674a0b3bf8a0a1f88b3e2bfa2363e08f8600d804642f93228ff454b4bc93a615292751d6c0562eb8bb61f78b8a2719e9a3748759488c03601480e6051520b67d884e74351d701591c31f78d65394c8426914b170ad923248892522c58e513fbca863fb50bf0a982be49d503f48192c203985021e648b72318fca24c479b492879a0ad920a42f82428db903e1e6943a3e1876650f88ca3e68e3a50794363be89be47091d622d9429492c79a3e4a091491cf160939ffa1b9877a810504b090a0660159049482d4220af8799470ca862c192d142fd3be1e648b70759f511e6c8b647094223e3a39a2c9928e090910209b879a075a47e92190be322a056180965a2dad1ea2da51c33e788b722da35250c48b750c8f925a6829a551920a22da3723e1966e598903e3e6943e1988e7e38e8b163bea05669581d64709f521db925e3cb520b8d491bb1d288c918cc34a705458730485861a284c218c50f338d8f2a61546eb0f186e942fd03e509883a3a2504734d891628e503f40f968e91e82b250b503f0ad942d35dc4fa35d8e9940bc4060fb9c7e7228eae719501b5c6a31a5604f37265898a5d24f0f3c39d167488d927494f0f3c38da63669d293c3de8e7464e9b88f8da236b9dfd35dcd9e36c9df52b3d89e6979f163f346270fe9a7908bc22e18983fa6584aab87d95312a3d532046a1f60f69faa35da329289c5328af49fb5399515268ca9e849497318785cd039cf8603945135c185111d6e0164af97f5039cf9e039425f8d6825d0ebc0da77540e73e480e60eb88b680246cb09386e1144dfbe5ee89a25f343338d6813a04c830e0c886410c3c13a8c9425f0c8a32d039c0e60eb88b63e6a2e1039c3ae22d814203990be28940e736281420c389fa3a983ae097875a25c8c4a32180fa2a386727589a1a03986c90c3c1420eb825e81288b63a7875a8d68a8e0c381d60cc8ab204ca26640b43332aa8ea60ad83321dc85110cccea63be973a1c795ae0cc95a10c3c25e0eb875a1f48a8e25ca35a3a7814222d813a04c842e10d8ace2cc830e09b87da8c54acf19c8c4a3a982b65ce95a27d78cca75b4a8f0eb875a09787d20508d8a3a988b62a38aca2a6a12644e919a6988cca263c2aa4f543af3e783ad25cc25e3a643af3e489728dca00a25ca3720eba01e0eb89723c3898e56e8ace3e695b12b3c1fa1988b320978f3604e814255591ba568851e10b843a491498f0eb829a3c343af0ada1160ad82aa4fb8a9a1e58f9a050a0d60eb93b925cc98e09789724e9970a543a00a1d9901a4118f361f48a6629c97325b2929675d92a525cc98e0979c762b381421d98f9a406813a3cda3621f482522998a7229e82164a59d7603ba11283289f28ac8c8625c929a7009d620da9a152b3c98e807903e2639fca3e6903e2638e7e198a0220a695ae0508ace568503f2638f0f0508a8d263c25e71d8b021e5903e05082421d98f9a40682520a3813a3cd87d22998a7213e929675d898e0ad825e1f49296090828e04e8252050947e4928aca516830a411a0ca43c872a27c9c1d263cf0e26382b6520951a2b2865e5ca498f0ad8aca53983ae312920a5109472263a0ca51b503f80290be0ad82aa4f193de3e6903e197a1514b4ccca119a0cd3f1cfc60f752b33699ce14aac5da07185cd4a9c65a574529b19c865e51d52473329cc93cdc25e1d89f0d3c3cb0a2c194dd392c14a06d425f3e18f9a09745135cc956e0829725097c68e3e78f0e8e88f0e09795160ad97e9097c51204e8f0e22d825e1f187ce8d89f4e43c8e4a14f80da0ad99e64e993a25c2872a53296c9392d47e49292465328f36392945943cd7320ad94a13c3cf9e4a685123c3813a4a992aa4ac4f0f4a681421e590f214481424a6813a0978c4a4fa8f0e4b453eb3c394a54a6cf9e144a372050929a22d864a1e596424fa82b657c963e5918e7e2b353eb4fd940a40f94054a6cf9e4a681421e593ea08382b65f353eb4a68512050825e04e8c4a4fa8f0f14fa3721f18f0e) (ReplayFast.packedGroup 4 0x5700d82da7fb405366e9c0e0de9b39011dd820c0a3de40240372828036014a2523ae403705180e601492f200d8ba62e68b8a011a2668948056119923a2ac854a4d491d603c8d2631d999e0379a6d051d382015e372014c052015814608189d64744207051875a2e28a0a2e9a245051c0524bc929208181461f8a2c9051c51628292f208180524a48bae2e28e760159fda26681464d5935a4d78cca2609a0677086f24ba414701492920818516282899a68187de14592f21f689c61bc8146332907a76787ea4e541472eb92f22e28a0a39d87da4e4814620649c74bc92fe4c088564bd499b2e280520159fda1458bae4bc8a0a39d93723fb936e4da93463119dba1bc9a064bb47df0ac92511d6c7de8e4451728285164d080e61d687df0148a0a2e98b8a4a489e2349475b1458a0a4889341145c5161d680e62e98b8a2828d260149292488475b1458fba014451714592f24e29339145c052145875a27880523ee93151d6c0522eb92f22e28a0a39d80562e987de266875a4a489c67a6817a3e78d268818f6e40f84362dc9cee7409c5a1a792e1266c5160148f9e4c547e32e280524bc899a01545172e288da0818052)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1705716888382521411653671),(2,14317174956040),(3,52260007),(4,7017952859361398823),(5,55399466),(7,7614279932783750),(8,14315832778760),(13,195),(17,4404043547412622508),(20,2198483045991224726054),(21,11770663865476),(23,32123213479),(30,32797430405),(39,7433265167522312),(42,10351840516657191),(47,8423524124418703),(57,98989),(58,969752651428557492742),(61,14459190201993),(62,102537),(63,26881102468),(64,8811239545853579),(69,33612211339),(73,4512023838823888015),(75,27702433451),(84,14179574231055),(87,16449637535366),(88,6168419049741956),(90,3735818307338051204),(93,4566455713056529050),(98,27694546063),(99,1244544569842616847),(107,8317819975393801),(111,3465172475251024423),(116,12252775786643),(119,8812407777757850),(121,18977855377924),(127,7507624615810182),(130,16265550367),(131,8459658733853248),(132,93843),(137,25684168335),(139,4257883674913036825),(141,20081802234372),(142,6146009968129091592),(143,2199422118262034716728),(148,49888915),(149,1912738515754624294532),(151,2272451012076802741380),(152,8882986581084332),(158,27426903684),(165,1792762621682010100868),(176,16455825729186),(177,3699591022661129),(178,10278584881795109),(179,21043475934259),(185,20072003291652),(186,31327604361),(187,20075359784997),(188,20075358734852),(189,28642218644),(193,6485212725006887),(195,13356185765015),(196,8354667478227141),(197,30644963373),(198,20218437193225),(199,10351222040579590),(200,3501244099297088644),(203,586227236880787430946968708),(204,4438380882962505389),(205,30917876903),(206,30915776134),(207,30917873286),(208,15829952974470),(231,5370334960285668901),(232,10492578945065515),(233,2001149307240846345),(234,10492234943190538),(235,7332116798919193),(243,12805221734026),(244,8246431611443371),(245,7226772282759339),(246,16105367230090),(247,16105367754378),(253,4257883677040603181),(261,6803665254698661),(273,271300924698901486188122151),(275,4476242228448692886),(277,17074704732902),(278,10351221367918095),(280,1913118077396995599),(283,108180),(286,10492441772709391),(287,10492579216119851),(289,8915892855182468),(290,33604335282),(291,20218434833935),(307,8460704583865999),(310,62738063),(319,8456229592785432),(324,16522792767569),(334,8459668279574577),(342,32946117292),(346,32262677037),(347,54353567),(348,17349171300977),(349,21035958691346),(350,20080732949013),(351,201515),(352,20285677914628),(353,8777358155542191),(354,17350658477780),(358,16719541774483),(359,16655125669522),(372,8742517647959188),(379,25682597543),(380,33349820649),(382,2328764796420014506014),(383,25684435627),(384,215893),(387,7614282086576823),(389,7614282085002919),(390,8177094318133820),(392,7614282086575795),(393,1570932611300325607438),(396,4185188214860173861),(397,2256100636117727288),(398,14525359287986),(409,8738942860153369),(413,4403690527253647421),(414,8177296181584425),(415,8703759729908894),(416,16315023723145),(429,1774244517161117967915),(433,7755020111804075),(434,33604335274),(437,25550480554),(438,7755016348718730),(439,2337916957214335112237),(442,1182384329754120334156932),(448,8882779749196492),(450,2237308258629995012),(455,2328765220006869123102),(456,6768205737049151),(457,4511847916955588779),(461,33881668732),(463,2183723905202792456),(468,34012239035),(475,213885),(476,25147043502),(486,88108),(487,33887212243),(489,70217),(495,13409720869089328),(496,17144083741872),(501,61186697),(507,13694218962229291),(508,16930000950927),(509,11406619798702596),(512,55939717),(513,2021455024096299524),(514,14595962014340),(515,15695472822345),(516,15696547383940),(517,8811239544543386),(519,8330244035119),(523,16592452820685),(524,4548371017213782220),(525,15833585258121),(527,199475),(530,16039743163045),(533,4406376756714057),(534,2183901750667260436),(535,16309915047562),(540,27425575556),(554,15970888681608),(557,4241138670649051290),(562,25550477471),(563,8812479994764970),(564,4294759441364491396),(565,16108059989642),(571,121509),(572,11688991352199753),(573,13412679838374474),(574,16311525660298),(577,8050397425685),(584,34007774903),(591,3970570573867218586),(592,11759358618407983),(593,30254926009),(597,8600558007853),(600,16385489084046),(604,8598136953851556),(605,16522789568561),(609,28103217798),(611,14040005122072),(616,24206058496025),(620,2039434103625912880),(626,1140123200426475392943258),(634,15421268400201),(638,4476030500225450008),(639,1154960796321025652272),(640,7516410621380039706),(646,2254761083292252940848),(647,3753197520692457993),(648,11969020535539732),(653,28642218681),(654,30254925972),(655,127701),(656,16797136160916),(657,10281332988987913),(658,62486199),(659,62486175),(660,8742243837465118),(661,8174203805136937),(663,41452072),(674,23376050819604),(675,4257954940778006573),(677,17141800459938),(680,7330466882428973),(681,6838365632402564),(682,4257954459473233965),(689,16731107334316),(690,16522792706584),(691,4186670233074835497),(692,7642403933415576602),(694,30253596302),(704,33344825433),(709,2254760375819870433840),(711,28361700494),(712,59087561),(714,8775229331048584),(715,17416687291012),(717,2143143377549797691945),(720,24202299093072),(721,2201175560589974042),(722,25550476436),(724,4295746193206367394),(728,8882986581086924),(729,586260312361920717789430946),(730,14786042474562107),(731,17074703650469),(732,49108127),(734,8776605868591748),(749,8527905917593234),(751,16524544678060),(753,59857061),(756,62236869),(757,20080191621641),(772,25550483114),(788,2217651559315804569641),(790,17068247773736),(792,27693764239),(800,17073763371081),(801,33349030600),(802,23381431069204),(812,16451657373322),(822,28506688165),(825,12815647305127461),(826,8777776389260450),(829,4367980190405057186),(832,4367838968524921506),(838,25550480427),(842,8460567284127789),(843,17349582624940),(845,59091664),(847,16452051345033),(848,33333740089),(855,32939022533),(857,32400841414),(861,4295746327935244337),(862,8531072656442530),(863,60651183),(877,6633704478092608077),(884,16662251265698),(890,16452052925583),(893,17074301014193),(899,58818718),(902,2237698385010260524),(908,33081648827),(911,4185826495331062281),(912,31455797931),(913,18423023689),(914,18710911803400),(916,2143249838917807275016),(924,60141781),(928,8777913827689634),(930,59091656),(932,8601441393008290),(934,2199422119911302156337),(936,8140671397224086),(938,8636489144574668),(940,8811239546357805),(941,2039504469950226446),(943,572496741761678349201456),(944,7516303142908367898),(945,220001),(948,17005033648815),(951,2328621562773196085402),(955,8882986311865004),(957,4367592539002068642),(960,8918925657080994),(963,4295746327951761968),(966,30918659735),(967,16174627511962),(972,53565093),(973,8458018987744832),(974,13378667731272252),(975,12956454058760752),(982,3970781954711303318),(1003,58803752),(1008,16799419706004),(1009,3970569195446154378),(1010,16318114931866),(1011,14311925762056),(1012,15696548432516),(1013,8175442374248489),(1014,208749),(1015,64316069),(1016,16524545215688),(1017,8883537141147827),(1018,17279518606498),(1022,217873),(1023,219921),(1024,221969),(1025,26666383713284),(1027,22280832846357),(1028,204565),(1029,2328621563323487983770),(1030,2069500657040919396415),(1031,4511354643719214746),(1032,2180901626364667392041),(1034,201509),(1035,2254688603069809451565),(1041,30254930580),(1042,14663198524575),(1044,16524007018663),(1045,1107159247597303021520026),(1049,213805),(1053,49102486),(1055,1755761188222182904358),(1056,181071),(1057,8175442374234153),(1058,25144671894),(1059,16520080302632),(1060,32805857940),(1062,201533),(1063,204605),(1064,16934037429895),(1065,17005177570466),(1066,2237308258629996581),(1067,163623),(1068,208751),(1069,33873262689),(1070,17413457933999),(1072,20563782562860),(1073,62743211),(1074,16654587995195),(1075,27425592969),(1076,166693),(1077,16799417866388),(1078,7588327068161577540),(1079,8174891275718697),(1080,213837),(1081,24608595591),(1082,219981),(1083,3983405556732973),(1084,456165143212910227812857707056),(1085,52510345),(1086,48053914),(1087,4293630999095958058),(1088,93855),(1089,15143835366058),(1090,4511847916963993754),(1091,4186670913416106544),(1092,300343515571110536610863144),(1093,17347405463617),(1094,204595),(1095,7444245549811274778),(1096,199535),(1097,61164077),(1098,215929),(1099,49901215),(1103,61186757),(1104,16383070518923),(1106,201581),(1107,66431689),(1108,77449),(1109,23659614268),(1110,203625),(1111,28495620136),(1112,12806296000167),(1116,26671762928684),(1117,12885122160547343),(1118,16934037426823),(1121,29712021170),(1122,15695473642133),(1123,13081847623334),(1125,7779817134639),(1126,217969),(1127,1192254240139462869087898),(1129,4548371083773965999),(1130,203559),(1131,20493313791503),(1132,4457805617201508002),(1133,34022742229),(1134,25953130655),(1135,2180145022593368354871),(1137,29581473439),(1138,23932512403),(1139,4186670920545378345),(1142,10281058111080964),(1143,59078292),(1144,25097250821669),(1145,59093200),(1147,50674728),(1149,65389264),(1150,2143142813759340562441),(1152,25815441965),(1154,2180252824615445107248),(1156,8354667072948872),(1158,32124522121),(1162,2678969353654309),(1163,30659676804),(1169,15146519717036),(1173,529875341137308909849092),(1174,6556962062936210),(1175,4548088094279129696),(1177,34022724755),(1178,28641948325),(1180,25303962917421),(1182,8605121944111),(1183,4256613390003505724),(1184,23130361487),(1187,49109151),(1192,8776878598490248),(1194,32797444243),(1195,27291900075),(1196,4185540683639322672),(1197,7895339352758337),(1198,17349448422060),(1201,17349582608037),(1202,8776879538801860),(1203,3176313734648058376),(1205,2254762350482360162346),(1206,13357122403989),(1214,12955628752388656),(1218,48328351),(1223,6556816410702905),(1234,15418973039758),(1235,32132910735),(1240,2256065243031828024),(1245,16518620176438),(1247,2180467588098120782405),(1249,33610372250),(1279,13760165368344),(1285,65631907),(1286,24205521631312),(1299,20075359783428),(1310,32260022326),(1316,1903369300980946984472),(1330,6839054574894724),(1332,14937676148390),(1335,28507678796),(1351,16106311735467),(1354,6131381671790948437),(1355,33604335251),(1356,16241463478317),(1358,12803046143000),(1359,64347881),(1362,2328765854432342132884),(1363,16174089332370),(1366,8315625535494192),(1391,4476025953465713177),(1393,1700275777848295575077),(1394,62223531),(1395,4403828864796645421),(1397,17208108747418),(1398,34022746348),(1401,45700773),(1403,17209580414122),(1405,12531011235462),(1406,3176525659471366676),(1413,14252499100335),(1417,3176524833227033096),(1419,1810957439385584294437),(1420,7895059513266784),(1421,3320497155124253221),(1426,3970570573867480747),(1429,1700095637231528856072),(1431,30920232591),(1433,25953136816),(1434,33619827902),(1436,63292105),(1437,27295045803),(1438,31319215759),(1439,16448965138058),(1440,17271987721866),(1441,30915776143),(1442,2327971456855651418142),(1444,199463),(1445,14039999611422),(1447,16245767637147),(1448,13237930102648361),(1449,8777844433973413),(1450,4185540683907758128),(1460,15421642156063),(1461,4331844944100693134),(1467,64073941),(1468,16935246172807),(1472,16383070513294),(1475,4186778676689408521),(1476,16524806544547),(1493,4476242710562439358),(1495,4548086718262444077),(1513,30253612191),(1515,1035020967604187580937),(1516,61184677),(1517,31863166601),(1522,33071920815),(1527,15417622183993),(1532,16731107859630),(1534,17208109800090),(1541,8385998716747406),(1542,64057507),(1543,16105367754285),(1548,13080231231108),(1551,23530651268),(1553,24744119455),(1559,14525352717454),(1566,33747742928),(1567,2328621563323487967386),(1568,13080368858766),(1569,17143959761079),(1570,586208347883935445650588826),(1571,4186354674855645225),(1572,3356811069925112856),(1573,13701652745348),(1574,6837817086647940),(1575,4186670233060135433),(1576,4185541234463371824),(1586,8599510254410288),(1608,17209454072986),(1612,8389851825363505),(1619,13237654151786025),(1622,13357128957589),(1625,16934034287763),(1626,17350658479828),(1634,8882981849815576),(1643,34021169300),(1644,28362481289),(1652,1921998196476869644842),(1664,34021169307),(1682,2328764796423772602426),(1683,17349986081452),(1686,16455282543241),(1689,27560592543),(1690,4439754863674731657),(1692,4474761657628786712),(1697,4257390680574286350),(1701,17205419663021),(1702,12113708087344),(1705,6838846670836868),(1722,3176525669672703001),(1723,27416660013),(1724,4402421075440597034),(1726,4402422453604756033),(1730,4041993195888869415),(1731,4402421487757457456),(1735,1893942594608318991),(1740,31327588998),(1743,43862665),(1745,43327113),(1748,32122948239),(1749,31870765705),(1750,7402829030446730),(1787,16236883769393),(1791,4042413748612268569),(1793,16245742139441),(1796,3753480243902445609),(1805,2180901626505864466473),(1816,8316592448919611),(1822,4258728101975980077),(1825,16520780027977),(1827,17349582624945),(1829,6203878968162345),(1844,2198916021365824843825),(1852,595709342751437119426204292),(1868,8174890999904297),(1869,17343119423552),(1870,49903274),(1871,4295746328354415212),(1875,4257883402175281193),(1882,17209452237973),(1885,14871640497319),(1886,2199421273837104584760),(1887,23395376774),(1888,8601641915870372),(1889,33347719880),(1890,3428939450392531495),(1892,4259567977453869605),(1894,33864349761),(1896,8175442366330921),(1908,2199422119913181192254),(1918,8174891275679785),(1921,10280714513697284),(1922,8883535528165553),(1923,8777841881485974),(1924,27832180383),(1925,49888918),(1926,17072545414264),(1927,8390129546748476),(1928,13765120655902),(1929,4406446555965972),(1930,8742592823282888),(1931,6836922118378628),(1932,8883537142993620),(1933,25543124622),(1934,14317174956081),(1935,6561611630827821099),(1936,17068247806521),(1937,70278),(1939,17418838718651),(1940,16383207117454),(1941,49110701),(1942,17411172293279),(1943,2039433621913493545),(1944,3176384103393026089),(1945,41756302),(1946,213845),(1947,12112902780976),(1948,13353362459780),(1949,16455553885338),(1950,128660),(1951,6838846670838916),(1952,8847113526539938),(1953,2125489689979423114394),(1954,47270111824),(1956,24607800974),(1957,41757838),(1959,6836922120737924),(1960,16935246204054),(1961,28101927598),(1962,28368792755),(1963,8883537143515285),(1964,1750639676395390996),(1965,174925),(1966,203557),(1967,62236357),(1968,51730597),(1969,14321487261326),(1970,8777846453801656),(1971,27690344073),(1972,15696680793220),(1973,8175441031493673),(1974,8883330312688812),(1975,15146523653786),(1976,7755020110751403),(1977,199467),(1978,8811239546378372),(1979,32807150756),(1980,33619830455),(1981,12530343825061),(1982,61170341),(1983,4259572526912403501),(1984,8882986310260899),(1985,33616916127),(1986,32941109914),(1988,21380010631),(1990,48053902),(1991,27425578628),(1992,6485353944873001),(1993,32936921749),(1994,39132809),(1995,151333),(1996,2273281190503383665302),(1997,56732356),(1998,31455795371),(1999,27963232271),(2000,8882779749193841),(2001,2183901958441824276),(2002,2217796525470205970568),(2003,37556868),(2004,53821076),(2005,17211733940890),(2006,7226149638835332),(2007,4548370188808046740),(2008,20081802235941),(2009,20079520532996),(2010,8175440755718185),(2011,28507736741),(2012,7753916700240006),(2013,917894696594268122326148),(2014,16383071558791),(2015,4257390679756397064),(2016,207685),(2017,30781558406),(2019,17273598859435),(2020,16383207118025),(2021,33080048827),(2022,29584632453),(2023,17349582638764),(2024,17143959761080),(2025,17074301002407),(2026,17273598334602),(2027,7190819084730399),(2028,15418978550916),(2029,3523669570902053),(2030,30917873285),(2032,4492106454648557609),(2033,16655125669531),(2035,95927),(2036,16245742139401),(2037,16522794080329),(2039,85641),(2040,16524542845640),(2041,11689816658844234),(2042,14177439089182),(2044,8811238732676740),(2045,17074703682757),(2046,49903282),(2047,14589757522462),(2048,4406377427791892),(2049,31860293291),(2050,33344797816),(2051,49903267),(2052,32253730881),(2054,30113610810),(2055,15417631883318),(2056,16522780663904),(2057,7332601490144943),(2058,16042699105430),(2059,2291836020968150114966),(2060,17142344937077),(2062,15696548432533),(2063,12528190827142),(2065,13217523073073),(2067,33080071870),(2068,25811255336),(2069,4406372991004180),(2071,57767572),(2072,17074703671945),(2073,14250881662618),(2074,13378666515169851),(2075,13081846046381),(2076,23533014687),(2077,8460703375923343),(2078,57753236),(2079,66403988),(2080,4330644128664934942),(2082,4406372990726676),(2083,15418152485434),(2086,17205822317727),(2087,8847524773337796),(2088,8671739812347030),(2089,3970500136136694955),(2090,27694538374),(2091,7507628377325204),(2093,16314218419850),(2094,29712021162),(2096,32805857988),(2097,8460704186473646),(2100,24202298040397),(2105,33348770537),(2107,4185333226927053350),(2109,33349031657),(2110,32123738283),(2111,8174891812573229),(2112,17349582638796),(2113,4185825808144715817),(2114,4404040660652468370),(2115,4548370673212692680),(2118,31326309001),(2119,31455796395),(2120,25952075406),(2122,31328406153),(2123,8882986581084364),(2124,32123213455),(2125,14389802781321),(2128,6486037373407781),(2129,4186036773160776233),(2131,16311526184586),(2132,58801192),(2133,14177456166025),(2134,4440174804092930710),(2135,10351427123695119),(2136,27690344070),(2137,15418974044200),(2138,10351839440555529),(2141,8460705124688527),(2144,1144918902468562336425092),(2147,31318429318),(2148,31318429321),(2149,24473325193),(2150,30915776137),(2151,6561154026617987628),(2152,24473325199),(2153,8881880740460608),(2154,5282589336656201772),(2155,10492439491008010),(2156,30917873289),(2157,31320526473),(2159,8385998717784711),(2160,31320526470),(2161,8177644760797319),(2162,13287603134639),(2163,15417631861784),(2164,7893827530813993),(2166,33348244198),(2167,33348244135),(2170,30646815369),(2171,31317904009),(2172,31320530087),(2173,25010198699),(2174,17204477517455),(2175,43848324),(2176,16315023723140),(2177,62217387),(2178,13207175450655),(2179,8809174864835733),(2180,7894102409771565),(2181,4548368742997065768),(2182,53565575),(2183,1116585389422719347036292),(2184,4511354648426001551),(2185,8460566472516267),(2192,15421658409025),(2194,17349582640356),(2195,59091652),(2199,33484286660),(2200,4258728515105497133),(2202,23395376777),(2203,12528190827145),(2206,8600133716494996),(2207,33484286612),(2208,48062111),(2209,64078549),(2210,17338547077656),(2213,34019569327),(2214,57780923),(2218,52502153),(2219,16040145816196),(2221,8742248823232684),(2224,33349030563),(2228,12875286273702),(2229,15489718126728),(2231,591367759433265238269997),(2232,32271055984),(2233,25952346287),(2234,48318100),(2235,47270113357),(2236,16311526185131),(2237,16593392081606),(2238,26887393924),(2239,31998188233),(2240,8883536471118540),(2241,4548300304467204286),(2242,4548300648469600446),(2250,33616916143),(2253,12875286273671),(2254,4403828865601927213),(2255,15143835360428),(2257,4349860169929296560),(2258,33080047279),(2261,10488934797694479),(2262,25549696675),(2263,33616919735),(2264,49888910),(2267,109210),(2268,109215),(2270,12805221734031),(2271,16105367754383),(2272,27694540431),(2273,16386830994574),(2274,2300951271014707333256),(2275,53565603),(2277,18973426985476),(2279,27694538377),(2284,20081801185813),(2285,61190793),(2286,6561154026619312172),(2287,71305),(2288,8671190059674791),(2289,8671396218104999),(2290,10492441101620746),(2294,31317642895),(2296,2309813579994122501775),(2297,14388186930348),(2298,8424211454728346),(2300,16378903742094),(2301,4548371017213782188),(2302,4060607032258794630),(2304,1755617073029946302505),(2305,2199422118674351553584),(2306,32262674481),(2307,6732333229624462),(2308,27694548623),(2309,4511953470075001003),(2312,8882986311865036),(2313,6803732065968170),(2314,73353),(2315,1163698193149439382459524),(2317,16313948932745),(2319,39654020),(2321,17415610668186),(2324,32128199847),(2326,1755436854615883403814),(2331,3753480931387678761),(2333,8775780294815382),(2340,30646815381),(2341,2328621563667085351066),(2342,30916562575),(2343,17281662946454)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29299,get4 s29299 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29299 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4634f0f7639c720fb9cd53a6cc020984d7749d828527ecf0e35d8daa3a648cb30f8bb913fc4fe27e83ad13fc8ca54684fe03994be4e793e61198f8e44081d6545947a195a05607e94fd27ec4fe03992d9232c4fe03993ae52f44ff13f8f8213f8f8643544ff46d939e4f989fa52f88ca1e3877e51584fe527839a4d9856270f50d743594bd232c9fa52f91b64e793e648f910223289d651e949e342998a1c49d8d27ed39e4f9923e1e58f9e1d989d627e51b74e793e64e991b654686f61be949e52f874a23251b74e9939e4f98f8652f86ee1e6949d435c2be0eb4e6f07e8e6e05090d646d53a703994be4e9951a4ebc2be4eacf820eb53a703994be4e793e648f86f25278b721df83bf0ef813a27149fb3e489f94e7c2aa0eb8f9e4e753a30d89bdd4e7c2a652f52db0af94bd0f8c3e24b6539b0f89f3921cc3e221c46870f886854b4c3e24b440470f880454a3c3e27fc42630f8826141ec3e241e500b0f89009491c3e24914a8f0f88a8d1e6c3e24a3430f0c387990ccc3321e6539781b8799039c0e61e653930f89f1d232c3e2232538f0f89f9d4e2c3e288643d30f883d1433c3e24334bc70f88bc54e0c3e27bd43d70f883d5497c3e249753770f89a4d4dcc3e26d64d0334087994dbc3e261f485f0f8885d2efc3e22ef47270f887254dac3e29054eef0f88eed4d9c3e287d455b0f885594a0c3e24a0535f0f8a40923ec3e223e535b0f8a49533dccf61e652bb0f892b94d5c3e287a48170f888154d4c3e28fd53470f8a3e54d0de5a1e6533b0f89fa94cdc3e27e3532f0f8a3794abc3e24ab53270f8a38d4c8c3e27b653170f8a33d13fc3e213f501f0f8901d4c0c3e28bc4ac70f88ac54bdc3e28ad524349087994bcc3e287b51bb8608799422c3e283e4d330f8a1311fcc3e21fc405f0f8805d34bc3e27b04d270f89675347c3e25a04cff33f879910ec43a1e6443310c8799108c4221e6442f10b879910dc4361e6442b10a879904ec13a1e644271098799107c41e1e6441b10687990eec3ba1e643b70ed87990f0c3c21e645570f88555157c3e215743cf0f883cd158c3e2158454f1538799344cd121e64d0b0f88d2d1d8c3e234c43db0f883d91d1cd0a1e642fb0be87991cac3e234946db0f886d90ecc3b21e643bf0ef8799140cd1e1e643af4bd83ae4dda0210ebc5024bd939a1ca87468089e124229832275950a2998a7a01d808e27c881a59388a60eb472b4bd85021d8972e80893025fb92f6039879a140939a090a06627597da25597cd140d3025fb92f6039879a5b185024c595b246e972e87d86f61ca92f146ec0e646e53170a695094c3d24a81f53033e192f54bfc0e615752f75e382b254252f30e6a42671c52ef3a08ef14bac0164ba83ea0f9984d4bad8ae0fc98494b8c6de046843d49fdb0e6bc83ee49f9d9d2edc24e0918bb54b6c0860999f567ba52d73eaa1dd3abdd563ab9db1463c3fa7104c134638c12748518f0fa840672b4b172c5918e0fea33a6289cb9463dc5a70e8eae713420f27e918e08395be5fa518f56982a25f34c130fe9c4d1d0c20e5f946872cf826e23b8bc63029a01105c7421a18c12105918d004d69200452d30469b5a88652c309a9d694afddaa6e6840273746eb32d8bb9190ce8e2a9864100dc0361ba430f00d830d097c036097433300d833105ac03605a52a700d94c93bdc0363bd529f00d9cf10c8c0360c8529b00da42d4a5c03678b429700d82954a4c0366224b6700d8b65340c036340425700d82553a0c0363a0528b00d9f7546cc03646c4cf700d8cf549dc0367a7526f00d9899494c03665649cb00d89c9415c036415524b00d92d907fc03607f524300d9f712a9c0362a9523b00da0ad48cc03679f522300d9f5935ec03635e4f0300d8f0133ac03633a50a700d90a53fac0363fa432f00d832d481c03679c51d700d9e81474c0367a14bbb00d8bb9016c03601650e343888f1470d3fe5358c4e503516b16b86d542fc3ea4b54b177488b16732507b2e39f0141cd9726c683626d0503f102903e687834a66d503f0de834e702500b5a9a4913fbcfee6f083f272b4fef10283fa6d34fbb3ee837e58d4fbb6c983666e0463375486326e74c533148c4e31297bd3aeddee70b83667594c5331497e939dce766e79d927384e7739d83fe1029d2139ddbc21019b71356c3ea65c4c477328c467484d0f039951d31dc3fa7114c470d99bf12ebd5ae08297e12e9dba66f284066df4aab0398aaa1e64b9b1ae87d12e2d47a5bd8cca5b74a2720e8c7d282e20a54949e329b9f55275c13604f89c700d9aa5266c37a676497f820897d260d8522bf497f5708cd256a481b260881a25f89925f3498326589ae26f97c1206d7da26a97c51f8d1ca05847df3438799050c1421e647db3c594151d6d9222d747032ea8b8e2d7891e1c0443f10f95321e6454b3339c610d0c0360d0803a0309e2d04cc1321e645176a58799119cb2681e43032c98b2247142072dfa0c5051de561e640f32b7a09d) (ReplayFast.packedGroup 6 0x103d17a03b42e33e180e68b887361038dc246490660b8440f8b88d2e3108c4a3aea00a8e2807e21c42e30b880e610384120e586f6806a0ba20042773e180e60b4855213e89d604d97b28b887360228bc62e182761789db275b8dc21bd865a468a01a3b18416268a01d178cb3a0b489d60b880e63128d1a80286f6190a01a241a05e0e585ae103906a3b189a2189a01d09dc0e634b8bc62e18b823f7808a3e182d22758736154a2e25ec81362ce88da13e873a312a00a1908906126939a81785ae1789d5e6ad91be09d45e30d99c266fd9a8e178827709d93c5346dd560d99c19241cb3a0b489d6200a01a71885ae167803e488480345aa05d1cec2e276c9dea3709e021bd9192241a01a4199b1610385ae346422f1f282323e182d215480e608b89d63e793a68b8422f3e185521f380e666294620b480e64a993b2024807e08b462719691bd17ac3da2e08ba201143f708c8f9e0b4a15202292a508ccfee08c8faa3e783f6126849e2ca855211087ca1f380e68d8930a1cd8cce17a80fa189807603b873a70d46271899b920d49c091cecac22268eca64a917917ac0e61e59f2240f86f66e485ea6cd42330fd849a3e787ca8d88232854465f4ce8afd09ec24e7b7423309e8f9e0fd849a1278b2a15484421f287ce08c865e3ee86328189c11197c7ce1f284421548b2a0fd849e1268f9e09e8232039865e1ce840a7599c0a818835270d473b6e29b966e4a0623eb8d8e4c2465f1f387ca11085522ca83f6127849a3e7827a08c813e039865e4e6a0f64c2a362039862670d8cce3e18735197e36280280ee19c865e8cda1cd08cc0e67c8942240fa0f6390930a08c997a0649a7d08cc6968d880e61e585ea41f9b2e610996e6cd9a7609d890208c8cce1d493ed17ac3626609996650827617a8c1e029831e42b873909ec3f62ca85521f287ce0398fee09e90ce0219422321a0f62008e4242e9f5d3fbcf9e0fd87ca12691ed3ebdc3618c840a6e346270d9837e6cd8d8e6ce43f73e780e62ef8b2a1f287ce1898fae47b83f641c80fa2268fee3ee83664c04faf039a42a3eb907341c83f53ebe1523eb89d5189c7ce03983f62ca855227c862690a817a85490737c8903e4b590720d883fa6cd4627039938a1f383f62ca87ca8d8a15279186267c883fa10290712efdc7a2ef83fa1029b492efdca60fc9bb9266c416806462751f86260fc89992cacf9e2ca84a612485521f287ce0398f862ef83f67f7930a8d8a1521cd9472333947f7df837a6e8530b8d8a2e12efcf921f28f863e78b2a12485521f380e62db82d66cf8bbe022983d2efe1528b8873651c8cce2ef462718981924b5d9720fe9991189c6266a151ef8d8a1512efddb268d83927554b2b4c284a615487ca1f380e623b8b2a3428bbe3ec92d651f9fde7daa1512cac5520398b2a414cf864e34b2b2ca84a623b930a1f287ce51f9fde7da91ed2cac5527e98bea41492d67f7892a247892e0b580e62ca8a6a20a935a04f9205526c26a3d28f4646d85ce7aa83e1520cc02024831551fe1220a482160cf530b12485521f287ce0398f9e3e1938e51c82d660f930a7ee54731cd9d3a884546f71a9d520fc88ee6e3546325f829a662533749284653fbcfee7bf476332a8c021d841034ab933604083cd516c04a00b9aed4c0c37e6cd83fa6c64aab03993022aa54572a999660164a8b04ba0b610f48f32a29eb623c544f4e29e45190e35a19052ef60692ed402c5ba40240370b680351dae11e10f45871da8585373cdce85d43d70f580e5510c07251354070b594051bac2da1ba43d30f480e5133cdda133543f0b78e262ee44470d784450c8c2d60c84adf2b795ed095d2764a581ea0954c5b5899975199de423508666316543b005943a0fa83fa630543b62b83ee64254370d499a9199c666530483f20f99e950cd39a3498b82887542f580963a1bc960d0fdc3f650b9b421029c6d50bc3f20fe9b9150ad42a612985a101984d50ad42a0ff840a630542b642840262b53ff6ad840a6ab50d361c98763ca986919dcaea2b993fe19d9905403d0d240354175059d19509c1f207a8059508e1063ee942240f836a0e49b21508d03e841997a0d9996d507d97a0ff99dd503d41e508940e65d5423100840665f541f67d99920ff9a35505c40a6db540f10299e12ddc3fe6ec483f0ff998515dc3fe6eb405707a81f201543ab7b9883e15d82ce0068b760ea540704480c201653ff64b8afd32cd8be2bf46eb30886e905dcf0a05d494b2528cb14fddcc63639ccd0ddc3760e2837e6d943776e1837672f53f30d7a4594facfea3dd436f0db99f14f9c0e638353bf38f93be0e09b5d2ebc01240944ef2eb84ed4efc38e38f416305892954eed0a68d253b7890957e0aa977d4ecc49a125a3614ebd4aa0af94cd4e9ccce1cd539f0aa83ad4b6dfae5d64baf18284e907fcbae53741f707d8a0607f9296031929948fc77660c51b73c286c9463ccb60f650d730087293c3cf0e4359cfa0fa9c91435c406)) (q (ReplayFast.packedGroup 6 0x2bb8aea0e586a61b99722582870614287ee42541bf1d0846e1718aea2b5843a3d540931f28742039846e16b85c616e8a0629b8a72024863a18f81be005842612e990a64f98c263c87ae0b09eca885838a0e1992e86498250b0c7ca1d081be0058426630846e16e98f264287ae171993e29b8a7216b809218f863a0398a063db993a0b0a2160e28b6e64b42c31f2874206f801610998c211b85ba63c990a1eb85ae024863a29b8a7218f84ba03985c62968ef231aa3da866983a609846a0e195e106fc46e16e85ae02485de1f2874203985c60b48aee2ba83961b986b606f98ea63e98f26338e1e1a987ce0b382c244698f641783a11adc43a63041bf11b85ae024874206f843a64245e76448a0629b8a5a3bc85e664141bf17781be10e98dd179c38a88541bf1eb86a60ea9171024c7ca1d082fa039846e16b85c616e82d22bb8aea281809200586e610e990a64f98c263c98de1eb86a61ad873a69297225b3991a64b8c6a1798b5291490d1024c7ca1d082fa039846e16b85ba024842664298c263c98de1eb880206f9871200ca0e2848a6a29691ba87ca19622b47cf63e8a0629b8a5a3bc87b669247cb10b874308b87421f28f3250e47cb11b809208b8a6a2969efa21c88ad1d0d48211b473b1eb838a57f45eb04c805908bc46e0509126296873a277814216e87420b4813616b85c61f2822e02489da2848a6a29b8a7222b99b24a785ea7a5966638347cb050873a277943a08bc22e15a4743247873b2b98a6a2b58a5a24c88a66d588a11b0cc5a0ff87391afcdee43746431b086be190822a1cecd5a65d46c31b0873a08a95f91ced6260f9c3e667246c36b9822a65f46bf0ff83f26ba46436b883ea6b746330398f9a3e18d0907fd4de07f89a61d0455b00583ea62e445723b82f5104c3924b342f73e6804603984121158f4a342891e2a8892a4c88ca24e3841615692ea0f886424d48a3a0bd9e2a18c464310484560118f4a0398d0a2478aa21568fb63b5863383fa2e2178cdb236685e1115c04603984561048f9a10592ea1f485da3d883e1178d0fe1789ce9189c4163f2936e34a8f467d545e30fc9b79163e00a8b88c4a85444573e6804603984121a38f9e802a2e28548c4a83f9052115454b1b086be7d544173d4892e3424413011843d0cbc32e29443f725f998a0a8925d0cbd39e47082a258c8c5259442e38b88736152a019011c0e60118f9a157427b884873509dcaf6253828d098e3622759391097da6e68c83fa675422f01192fd05dc96e2069e5214440473e787ca011896e05d822e154881a097899626f937a275425f15482330eb82b613f422f05ea0660a48af67b141773e7817685441df42383ae26b963d05dc22e05d81de3e180e634b804625b8b2a15487ca1f387361048bc63338b822e18bf63028232097881a14488224b2425f02280e603c8b3a241939a817824e8834233534988508bc1760778f861f380e61cda00a1048bc63338c4a2fd9db275b86f6266a1d1077c5528b841773e18f9205d8b2a15487ce03981de8b887368068cce1bd9d4d077c7ce15481760118b2a1f280e63c5a2d28b88736802a1d21b28cce6e4849a06793fd05dc55203981760fd817609d8bea011896e2ca85521f287ce0398b3a585822e3ea8f4a3d18cfa115a0e617ca00a30a823209785da07a9d8207c94d23a8832e2298a7209281dd097cb3a093890e24a99222294233039a3be227a15613d88fa817892289ba02a874819e60d422f4ae8eee32a8ca213d86ca7b382e105dc5520118b2a1f287ce0398f927b5a2e225ba00a312a1068ef80fa08b81761cd86f651ca01a127824e7e58f1627841772ce8f4a3458cfa08c824e05d892a2968a6a22842333d288fa4aa85ce176807a526858e0cb422f3428aca42e867223e946d011cb2a15487ca1f380e608b825e10480462e38bfa08c8faa3ec8d164c3a00a854a2e2312a1068ef807a6bb423308b80462ff8b8e03984120978b2a15487ca1f38d0a2758b3a3e787368549ed61bda01a817890e24781365098ace02e80fa2288a5a09e40471f2823208b80e615484161ca8ca21b28b2a09884f63428b3a4dd84121f3891e90a82e23ed8d362d793525348045105c23210580e608b84120978b2a15487ca1f38faa3ec8f4a46d981a60ca00a854a2e28068c4a51ba0ee18c834a6ea869e6d34233039822e09785521f2849a4ec8caa889872a2ce8faa3ec8f46802930a85495ca2478c4a08ca05d105c0e608b841215487ce021813e3428f4a17644133008bc5097c22e0398bea2f1825d0fdcd0a3ea92f50b8d07a34289d6854873680686f67c8425f0b8822e09d8b2a15487ca039825e41e938e34292ba87689d68bf8136247892a04f84f63b881827d380c6229425f0b8855208b87ca1f380e63ea8f4a11592f6309813604f825e52685d90b8c22e15480e632a8f863bb427715480e637d8fe23ea938d08cd9260f8422f08c83f62ca87ca1f3822e3e782d2022983215484fa09d82e1) (ReplayFast.packedGroup 6 0x4d242e32ce811a4dc82621de8d25098c6c6197420f50a937107fc11a01d82da27190ce07380fa2c88e0d073c0e601181fe18f820e098811a01d90ce2ce82f6073942a0f593724a9874e1f480ee03e84e22c8824e1d4868e28d9f0a0b884011d3c04607f8262039820e0bd942a43381ce0f587c63438cba1d3476774f993262f8d8e631426308381fe01182f604681ce18f82621d992a602185d6011826208382f607381fe046876618f92a60219e7a011826208382f607381fe04687661d787c218f80e6826939a1d7904a4c399691d9c0e62aa8d1e8264263083811a0398d9a3e7a15207f82f601180e65038f923e782623e687668b8426308382f603982621f1811a073848a0f6476714983aa83d8e760e09b763639b791d3d2c217242f709885ba2e6820d098c0461f4820e03982f6098471f2e08bc5098c74e4d9420f011820e1f48766098448771283fa7374263011820e3e781fe0398f92098a009115cdf633642e31cda00a38e84564f782b61c7426310f8bc64498c0a2c5420f3e7804607f843e03987c61218c0a0839a02090824e2e18f9a0b8420f01181fe10f87c616e80e6022863e09b82623a8868e2ce8f9e1e58f9a0834ea33e7804607f843e02280e616887c682e8b3e18f8d8a09882e12edc3ea6764b871218b862ed4e7b3908c1210183fa3699c49390ce4236b92b1390dda636a9cdd387dce676c8d9e76f4b172c58df640b90be3ab4cdb8ce8cda74b4df78ce84060fa9cb1336c3fa71641ff07f8f9a3e18632039907a1d989d5115c2aa5b441ff11595ca80181fe7fe4b9b03987c61218b824e6a05e16891852c0c136509474b2cea0a51b3c0c275f43f77e18bc50f4df6e2c88cd90bdc0468b941ff23b81cf07f85b601181fe38982f604680e60f4942a073826e3d38b320fd85aa1f443f707f8d0e3e49969073c0e62b881ce1b38bb61b6a1ca16743d338980460398f4a18c8bfa24b858e801826e1f09ead0bdc1fe011843e0bd863216d9f5107fc2de01180e607f86320f482f64ba82427d589d638b87c61d243d307f8caa18c8b3a01195ca16583f60f4475757286d27d5474b1d2875676043d31f486ba0f49d81163cafa2bb8ae21b39369100c40257341ff2e6804610f81fe0fdc5a6039a05e09b939a2e88bb507fc0e6011843e2e687c60468d9a3e78f9a2ce81fe3dd908a360881a01180e627c87ed07fc0462e687c61a38f9a2ce80e63e7843e1fc85a666b83f65738b321928e7a1e5820e03983f62c08736802858e8548e3a14981fe3af47f3785a3621e68a7e1fc4d9b3c593392e9cb3e4b844032e9840a1009ced2e6c04610f8b9a011843e0398aaa4e68ba28729d81314e4063148daa3659ddd314cc5277648ff2a0a0c221888fe46243df0f7967e8134347708834673d4d5b62493cd346c2b60af93f907bc1ee89f48cb29a8a0e2324393841837e0e44cb7686a14265e4c533679de130acc2a3698d9a6f14c2b6ee8d8e6ef4bbf0d39a212ebc24e2ce92912dbcbf27cc4b533a487ad2cad0a63dd4acb3828ee63214a47142849e59a8fbd00dc25a1dd952e00d86e1278cff206d49a349d9289266ceda3ef44f349b9e65138c0ae02d84e246384f125fcaa619149234b69575155c5561428569241c0ce032a47675d48d32eb8a4521cd9166478d8e646463f0b482da10f45e718f85e5200c91e34247ef4af941610183fe6ee47cf3cd977226e973d05ac16a7de8059154c26e7e69205142cf96142808a14282d21549fb11f2c16a23447bb1de9d39153c08a4e4450b1428e121538dfe1f2849a1ee47cb06a8bbd1eec5523e58e0e1e3a361142c5521538f9637f850a79180760109fb1142c50a7df92d610283f267647af0b683ca4ee47431de824e3c793b91cec36a6c646e70b78bb255246b71bb86fa4c1467719d9bd20d399d519dc3820d4999918fc63e708834e691463f0e0943518ed24a38345e76ea9b2a0da9981142d3b238344d755782aa5ba43930d9839265b42c776c82c676744872f180e511bdb5e5719bd911ad9e24e89cb90efc76a0eaccb6327843d0e1cb721df879a0ef43574408e0d0b3c13204e84850b0c0ae016422f2bb917a4814093024809f34b809d06fca062f49439027ca060509f6d024caee2ba846e16e85c616b874203987ca06f80920b3809e62b98a6632842200586e61a99722582870619383aa425409f11b85ba17185ae1d087ca06f80920b38cc60be82d22bb8a0e2b582c208b838a0e1835619d90d230b8bba027a19a11a83ba2d4409f027982d11acc2e86da19a135863908bc2c206f80921d080e611b85ae17185ba08b8aee2ba8a0629b846a5848cca58884227b280161b9a21657f99121a998e511ac46e16e85c616b87421f281be02487ba0b342c308b846e16e85c616b87421f281be02482ce039842200582c21ee96290b0c0e60e283861ee976611a82c263498da60088e222698d511ad8fe1799812238889a64042cf63a98aa63e98ce3ca82c210880150b0c0e6))) (q (q (ReplayFast.packedGroup 6 0xb19a361f082c103fc0aa0009dbe0119ce669686c503dc0467399bee02a8046739863e0009dbe25480f6119924a06984de8e79a3503dc0aa0009dbe2548046739811285586c502ac48e011c04602a40e748a9d9d02fc24601640ab155800276f8de602a9c1a0009dbe02f9a360399daa0679ac212d8565039c42e6e8800276f90c672080e66b080fa226888276c9b1e76740e702b84b6254a0a902fc00276f990a06a819276a9ac205080bd02ac00276f921a68d80aa4d3875902ac00276f921a7f49a35000c0f67399c060009a3603d81a6739400303d9ce66fb8d3a02a8002039807e0b482c2044854e8aaa2fe855a3821d789c5000c1ae70681a202b80f67398196720845232680aa01f812234e80fe6cc883a2209db23879d9e2f2800211188da15341af6cf80a9068c0f606580aa0689b3e70641a36b09ce67208452326812202a8d3a307845a118904e4bc90b23878d49065c0aa10880aa03d9ce60b4819a4809ac213189c1048c12203dc0f602a41230489ac2739819602a9ce60489ac26cf80fa706835e76c889a068412302a812268d81ae03d9ce506bc08a0e3835a76c9c1a030a1c20849405048db4602a40f7011855610b40ab6e882ea06b80aa0489a3602b990a6cc9db20d4837e03d9c19048c3820dc834e0b940ab0bc843e06b82ea642893a02a831a706812204e9405048cc6225386ce09485ee048826a472431b02a893a0ba831a68d845e89a431b0bc9ce606b9ba20c69f2e120445f0bc893a02a82ea18f9ce61cb9d8e1178c1e10f81ae6e8990a02b82c28e789362538122261826a76791ca0bb86ba409a37e4488c8e354472f1c381a668d82c2094a26902ac93a0bc843e739863e06b82ea6e88d3a11084be13183b27069d8e1ea81a668d82c209480aa410969240a906e0bb8546767913e38740ab73987aa03980aa549829a1cb948524ec2ea0bc843e739863e06b893a13186c6270c0ae0b090ce01d8252858898327080fd24ec2ea06b811210f9ce6642932e34792d275f825a5fe90ce1b1c1a668d4123048827e1b18fc50bcc2f206b87d71f580e67a947d701193450bcdba21f59a3601881ae0ba84421299c1a85a904240a84820bc891602393911f5c04606b82ea6e89f2a1559b1201a893a3628566129849a7069c8200487d640991da76c493b6e882ea7ca9b1201a804615581ae8aa883a2269db22f38c16495448f76a81b273942e77399db259e9c1906bc2ea06ba42a68d41af6e8848e06b9daa34e9db27878bce5eb41af12381ae73982ea6e8967a70682e61069c810b9c34e018801240982e5123c1ae2329ce5065c19668d42f30bc9d9d120cbd60bb9db244f9d9d03dc0f675541a30689da90bac2ea6fb9ce50badac26e8990a1d69a3601d88ca1069c8246b905a7ae91aa1209daa1239c1a0baa2fa03d9db22209d562f39d9e0df8072781448f12383521f59db1120c8ca6b0841a72091ae41890b21208c9a1d69a3624e917676c8982362850a353a1923079c19260c75a68d88ca1069c826b091ae41890b245d9db241691aa7ae804601d9ba215989828be888e5109d9d260dac234e990a70684f6123834a75591528ed8aca3b49a69232c046155475b0359ac20649a35190cbee50f463b4ee83d90f8d2ea0f8463328392ea0b68caa2ee462729b88c915accee33f832f33e863215a862633e824218c875a32a8b3e1898aee3288cfe33e8eb201d808a099864202382420cb8cee3e09fe227c882218e475b3e98e0d18ec63232aa0f683f8e0e13f91c22ae88ad189cb3e09b8086329832e33e8cfe3278cee4e48f825b5432f3e0832d144c2661d6432f0cb8ca633e86323279f9233f8caa33b8b822f1881a15a8aa10cbc8ee0cb8cfa33b8ca23298b8218c8cfe32a85122cf840218989820fc8015100c242383432f33e8cee3288ca62e092661448ba22e48b3e6408f4a3f287524b085d609085da1678c7e1a2832e7694003306800231743cf07385563e581ce3e2843e100942a2e9811a2a38aaa18e8b862cc8b3a1e69aee02383cd2e1c1ce3e58a8e10f942a2aaa05e18ec63e18e4aab093811a36686ba1de9eee4074a8f10f811a366942a18f8d262a392c2175802e2aa43cf78693b638e9afa869404b0f3981e012954d2c5d0b6445979500bc03e00b922251641032b88aee09381012aac59e2e883d928dcf0257648cf35c88cd1f1c2b60eb43070dc83066c843930e487c51f4d3be32d47c784187c659599791f1c38247e42c301d81120b047c3094a1551e5c902252474f73796aa73a472b2e38baa348863d102db026bd840a6b8468f32a8729197ce322ee43470d19ba9138d2de1bd933d0f5c3d66909dc62139dcd0f5c3d668f885277243d72118e5107fc0764338b3a07f826e09381ce0f58aee0b692225729f523838b2241194322d68f6a45e43d701d811a4338b3a09b824e2bb93720b6922215584e10bdcd2619742e3298a34907fc1fe09990ce0b88b2203e42e343382da07382e229c99b2) (ReplayFast.packedGroup 6 0x7388842736424b092824e1c783d931ddcda31d9d0d413c7921c88f0d186c8aa18681ad412c5b285650472f386f62e143d334d83d1410dab20649a0d0a1c43e2a282852adc29a24e42873d18afd07dc2420a182422cc8ab609b811207d503f1dd9335208c82206b43c34cb83de0f0a37d40bc24e4c5814224f43331e1833140ae2820dc501f78381ad19bccce19b501b2ae81ad3fcc4662c98a062ab8f623da811607d4fef1df9335184c6123b385ed11cc47286b4fdf758834a70a41cf1a58769039c1ce0394d5b0738d59282c1ce2824a470738a45346c1ce3464fbf073a0453eec1ce7ec4fb7073a1651f3c1ce1f3492307389210d5c1ce0d544d707384d5266c1ce266466707386653ecc1ce74d4faf07393b53eac1ce4d74b8b0738b893e7c1ce40645d307385d13e6c1ce42d4f930739a713e1c1ce4804f53073968914ec1ce14e497707389753cdc1ce6c245fb07385f93ccc1ce5d74f1f07397551c8c1ce1c8467f073867d3c0c1ce7824ed307391a53afc1ce4cf4ebb07393313abc1ce4c64ea7073961d3a8c1ce4984e8b073928539dc1ce4ca45670738565394c1ce4854e330739611387c1ce55d4e0f073976137dc1ce5b74d9b073975935cc1ce4c44d570739775354c1ce5da4d4307396ad34fc1ce52c4d1f0739579343c1ce5b84cff073976d33ec1ce5c54cef07394b5336c1ce5b94cd7073977d32ec1ce5e14cb70739779326c1ce5e74c8f073979531fc1ce5e24c6307397a1317c1ce5d94c5b0739525306c1ce5864c0b07396292fbc1ce52b4bd707394c12f3c1ce5314bcb07394b92f1c1ce5194bb707393f92e9c1ce5c74b9b07396cd2e1c1ce5214b7b07397192c5c1ce4b74afb07396bd2b7c1ce5784acb07396b12aac1ce5ad4a8f0739449294c1ce5ae49f70739589270c1ce56049a30739585261c1ce5574943073957d24ec1ce55947fb07395511efc1ce56347ab07393cd1e4c1ce1e4475707397991b0c1ce5e446b70739781155c1ce5c843e707396e90f3cc5a1b083e665f412b07385563df875618e8d2e24a843e245812a3558f8a3859d861fe996a0f3412b2be8aee2b8872604a8d6a8d1463b24a863d04acafa2bb8ae21c9812a35a8639138c1ce1ad84e11d6cac22de475734b875624a88ca10f811a3664757073892a575809e15594291b9c50a88146c70738b151a4ca867ac466f1be8001130c4c2195c8aa06b46372e382d21b944f307281c213c45bb23085637e481af07381ae3e589864eb41af06b898613f42af34286fa1b1429f04c89c506bc98606b829e0ab877e4cd81ce4eb42af27d93d106bc1ae26194890a7c1ae1f692e506bc1ce0ab8d8a1ef8696294893a1d68f8e119808606b8636195983e16e89c215893661bb829e72e46571ef82b248745bb0ab893a1d68f8e18d8f821ef85ba1bc89a118dc7be19587a916ec1ce06b8a5224e875a119808660f89c204c8b26090869636285660d0d8ae72e8fc60a7c5ba10f41af07381ae294893a1d68f8243d84660218f8e1a5829e36287be8438d0a840843610e872a60f89c20d090de1a48d4250b9cb906bca5224e875a3e08d8a05081ae18d907a3d8933518dc93a1d681421ef86ee3e0863506bc7be294893a1d681421bb8f822c981ae18dc00233389a10abc29e1ef82b251a429f1ef82a60ab87be0a78ea636291024f4866e250875a1d59fce55a8efa3a28636564480333280011d5c7be1bc9fce55a429f0a7880244087561ef48033e39102567429f2008f8e0a749c315087bd0abc9c23e082ad294c7be78889f70a987bd270c98653642af44082ae1ef416f05b9295268c2b2536429f0a794d5261c2b21ef49430ae87bd0a7c29e1ef493b0af87bf07387be1d682b652a48030aa87591efc1ce1ef95720a694a91efcf8e1ef47c31bd80011efc1ce3a297425d3846607594aa44096da198a0563e09751164c77680387760939396164813a04c89a10abc7560ab87591eac652535475f1bca06a14687bd1d6c1ce5d182b253345eb04e85e91d5c2be565472f0738fbd0e1c7da0e1463729486351b1ccd600046bb73799e22119cd917bc1ce1a444f31758eda17244c737e8801130caa283f88521b08619123c24e7f144834e6843d118c4f2058445f073a051116c4c210f444b07395de57a86f2578444709391d1100ca0e2e5a3c243741a307382d20b681a10e3c0864a543730738e0d0d6c8be250431b2b7a05d0bcde4690a80424a542eb0ba8bb667d42eb0fe840667042e71c793990b1d9d2728421307381a33e081a23d1814215592ea1009f5506bc466247890e14441a3050855610f40e737480e5065c13604f8161048c91e10f40ff09482d6501923103dd84649640e7429975502ade6612b8251011c58e1d540030119ce66fb800276f80aa03d8de2011895281d89f6236883a03f9ba210f934e1338d3e34c891629580e503fc00276f9b5202a800276f80f6378a07601189164d39c1a0449ce63db9d8e720844a25488da18f80fe)) (q (ReplayFast.packedGroup 6 0x4682624ce8d261b181a64b086f61be840a08a8b85098c0260dc843e098908a293426310f80260dc87761fc4037090811a4dc813e00d41d3009942a10f811a18f80764339372098824e0dc803749d877600d928a49286d2074426310f90ce2ce802650a811a07fc2f60908371009c43e07f8f821b7938a2c881ae18f843e046942a2c986da00f8026058806650381aa03787ee248890209382627b89ff91b7c43e046863e50984662c98b4e09ba05e481813e01d806650381a6102822a24886de3978f921bb9539248d0461bea289227c3361828971226d9d20fe937e779471f69b884677a46cf214884269483fa67343d70f586551aed2a206b466b55086f254845a74829d21160dd062139d15153e40e1e4446b0478795117d00e8ec44172f98581039c5f283d80e50ebcefe3d5438b22b81ad0d0cd2a15a8d090aec3420ae898d092c11a09282f50dac9de06b435f678841673843430e294e10bcc5ee76042ef1cb82533bf95d9089c28640541df2998aa68f1419f0678dae3649ce9067dcde3659dad060c1b26a64067060803a01981de04e813206780fa0bc96720dc419f00e82ee0198182077813204e8226384850a382842e7da8a560d09a2e067994a50186ce868860a094434306a9b9a0e09da50bbcf9605b42270898dfe4174227455863e38182ee0699a323e5837205b92767859da20d7822666942ef18f8f9673899e2455837249d9e1605b9da20da82266f741df232944e45593921538086503843e06992821029c9608a8f963469409060c03a3e58372050813e04d88ca04a82f2060852214a8d1a3a941836789cda06a9cde2778e060d081ad00ec18200e81de05088ca3ea99e262b81aa737891673682ee2c881ae32183432139ce10bbc3721cb82423bf97f9077c18200e86ba0198002077872e2c982ee3cc813a04c83560a6846a11982423fb90fa60f85a619985ee0d081a6682435713f83032fb8cca2f342ef00e81de1cb8b2606086ba01980020ac82ee13f998a321854204e81320d58466090830243e983e169871d0d5c2a60ac83ad077cf8207782b213f85420af8b3e060803a1ae8066000837254394e250282424c391c619a8cd209b878e04c85660d041df00e8b3e06086ba019800211784fe2ed81de14f813a04c8f820dc824216992760d590763ee826e1c7c6660d0445f0ad93aa00e81821ae82b611780da14f99e2232813a04c85a63e08371117cf823a942ef060803a1ae806600082be0ac84fe0bb8542079940a50084664cd8cd20218132169845d1aec2d60b4a2c229591fe0ac8e8900ec182019800200e8b8e00c863e28f88ca0508fd21818fa6397981a3b98eea7d28619181c6060ac84fe4898cca49346073ae8d723328ebd00ecf8e00e45a715980aa058446b3d489a10ebd3ee332969500ec03a05bcd1a3a982b2502403b0dc8182019800205b82b613f853e00e416f0dc818201980020eb897600ec2ee3b9846a30b85a68708336009803a05b45a70dc902a5a186b90e2dbfe36642bb2d382ba24841df13f8cd22fb4183077807690a9e468ef80fa06080b60bc83722c88aba51385a6181842e024889a103838a3b3871d181ded63b3840e641986a0d4984d169c0fa01da3be0bc837279180b606081de2279dfa7b5856617b85a616a90e5169caba2c98042181826e16990e5181c076099860608b489f03e80768ef82f20dc8b225138aba79180b6060a42a077842e024840e226838a1c78e9e17b489b738819a6af438b0e283666f7471f7549cba0d79bf9077c1de03e446b11a9efa7c8460718185d51aed1567a48565117dce23db8d8e73a42ef14f845e4559ce236382ee1369ce9117c8ca159842e29584a612a845e3639a3a0649ac5117da320649abd0bbcdaa798406701990520bb9155105c84e73642ef41488ee79180fa02d818277e81df226889e8ef80760bc91e60dc41838ef80760bc81e5019c06641481121c788ee90a9d3272580c2870a1de30ba18e40a8fe28a0a3fa47d406790a80662f4a372079406741481121c788ee077891e105813a10a8066069981265f9a2a67282ee40981822cf8f4607982428888285060c1a61caa10206089c6079ca5e11741835978f6e669801268e4067077891e105842a04e871e414811223b9b626789cda70f82ee409903240481e61caa102019818249d9e165978f6e6f7801273a40671c7a10262b8bea31ea4223b58ca232992c2019418373699e2738884e06b86ba8b58b5a87181811aee38a1cb41e762b891e0448b3e3d28f4601982664b0894e0a1406773680666bd9b0e0794417414871e4e484163428faa0218f4a09b8fc26c3824245741df414871e1ae81ae22a8bea07781423ea905f79b9cdd077c6ba06b88aa41788a62098c7a47d81dd417caba077c1de3468976737505323284351aec6ba37fc1b20699a2d1c7c71e37f905206c81aa90a99e1414c71e37f8dfa73781a690a9a2d1c7cdfe37e871e06c819a6ae471f6a69cdd0f6dcde) (ReplayFast.packedGroup 6 0x4a5944605c949114bc9a22d38362523820a3e394a10d8c3624838b8627187c63e08f8e4cd834252994a21c3878a050949638e931e1be852d271c2be2e149a32598b85263cf7e08c4977050880d259c2be1f1e08e2de4757219882221b46b7208896513fc1ae8ab886908cc4fe0ac8231197d03e1dda00d0d0cff24cd423313f87c63e0865e0908c9a08c84668db81d61ad865e43e8f8e51e83428158755257c822257437b0de989d1d7c7161d749731258a45083c85e083452f14ba2dd104cf7a104466b19a8c590b3c2520b3427b0948279011c04610a49233318e7903ac38203a491350780650d1c2520d1490709490450abc8da0ab46932c186910bac2ea019455b15699011d0c7da1d048cf0948e6d1b4cad61b44177094817522cc7da3fb456b023856922bcf1223347631d884250b9c2e6108468f094868d22ac5423ef48a70948e99228c252435489b0948f31225c2523bb48930948141138c252138488f0949341222c25234248870948131220c25241e487f094938d21ec2524dd483b09492b9140c25214047df09487dd204c83a204480b20e880921dc83a32141af22c81ad21bc8a206b486b22981ad219c9d206b486321f81ad214c88206b484722181ad20fc86a06b482b21981ad209c86206b481731c81ad1ffcc6606b47f31ff81ad1f4cc6a06b47cf21d81ad1e7cc6e06b479722481ad1dcc86e06b474b22381ad1c9c87a06b471f22581ad1b7c88a06b46db2ac81ad1a1c82a06b465320981ad163cac206b436354e8b850b8c2e24d6434b362872d014c0520d299960d89b950d2c34a2ef433b241833915dc9e606b455327681ad131ce4200043ef0a9829a3e443af36b8d92733423f7a880ca15440fb08f93f63658daa75c408303e8b3e0fb80824538fd239a83ad130cc2a0d49c2e3639c310fbc682453a435094c8ca0b8825200943e3304800273883ee71f434351e84fe19486621d5432f14c910d0b8c2e20cb95ca5ed890e3458caa88182da0938b3e35f90550cbc32e23b8211024d2f229a809200599b225781ae0d0852a0fa87ce64043432bb8aea62d98ba2108cb10cbc32e1a18f9613183710cbd3260b880764e292062cf826e2328f460f842e33e082523df88ca2cf84c20b88f4a0cb83420688212345890e8818d7e2d4858e41543430d08bea2ff86da881857627c9f4a29897c91b6cb720dc432f3df832d0b8c4c209488ca50a843e0b88cbe1d442e309488ca10f811a50a84c22cf9e4e3c28f7e1c986da1d4824e205857624087960b89f491b6d42a10f872635f877a1909ff9130c25223284c23c18f4612044c30948f7e232802657284c20848bea0d044c30948f7e2328b3e3d295ca08492ea0f88eb25168ac602384c20dc82428fa9f0684246873008341094c8ee09485c61a146d32b9809e24c46cf674884221499cd1b1dca27268846675458322a81ae1b186ce16099ed1b3c84221499e91b1c8aa1b381ad15dc8aa06b806615d86c61b4884667c83fe66346d32dd9d0915dc8aa06b80661b486da214857616046db20f80651b4c84221380091b3dd1667c884674246c76ed83fe74543db2a8a0fe21083da58b9b69197c4fe804829a2684633244a201172c50a04a92ae1d24587226806515ac9163f445137289dee0fe9da513aca72617437b0de9b2e0d88ee66e2437b0de834e3b99c01097c0661b3825e1c788460fe9c99134c6ee01944c70908b3e09b80863bf928d121c4868984413292872e1a285861dc440b27381ad0eec3ba00b423b2a4823a28843cf33f8d462aa43a70e981a60649aa90e9d95606699f90bdc2b634f41770bd81750dbcf9a32343472e986f6318432339d82b639442f71bb86fa5cd428b0d193f2900417732386f62de406333a8e82197402f0ea806200ba1be04e80ed018c02e2ea8b922e8843e3408cf615a8b820a2826609a836e0bd81762ea8b922e8843e00b8d0204e813233d8ca60ea816a501881a27c80610bdc43e3298ca20a2826a2ea8b922e8802e340826664887ba0bd813a04c8cf615a83aa14492c24e18a6a2848bd205a89ee22b879e3e382f105dcba21ee82f60a28baa2e4843e00b8d0233d856a3288ca60ea8b824b081763e39eae0bc41775b5817678e98b90a2c02e2ea8b922e8843e3408cf632983aa0c88b260a296d605d800a7cf81a66a8428b0c883a62e48baa2e8843e00b8cf62c98ae204e8132340927605e828a20689f213480610e9c3222c9802e4f9436f28490150c8cba20bd826e090848e0dc82f63e381ab17b85c900bcb920bd83aa2ea802e06a82c286c84e906ac43e15a83ce06a84c62a8402f10f8ca23298b822e486324b08baa00b430710f8ca23298b922e086322bf42f72e88b922e08baa3bd406310f8ca232983aa00281a662e9d1e7129b6e6fa92c2018834e0e980122879afe0069005098c13a04c832108ac7d21048e3e0db998d07fced61cb41d30c1846d009d42a10f811a00981d22cf826207f41d3074940e019802650a843e)))) (q (q (q (ReplayFast.packedGroup 6 0x68582166779a0a6028df22fa823214f854214c801201b8b5644f891e10e9a1265e8be609990163c890a901bc21606c9a1637c806e3d281fd01bd9de08581b26858df208c8532150853e682981a689806e1cb8f221409fd62189a122f790aa0a3406f00499de08581b26858df208c853214f980a3b88eca24780867f587722a088aa0708132058a151004c1b2685891e004995e677821606c9a1637c823214c854214f9fd62189a1201b828f10e997901bc06e6828be61c2845e3c881fe68940138ba99de08581a268881b26858df208c853214f8b56066913e10e842a6519a1265e99c60b2902600499a2030924106cc1b2677421708599de06c9a1509dda166869a122108655015c056195421767782760858dfa08c853210e421709d9a1a6779a1e36a82320a390863e599de14d850e6878daa08c9a0a1018de268882162198e1a6879a0a3ca8f266898c923058bc236a9a0a101980616c99fe352918245f915a426914a15f8c561bfa19e0e8869a1aa99c668384ba2aa8d422a68b45085da1e6778daa08c8de26888c92305850e2f09a0a101821627a8936353917e4528cde6879a0a3ca9a26101857e16c842267f83a2671421768799de0859a090a3da1a09d828e6779a1e36a82322f09a0a10182d23789a2232483d611199c6114813a85491122b785463ca906e6899ee617185b21f880cd111d9de682840610843d767787b66824277686822a09d816e0a3d9de6869a1e36a836109dd9de37e823222a85423678e8a688828e1378dce4cd81e5097c4460ab4127682997a67183f230881a20f58642049825e09d994611084b2683869e8d5905a7ae944244f9a11133da0a0fc903a3f684366878f2a33943d767181a268299fe1a982ae1b584b209d43ab43181a109dc1a23778565097c1a23779a0a37a967a12d895213398462dc97f267182ae82a86a600f859e67f41a330899de0688dda09d825e0ea819a65189521338d862ac843e3e08b61097d9de0688dda08c825e6878bf60b48276308853e150953e38c8cca28d8c090a3c19a651427706899de682891e68782171018141068d9de6858dd608c8dae687883a097997a06888da24a853e26e922a68441a36779a16375823236b9a1e2faa12e3d2896e049da1604999de08581a2097c83a10e42176779a26682997a2448be20858bea371842a08c853e15089ba26b922a42a9a123c889e684b421767781a36878dae3758231049da167be8dde08c89ae68981266879a0a3ca997a43199c633991e21108965049c83a10d40cf65199c646b9a21027c09e0b588ee1f18c32085842204980ce91481a232b8e2e0be8bb9033c656015861a18780cd049c09e23b87c608584223db8125085c656017825d033c9fa0f5409f0b5809a0278c0e48b8d2e23b81421f19f6e2038c3207ea27a39686da2ee81ae79d80ce48141a3195805618683d61b289dd049c6d62b182ad015c6ce1b1404f015804e7858a7209092520ab81263e597a64cd828e2538b8e2ea817a4b081a23d1a249068d3360b782ae18f9c623e08215049c04e7858a7a09081fa492828e05e812618f856638281a1085c55e0508605068cb8e0b78e12379a2f680e8215049d24a07c80fe090828e1a581262ea82d22e3a42a019816e138814210d86be348412707e8bd249282de090828e09a804e7858a7e29c81a21f78f463d281264b0981a3c782763b9821790a8ac5013c04e01589d678582160868a7a29c8a660908086492826a0a382de0b48baa2eca00e4c9a0aa07e910a0ab84361429c6290a860613f8fa63d082f113fc9f22ac816e03884fd013c0562759e160858a720908086492826a0a380fe01381861398d6a2ea804e235a4461ca40577858216015a3610f1c3c60ab49d705089d680384e20194ad71d39da63679dad2b1c6560f5861a1a7869a1b39c5d2b0d81a3b583912aed66a1cb4ab73b98eea1609fd60e24ab320689f20024a9726e88690b1c2c618648134068aae20443af75e83ae7349cc12a4c7921c8967e3144a6362e98c236498c5297c65606b9f6e623419f067800123dc8f63cb47830ec82ad13ace9e1e0821a2a0a49e87e84e9293ca960ab488f22382ad292cc024d54a4734f8d462a345877f589f216388224a642c719583d626e89fa0b145131ef820a317425f09785861444a2319481ad109cc021a38425287ca6629e886d27ec70e1a789ef74e82ad279c92a10f49df1a782ad08dcbda3caa1aa08d49d32c9901a2d749cf45e8e4524ec6f20ab47c727e8e1608c42af2748f8e273893a0ab45572088d650abc9de2e687c60ab8ba62ad82ae1988e7e2c58f82119834215581d68008cf9277c2b60ab49db21b808206b49d30ab82b61f1493b24e89cf0ac82ad271d01a1548b5d268ce9e515493b440893a0a682ad257c8c2257496738285651d5d17a6258a8114bc23220587550abcb8625982ae0d8cf9608c42af4838b86362836252389a23e094a633282ae14b93ca119813a07a813217a8162) (ReplayFast.packedGroup 6 0x6290924558f4a1bc809903ec10a1c980c62c9813215d82321028552218882601a81da2a2843e01981e21d987b21e880fa314860e5928a920908fc5078c3be081824e3d7938615a41db04280c615d856506ec6f2200419b2c9813208c97125fc894a3db90c63e0902e3d98f5e0ab8a822bf830e123819a71841b33d88f6a4428baa4a641a30ae819b3328099031c0c605b418f327a385057e03e17541272f4843d031c10a218885201a81264378e1215980c62458d8227c40c70428862214806a04990de384856629580c6057849a12b85e605a869e2d282ad05ac67665c873a6d3415f0428862214806a04980c620990de384815d049c12604288261f584aa129850a031815f050970227c41270428862214806a066806a0428726214882621880c608a861604985ee3b68ece1758a8210081ca16780ca1648221031c10a2188826214872601a816a031823214f815e159822a0638125057c0c605a810a209815e12984aa12881427c989f225a8af210d95da2ae415f031816a0428862214806a245822a04c9f260b5810a1c996ee07a826250985ee032815d031c16a025810a2188826214872601a836a7c981a2142822a74c80c607e8631031c50a10f84be81c83a60318fa209885ed068ce1208a8126066c67a063d8be61283825ff415f3b3815d05ac142042886201a88524378e12159839210d81fa02585c207a82ee3b3815e080864a075896e1f9a03a04c8b8e49d82ba3eb86922c4816a05fd3e20a98bc905ac0da08e415f025810a20987262a08ae604c814227ca03a3608b8e05a41271859d75042c10e2cca29a05f810a05089ea057806a04c81262e08b8e1d1876a0238d6e8db8af6091816905fce12057c10a0509fd5049c08e25d410f0238142202410b245808e202880e301a285041c0ae06140cf2b5874e36c8da276d40c71cd80c606681a63ca9951031d55a3ca809b7668fb101bc77e0ab406b0509f6e303809a20386da0b4922e07e926a01a846601b884a84d88268db9e7a10e842210b8af6031823e42181e5031d0a63d98cc101bc3d201ac1427db8c0e02683720909ed100fd4121bc8bb5006cef220a8a81004c03e004842e001c03e004800610d9a1d001c06e671801200f806a1428d8a682801a689997a2f88f2a3259e3e08d916645b91e20019ee67aea3ca7d886961a79a0e03199a20e484763779a21031c5ce187889e2e59d8101bc03e06c406b00f801201b823201a9a1e0319a223649a163639a1a0069a266828f2a65e803e00484fa601980e44f9a12510902640c84ce7b9909e23988de46b870606d86b21ab8ffa2b440c700480c668384b215940c701a9a1e00485660069a266828f2a00f801212784b667199461a790c211e406b00f8436004403f2328011006c012232801a06c99c5006c1fe687817e682839632583fa084997a2f6810a301801a41690627ae8fda15e995e28c9f2615a88da6858ce28ee8da66889a1a3b5996a049401b043821207f9a1e68283fa0e5806a40c801a052810611c847a033a3ca6689a0e0578696187803e16d925901ac1fe687821265e9a0a15e81a1006c1fe08499460448e260b7810a023997a6879a0a0fe980a404801a1a5869e16d9a0e657806a0638a1628a81e206e859e01680c6188418f0238c06053c1423f4401b07f9a1e68283fa8f28006006909e40481fe6879a0a0fe86fe0ac81da068410f04281fe687821265e8bda68283fa67f86a68f280067d99032404909e1bf82b28e5995e0509f25042c1fe084997a6879a0a0fe801213e98066039a1204388e223988de06399fe1a9944240990327b9909e0e7a3ca1c1810a0538f2644789e1063c1fe6879a1204388e268582120048216384818d085c17e0048ed6085a24e3c0410f68481fe0849a1e09d997a01c8bda68283fa325801213e980e67f86a620194427ed902640c903626e9ee64279f820e7a3ca1c187f6042814e0438f262808ff606d4277084997a684807207f9a1e2f69a0a0fe8c9605f88065108d8a40d9f821fd8a1606382173b58fe5063da1a65e9a0a0fe801208c85663639a2212a84b666883920639945084c1fe6879a0a0fe842e00441ff05f801268281fe171821267185b267f86a60c682ad084c432109876238085c907fcbfa00481fe671841e1b9868d07fd97a0049a0a0fc843505fc0120948436094801210b9a1e05f9a1a65e81fe67182120858d8e3699a22685846a09d980a1d482ad09dda0a1a78f6e683421705f9a1a2f082523c88012682823278f8e1245b82767ae9f2615e995d07fc25206cc41a004417f09480123e08f4a3d08f4e07f8216685913e68481b24099ee6106821668582520048e0a07f9a0a60299c608481167f589f21e588ae0499a22033847e2539a0e2bf8f6a12b827e428817d085c0123829a1e08c9a0a3649a223db83aa68389fa67141ff7be801106cd97a0949441068c5b6657406f10699c5004d9de08581a268881b268580126878d963818231004c1b2)) (q (ReplayFast.packedGroup 6 0x19385ee6e2410b21d874a7cf40ff031801a003850a00180fe21d874a002834e7cf9a8903fc06a001800e00680c6125850a08c8ace03f8c4e0df8352406883e61b9c0218385ed03fc01a00180c61109df270a9aca3f79ca230780a646b905a46a831e17785ed03ec06a001808e00680c6034cabe0de800a03480ee03e810a3f7992603f410b0df835261b9c0203fcece45e40fb6ed98526cb836645e86126e240d31d2a12a3b296f239140c7003850a031401b00384a6001850a08c801a26e86b601480c708c89ba025c00627440530508819006dfde003843612484a2142823200181460ab801e2fc8c2e2898006003850a08c84a2124843605182ae00782d6023801a31e8fea59a401f7879dd21a79ca67288d8e72a401b30d80d2204858e3c7400f023800600687c600e806a0ee801e003831218e8625003c06a006809603e801e3f58ece0148006003803a025875a1d5405390f800d007c006003803a025875a01a82d602d80522e58326042801e13c85e9014c00600e80961d6800e01a83ba0b58e8203f80b62ee833e2838a8201480c62a940ff29e8a6a1d5400f001803a025801a1f180fa01a83ba08a90de0b58bd210a921230e800e2ee84ee39381ee5014097001801a1f1806a0ee809603f8c3a484806a00680960ee80fe0ca812639186dd049c006006803a0258b9601a83ba03f83260428c360ca8c3a2e78a8217a81c207281a9042c06a2848a0646e812503fc00603f8b9e00e90a503fc0061f1803a30f865224a880d025c01a03e806a0258fd617b806a00680fa02590de001803a0ee80fe283806a00680fa3f590de00187c600e892a2f4842a20384e61b6883e18340ff2eea42a8fc4097001801a1f1803a01a83ba0b58bba0258a763a5a1b2484409701a800603e801a03f803a0ee82d62ee8a0e04288128f0809612e862e18289e62a0822a203883d042ca0e1f1803a3c784ba1cb81263958b2e8a58fc228ba3c103fc00600e806a0ee82d62ee801a1f18d123f4880e1b680fe29d8e9686c81ad03fc00600687c6344805200e8fd220386da01a83ba0b58bba28380fa2a0a3c220f822a1828095014c00600e8fd220386da0068a7a0329e4606b401b03e800600e806a0ee808e00681428468fd22038a0601480fe0b58bba042814e07783b6877843d053ca06113410b46c8e2a38885ee17340ff20a884601a83ba876863e10f83b603f90a62a040ff2a9866617b81d20044053023800600e8142203a11a00680fe03e806a2e78c2e1ff82320398f628ca85ee199a46e0148da211b401b050808e001803a1d6806a0ee8fd22038a061f4881604282d63a08bba393801a3c68b6d006c2d60068132077410b023800600e880e2058fd2281a11a1d680fe03e806a7f08eca3b58ac291b801a89f81c21f2881903fcf8e03f8b9e876863d03fc00601a8f820238f8e03f8f9608c810a10f89e68c0410b1e1842a17b86660eb40ff001803a204806a0ee987a2ca40fb079a372001803a023814d034cc2e28840c70ed89e5025d0a64fa403b2ff8bf21f1400701a80fa076800604c803a18f843e0238462079403b03e80c60018132042855201a803a07984668a080aa0259f260588b8e2ec856a28f82f100ec0fa031800619781e5001c1da03e810a218885201a800600e82ae03f90de12c80d103fc4aa11640d34378a56179849e1a7816900ec00604280c62d581da03e8862214806a0ec843e12a84b24418391001c06a0428862214800603f85e60e480c62098726034860e00e40d301a810a214886200190de03e80fe17984ae2098a722848a06034856a2e385e903fc10a2148862031806a001870e0e48b5603e80fe0ec910503fca5643782ae1a7841a05a400703181da042857608c886220988521c9806a001876608a861600ecf8e17b400703181da03e810a15d823221884a212480062ba8aee21c80161b882ae1a78039001c0fa128806a02380fe129810a21888262148726001a146410861617b8eda3b38a8203281e205740070318f8203e84a202380fe026806a076808e0b580c6042857608c8552218882621487263e380060858132268400717b86667da90220018cca03687a22fb41db04280c61548b262ff80fa10285761c9806a2f4842a10d813200b81da3aa826642441e3032862a57d419b093893d03ec0c63e080fa04280c610287262c9846601385527c980960908132209806a3e381b2471910228382f103ec1fe03e810a1c980c604c840a15d85522d3882601a81e205482063e3856a281819a0fb8e1d054c18a0548231078c18a08c8a8a078815302682020a681520d58a466b641ff03e810a1c980c62c9813215d823210285522d3806a82d81fe853843604981da09990923d2824208442170878e9e2a04213026820228f83ed080c7fa387927a34741db28182863b740fb04287260318b2604c840a15d8552214806a03ea0b607f843607641ff0938bd228187523b741db2ff82ae853812628182260908266) (ReplayFast.packedGroup 6 0x2488b603383d609080f9008c14223281be049817a0508b3a039802226e89c5008c3aa14c80b200840e705e812605083aa06f853202c80e6008caa26a892f20648021039c12605080e626f817601941bf049817a05083aa0c781c202c8a5a29a81be15699b22a541c305e81260508b3a039823a090889203e806505ec14204985322ce80e602c81360978356298824a009412703980b22ce817a049814204a893223191260f240e705081c203981264498025070c17a039c14210781c223283aa02c82760098bf61b486ea2ce80e60c6427704683aa14c80b229880262fd83924dc41c307088ca097d12610f41c32328bea0c782de0708276243892e24a89ba02c810a097836a0c199220ef92f229a8869107c0b2050853223298ba1078aa212182d22fd82ba0b783d5107c14210783ab2fa83a9107c2da050853202c88ca62e88927468cce00d8099106d01a21b40b302c81410abc6860e2408302082ad007c696007419b06682ad054cd8a05444133628585101cd8a7f544033629c850fecd8a2ad409336280910fdcd8a27c423320b82310fcc55608c424b1a582490fbcd8a2ac406301882ad0fac2ae36284110f8c69615343471a5834505dc69605d43c31a583c10f7c8b20ab43d72eb82ad0f4dee20ab403700d82ad0bcc6960bc42ef36282ed0f2c696120412b04a82310efc54a0ab40f71a580f50edc6963f142e71a582e5012c69601243b31a58d590ebc6960f743ab362868d0e9cd8a1ca43a31eb82ad0e1c3860ab439f12282ad0e5c7ba0ab43931d082ad0e0cd8a266437f36288a50decd8a228436b1b282ad0d9c6964d943571a5918d0d4cd8a222434f81782ad0cac7da0ab43273628b890c7cd8a220431b49182ad0c4c6963e742eb1a59ea90b8c79a0ab42df362887d0b2cd8a15942bb36288790a5cd8a14e428f36288990a1cb6608c427f1a5872109ecd8a8c242773628895098c69619f425b36285f1093c69623e423f36292c508ecd8a0b84237362a421089c23227282ad088d3160ab421f41582ad085d1de0ab4213362a101083cd8a8c142070ab8d8a46741ff362883107bcd8a72341e73629e31078c5160ab414705182ad077dfce0ab41db1a595c9074c69645841cb1a585fd070d1d60ab41af3c582ad06acd8a15741a333c8231065cf8a08c417b382823105acdca08c415f35a8231055cd6208c414f3418231049cdee08c41231b882ad042c24e0ab40e716582ad038c77a0ab40c71a5879100fc0de038803d02cc0c6232891e18f80b26998371031c0c6232891e18f80b2039846607a8195040c78e4cd40c704080c61e98551031c10a09388ca247863e240891a02c8f1664881220f280c6093825235f877a7fe8ed241585a25a941230938f1624788ca50e97f9042c8ca2478025040c91e232802604f88ca247863e02c923e09388ca247863e24680b209b85c60408bf616b8e921d041030dc891e24588ca3e5855208c853209485a603fccce02640fb1bd8099039c06609482ae13486f61ef829a24140d333387c1031ca6e5fe40b323280b2048811a03140b3579891e02c80660ba80e603484d20ab824e50e8f165fe40e724585320fa840608c80e672740d324580b20ba943a0198c7603980d203e85525fe80de093890503ed43a01997fa093824209e40e70da884e38183e1034c06608c8f5e3d88f0e27e9c567148d8e44983e102cc13624780c602c95e650e40b3247863e04f8b3a09480b20da85521c7872e3a1822e45e8b0209b40b304f891e18f8e4602c80ba03981364a580c603489162ce825203e826e09381020ab904e3a7904a026822e29084561bd8b5a49f8fad03ec2662408b3a0dc8b5a3d640e704f89828e740d302d83f5031c20e04840a71cc871a2a3409701985820fa8055020c77609698820a540532c39e5e282401f0ab844a1cc8669003c142003401b0018d35003c00e02380060068d36202401b025800f003801a142823200789ba26b89be01487f22068d9a05e92b5014c006003850a08c801e26e89ae26f801a12b808e01481422068fd236688221b6895a27684362bc97d2787851624e4053014800e142801a12b966a0204053003850a08c801e26e882a0018af22568051020e2c2039401f003801a12684ae142823200181460ab80822ff8bf2007408302081fa050a039020c1460ab800e006849a12b850a08c800679e843659a8f760078c267fd401b02980fa85480d200180fa00380a603187a61d2801a142823201a843605084c277b808206840fb02380c690f9e95031c01a001806a03180d200280fa0649a8a6a09ad26b39a920d388d103ec41a00340d3029800e142823200189ba26b899626f86b605097c1031c43600340a700189620018ada006800e029841a13d40a707980c6006808e001806a03480a600380c61428232001806a03f9a820429bb631289f60558d55029c00e12580c60068442001806a07980fa03f9bbe6a09b2e6d28c1e02991ae41691aa0c785de))) (q (q (ReplayFast.packedGroup 6 0xfbc022297419f06780110fac4c600442c70b180110f6c01200883ed0f5c3ea00443cf0f380110bbc2ee0044303008830200443d31d780110f2c02244243bf1d380110e9c01200883a50ecc8aa00443ab23c80110e0c38200443a3008a0b50d4c0220d480110c9c01200883250e7d0e2004439b43c80110e4d2fa004437f79780110dec85a004436b0088f910b2c2ca00443630088f5200442970a580110a3c012008828d0d5c81e004434b43b80110d1c0221a0433f36d801109ec01200882790cbc9fe004425b09680110c7c856004431b0089f6d08dc02208d80110c1de1e004412f008812d0b7d27200442db6538011084c01200882110b5d196004420f00480220834207008820600441ff00881fe00442d3004802215c41ef00881ee00442c349e80110aec73e00442873ad8011079c1e6004427726c8011097cf3e004424f81a8011092d0da004423f0089f2508ec53e00442331508011089c5260044223141801106ac1aa004421f3348011086cd8e00441c73328011070c0227d0801106fc02253841a300894dd065c022387419300894e9060c022489417f0088e0d05ec02237d41770088d9905ac02235c415f25e8011055c99e004414f2698011050c9ae004413f36e801104dc34a004412b0088c5d049c0222fb412300894ed03ec0224f540e73518011030cdbe00440a7146801101ec51e004406f3708011011c022004835219b401301b82b601e80c20d880120298cd5004c0c20d8801203e8071004c02201e8a1635780e600487a601140e7030836201b80ba0308362039813a39d983e0d880c239d8012039813a04c81064a540fb039813a03e8011029ce6602940ff3be88f5039c022513801306580c20d8801233580a78dc8071004ca1603083621b0807a01b898e16280a65f78ea617b80da00440a7030836201c86c2086878a7c68ea63a7807a01b80da19c801216a85be191a49a5a180a612f8bfa10f407b01e910201b80e6030836202e407b06580e603083623a9806e0f9865a036807217b801201e80fb90f9f1203b40f304e983d039c2b601b40c30ac806d02cc2422c792c101bc19602c82428db802201b80e62fb8b0a26a8bd62a68b4244d912a2638bce33b80c22f196a22ed40e70af806f065806d034cd3a828406f01b80c344080b101bc36201b898e544406f02c80c201b8362543947639f97de2f280b209093628db94f9030c362543947639f97de2f2923602c804e030936248e94f9030c38602c40bf86f85e902cc36205f82be0aa87a9029c2d6030833e136965e3faa35d025c0221bd85120d1408308287bd01cc042270405f347820a355404300880423664047163852d010c20a1b040371e980ee1a1886d00cc0a60ec402305088ca02c804604a802200d80321e9858100cc04604d8042017814e217824e0e880420118136017824e042885e068814e00c8b3a055890e087405f01080b201180221f1815e422404302c804604a802200d858200c807201780421f184863db815e8e789ee1bd8181010c04604a802202c80361608a4a01792ea01986f604281ae7d5403302c804604a802200d8582010803203b4037011836202c852a00d82d20b6863e39d8aa205a89b626485ba3ab403714a8b3a017804604a836200880b2020865618680960ff86f6042822602f803626d898a33f403702c80221958fce5c3803502fc046148836285440bb0a689c1020c13e7d38f86148804604d836204f80ba020a15102ec05e02dc6f601940930aa82b61ea405f22480460d8805e4458c8d01cc0b22ce804604a88c204f82320a18022287895e02b82c248181ea166405f011805e26d83f2017899222482be32d405f02c80460d8805e2758092737806e22486ee01c8175024c89214a836d01cc2b62f3405f2248099011c53201789ba02c80461fb808a121811a22480221f183564228d3202080fe746405f02c802201187c622480720238092046908a34c835602080fe02480b200880461f1811a0d58072023810a34c895e42284ca017890a249863e13185322249d1a6309bf273e83d22bf899672d8f7217d897e5bf86fa343409302c802201187c601c892602483963db8221024c0b214c804612189960088922714807224284c622480d21bb839a1a78cb62be9cfa208a02501cc0b200880461f184c614c889203c969e01c848626580e6208809203486ee32d40933db812101cc04602c8532008858201d80f21f1863e046908a0d584ca0e7807201681c6488407302c802216080ba039404714c802202c892a160804602e80e602c8532008892a160804602d80ae024a206110889208f89ba0cb9b6e7419aa24739bea01c8416857404702c8532008892a1608076024811a0c7805a2848092076892e0118319024c0b214c802224a858201d892e0c780920f692ea2a8a0fe17880e61a18f5e04580be7d540e7008889202c841a21b858e0d2409302c8532008892a160890e24b82ba0c782de224837a0df8c02) (ReplayFast.packedGroup 6 0x3de8f8e01a80fa0178f36053806201d9e8a44e919a0ec88ee00582e60098002714813e01b86a611d8c4272d8ade1688c4501dcaca306830a336406b03e81c60c98afa0c28c09018ca3e003405f0ec88ee00582e6009806a0038f7a3e38a3e03e80166f99bce6fc98666f786b21ab81c62378c7e0608c8d009c00e87c9382865809e3e38421005c0fa0038f8e009814600582963a983d63cd805e2aa802232381c628f8cd63a1813a01d858e01e82120b4833601898621039fc101ed8c275d9bf1018c0fa0038a3e3e3801633580260518aaa01780760a58ea60f58f360088c8e071832a042807a3b5879e1f4a1f217680626fc986209a8fc901ecb3608a407703e87ea03e8156043807a1019d05017c02605182c9009c05e06a80fa005800e3e3805e2aa82220d4802232381c628f8cd63a180260c6808a0c5807303e835274387ea1638026398900a286405f0d480220038f8e0ca817a0e58a4e00983c60bf8415010c0fa07583aa04940233de800d005c386024400f005800e0aa800e09c8f8201c401703e80160038082003827210c8735005c0ca003c01600387aa0ad8071003c1360c882ce00340170038126008801627d87aa2c981de261866239f837a075834d005c0fa00889f61ea80162ab901a04a831e3e087bd008c00e1198f8244081d604981fa03e8022318817632e402303e80222f3831e33b402303e80de0ae8cda1988e7e0de40173e080fa27d87aa3a8800e1ef83623be801604a831e049401703e8b1a7cd8e728a18e5a1f98e3635e81423cb91f247a90ea092819a23a400f03e80422d38b26041801601780e201d80960238ea21ef83620348942281802208089567cd8e728a18e5a374800d034c0fa2c688be0578b2638e820203f80fa06b81e2008834a29c8a6e29a80d1038c016038405f005805e02580e327d80cb0a68bd5025c0fa010901a2ab801604180961ef831e250409703e8042020cb4e082407703e820a347405f03e80160108b4e01780fa00580420208096032807606280e21378956003a24d032ca06025c0fa005810602081c62c6808e34785fa05788be08080fe038408f00580422d3829a0da408303e801604180422d3808231840770108b4e00581062c98b5e3d88f6a04580ca09b810a09184020238a3a18d811e2a0809601d822d025c0422d381060058b262d7826e04282461008a3a18d811e025838a0c381060108b2609b81e6174825a123411f1a1809617a40cb0108b263d881163da8b5e04182664b083ca2e08b922ea8ba27ab80ca2a0a02e23f883615a8402044c2ae50940cb0e8812e02180420058f6e0418aa680f80ca044839605441132d380960f8842e0bc40170108b260908466021804e0158f620059e9602c8a7229e811e06c4017010846601380563db8f6a1e383de440a4128e781120d0818642882ea06898e260a990e06986a663181ca00541a30108106119804e1e383de44081d60ff81a23be81be0398d0e355a08a35441bf03e81c62949e262b241a332d80e62be405703e8466013878e0f7910202181420908b262968a662ab901a7a584020fca39e04481ea0ed8f623db83ca2e08b922e88fca32090ca0c180561a99d46752821a75041073e0804303e84320108c8e2cf825201c824233f86c239d83f64c3888609b878e04e8aaa0f3929601e83560b5815a04182863318c420bb823e195404310c82f601082b62f380fa05082b60908b0a2cf826e013878e2f58a8e50690820d6404303e8b0a050804213582aa27d941a2a6913644a82da3164043010910202489c1010c2aa010419b22e8425065dd6663b820e2a08bfe2fa8a1d064c406066418303e814e7a28ec244c417f101901e0fd400b03e814208e87a6002417707183a904ac29a250412710289d1048c2b602e40fb03e812204a8f8205d812304882be0ac81bd048c0fa0ac8f8204840fb03e82b204940fb05f81be3e3817e06f818206480fa0658342068419711981d60498c8a1808b6a0f7417f0af812503ec1260a980f905ec1ae25c839505ac2ae061412705d81260658f8e05f8126440816a198817905acf8e05f816a119834244081d6068a05605e417705d82b604944470aa894110ccf2204d43d319283d210c443b270829a2f244330af804610c81460a9838655544331bc8065065c29a065441b01d89cd00dc40e00d9ebe64a406b34b80690e0c822102841907fc352009401b3b685c216f85aa0e08b4e1198b2617b81de025801a65a81fe18d924243982ca073409701986ee025401b0068945109c40a15844231018421070cbfa070408f001808e105400b00282ca67b44230fd800620886b9066c8220fd4053514856e1e383f617b9d59004c05200440230088199054c0120088151080c012008820106ec1ba00441b300881b1107dfe600444130048022104440700884060044403004802210044170089aed0fec0220fe8011033c0ce00443f700480220fd435b0d680110ffca4600443f30088809)) (q (ReplayFast.packedGroup 6 0x280160af9115008c01a3e0800a005801a00784662b682b207c81ea05c81664938059007c016026401b00280160af82b20dc92360b39511005c00a03e8f220718046006801e02980260508b26008810a005800674698ba081401703e800a00782c2005802a00d402f0a9800900ac0fa0088032006402303e800a006801e0b0814200980a611080161bc82a61c5832e62b9cde73582b23108b5a00882624f68382106835d009c0fa002801a2c9801e0b081c6011843606e802200582a60ac834e4f6804289393dd008c00a00680460018d3604389d1007c01e03e800a008804606e8145008c00a011801e00886f205140230078026008800a0118f220b481ee03383ba08d4023008801d009c01e009800a0068b26406802201180063c8813200e87820d382d207b870200b8236044801a2c9834e07a802900ec0fa002801a10280162c6824e47c90ea10788be00dc2a67fa402b002801a2c980463c881ee10a870202f4027100800a03e80460018232009802a1fa80361bc8436736403700280fa00680460018033009802a0718042085801900ac01600282a67ff40278938019008c0fa0028d3a01182320978146464876e093401f00280160ac82a64f0401b00280160af82a60ac93e1005c00a03e801610c814208c80463c883861bc81ba09383d20cb91f23108ffe006819210183f6108858e0359fa20708e4a063401b03e800a050823210d9cdd005c00a03e8016050823209080463c88b261198132013813a0f786f206e832e07b8c420e983be62b8d763d88fca8f883c9005c00a03e823234e825e464876e0938385004c2be002400f0108465002c0120b2800e3de801a005800a3948bca03c8091002c0fa00781c6004801a050800e00883f60ad8ea63a180da002829a0f6858e270878e00987ce3b984ea065865a0f9402703e801a0ad801e008800e0fd80163a980da002858e0f68e86071814204e8035008c01a15b8121007c01a0db4017005825202d836d006cf8e00340130038f8e0068bca02e80fa0038f8e0068ea60048f7a3238bca036823a00781420718a3e15b878e0fd83da0a49d1a00283462878bea017401f0038f8e00680123a98bca036829a270856e90a83d9006c0fa0038f8e0068012024856e0f683f6008814e3de801600780261e78bf21fa803e7654027007800e3e38012024856e0fd878e00680160098d3a1f1803a07682c5009c0fa0038092004878e05380227a2913a4668f7a0e982de01e401f0038f8e0068012024856e0f683f61e38f7a005805e0078d3a0098c420fa803e00480921e3800e3e3856e0fd801a0f6801e34e80263108f7a3d783a63749ef228f858e0fb816d009c0fa05380227a2913a466800e3de833e030823a302401f003805e3de83a6005966a1f1819e3c48fea3b88ee63b5803e007401b00380123de83a63a1801a01f87a616380260be840e03ba1fe28380ae374981602440270038a3e006831a0088f7a3a180160a380b64d58c0a0898071006c7a607f81320038f7a0e98026284813a01680ae03e81fe05380227a2913279a8a862c2800e3a18012005801a54a83320ba401b2ba8ae60038f7a005801a1a282ea17580b20244027003858e0038e8604e840d008c00e28f82b633b401f2df87d24bb40130ec800e3de802600780120aa87bd004c026003801600780223a38efa012801200c8029004c0fa071800e004858d012c68a003402b0038a3e00a403303e81c60538b0a44c913a1db919a3cb839a3ce402b03e814e7a28445009c00e0078f8e10e401f007878a008401f0038f7a0038f8e0ec80fa00a814e2c2802600380620078c4209d806e1e791a23b1a2ee2a780320179cf900cc032005401f019806a00a80620098016012801d01ac02a0188026735804a3ed406300983620a88301012c0fa00a8b0a00380223a3837e163804a62c9cfa08480620ce8289012c02a009802203e80161a8814e2c280322a7a0d21cd91321db800e80c8f2d00ac0fa009800e0088e8e00583123238ea60a581c673e8062017868a2fa837673d402744b802303e800e00a8f8e3cd814e00580263a18022012805e2ff8f7a09ea25e01d9e8a44e919a0d4806a0e983b201b807a09f9d8a3ed407b04e829d012c43e04683ad008c0fa00a800e3e38f360538e86009801603183b200883a601a804a10f9d1a6308366046813a104404b03e83a60d48cc600580c60ec802a0038f8e3cd814e3a1802604c813a49d929607d814a01d82b67a29132451913a0e7900246681b60e480d602880ea31084226db402b03e8026005800e00a80c63a18f8e05083b20129bea618840606483f605f8f7a3db858e45082820e9929a8e1813a0d481cd012c026005800e074833610f8f7a084402b0098016003802a074833610f8b7e017402b0ec80fa0038e863e380260059bde6f8827e1a7869a0139bce6f581420f083ae0129bea0a49e3600a8006064a43e0fe80f5018cc02083405f3a18f7a0834027003805e) (ReplayFast.packedGroup 3 0x1008b5e47d8055001c01e00a80160098466021a37200f800e01181320954003007803600180260008022019846604ca39e0e3400700d800600a8031001c02a00d8026002901a000802200e801600b815a039846601389d204c838e310800605a4037018806a007402f00b803501ac00202a813204e8162019c02a00540630e98026040801d017df4603e405b0b580f9013c28603e4017005924d002c232002404b1c48009011c21e03e404305080f900fc016541403b00594f500dc0164fb4033005945d00ac2b2002400303e800a0d4821e00086ee0b8801d008c0221028027))))) (ReplayFast.packedGroup 2 0x2a0008f820dc80023e080060009102004950e5f782422cf826e075947600294523bf800e23394f9003c00239f80120178e3600695da53c8cc6016400b00480022238442440804251d804a001950e5f78051001cf7a000c01e00080262c98006))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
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
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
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
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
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
  intro h8 h16 h70 h72 h76 h78 h84 h90 h94 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29299 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 7 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1108,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z1108,Z1108⟩,⟨Z1772,(zp false [3,24] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,27,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z194,(zb 41 1 (by decide)),Z194,Z194⟩,⟨(R u8 Z1204 8),(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1973 70),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2770,(zp false [23,30,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z512,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),Z512,Z512⟩,⟨Z1388,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1388,Z1388⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2882,(zp false [51,53,57] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R Z932 u84 84),(zp true [28,59] [32] 0 1 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1541 u26 26),(zp true [26,41,55] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2329,(zp false [9,23,53] [] 0 0 (by decide)),Z2329,Z2329⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1148,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z1849,(zp false [17,18] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨Z2628,(zp false [20,23,30] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(m.conC 10 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u8 Z1221 8),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2020,(zp false [3,6,17] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2791,(zp false [24,39,51] [] 0 0 (by decide)),Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1411,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1411,Z1411⟩,⟨Z2206,(zp false [3,30,39] [] 0 0 (by decide)),Z2206,Z2206⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨Z988,(zp true [31,61] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1599,(zp true [31,35,41] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,20,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R u128 (zu 61 1 [60,63,57] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1164,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨Z1876,(zp false [20,27] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2678 u84 84),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z348 u72 72),(zb 54 2 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1279 u26 26),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,(zp false [3,17,30] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u127 Z2833 127),(zp false [27,54,57] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z767,(zp true [14,61] [32] 0 1 (by decide)),Z767,Z767⟩,⟨(R Z1439 u26 26),(zp true [21,31,59] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [6,17,39] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z1005,(zp true [38,55] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1615,(zp true [31,41,55] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u128 (R u127 (zu 63 1 [62,61,47] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1187,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨bk109.1.1.2.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2731,(zp false [23,27,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 59 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1349 90),(zp true [14,55,61] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2076,(zp false [3,20,23] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R Z2866 u64 64),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [22,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1505,(zp true [22,37,47] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z1078,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1078,Z1078⟩,⟨Z1656,(zp true [37,38,47] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z1121 u6 6),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1781,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨Z2575,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 42 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1208,(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),Z1208,Z1208⟩,⟨Z1981,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1981,Z1981⟩,⟨Z2776,(zp false [23,33,57] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1393,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1393,Z1393⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,27,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u128 (zu 55 1 [63,39,23] (by decide)) 128)⟩,⟨⟨Z958,(zp true [31,37] [16] 1 0 (by decide)),Z958,Z958⟩,⟨Z1573,(zp true [28,31,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 20 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1152,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨Z1856,(zp false [17,39] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2648,(zp false [20,23,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z308 8),(zb 51 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1236,(zp true [14,22,31] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨Z2032,(zp false [3,6,53] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R Z2813 u63 63),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1419,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1419,Z1419⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨Z993,(zp true [35,47] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1603,(zp true [31,35,61] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R Z2456 u64 64),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 (zu 61 1 [63,53,45] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 27 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1175,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨Z1880,(zp false [20,39] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 55 1 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1286 90),(zp true [14,35,41] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2058 8),(zp false [3,17,53] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2843,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1464 u76 76) u84 84),(zp true [21,41,61] [] 0 0 (by decide)),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨bk43.2.1.2.1.1,(zp false [6,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨Z1009,(zp true [41,55] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1619,(zp true [31,47,59] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R u128 (R u127 (zu 63 1 [62,59,31] (by decide)) 127) 128)⟩⟩,⟨⟨⟨Z139,(zb 33 5 (by decide)),Z139,Z139⟩,⟨Z1191,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨bk109.1.1.2.2.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2750,(zp false [23,27,57] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z455,(zb 59 4 (by decide)),Z455,Z455⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2081,(zp false [3,20,39] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2870,(zp false [30,39,53] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [26,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1510,(zp true [26,28,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u45 Z2312 45),(zp false [6,39,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨Z1090,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1090,Z1090⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [37,47,61] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.1.2.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 14 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u70 Z1127 70),(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,51] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,30,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 44 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u8 Z1213 8),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1986,(zp false [33,39] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨Z2781,(zp false [23,51,53] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨(R Z559 u76 76),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1398,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1398,Z1398⟩,⟨Z2177,(zp false [3,27,54] [] 0 0 (by decide)),Z2177,Z2177⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z979,(zp true [31,38] [32] 0 1 (by decide)),Z979,Z979⟩,⟨Z1578,(zp true [28,31,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,18,27] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1156,(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),Z1156,Z1156⟩,⟨Z1864,(zp false [18,23] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨Z2652,(zp false [20,24,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z340,(zb 51 5 (by decide)),Z340,Z340⟩,⟨(R Z1251 u72 72),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2046 u111 111),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2820,(zp false [27,39,51] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1423,(zp true [21,26,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨Z997,(zp true [37,38] [32] 0 1 (by decide)),Z997,Z997⟩,⟨(R u127 Z1607 127),(zp true [31,37,59] [] 0 0 (by decide)),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R u128 (R u127 (zu 62 1 [63,60,30] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 29 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1179,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨Z1884,(zp false [20,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z363 8),(zb 55 4 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1335 90),(zp true [14,37,47] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2062 8),(zp false [3,18,27] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2850,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1470,(zp true [22,26,28] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z1064,(zp true [47,59] [16] 1 0 (by decide)),Z1064,Z1064⟩,⟨(R u16 Z1628 16),(zp true [31,59,61] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R u128 (zu 63 1 [61,59,55] (by decide)) 128)⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 37 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1195,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1195,Z1195⟩,⟨Z1955,(zp false [24,54] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2757,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 61 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1361,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1361,Z1361⟩,⟨Z2089,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2089,Z2089⟩,⟨(R u128 Z2874 128),(zp false [30,53,54] [] 0 0 (by decide)),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z883,(zp true [28,31] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R Z1516 u94 94),(zp true [26,31,38] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.2.1.2,(zp false [9,17,23] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u128 (zu 59 1 [63,51,43] (by decide)) 128)⟩,⟨⟨Z1095,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [41,47,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 17 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1134,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z1134,Z1134⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,39,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 47 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1217 8),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1990,(zp false [51,54] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2785,(zp false [24,27,53] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1407,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨Z2201,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z983 u84 84),(zp true [31,55] [16] 1 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1586,(zp true [28,47,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,18,51] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 23 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1160,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨Z1870,(zp false [18,53] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨Z2671,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2671,Z2671⟩⟩,⟨⟨Z344,(zb 53 3 (by decide)),Z344,Z344⟩,⟨Z1267,(zp true [14,31,35] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2050,(zp false [3,17,20] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u127 Z2827 127),(zp false [27,51,54] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z724,(zp true [14,41] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1433,(zp true [21,31,37] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.1.2.2.1.1,(zp false [3,51,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨Z1001,(zp true [37,61] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨(R u127 Z1611 127),(zp true [31,38,55] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(R u127 (zu 62 1 [60,58,54] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1183,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨Z1888,(zp false [23,30] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 57 3 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u90 Z1342 90),(zp true [14,47,55] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2066,(zp false [3,18,51] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2859,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [22,31] [32] 0 0 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1475,(zp true [22,31,41] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z1070,(zp true [55,61] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨(R u16 Z1637 16),(zp true [35,38,47] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(R u128 (zu 63 1 [61,47,31] (by decide)) 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 38 1 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1199,Z1199⟩,⟨(R Z1966 u6 6),(zp false [27,53] [40] 1 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2763,(zp false [23,30,33] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 61 4 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1369,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1369,Z1369⟩,⟨(R Z2099 u72 72),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2878,(zp false [39,51,54] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R Z907 u26 26),(zp true [28,38] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1523,(zp true [26,31,59] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨Z1100,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u76 76) u84 84),Z1100,Z1100⟩,⟨Z1755,(zp false [20] [40,46] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,23,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 9 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1110,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1110,Z1110⟩,⟨Z1778,(zp false [3,27] [40] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.1.1,(zp false [18,27,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1205,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1205,Z1205⟩,⟨Z1975,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1975,Z1975⟩,⟨Z2772,(zp false [23,33,39] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1390,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u128 (zu 55 1 [51,63,39] (by decide)) 128)⟩,⟨⟨Z936,(zp true [28,61] [16] 1 0 (by decide)),Z936,Z936⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [26,47,55] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 18 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1149,(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨Z1850,(zp false [17,20] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2645,(zp false [20,23,33] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 47 5 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1223,(zp true [14,21,47] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2021,(zp false [3,6,27] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2797,(zp false [24,39,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,59] [16] 1 0 (by decide)) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1412,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk43.2.1.1.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨Z990,(zp true [35,37] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1600,(zp true [31,35,47] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R u128 (zu 61 1 [60,63,53] (by decide)) 128)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 26 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1165,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨Z1877,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1877,Z1877⟩,⟨(R Z2679 u84 84),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z349 u72 72),(zb 54 3 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1281 90),(zp true [14,31,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2055,(zp false [3,17,33] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2836,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z2836,Z2836⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u90 Z1440 90),(zp true [21,31,61] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z1006,(zp true [38,59] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨(R u127 Z1616 127),(zp true [31,41,59] [] 0 0 (by decide)),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,27,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R u128 (R u127 (zu 63 1 [62,61,31] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1188,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨bk109.1.1.2.2.1,(zp false [23,54] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2734,(zp false [23,27,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 59 2 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1353 90),(R (zp true [19,21,22] [] 0 0 (by decide)) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2077,(zp false [3,20,27] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2867,(zp false [30,33,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [26,28] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1506,(zp true [22,47,55] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z1082,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1082,Z1082⟩,⟨(R u128 Z1658 128),(zp true [37,38,55] [] 0 0 (by decide)),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨bk49.1.2.2.1.1,(zp false [17,53,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 9 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1122,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),Z1122,Z1122⟩,⟨Z1782,(zp false [3,39] [40] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 42 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u8 Z1209 8),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u70 Z1982 70),(zp false [30,51] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2777,(zp false [23,39,51] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1394,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1394,Z1394⟩,⟨Z2155,(zp false [3,27,39] [] 0 0 (by decide)),Z2155,Z2155⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨Z959,(zp true [31,37] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1574,(zp true [28,31,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,51,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u127 bk109.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1153,(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z1858,(zp false [17,51] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2649,(zp false [20,23,54] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z309 8),(zb 51 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(zp true [14,22,47] [] 0 0 (by decide)),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2038,(zp false [3,6,57] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u127 Z2815 127),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1420,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1420,Z1420⟩,⟨(R u43 Z2225 43),(zp false [3,33,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨Z994,(zp true [35,55] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1604,(zp true [31,37,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u128 Z2475 128),(zp false [17,20,54] [] 0 0 (by decide)),(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 29 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1176,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨Z1881,(zp false [20,51] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,33,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z359 8),(zb 55 2 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1287 90),(zp true [14,35,47] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2059 8),(zp false [3,17,54] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2844,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1466,(zp true [21,47,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z1042,(zp true [41,59] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1625,(zp true [31,47,61] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.2.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R u128 (R u127 (zu 63 1 [62,55,47] (by decide)) 127) 128)⟩⟩,⟨⟨⟨Z141,(zb 35 1 (by decide)),Z141,Z141⟩,⟨Z1192,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨Z1939,(zp false [24,39] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2754,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z459,(m.conC 0 (by decide)),Z459,Z459⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2083,(zp false [3,20,51] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨(R u128 Z2871 128),(zp false [30,39,54] [] 0 0 (by decide)),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [26,55] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1513 u94 94),(zp true [26,28,61] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u128 (zu 59 1 [57,63,51] (by decide)) 128)⟩,⟨⟨Z1091,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1091,Z1091⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [37,55,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,23,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1128,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1128,Z1128⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,53] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.1,(zp false [18,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 44 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1214,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1214,Z1214⟩,⟨(R u70 Z1987 70),(zp false [39,51] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2782,(zp false [23,51,54] [] 0 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨(R u16 Z571 16),(R (zp true [11,37] [16] 1 0 (by decide)) u76 76),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1399,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1399,Z1399⟩,⟨Z2178,(zp false [3,27,57] [] 0 0 (by decide)),Z2178,Z2178⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z980,(zp true [31,41] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1580,(zp true [28,37,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zu 61 0 [60,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 21 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1157,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1157,Z1157⟩,⟨Z1866,(zp false [18,23] [46] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2660,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2660,Z2660⟩⟩,⟨⟨Z341,(zb 53 0 (by decide)),Z341,Z341⟩,⟨(R (R Z1252 u72 72) u84 84),(zp true [14,28,31] [] 0 0 (by decide)),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2047 u111 111),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2821 127),(zp false [27,39,53] [] 0 0 (by decide)),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [14,31] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1430,(zp true [21,26,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨Z998,(zp true [37,47] [32] 0 1 (by decide)),Z998,Z998⟩,⟨(R u127 Z1608 127),(zp true [31,37,61] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk49.1.1.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R u128 (R u127 (zu 62 1 [63,58,54] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 30 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1180,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨Z1885,(zp false [23,24] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 57 0 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1336 90),(zp true [14,37,55] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2063,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2063,Z2063⟩,⟨Z2852,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1471,(zp true [22,26,31] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z1065,(zp true [47,59] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1630,(zp true [35,37,38] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R u128 (zu 63 1 [61,59,47] (by decide)) 128)⟩⟩,⟨⟨⟨Z161,(zb 37 3 (by decide)),Z161,Z161⟩,⟨Z1196,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1196,Z1196⟩,⟨Z1960,(zp false [24,57] [40] 1 0 (by decide)),Z1960,Z1960⟩,⟨Z2759,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(m.conC 7 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1362,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1362,Z1362⟩,⟨Z2092,(zp false [3,23,30] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨(R u128 Z2875 128),(zp false [33,39,53] [] 0 0 (by decide)),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [28,35] [16] 1 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1517 u94 94),(zp true [26,31,41] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u128 (zu 59 1 [63,51,27] (by decide)) 128)⟩,⟨⟨Z1096,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z1096,Z1096⟩,⟨Z1731,(zp true [41,55,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,23,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 17 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u70 Z1137 70),(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1833,(zp false [6,27] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 47 2 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u8 Z1218 8),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1996,(zp false [51,57] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2786,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u16 Z584 16),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1408,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1408,Z1408⟩,⟨Z2202,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z984 u84 84),(zp true [31,55] [32] 0 1 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1589,(zp true [28,47,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.2.1.2,(zp false [17,18,53] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 24 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1161,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨Z1873,(zp false [18,57] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨Z2675,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2675,Z2675⟩⟩,⟨⟨Z345,(zb 53 5 (by decide)),Z345,Z345⟩,⟨(R Z1275 u26 26),(zp true [14,31,37] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2051,(zp false [3,17,23] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u127 Z2828 127),(zp false [27,51,57] [] 0 0 (by decide)),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1434 u26 26),(zp true [21,31,41] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,17,18] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z1002,(zp true [38,41] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1612,(zp true [31,38,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 31 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1184,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨Z1889,(zp false [23,33] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zb 57 4 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u90 Z1343 90),(zp true [14,47,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2067 8),(zp false [3,18,53] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2861 u64 64),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [22,31] [32] 0 1 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1477,(zp true [22,31,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.2.1.1,(zp false [6,27,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨Z1071,(zp true [59,61] [32] 0 1 (by decide)),Z1071,Z1071⟩,⟨(R u16 Z1639 16),(zp true [35,38,55] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(R u128 (zu 63 1 [59,47,31] (by decide)) 128)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zb 38 2 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1200,Z1200⟩,⟨(R Z1967 u6 6),(zp false [27,54] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2764,(zp false [23,30,51] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z503 78),(m.conC 6 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1371,Z1371⟩,⟨(R Z2100 u72 72),(zp false [3,23,53] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2879,(zp false [39,53,54] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R Z908 u26 26),(zp true [28,41] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1528,(zp true [26,31,61] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z1102,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),Z1102,Z1102⟩,⟨Z1756,(zp false [3,17] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,24,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 9 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1113,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),Z1113,Z1113⟩,⟨Z1779,(zp false [3,27] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,27,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 41 3 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1206,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Z1206,Z1206⟩,⟨(R u70 Z1976 70),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2773,(zp false [23,33,51] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1391,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u128 (zu 55 1 [51,63,23] (by decide)) 128)⟩,⟨⟨Z941,(zp true [28,61] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [26,47,59] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk45.2.2.1.1.1,(zp false [9,27,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,bk109.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 18 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1150,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z1851,(zp false [17,23] [40] 1 0 (by decide)),Z1851,Z1851⟩,⟨Z2646,(zp false [20,23,39] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z300,(zb 48 0 (by decide)),Z300,Z300⟩,⟨Z1229,(zp true [14,22,26] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2025,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2025,Z2025⟩,⟨(R Z2809 u63 63),(zp false [24,39,54] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1413,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1413,Z1413⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,30,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨Z991,(zp true [35,38] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1601,(zp true [31,35,55] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R u128 (zu 61 1 [63,57,53] (by decide)) 128)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 27 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1166,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨Z1878,(zp false [20,30] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨(R Z2680 u84 84),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z350 u72 72),(m.conC 3 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u90 Z1283 90),(zp true [14,31,59] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2056 8),(zp false [3,17,39] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2840,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u90 Z1443 90),(zp true [21,37,47] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,18,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z1007,(zp true [38,61] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨(R u127 Z1617 127),(zp true [31,41,61] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R u128 (R u127 (zu 63 1 [62,59,55] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1189,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1189,Z1189⟩,⟨bk109.1.1.2.1.2,(zp false [23,57] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2748,(zp false [23,27,53] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 8 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2078,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2078,Z2078⟩,⟨(R u128 Z2868 128),(zp false [30,33,51] [] 0 0 (by decide)),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1507,(zp true [22,47,59] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.2.1.1.1.1,(zp false [6,39,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R u128 (zu 59 1 [58,63,51] (by decide)) 128)⟩,⟨⟨Z1083,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1083,Z1083⟩,⟨(R u128 Z1660 128),(zp true [37,41,47] [] 0 0 (by decide)),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 11 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u70 Z1124 70),(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1784,(zp false [3,39] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 42 2 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1210,(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),Z1210,Z1210⟩,⟨(R u70 Z1984 70),(zp false [30,53] [40] 1 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2779,(zp false [23,39,53] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1395,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1395,Z1395⟩,⟨Z2175,(zp false [3,27,51] [] 0 0 (by decide)),Z2175,Z2175⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z960,(zp true [31,38] [16] 1 0 (by decide)),Z960,Z960⟩,⟨Z1575,(zp true [28,31,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 20 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z1862,(zp false [17,53] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2650,(zp false [20,23,57] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z310 8),(zb 51 2 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1249 u84 84),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2043 u111 111),(zp false [3,9,20] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2817,(zp false [27,30,39] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1421,(zp true [21,26,28] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,33,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨Z995,(zp true [35,59] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R u127 Z1605 127),(zp true [31,37,47] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u128 Z2478 128),(zp false [17,23,24] [] 0 0 (by decide)),(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u128 (R u127 (zu 62 1 [63,60,58] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 29 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1177,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z1882,(zp false [20,53] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk49.2.2.1.2.1,(zp false [20,33,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 55 3 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1290 90),(zp true [14,35,55] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2060,(zp false [3,18,20] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2846,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1467,(zp true [21,47,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨Z1044,(zp true [47,55] [16] 1 0 (by decide)),Z1044,Z1044⟩,⟨Z1626,(zp true [31,55,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R u128 (R u127 (zu 63 1 [62,55,31] (by decide)) 127) 128)⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 35 2 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1193,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨Z1943,(zp false [24,51] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2755,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(m.conC 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2086,(zp false [3,20,53] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2872,(zp false [30,51,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,55] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1514 u94 94),(zp true [26,31,35] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.2.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u128 (zu 59 1 [57,63,27] (by decide)) 128)⟩,⟨⟨Z1093,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1093,Z1093⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [38,47,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u70 Z1131 70),(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,54] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u8 Z1215 8),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1988 70),(zp false [39,53] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2783,(zp false [23,53,54] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1400,Z1400⟩,⟨Z2195,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2195,Z2195⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z981,(zp true [31,47] [16] 1 0 (by decide)),Z981,Z981⟩,⟨Z1583,(zp true [28,41,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk109.2.1.2.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 21 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1158,(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨Z1867,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1867,Z1867⟩,⟨Z2662,(zp false [20,27,51] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z342,(zb 53 1 (by decide)),Z342,Z342⟩,⟨(R (R Z1253 u72 72) u84 84),(zp true [14,28,35] [] 0 0 (by decide)),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2048 u111 111),(zp false [3,9,53] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2822 127),(zp false [27,39,54] [] 0 0 (by decide)),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [14,35] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1431,(zp true [21,26,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨Z999,(zp true [37,55] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1609,(zp true [31,38,41] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(R u128 (R u127 (zu 62 1 [63,58,30] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 30 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1181,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨Z1886,(zp false [23,27] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.1.1,(zp false [20,39,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 57 1 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u90 Z1337 90),(zp true [14,37,61] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2064 8),(zp false [3,18,30] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2853,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1472,(zp true [22,28,31] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk43.2.2.1.1.1,(zp false [6,23,57] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨Z1067,(zp true [47,61] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨(R u16 Z1633 16),(zp true [35,37,47] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R u128 (zu 63 1 [61,59,31] (by decide)) 128)⟩⟩,⟨⟨⟨Z165,(zb 37 4 (by decide)),Z165,Z165⟩,⟨Z1197,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1197,Z1197⟩,⟨Z1964,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1964,Z1964⟩,⟨Z2760,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2760,Z2760⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 61 2 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1365,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1365,Z1365⟩,⟨(R Z2097 u72 72),(zp false [3,23,33] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2876,(zp false [33,51,53] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R Z905 u26 26),(zp true [28,35] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1518,(zp true [26,31,47] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u128 (zu 59 1 [63,43,27] (by decide)) 128)⟩,⟨⟨Z1097,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z1097,Z1097⟩,⟨Z1742,(zp true [47,55,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.1.1,(zp false [18,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u70 Z1140 70),(R (zp true [11,21,59] [] 0 0 (by decide)) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1837,(zp false [6,53] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 47 3 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1219,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1219,Z1219⟩,⟨Z2006,(zp false [53,54] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2787,(zp false [24,30,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z589,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),Z589,Z589⟩,⟨Z1409,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨Z2203,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z985 u84 84),(zp true [31,59] [32] 0 1 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1593,(zp true [28,59,61] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,18,54] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 24 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1162,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),Z1162,Z1162⟩,⟨Z1874,(zp false [20,23] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨(R Z2676 u84 84),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z346,(zb 54 0 (by decide)),Z346,Z346⟩,⟨(R Z1276 u26 26),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2052,(zp false [3,17,27] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R u127 Z2830 127),(zp false [27,53,54] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z750,(zp true [14,55] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R Z1435 u26 26),(zp true [21,31,47] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z1003,(zp true [38,47] [16] 1 0 (by decide)),Z1003,Z1003⟩,⟨(R u127 Z1613 127),(zp true [31,38,61] [] 0 0 (by decide)),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u49 Z2505 49),(zp false [17,23,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R u127 (zu 63 1 [62,61,59] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 31 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1185,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1185,Z1185⟩,⟨Z1890,(zp false [23,39] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z406,(m.conC 2 (by decide)),Z406,Z406⟩,⟨(R u90 Z1347 90),(zp true [14,47,61] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2068 8),(zp false [3,18,54] [] 0 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2864 u64 64),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [22,38] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1503,(zp true [22,31,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z1072,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),Z1072,Z1072⟩,⟨(R u16 Z1642 16),(zp true [35,47,55] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2521 113),(zp false [17,39,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u128 (zu 63 1 [55,47,31] (by decide)) 128)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(zb 38 3 (by decide)),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1201,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1201,Z1201⟩,⟨(R Z1969 u6 6),(zp false [27,57] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2768,(zp false [23,30,53] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1383,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),Z1383,Z1383⟩,⟨(R Z2101 u72 72),(zp false [3,23,57] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2880 128),(zp false [39,53,57] [] 0 0 (by decide)),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u90 Z927 90),(zp true [28,47] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1534,(zp true [26,37,47] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.2.1.2.1.1,(zp false [9,23,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨Z1104,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84),Z1104,Z1104⟩,⟨Z1768,(zp false [3,20] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 9 2 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R Z1118 u6 6),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1780,(zp false [3,27] [46] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.1,(zp false [18,27,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 41 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u8 Z1207 8),(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u70 Z1979 70),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2775,(zp false [23,33,53] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1392,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1392,Z1392⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,27,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨Z957,(zp true [31,35] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1572,(zp true [26,55,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 18 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1151,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z1853,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨Z2647,(zp false [20,23,51] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z303 8),(zb 48 2 (by decide)),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1231,(zp true [14,22,28] [] 0 0 (by decide)),Z1231,Z1231⟩,⟨Z2026,(zp false [3,6,39] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2810,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1418,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z992,(zp true [35,41] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R u127 Z1602 127),(zp true [31,35,59] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2435,(zp false [17,20,51] [] 0 0 (by decide)),Z2435,Z2435⟩,(R u128 (zu 61 1 [63,57,45] (by decide)) 128)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 27 3 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1167,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨Z1879,(zp false [20,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2681,(zp false [20,30,51] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z351 u72 72),(zb 54 5 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u90 Z1284 90),(zp true [14,31,61] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2057,(zp false [3,17,51] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2841,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u90 Z1452 90),(zp true [21,41,47] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,18,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z1008,(zp true [41,47] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨(R u127 Z1618 127),(zp true [31,47,55] [] 0 0 (by decide)),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R u128 (R u127 (zu 63 1 [62,59,47] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1190,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨bk109.1.1.2.2.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2749,(zp false [23,27,54] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 59 3 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [19,21,31] [] 0 0 (by decide)) u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2080,(zp false [3,20,33] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2869,(zp false [30,39,51] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [26,38] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1509,(zp true [26,28,31] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u128 (zu 59 1 [58,63,27] (by decide)) 128)⟩,⟨⟨Z1089,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1089,Z1089⟩,⟨(R u128 Z1669 128),(zp true [37,47,55] [] 0 0 (by decide)),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨bk49.1.2.1.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 11 4 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1125,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z1125,Z1125⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,39] [46] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,30,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 44 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u8 Z1211 8),(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u70 Z1985 70),(zp false [30,54] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2780,(zp false [23,39,54] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,35] [16] 1 0 (by decide)) u76 76),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1397,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨Z2176,(zp false [3,27,53] [] 0 0 (by decide)),Z2176,Z2176⟩,bk49.2.2.2.1.1⟩,⟨⟨Z962,(zp true [31,38] [32] 0 0 (by decide)),Z962,Z962⟩,⟨Z1577,(zp true [28,31,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.2.1.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨Z35,(zb 20 3 (by decide)),Z35,Z35⟩,⟨Z1155,(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z1863,(zp false [18,20] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨Z2651,(zp false [20,24,51] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z320,(zb 51 4 (by decide)),Z320,Z320⟩,⟨(R (R Z1250 u72 72) u84 84),(zp true [14,26,31] [] 0 0 (by decide)),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2044 u111 111),(zp false [3,9,27] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2819,(zp false [27,30,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1422,(zp true [21,26,31] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨Z996,(zp true [35,61] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1606,(zp true [31,37,55] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u111 111),(zp false [17,23,27] [] 0 0 (by decide)),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,(R u128 (R u127 (zu 62 1 [63,60,54] (by decide)) 127) 128)⟩⟩,⟨⟨⟨Z88,(zb 29 2 (by decide)),Z88,Z88⟩,⟨Z1178,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z1883,(zp false [20,54] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.1.2.1,(zp false [20,33,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(m.conC 9 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1306,(zp true [14,35,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2061,(zp false [3,18,23] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2847,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1468,(zp true [21,47,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,23,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨Z1063,(zp true [47,55] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1627,(zp true [31,55,61] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(R u128 (R u127 (zu 63 1 [62,47,31] (by decide)) 127) 128)⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 35 3 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1194,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1194,Z1194⟩,⟨Z1949,(zp false [24,53] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨Z2756,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2756,Z2756⟩⟩,⟨⟨(R Z483 u26 26),(zb 61 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1360,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨Z2087,(zp false [3,23,27] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2873,(zp false [30,51,54] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [28,31] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1515 u94 94),(zp true [26,31,37] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.2.1.1.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨Z1094,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1094,Z1094⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [41,47,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u70 Z1133 70),(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [18,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 47 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1216,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1216,Z1216⟩,⟨(R u70 Z1989 70),(zp false [51,53] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2784,(zp false [23,53,57] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1403,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1403,Z1403⟩,⟨Z2196,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2196,Z2196⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z982,(zp true [31,47] [32] 0 1 (by decide)),Z982,Z982⟩,⟨Z1584,(zp true [28,47,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 23 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1159,(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨Z1869,(zp false [18,39] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2668,(zp false [20,27,53] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z343,(zb 53 2 (by decide)),Z343,Z343⟩,⟨Z1254,(zp true [14,28,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2049,(zp false [3,17,18] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2823,(zp false [27,51,53] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [14,38] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1432,(zp true [21,28,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨Z1000,(zp true [37,59] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1610,(zp true [31,38,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R u128 (R u127 (zu 62 1 [63,54,30] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 30 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1182,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨Z1887,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1887,Z1887⟩,⟨bk113.2.2.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u8 Z372 8),(zb 57 2 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1341 90),(zp true [14,41,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2065 8),(zp false [3,18,39] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2856,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u16 Z787 16),(zp true [21,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1474,(zp true [22,31,38] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z1068,(zp true [55,59] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨Z1636,(zp true [35,37,55] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,33,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R u128 (zu 63 1 [61,55,31] (by decide)) 128)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(zb 38 0 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1198,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1198,Z1198⟩,⟨(R Z1965 u6 6),(zp false [27,39] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2762,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z492 78),(zb 61 3 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1368,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1368,Z1368⟩,⟨(R Z2098 u72 72),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2877 128),(zp false [39,51,53] [] 0 0 (by decide)),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z906,(zp true [28,37] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1521,(zp true [26,31,55] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 59 1 [51,43,27] (by decide))⟩,⟨⟨Z1099,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z1099,Z1099⟩,⟨Z1754,(zp true [47,55,61] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1143 u94 94),(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1840,(zp false [9,20] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨Z2626,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 47 4 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u8 Z1220 8),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2018,(zp false [53,57] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2790,(zp false [24,30,53] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1410,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1410,Z1410⟩,⟨Z2204,(zp false [3,30,33] [] 0 0 (by decide)),Z2204,Z2204⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26)⟩,⟨⟨(R Z986 u84 84),(zp true [31,61] [16] 1 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1597 u63 63),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [17,20,23] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 24 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1163,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨Z1875,(zp false [20,24] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2677 u84 84),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z347 u72 72),(zb 54 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1278 u26 26),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2053 8),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u127 Z2831 127),(zp false [27,53,57] [] 0 0 (by decide)),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z764,(zp true [14,59] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R Z1436 u26 26),(zp true [21,31,55] [] 0 0 (by decide)),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,17,27] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z1004,(zp true [38,47] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨(R u127 Z1614 127),(zp true [31,41,47] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.1.1.1.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u128 (R u127 (zu 63 1 [62,61,55] (by decide)) 127) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 11 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1186,(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨bk45.1.1.2.2.1,(zp false [23,51] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,27,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 59 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1348 90),(zp true [14,55,59] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2069 8),(zp false [3,18,57] [] 0 0 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2865 u64 64),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [22,47] [32] 0 1 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1504,(zp true [22,31,61] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z1076,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1076,Z1076⟩,⟨(R Z1647 u64 64),(zp true [35,47,59] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2522,(zp false [17,39,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(R u128 (zl 63 1 [61,59,55,47,31] (by decide)) 128)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(zb 38 4 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1203,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1203,Z1203⟩,⟨Z1970,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1970,Z1970⟩,⟨Z2769,(zp false [23,30,54] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [11,19] [16] 1 0 (by decide)) u76 76) u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1387,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z1387,Z1387⟩,⟨Z2102,(zp false [3,24,27] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨(R u128 Z2881 128),(zp false [51,53,54] [] 0 0 (by decide)),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u90 Z929 90),(zp true [28,55] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [26,38,61] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [9,23,39] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u127 bk109.2.2.2.1.2.2 127)⟩,⟨⟨Z1106,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),Z1106,Z1106⟩,⟨Z1769,(zp false [3,23] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.2.2.1,(zp false [18,27,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 7 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

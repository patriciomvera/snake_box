import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s26708 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144024269602144328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550824083) (lf 9298077834343338311710) (lf 12550824083) (lf 12550824083)) (node (lf 5973385241) (lf 846770197829599244) (lf 5973385241) (lf 5973385241)) (lf 2089087)) (node (node (lf 109961364447364) (lf 139646432772112) (lf 109961364447364) (lf 109961364447364)) (node (lf 2064573) (lf 1135023662652096556) (lf 2064573) (lf 2064573)) (node (lf 123709622460577) (lf 6789167512429386874900) (lf 123709622460577) (lf 123709622460577)) (lf 3522869)) (node (node (lf 116558232961156) (lf 1008889885857513496) (lf 116558232961156) (lf 116558232961156)) (node (lf 99135754527527676485877768) (lf 9371873843126332932172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 1098982773421408318) (lf 15906726091) (lf 15906726091)) (lf 3408249)) (node (node (lf 8191210140627843072142) (lf 1008908577555300380) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535388905489) (lf 1098966279136378888) (lf 44535388905489) (lf 44535388905489)) (node (lf 958549) (lf 140750106279986) (lf 958549) (lf 958549)) (lf 112163272884252))) (node (node (node (lf 1089541) (lf 1008922871206674499) (lf 1089541) (lf 1089541)) (node (lf 1387172460662915092) (lf 139646432804904) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1007699) (lf 1044938477039058956) (lf 1007699) (lf 1007699)) (lf 3187075)) (node (node (lf 24740957921293) (lf 109955995140112) (lf 24740957921293) (lf 24740957921293)) (node (lf 175926223028280) (lf 9371846811632964010042) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 1153055654958497812) (lf 1990887) (lf 1990887)) (lf 3375433)) (node (node (lf 1237127) (lf 7822320290746845429784) (lf 1237127) (lf 1237127)) (node (lf 13758980235) (lf 630578720192692232) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 140753864228980) (lf 139104127639757) (lf 139104127639757)) (lf 3408255)) (node (node (lf 1351717) (lf 954875276826345500) (lf 1351717) (lf 1351717)) (node (lf 942163) (lf 7010591485112017682440) (lf 942163) (lf 942163)) (node (lf 7986913385) (lf 936856487249707076) (lf 7986913385) (lf 7986913385)) (lf 927848736225869854))) (node (node (node (lf 11074117765) (lf 837753097467133968) (lf 11074117765) (lf 11074117765)) (node (lf 4362543145) (lf 1144030862041055272) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 765699907113009166) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375385)) (node (node (lf 9961593089371192508422) (lf 1135023662652096528) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97926681115943859833552900) (lf 927851479636181056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 103365234393126) (lf 7852564517) (lf 7852564517)) (lf 3391829)) (node (node (lf 7969822190145161576596) (lf 86864371630108) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 114912724033677) (lf 116010423418930) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 8781478931584518651940) (lf 17114718415) (lf 17114718415)) (lf 112163272884240)) (node (node (lf 57727112241189) (lf 954849988058611742) (lf 57727112241189) (lf 57727112241189)) (node (lf 8117540287063797563540) (lf 9002947931467330224136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255332411) (lf 1153049061915164752) (lf 8255332411) (lf 8255332411)) (lf 116561319460908))) (node (node (node (lf 1122313) (lf 138546786828304) (lf 1122313) (lf 1122313)) (node (lf 103916399648923) (lf 138546787123244) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353237) (lf 1153051256509267982) (lf 16980353237) (lf 16980353237)) (lf 3490079)) (node (node (lf 1225023080250834952) (lf 1143997876691763224) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 13893181639) (lf 1144030862041055296) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1098976176351641650) (lf 15638257831) (lf 15638257831)) (lf 3514795)) (node (node (lf 1279038238836817932) (lf 138546786926620) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100949364644899552838074382) (lf 6789032397843495747592) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2105577) (lf 936852087726800934) (lf 2105577) (lf 2105577)) (lf 954846689523949592)) (node (node (lf 59926403964941) (lf 7822257243650597011486) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827033) (lf 103364831576076) (lf 1827033) (lf 1827033)) (lf 141304224768189) (lf 112161125400640)))) (node (node (node (node (lf 1335429) (lf 954875276826345539) (lf 1335429) (lf 1335429)) (node (lf 3825623061) (lf 9298113863140357341214) (lf 3825623061) (lf 3825623061)) (node (lf 729161) (lf 846774595876175884) (lf 729161) (lf 729161)) (lf 14093884494345342271550)) (node (node (lf 9597722763) (lf 116553870049296) (lf 9597722763) (lf 9597722763)) (node (lf 69823350956063) (lf 1144052852273938476) (lf 69823350956063) (lf 69823350956063)) (node (lf 8302034753247350751392) (lf 7674674278363839266836) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375425)) (node (node (lf 2080579607) (lf 7379535382582227583000) (lf 2080579607) (lf 2080579607)) (node (lf 128106595147913) (lf 9298167931624653324364) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 1098986071956291652) (lf 16846250155) (lf 16846250155)) (lf 3506553)) (node (node (lf 123156108132504) (lf 112155286831132) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912858317001) (lf 846766899026231304) (lf 114912858317001) (lf 114912858317001)) (node (lf 1135041812513980628) (lf 1098981675520393272) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 123156241842204))) (node (node (node (lf 4630585349) (lf 1135023667417153620) (lf 4630585349) (lf 4630585349)) (node (lf 16577405107) (lf 109955995140136) (lf 16577405107) (lf 16577405107)) (node (lf 104576584825608356753915930) (lf 140750105968652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 81000833945388945089052676) (lf 123151745286160) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1597507) (lf 9371864826031473524794) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 828752502127525924) (lf 1990851) (lf 1990851)) (lf 3490121)) (node (node (lf 84628054252196339615170568) (lf 9298077831044803428376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 59928551710789) (lf 1004417075240370184) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 7674593222366639472676) (lf 139104127590605) (lf 139104127590605)) (lf 13086752803)) (node (node (lf 15302172834) (lf 954876376337989660) (lf 15302172834) (lf 15302172834)) (node (lf 1990867) (lf 1153022668803866632) (lf 1990867) (lf 1990867)) (node (lf 1693418338862694456) (lf 1044949475376562256) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 1134996726899245086))) (node (node (node (lf 13221798021) (lf 1134990677302771728) (lf 13221798021) (lf 13221798021)) (node (lf 466985) (lf 102258876825644) (lf 466985) (lf 466985)) (node (lf 8389402717) (lf 1098966279539032078) (lf 8389402717) (lf 8389402717)) (lf 3490073)) (node (node (lf 10671480967) (lf 1144052852273938448) (lf 10671480967) (lf 10671480967)) (node (lf 117111478853765) (lf 1144024264971190336) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 828755800662409258) (lf 15638241445) (lf 15638241445)) (lf 3539285)) (node (node (lf 1269787) (lf 918821190502694940) (lf 1269787) (lf 1269787)) (node (lf 130306960629901) (lf 14966816928) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 1044938478649671716) (lf 17114718415) (lf 17114718415)) (lf 139646432993296)) (node (node (lf 31338833158153) (lf 86865713922078) (lf 31338833158153) (lf 31338833158153)) (node (lf 729159) (lf 846754804666581004) (lf 729159) (lf 729159)) (lf 16980598971) (lf 107214866481210))) (node (node (node (lf 40133852274697) (lf 86865713807376) (lf 40133852274697) (lf 40133852274697)) (node (lf 138001528610995) (lf 954873077803057196) (lf 138001528610995) (lf 138001528610995)) (node (lf 1040479) (lf 765699907515662356) (lf 1040479) (lf 1040479)) (lf 3326245)) (node (node (lf 1220629) (lf 7822131139562495524888) (lf 1220629) (lf 1220629)) (node (lf 13893165191) (lf 7822338331533634011208) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1044936279357980728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211625)) (node (node (lf 10478164980977407000588) (lf 109955994976284) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8191291231262545068174) (lf 8707493781512778776584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 1153035864956862502) (lf 16577896691) (lf 16577896691)) (lf 1144021517937393688)) (node (node (lf 1400999) (lf 900806791725056030) (lf 1400999) (lf 1400999)) (node (lf 1728711) (lf 1062937482385784844) (lf 1728711) (lf 1728711)) (lf 141304224719037) (lf 116561319460928)))) (node (node (node (node (lf 1335431) (lf 1144026468625399884) (lf 1335431) (lf 1335431)) (node (lf 7852154901) (lf 9372080983420424912926) (lf 7852154901) (lf 7852154901)) (node (lf 14564368585) (lf 8560117989505461846028) (lf 14564368585) (lf 14564368585)) (lf 9445881521099197104318)) (node (node (lf 10403045515) (lf 102258876825616) (lf 10403045515) (lf 10403045515)) (node (lf 17114325179) (lf 954865381221597242) (lf 17114325179) (lf 17114325179)) (node (lf 876647) (lf 1098981673104474132) (lf 876647) (lf 876647)) (lf 3506497)) (node (node (lf 10268893331) (lf 9297996766251510611992) (lf 10268893331) (lf 10268893331)) (node (lf 8560226109437932765320) (lf 9298113889528636407886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792429613) (lf 140751448309840) (lf 68726792429613) (lf 68726792429613)) (lf 3375485)) (node (node (lf 15033704600) (lf 138546787123228) (lf 15033704600) (lf 15033704600)) (node (lf 14027448521) (lf 846767998537875464) (lf 14027448521) (lf 14027448521)) (node (lf 138554908639444) (lf 9002947957855609290808) (lf 138554908639444) (lf 138554908639444)) (lf 139648916504604))) (node (node (node (lf 2483200005) (lf 1135030264486920288) (lf 2483200005) (lf 2483200005)) (node (lf 16577405095) (lf 123151745286184) (lf 16577405095) (lf 16577405095)) (node (lf 2056413) (lf 8560226075896518934540) (lf 2056413) (lf 2056413)) (lf 3293455)) (node (node (lf 13691363466) (lf 954873077803057168) (lf 13691363466) (lf 13691363466)) (node (lf 1663171) (lf 9371873833230728282170) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 936838893184614436) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 88520954912905) (lf 9371873814539030609944) (lf 88520954912905) (lf 88520954912905)) (node (lf 59928820162573) (lf 140751649472524) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291535) (lf 846770199440212004) (lf 69826438291535) (lf 69826438291535)) (lf 89620801110032)) (node (node (lf 10847144904496058220550) (lf 1008922871206674460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102762974726248130400632900) (lf 1098981672299167752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 140753059151976) (lf 2056315) (lf 2056315)) (lf 13086588968))) (node (node (node (lf 2617368583) (lf 2953019408) (lf 2617368583) (lf 2617368583)) (node (lf 4362543129) (lf 1008908577555300396) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 6789167509130851991566) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 9346855575561) (lf 837753097467166744) (lf 9346855575561) (lf 9346855575561)) (node (lf 8412670172896167502018) (lf 1135019264605519936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1062942981286101034) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 3959660571) (lf 1134993975837704220) (lf 3959660571) (lf 3959660571)) (node (lf 8707854109071898132620) (lf 17181696160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105583) (lf 8560226089090658467876) (lf 2105583) (lf 2105583)) (lf 878288798956634136)) (node (node (lf 10994736881380184383522) (lf 954849988058644510) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 974931) (lf 6789068428839538032652) (lf 974931) (lf 974931)) (lf 16846250171) (lf 954870335869190202))) (node (node (node (lf 79791760605864921497911300) (lf 1008893184392282128) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9224227824150619963546) (lf 927853678659469356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089183) (lf 855771900063236116) (lf 2089183) (lf 2089183)) (lf 3162411)) (node (node (lf 1946329093) (lf 83565836828696) (lf 1946329093) (lf 1946329093)) (node (lf 57729259986953) (lf 9371873840927309676616) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 104466222415934) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244397)) (node (node (lf 10551960965571011592206) (lf 123151745122332) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 855787294702420010) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939105308)) (node (node (lf 1564839) (lf 1134993975837982750) (lf 1564839) (lf 1564839)) (node (lf 2023623) (lf 6125057699778824273932) (lf 2023623) (lf 2023623)) (lf 139104664395965) (lf 138551552344128)))) (node (node (node (node (lf 1597579) (lf 1008919579315667022) (lf 1597579) (lf 1597579)) (node (lf 7852040213) (lf 112155286667304) (lf 7852040213) (lf 7852040213)) (node (lf 14564270233) (lf 1153022669072302092) (lf 14564270233) (lf 14564270233)) (lf 141304359002337)) (node (node (lf 7453250302387237781643) (lf 954865381221548048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2089151) (lf 7527172404258653405242) (lf 2089151) (lf 2089151)) (node (lf 1990885) (lf 8707800032884510294036) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 10671546515) (lf 954846689523925016) (lf 10671546515) (lf 10671546515)) (node (lf 1663051) (lf 9298167936022699835476) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 1071986464424575084) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3506557)) (node (node (lf 1351843) (lf 1008916274136809500) (lf 1351843) (lf 1351843)) (node (lf 15101206733) (lf 7674611221371986198536) (lf 15101206733) (lf 15101206733)) (node (lf 2023667) (lf 1153055657374416952) (lf 2023667) (lf 2023667)) (lf 89620801388574))) (node (node (node (lf 10000343173) (lf 1144052856904466556) (lf 10000343173) (lf 10000343173)) (node (lf 1107986675349635222) (lf 1135019264605519912) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056403) (lf 1153051256375050252) (lf 2056403) (lf 2056403)) (lf 3440913)) (node (node (lf 43431850270731) (lf 1144026463994478608) (lf 43431850270731) (lf 43431850270731)) (node (lf 42336097181701) (lf 9298167921729048674362) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 140748495519780) (lf 7047258149) (lf 7047258149)) (lf 3457359)) (node (node (lf 119309428072601) (lf 9298167903037351002136) (lf 119309428072601) (lf 119309428072601)) (node (lf 100344827939109294114947084) (lf 116009483894820) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958123) (lf 846777896021721124) (lf 1958123) (lf 1958123)) (lf 10939269136)) (node (node (lf 1892519) (lf 1144037459110920220) (lf 1892519) (lf 1892519)) (node (lf 119311307415701) (lf 7674728314962298044424) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615675) (lf 7674728344649111994430) (lf 8389615675) (lf 8389615675)) (lf 123158389325864))) (node (node (node (lf 13355786375) (lf 112155286536208) (lf 13355786375) (lf 13355786375)) (node (lf 34638576115755) (lf 112155286831148) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1153022669206519822) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 1224988445433233416) (lf 927825091356753944) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8412670172895966150788) (lf 1135020364117164096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 103366039699506) (lf 7047274535) (lf 7047274535)) (lf 3375457)) (node (node (lf 12550660251) (lf 109955994943516) (lf 12550660251) (lf 12550660251)) (node (lf 100949364644900102929465414) (lf 140752454975524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919761) (lf 1153051257985663012) (lf 17248919761) (lf 17248919761)) (lf 900827138058944536)) (node (node (lf 15772115115) (lf 837756396404949022) (lf 15772115115) (lf 15772115115)) (node (lf 581655) (lf 747685508469276684) (lf 581655) (lf 581655)) (lf 1711436586065756252) (lf 1144016570873266234))) (node (node (node (lf 900803497552822404) (lf 102258474024976) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16912982202) (lf 1008919572671741996) (lf 16912982202) (lf 16912982202)) (node (lf 12986944728738600517712) (lf 1071944682177413140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391789)) (node (node (lf 83572884127876) (lf 83567179038744) (lf 83572884127876) (lf 83572884127876)) (node (lf 57729796874249) (lf 9298167929425630068808) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 129754989854828) (lf 7449976939) (lf 7449976939)) (lf 3342703)) (node (node (lf 88521357615247) (lf 900822184887795740) (lf 88521357615247) (lf 88521357615247)) (node (lf 53331750412361) (lf 765699906710355976) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566579) (lf 1153051258388316202) (lf 8389566579) (lf 8389566579)) (lf 10939269148)) (node (node (lf 1958031) (lf 9298059819944828796958) (lf 1958031) (lf 1958031)) (node (lf 1777753) (lf 1153011673955860492) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124) (lf 927851487487967304))))) (node (node (node (node (node (lf 1106053) (lf 927853686511222860) (lf 1106053) (lf 1106053)) (node (lf 16308986035) (lf 9371864810638310735902) (lf 16308986035) (lf 16308986035)) (node (lf 6510288969) (lf 8560054939110678544396) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902529118)) (node (node (lf 1006739467) (lf 102258474057744) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 1144030862041055276) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 846774596413046804) (lf 141302345441441) (lf 141302345441441)) (lf 3359035)) (node (node (lf 116558434312324) (lf 1134990677302935576) (lf 116558434312324) (lf 116558434312324)) (node (lf 128106595147973) (lf 8265096220299510841420) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 140750240350270) (lf 15906726059) (lf 15906726059)) (lf 3424633)) (node (node (lf 8191210140077751713934) (lf 1135009369000722460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 53331750395921) (lf 140748226887688) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566549) (lf 9003074055346641010738) (lf 8389566549) (lf 8389566549)) (lf 113262784528412))) (node (node (node (lf 872488965) (lf 1008922877850550356) (lf 872488965) (lf 872488965)) (node (lf 12819308723) (lf 102258876825640) (lf 12819308723) (lf 12819308723)) (node (lf 1007691) (lf 1062952875548573708) (lf 1007691) (lf 1007691)) (lf 3252619)) (node (node (lf 42333143965709) (lf 112155286831120) (lf 42333143965709) (lf 42333143965709)) (node (lf 21475369022) (lf 7822338323837052616762) (lf 21475369022) (lf 21475369022)) (node (lf 1892547) (lf 747687708834709540) (lf 1892547) (lf 1892547)) (lf 3408201)) (node (node (lf 1253401) (lf 9298059816646293913624) (lf 1253401) (lf 1253401)) (node (lf 15772278987) (lf 950349690455752712) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 6272640672762163413028) (lf 16980484325) (lf 16980484325)) (lf 3441023)) (node (node (lf 3020234789) (lf 1008918473160097820) (lf 3020234789) (lf 3020234789)) (node (lf 679955) (lf 7674674271766769500168) (lf 679955) (lf 679955)) (node (lf 7852597305) (lf 1044942878306795588) (lf 7852597305) (lf 7852597305)) (lf 954870333990141982))) (node (node (node (lf 13221601413) (lf 83567178874896) (lf 13221601413) (lf 13221601413)) (node (lf 4362543129) (lf 1135030259721961512) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 801728704132038670) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 10671480971) (lf 1144030862041055248) (lf 10671480971) (lf 10671480971)) (node (lf 117111747322053) (lf 954873077803057216) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1062940782262845478) (lf 6778560549) (lf 6778560549)) (lf 3424597)) (node (node (lf 7969822186296669536392) (lf 837756396002066460) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 130306155323533) (lf 122607493185586) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089199) (lf 1153022670682914852) (lf 2089199) (lf 2089199)) (lf 123158389325840)) (node (node (lf 31338833174537) (lf 1008893184392364062) (lf 31338833174537) (lf 31338833174537)) (node (lf 9003002018649834406036) (lf 1153035862943596552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114833147) (lf 1153055658985029712) (lf 17114833147) (lf 17114833147)) (lf 138549404860460))) (node (node (node (lf 22541129293831) (lf 139646432673808) (lf 22541129293831) (lf 22541129293831)) (node (lf 138001394393267) (lf 139646432968748) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353229) (lf 1153055654555844622) (lf 16980353229) (lf 16980353229)) (lf 3522847)) (node (node (lf 10403094675) (lf 711652306961285144) (lf 10403094675) (lf 10403094675)) (node (lf 15503794375) (lf 1135030259721961536) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 140749435043890) (lf 16040911047) (lf 16040911047)) (lf 3539297)) (node (node (lf 10478164980977407000588) (lf 139646432772124) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912858300559) (lf 846753704886501384) (lf 114912858300559) (lf 114912858300559)) (node (lf 1908945) (lf 1044938478783889446) (lf 1908945) (lf 1908945)) (lf 954870333587488792)) (node (node (lf 59926403915789) (lf 8264979101420431556638) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777863) (lf 882793497290637324) (lf 1777863) (lf 1777863)) (lf 139105067245757) (lf 112163272884288)))) (node (node (node (node (lf 1597573) (lf 954875284275494988) (lf 1597573) (lf 1597573)) (node (lf 7852204083) (lf 9371900839435329765406) (lf 7852204083) (lf 7852204083)) (node (lf 5973286937) (lf 846777894411108364) (lf 5973286937) (lf 5973286937)) (lf 141304358985919)) (node (node (lf 10403029131) (lf 123151745122320) (lf 10403029131) (lf 10403029131)) (node (lf 69823216705567) (lf 900822184887844922) (lf 69823216705567) (lf 69823216705567)) (node (lf 9445746397716005191840) (lf 8707691946493453205524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408193)) (node (node (lf 1677910023) (lf 7527109335172172431384) (lf 1677910023) (lf 1677910023)) (node (lf 128107668906181) (lf 9371954907919625748556) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 140750643003460) (lf 15772246187) (lf 15772246187)) (lf 3539321)) (node (node (lf 123156108132504) (lf 113254932676636) (lf 123156108132504) (lf 123156108132504)) (node (lf 123709085573325) (lf 7674584199774221926408) (lf 123709085573325) (lf 123709085573325)) (node (lf 138554908754148) (lf 140750106329144) (lf 138554908754148) (lf 138554908754148)) (lf 123158389325852))) (node (node (node (lf 1409392645) (lf 1144030866671910996) (lf 1409392645) (lf 1409392645)) (node (lf 12819308711) (lf 112155286831144) (lf 12819308711) (lf 12819308711)) (node (lf 1827037) (lf 1153025967607234572) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 9463480452) (lf 138546787123216) (lf 9463480452) (lf 9463480452)) (node (lf 565315) (lf 7822347331036307374138) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 103365100175396) (lf 1990819) (lf 1990819)) (lf 3539273)) (node (node (lf 10330573028832560988168) (lf 9371864807339775852568) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 59928551710733) (lf 103363488931852) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 8707610890496253411364) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 139651063988259)) (node (node (lf 125355399856260) (lf 1008919572671741980) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728659) (lf 882808890184990728) (lf 1728659) (lf 1728659)) (node (lf 13872483031964266987576) (lf 1062963873886077008) (lf 13872483031964266987576) (lf 13872483031964266987576)) (lf 1135014319085289502))) (node (node (node (lf 7231862348606289805445) (lf 1143997876691730448) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 466969) (lf 900822184887795756) (lf 466969) (lf 466969)) (node (lf 6510321693) (lf 140748226936846) (lf 6510321693) (lf 6510321693)) (lf 3522841)) (node (node (lf 13892706439) (lf 711652306021744664) (lf 13892706439) (lf 13892706439)) (node (lf 125908377247941) (lf 927853678659469376) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 103365502828586) (lf 16443613413) (lf 16443613413)) (lf 3359063)) (node (node (lf 2080612379) (lf 927828389891653660) (lf 2080612379) (lf 2080612379)) (node (lf 8707854109071898132676) (lf 104464342736958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 1062952877159186468) (lf 1958125) (lf 1958125)) (lf 139651063988240)) (node (node (lf 57727112224777) (lf 900806791724892190) (lf 57727112224777) (lf 57727112224777)) (node (lf 974937) (lf 7674485122781442850828) (lf 974937) (lf 974937)) (lf 17114816755) (lf 900827140340645946))) (node (node (node (lf 40134926016521) (lf 900806791724777488) (lf 40134926016521) (lf 40134926016521)) (node (lf 7010609527555859234970) (lf 1008916274136809516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778271) (lf 801728704534691860) (lf 778271) (lf 778271)) (lf 3162407)) (node (node (lf 1946361877) (lf 8264852997332330070040) (lf 1946361877) (lf 1946361877)) (node (lf 15503777927) (lf 9298077857433082495048) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1062950677867495480) (lf 1908841) (lf 1908841)) (lf 3309929)) (node (node (lf 1279072873654419468) (lf 112155286667292) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8781650092566125297806) (lf 1152998479547695112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 7231952432688632627242) (lf 16846332147) (lf 16846332147)) (lf 89620801110044)) (node (node (lf 1564843) (lf 918821190502973470) (lf 1564843) (lf 1564843)) (node (lf 1728663) (lf 1071944681640542220) (lf 1728663) (lf 1728663)) (lf 141304224653501) (lf 123156241842240)))) (node (node (node (node (lf 1597575) (lf 954876376337989667) (lf 1597575) (lf 1597575)) (node (lf 3825508373) (lf 102258474057768) (lf 3825508373) (lf 3825508373)) (node (lf 14564368537) (lf 8707691942095406694412) (lf 14564368537) (lf 14564368537)) (lf 9445881518900173848766)) (node (node (lf 11476787339) (lf 900822184887795728) (lf 11476787339) (lf 11476787339)) (node (lf 12819325087) (lf 1008908577555349562) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 140750106034196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881)) (node (node (lf 10671562903) (lf 9371783742546483036184) (lf 10671562903) (lf 10671562903)) (node (lf 8560262138234951729288) (lf 9371900865823608832078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 1062977066146562152) (lf 68726792233005) (lf 68726792233005)) (lf 3391869)) (node (node (lf 303139) (lf 139646432968732) (lf 303139) (lf 303139)) (node (lf 15101206735) (lf 7674593206973476683784) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 8707908139066776682552) (lf 2023543) (lf 2023543)) (lf 139651063988252))) (node (node (node (lf 4630683653) (lf 1144037461594194016) (lf 4630683653) (lf 4630683653)) (node (lf 855785096216887446) (lf 138546787123240) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810587) (lf 9002947933666353479692) (lf 1810587) (lf 1810587)) (lf 3326223)) (node (node (lf 112159649513604) (lf 1008916274136809488) (lf 112159649513604) (lf 112159649513604)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1044925284241702948) (lf 7315726437) (lf 7315726437)) (lf 3490125)) (node (node (lf 101715631349909) (lf 8265096191712208519192) (lf 101715631349909) (lf 101715631349909)) (node (lf 59928551661581) (lf 122606285078542) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493627318350) (lf 8560054952304818077732) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 107212987154448)) (node (node (lf 10847144904496058220550) (lf 1135023662652096540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102762089264516544363790356) (lf 140750105935880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523849851) (lf 140753327587436) (lf 8523849851) (lf 8523849851)) (lf 107214866432040))) (node (node (node (lf 9597689991) (lf 102258473926672) (lf 9597689991) (lf 9597689991)) (node (lf 3825541145) (lf 1135009369000722476) (lf 3825541145) (lf 3825541145)) (node (lf 8389369933) (lf 1153014972625010702) (lf 8389369933) (lf 8389369933)) (lf 3473693)) (node (node (lf 44531361898509) (lf 83567178907672) (lf 44531361898509) (lf 44531361898509)) (node (lf 7822338331541218279556) (lf 1144026463994478656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1098971778305130538) (lf 16443547813) (lf 16443547813)) (lf 3490139)) (node (node (lf 3959676955) (lf 1144001175226662940) (lf 3959676955) (lf 3959676955)) (node (lf 8707854107422429315212) (lf 950350791846445092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958097) (lf 1153035864822644772) (lf 1958097) (lf 1958097)) (lf 878304192119652376)) (node (node (lf 90068884532266470469812234) (lf 1008893184392396830) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 679959) (lf 846758103201513484) (lf 679959) (lf 679959)) (lf 2072701) (lf 1008908582051905594))) (node (node (node (lf 110511187370119) (lf 1134993975837704208) (lf 110511187370119) (lf 110511187370119)) (node (lf 9224218816401005428890) (lf 1008918473160097836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826975) (lf 882793497827508244) (lf 1826975) (lf 1826975)) (lf 3244331)) (node (node (lf 5704491029) (lf 83567179005976) (lf 5704491029) (lf 5704491029)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 107764757299268) (lf 15638257865) (lf 15638257865)) (lf 3309933)) (node (node (lf 10551960982613777399830) (lf 138546786959388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535523156041) (lf 9002677715489687502856) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 936852087995236394) (lf 2007157) (lf 2007157)) (lf 13086588956)) (node (node (lf 1368207) (lf 1144001175226941470) (lf 1368207) (lf 1368207)) (node (lf 1630359) (lf 6789140486433576091660) (lf 1630359) (lf 1630359)) (lf 139104127525053) (lf 139648916504640)))) (node (node (node (node (lf 1335443) (lf 1135020368882270286) (lf 1335443) (lf 1335443)) (node (lf 1387139474911428628) (lf 116553870049320) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 761931) (lf 855787292689154060) (lf 761931) (lf 761931)) (lf 17249067233)) (node (node (lf 1155085) (lf 1008908577555300368) (lf 1155085) (lf 1155085)) (node (lf 17114325151) (lf 7822320309438543102010) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 9002947938064399990804) (lf 1876163) (lf 1876163)) (lf 3227973)) (node (node (lf 1237139) (lf 1008889885857677336) (lf 1237139) (lf 1237139)) (node (lf 5302231115) (lf 9371954912317672259668) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 1099008062188847212) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539325)) (node (node (lf 1368227) (lf 1135017065582231580) (lf 1368227) (lf 1368227)) (node (lf 15101206729) (lf 846774595607740424) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 936853188714823742) (lf 17114783975) (lf 17114783975)) (lf 107212987432990))) (node (node (node (lf 11074084997) (lf 83564762955792) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974287171734) (lf 1144026463994478632) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2056395) (lf 1153055654421626892) (lf 2056395) (lf 2056395)) (lf 3457297)) (node (node (lf 43431850270727) (lf 954876376337989648) (lf 43431850270727) (lf 43431850270727)) (node (lf 97926681115943860034904130) (lf 9371954898024021098554) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 765703206855852070) (lf 7852630117) (lf 7852630117)) (lf 3539279)) (node (node (lf 119309428007049) (lf 9371954879332323426328) (lf 119309428007049) (lf 119309428007049)) (node (lf 114912724082829) (lf 122606553661476) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 7231952429390097743908) (lf 17114718439) (lf 17114718439)) (lf 13086752784)) (node (node (lf 15503515783) (lf 1144052852273938460) (lf 15503515783) (lf 15503515783)) (node (lf 134705007206549) (lf 8560226073697495678984) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833459) (lf 1153035866567475262) (lf 8523833459) (lf 8523833459)) (lf 139651063988264))) (node (node (node (lf 10134610055) (lf 113254932381712) (lf 10134610055) (lf 10134610055)) (node (lf 11585104751532957909018) (lf 113254932676652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305037) (lf 1062952875682791438) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 10035389073414974177288) (lf 954846689523630104) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1630279) (lf 1144027563506122816) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 936846589766008882) (lf 7449927719) (lf 7449927719)) (lf 3408225)) (node (node (lf 12550627475) (lf 113254932480028) (lf 12550627475) (lf 12550627475)) (node (lf 100948774286038799349235726) (lf 720652915320127496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2105581) (lf 6789167522324991524902) (lf 2105581) (lf 2105581)) (lf 918841536568459288)) (node (node (lf 1053944578863022218) (lf 7379535385880762466334) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 974871) (lf 765699906978791436) (lf 974871) (lf 974871)) (lf 1711436586065690716) (lf 1144021520219095098))) (node (node (node (lf 109960357789828) (lf 4295294992) (lf 109960357789828) (lf 109960357789828)) (node (lf 16912982202) (lf 1135020364117164076) (lf 16912982202) (lf 16912982202)) (node (lf 1585320401457348696) (lf 1098966279941685268) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391797)) (node (node (lf 954846693886673028) (lf 900803493190008856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99135754527527676485877828) (lf 9371954905720602493000) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 130854501482606) (lf 7315742763) (lf 7315742763)) (lf 3482023)) (node (node (lf 105014166282395) (lf 918836583665713180) (lf 105014166282395) (lf 105014166282395)) (node (lf 44535523123217) (lf 828750301493657608) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389566549) (lf 846777896961245234) (lf 8389566549) (lf 8389566549)) (lf 13086752796)) (node (node (lf 16040419471) (lf 9371846796239801221150) (lf 16040419471) (lf 16040419471)) (node (lf 6510288981) (lf 6789149493632830849036) (lf 6510288981) (lf 6510288981)) (lf 9445872513899808129212) (lf 954873085252239432))))) (node (node (node (node (node (lf 1138821) (lf 954875276826345507) (lf 1138821) (lf 1138821)) (node (lf 1089973376418857106) (lf 9371873817837565493278) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 794713) (lf 1153014972490792972) (lf 794713) (lf 794713)) (lf 14093884496544902398014)) (node (node (lf 2885787659) (lf 4295327760) (lf 2885787659) (lf 2885787659)) (node (lf 35738356244511) (lf 1135030259721961516) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345375905) (lf 8707664924895688933396) (lf 141302345375905) (lf 141302345375905)) (lf 3391803)) (node (node (lf 1237015) (lf 1143997876691894296) (lf 1237015) (lf 1237015)) (node (lf 110514274869385) (lf 9298113888429124780108) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 1044942876427747396) (lf 16846282987) (lf 16846282987)) (lf 3449251)) (node (node (lf 123705863954585) (lf 1144016568389681180) (lf 123705863954585) (lf 123705863954585)) (node (lf 53331750363153) (lf 6272631650169745866760) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 855787295641944120) (lf 139104664576213) (lf 139104664576213)) (lf 116559171977244))) (node (node (node (lf 1409359877) (lf 1135023662652096547) (lf 1409359877) (lf 1409359877)) (node (lf 12416606375) (lf 1008908577555300392) (lf 12416606375) (lf 12416606375)) (node (lf 614427) (lf 1071960074803331084) (lf 614427) (lf 614427)) (lf 3293443)) (node (node (lf 42334217707533) (lf 113254932676624) (lf 42334217707533) (lf 42334217707533)) (node (lf 175926223028280) (lf 8265060181606887161914) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 765702107344224292) (lf 1892515) (lf 1892515)) (lf 3424585)) (node (node (lf 10330428896601853558792) (lf 9371846792941266337816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8634004080183119200394) (lf 103363220594696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 6789149506826970382372) (lf 15906676941) (lf 15906676941)) (lf 3506559)) (node (node (lf 88255274378863047984037892) (lf 1135019264605519900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1745107) (lf 8707691939896383438856) (lf 1745107) (lf 1745107)) (node (lf 1693418338862825560) (lf 1062957276816310340) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 1008895937332641822))) (node (node (node (lf 11074183301) (lf 954846689523597328) (lf 11074183301) (lf 11074183301)) (node (lf 532537) (lf 1144037459110920232) (lf 532537) (lf 532537)) (node (lf 6510321749) (lf 103364831592462) (lf 6510321749) (lf 6510321749)) (lf 3424537)) (node (node (lf 113810124955787) (lf 1135030259721961488) (lf 113810124955787) (lf 113810124955787)) (node (lf 112713432342661) (lf 1008916274136809536) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 140748629737510) (lf 16443580645) (lf 16443580645)) (lf 3473749)) (node (node (lf 7969822190145161576584) (lf 86865713807388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 121509793800333) (lf 12617777235) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958095) (lf 855787294299766820) (lf 1958095) (lf 1958095)) (lf 138551552344080)) (node (node (lf 57728185999399) (lf 1144001175226744862) (lf 57728185999399) (lf 57728185999399)) (node (lf 9002984002601856041108) (lf 720654015100207116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599027) (lf 138551552344108))) (node (node (node (lf 40133852209157) (lf 86864371630096) (lf 40133852209157) (lf 40133852209157)) (node (lf 103916399583387) (lf 918844280247222316) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 738678309751390228) (lf 794719) (lf 794719)) (lf 3178789)) (node (node (lf 12013707411) (lf 6862900447727854010392) (lf 12013707411) (lf 12013707411)) (node (lf 13490512007) (lf 1144037459110920256) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 103366442352696) (lf 16577781927) (lf 16577781927)) (lf 3162467)) (node (node (lf 1279072873654468628) (lf 102258474057756) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 131405532684431) (lf 7674476113383164837896) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105553) (lf 140750106181670) (lf 2105553) (lf 2105553)) (lf 1008913529116033048)) (node (node (lf 1351104630041640972) (lf 9297996769550045495326) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 2023641) (lf 936836692819181580) (lf 2023641) (lf 2023641)) (lf 139105067180221) (lf 113262784528448)))) (node (node (node (node (lf 1138823) (lf 1008918479804039244) (lf 1138823) (lf 1138823)) (node (lf 3422855189) (lf 9298167906335885885470) (lf 3422855189) (lf 3422855189)) (node (lf 729113) (lf 7010591487311040937996) (lf 729113) (lf 729113)) (lf 9445881521099734106334)) (node (node (lf 11476770955) (lf 138546786959376) (lf 11476770955) (lf 11476770955)) (node (lf 1564859) (lf 918836583665762362) (lf 1564859) (lf 1564859)) (node (lf 9445746397716005126304) (lf 1153022669609173012) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440961)) (node (node (lf 2080563219) (lf 7822257240352062128152) (lf 2080563219) (lf 2080563219)) (node (lf 8560262142083443769540) (lf 9372081008709192351820) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 1062963872007028816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075)) (node (node (lf 15033704606) (lf 116553870213148) (lf 15033704606) (lf 15033704606)) (node (lf 14027448525) (lf 8707601867903835865096) (lf 14027448525) (lf 14027448525)) (node (lf 138554908754132) (lf 1153025970560024632) (lf 138554908754132) (lf 138554908754132)) (lf 138549404860444))) (node (node (node (lf 2483134469) (lf 1135030259721961507) (lf 2483134469) (lf 2483134469)) (node (lf 16577454265) (lf 113254932676648) (lf 16577454265) (lf 16577454265)) (node (lf 1810643) (lf 7674728317161321299980) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 112159649513604) (lf 139646432968720) (lf 112159649513604) (lf 112159649513604)) (node (lf 1614019) (lf 8265069188806141919290) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 855774099891798052) (lf 1597603) (lf 1597603)) (lf 3375437)) (node (node (lf 10330573028832560971784) (lf 7822347312344609701912) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 59928820162629) (lf 882782498349154316) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1153012775078117412) (lf 1957999) (lf 1957999)) (lf 107212584452112)) (node (node (lf 125355399856260) (lf 1135020364117164060) (lf 125355399856260) (lf 125355399856260)) (node (lf 1744981) (lf 936852085713534984) (lf 1744981) (lf 1744981)) (node (lf 1693418338057388088) (lf 140751448539216) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 1144021518340046878))) (node (node (node (lf 1006706695) (lf 86863432089616) (lf 1006706695) (lf 1006706695)) (node (lf 35737953443865) (lf 918836583665713196) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 846766899428884494) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 13892837519) (lf 83565568294936) (lf 13892837519) (lf 13892837519)) (node (lf 117111747289221) (lf 954875276826345536) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 882798996190953514) (lf 15906676933) (lf 15906676933)) (lf 3424599)) (node (node (lf 1946378259) (lf 954849988058529820) (lf 1946378259) (lf 1946378259)) (node (lf 8117504253868195217548) (lf 129756533358700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958121) (lf 1098981674178215972) (lf 1958121) (lf 1958121)) (lf 89620398440472)) (node (node (lf 1400875) (lf 918821190502809630) (lf 1400875) (lf 1400875)) (node (lf 729111) (lf 1152999579327774732) (lf 729111) (lf 729111)) (lf 17114816699) (lf 918841538850160698))) (node (node (node (lf 40134926082057) (lf 918821190502694928) (lf 40134926082057) (lf 40134926082057)) (node (lf 9224227824150620029098) (lf 1135017065582231596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 828750302298963988) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 46731190542357) (lf 9297870665461944008728) (lf 46731190542357) (lf 46731190542357)) (node (lf 8486430125394151096454) (lf 9371864833728054919240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274569) (lf 1098979474886524984) (lf 7047274569) (lf 7047274569)) (lf 3342697)) (node (node (lf 1302559) (lf 113254932512796) (lf 1302559) (lf 1302559)) (node (lf 8781650092566125265038) (lf 7674485120582419595272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 8560118005998136262698) (lf 16443662515) (lf 16443662515)) (lf 107212987154460)) (node (node (lf 1400975) (lf 954849988058808350) (lf 1400975) (lf 1400975)) (node (lf 1827015) (lf 1098966279404814348) (lf 1827015) (lf 1827015)) (lf 141304224522429) (lf 123158389325888)))) (node (node (node (node (lf 1204363) (lf 954876376337989699) (lf 1204363) (lf 1204363)) (node (lf 7852204069) (lf 4295327784) (lf 7852204069) (lf 7852204069)) (node (lf 15101272265) (lf 8781478918390379118604) (lf 15101272265) (lf 15101272265)) (lf 9408965512754617893054)) (node (node (lf 13624270987) (lf 918836583665713168) (lf 13624270987) (lf 13624270987)) (node (lf 140200551866527) (lf 1135009369000771642) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 7674728321559367811092) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 10268893319) (lf 900803493190172696) (lf 10268893319) (lf 10268893319)) (node (lf 8560262142083443769480) (lf 9298167932724164952142) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845590604) (lf 1099005863165591656) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3416479)) (node (node (lf 319523) (lf 918844280247222300) (lf 319523) (lf 319523)) (node (lf 123709085556937) (lf 1153012773199069192) (lf 123709085556937) (lf 123709085556937)) (node (lf 1040503) (lf 8781713129760258621496) (lf 1040503) (lf 1040503)) (lf 107212987236382))) (node (node (node (lf 4630814725) (lf 1144037463741677664) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974287270054) (lf 139646432968744) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2056415) (lf 1153035863212032012) (lf 2056415) (lf 2056415)) (lf 3375377)) (node (node (lf 13691363460) (lf 1144024264971190288) (lf 13691363460) (lf 13691363460)) (node (lf 46734412161093) (lf 9298113878533520130106) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1062939682751217700) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 101715094446217) (lf 9298113859841822457880) (lf 101715094446217) (lf 101715094446217)) (node (lf 100344827939109294114947140) (lf 116009215361044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718443) (lf 1153014974101405732) (lf 17114718443) (lf 17114718443)) (lf 13086556176)) (node (node (lf 1324114368157466630) (lf 1144030862041055260) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 102762974726248130400632852) (lf 7674701293364533772296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615731) (lf 140753461805166) (lf 8389615731) (lf 8389615731)) (lf 13086752808))) (node (node (node (lf 10134560903) (lf 4295196688) (lf 10134560903) (lf 10134560903)) (node (lf 1515672) (lf 1144016568389681196) (lf 1515672) (lf 1515672)) (node (lf 6241755165) (lf 7010591488410552565774) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 44531361898505) (lf 900803493189877784) (lf 44531361898505) (lf 44531361898505)) (node (lf 8412634141899923931268) (lf 954876376337989696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 140748898172970) (lf 15369543845) (lf 15369543845)) (lf 3539291)) (node (node (lf 10671579283) (lf 2953117724) (lf 10671579283) (lf 10671579283)) (node (lf 8707854109071898083468) (lf 950360687451242532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919785) (lf 8707908128071660404772) (lf 17248919785) (lf 17248919785)) (lf 89620398735384)) (node (node (lf 10994736881380117200906) (lf 1134993975837818910) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 778263) (lf 1153002877862707212) (lf 778263) (lf 778263)) (lf 14020088513050675347548) (lf 1008913531397734458))) (node (node (node (lf 110511187370117) (lf 1144001175226662928) (lf 110511187370117) (lf 110511187370117)) (node (lf 9224227823600260169882) (lf 1135019264605519916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 936836693356052500) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 117108257235091) (lf 954846689523728408) (lf 117108257235091) (lf 117108257235091)) (node (lf 44535120437257) (lf 9298113886230101524552) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 114361827065936) (lf 15638241481) (lf 15638241481)) (lf 3342701)) (node (node (lf 10551960982613777399822) (lf 139646432804892) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 53331750412365) (lf 1153002877594271752) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566579) (lf 1062952877561839658) (lf 8389566579) (lf 8389566579)) (lf 102265520603164)) (node (node (lf 1958055) (lf 7822320294045380313118) (lf 1958055) (lf 1958055)) (node (lf 2023575) (lf 846766899294666764) (lf 2023575) (lf 2023575)) (lf 9445872513900345131228) (lf 139651063988288)))) (node (node (node (node (lf 1597587) (lf 1144027568137027662) (lf 1597587) (lf 1597587)) (node (lf 1387172460663029796) (lf 123151745122344) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1007709) (lf 882808890453426188) (lf 1007709) (lf 1007709)) (lf 17249050849)) (node (node (lf 42333143932939) (lf 1135009369000722448) (lf 42333143932939) (lf 42333143932939)) (node (lf 17114325151) (lf 8265042167208377647162) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 1153035863748902932) (lf 1876131) (lf 1876131)) (lf 3293509)) (node (node (lf 10671546503) (lf 1134990677303099416) (lf 10671546503) (lf 10671546503)) (node (lf 13893214411) (lf 9372081013107238862932) (lf 13893214411) (lf 13893214411)) (node (lf 16980484331) (lf 140753327358060) (lf 16980484331) (lf 16980484331)) (lf 3359103)) (node (node (lf 1400995) (lf 1144024264971190300) (lf 1400995) (lf 1400995)) (node (lf 1008921229322191048) (lf 7674647250169005228040) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089207) (lf 1062953978281427006) (lf 2089207) (lf 2089207)) (lf 900827138461597726))) (node (node (node (lf 13221568645) (lf 711652306021711888) (lf 13221568645) (lf 13221568645)) (node (lf 1107989973884518550) (lf 1008919572671741992) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1663131) (lf 720657313769357326) (lf 1663131) (lf 1663131)) (lf 3490065)) (node (node (lf 43432789811215) (lf 1144027563506122768) (lf 43432789811215) (lf 43432789811215)) (node (lf 97926681079912863791333380) (lf 9372080998813587701818) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 801732003874881574) (lf 7315693637) (lf 7315693637)) (lf 3244369)) (node (node (lf 6789122479188201341064) (lf 9372080980121890029592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 112713566560397) (lf 116009886548010) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 8560118002699601379364) (lf 16040911055) (lf 16040911055)) (lf 109964249595920)) (node (node (lf 31338833174565) (lf 86864371712030) (lf 31338833174565) (lf 31338833174565)) (node (lf 134704470204565) (lf 8707800026287440527368) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833451) (lf 9002947964452679057476) (lf 8523833451) (lf 8523833451)) (lf 10939269164))) (node (node (node (lf 13355835527) (lf 116553869918224) (lf 13355835527) (lf 13355835527)) (node (lf 105016045559987) (lf 116553870213164) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980386013) (lf 140750105985038) (lf 16980386013) (lf 16980386013)) (lf 3440927)) (node (node (lf 1225023080250851340) (lf 1008889885857382424) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 5302198343) (lf 1008922871206674496) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1062947379332612146) (lf 16577798375) (lf 16577798375)) (lf 3440993)) (node (node (lf 12550627467) (lf 116553870016540) (lf 12550627467) (lf 12550627467)) (node (lf 100949364644900102929465358) (lf 6051162634893771505672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941713) (lf 8707691956389057855526) (lf 1941713) (lf 1941713)) (lf 927848735823216664)) (node (node (lf 24741897609229) (lf 7527109338470707314718) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038938879508502) (lf 801728703997820940) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1711436585663037532) (lf 109962102112320))) (node (node (node (lf 900803497552822404) (lf 116553870016528) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16912982202) (lf 1144027563506122796) (lf 16912982202) (lf 16912982202)) (node (lf 1585320401457348688) (lf 140748226986004) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 116558434312338) (lf 918817891967926296) (lf 116558434312338) (lf 116558434312338)) (node (lf 99135164195684672269221896) (lf 9372081006510169096264) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8255299691) (lf 134153036365940) (lf 8255299691) (lf 8255299691)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 927843783054671900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 53331750412305) (lf 103364831543304) (lf 53331750412305) (lf 53331750412305)) (node (lf 1024117) (lf 8707691962986127622194) (lf 1024117) (lf 1024117)) (lf 109964249595932)) (node (node (lf 1071961176328683662) (lf 7822338308443889827870) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5973385289) (lf 1153012773467504652) (lf 5973385289) (lf 5973385289)) (lf 9335178535360133824700) (lf 1008916280780783688))))) (node (node (node (node (node (lf 1204357) (lf 954875282128011340) (lf 1204357) (lf 1204357)) (node (lf 3825623077) (lf 8265096195010743402526) (lf 3825623077) (lf 3825623077)) (node (lf 6510288921) (lf 6789203536828359393292) (lf 6510288921) (lf 6510288921)) (lf 14093884496544365527102)) (node (node (lf 2885804043) (lf 109955994976272) (lf 2885804043) (lf 2885804043)) (node (lf 69823350956091) (lf 1144037459110920236) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397716005191888) (lf 846777894947979284) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935)) (node (node (lf 1677910035) (lf 837753097870065688) (lf 1677910035) (lf 1677910035)) (node (lf 114912455614601) (lf 9371900864724097204300) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 1062957274937262148) (lf 16040943819) (lf 16040943819)) (lf 3473785)) (node (node (lf 10805821592) (lf 109955995140124) (lf 10805821592) (lf 10805821592)) (node (lf 12396576851988690042896) (lf 6789140484234552836104) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104664461525) (lf 936852088934760504) (lf 139104664461525) (lf 139104664461525)) (lf 116561319460892))) (node (node (node (lf 2483101701) (lf 1135023662652096579) (lf 2483101701) (lf 2483101701)) (node (lf 12416606359) (lf 1144016568389681192) (lf 12416606359) (lf 12416606359)) (node (lf 1007643) (lf 1098981672567603212) (lf 1007643) (lf 1007643)) (lf 3350935)) (node (node (lf 42334217805837) (lf 116553870213136) (lf 42334217805837) (lf 42334217805837)) (node (lf 21475369016) (lf 9298077849736501100602) (lf 21475369016) (lf 21475369016)) (node (lf 1990891) (lf 801730904363253796) (lf 1990891) (lf 1990891)) (lf 3457353)) (node (node (lf 10330573028832560988180) (lf 7822338305145354944536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1679437) (lf 950373879711924232) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 846768000416923684) (lf 16980484301) (lf 16980484301)) (lf 3539327)) (node (node (lf 11074289796) (lf 1144026463994478620) (lf 11074289796) (lf 11074289796)) (node (lf 1728707) (lf 9002839845076273135624) (lf 1728707) (lf 1728707)) (node (lf 1693418338862825528) (lf 140750643232836) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 1008913529518686238))) (node (node (node (lf 13221666949) (lf 1008889885857349648) (lf 13221666949) (lf 13221666949)) (node (lf 3825541145) (lf 1144052852273938472) (lf 3825541145) (lf 3825541145)) (node (lf 6510321741) (lf 1062937482520002574) (lf 6510321741) (lf 6510321741)) (lf 3473689)) (node (node (lf 13892706443) (lf 1144037459110920208) (lf 13892706443) (lf 13892706443)) (node (lf 125908377215173) (lf 1135017065582231616) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 801734202898137130) (lf 15638241477) (lf 15638241477)) (lf 3490133)) (node (node (lf 7969822190145161560200) (lf 900806791724777500) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 130305886822541) (lf 12617777247) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 936852087592583204) (lf 17114718443) (lf 17114718443)) (lf 139646432731152)) (node (node (lf 57727112241161) (lf 837756396002181150) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002017000365523092) (lf 6789041407241773760524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019) (lf 102265520652346))) (node (node (node (lf 22541666230281) (lf 837756396002066448) (lf 22541666230281) (lf 22541666230281)) (node (lf 138001394393259) (lf 927851479636181036) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 747685509006147604) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 7748434236364146507923) (lf 711652308303462424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15503843527) (lf 1144052852273938496) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 882806692772347960) (lf 15503777959) (lf 15503777959)) (lf 3309923)) (node (node (lf 1279072873654468620) (lf 4295327772) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8781650092566125297862) (lf 8559919828922833928200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153052362330144976) (lf 8560226090190170095654) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 1135014318682636312)) (node (node (lf 1351139264859242508) (lf 9371783745845017919518) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1777815) (lf 1044923083876270092) (lf 1777815) (lf 1777815)) (lf 141304224719085) (lf 116559171977280)))) (node (node (node (node (lf 1204359) (lf 1135019269370642508) (lf 1204359) (lf 1204359)) (node (lf 7852154917) (lf 9371954882630858309662) (lf 7852154917) (lf 7852154917)) (node (lf 15101272277) (lf 7231952416195958210572) (lf 15101272277) (lf 15101272277)) (lf 9445881521099733975230)) (node (node (lf 13624254603) (lf 139646432804880) (lf 13624254603) (lf 13624254603)) (node (lf 12819325087) (lf 927843783054721082) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397715736690848) (lf 1062952876085444628) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3473729)) (node (node (lf 2080563207) (lf 8264979098121896673304) (lf 2080563207) (lf 2080563207)) (node (lf 7969930299079227113608) (lf 8265096221399022469198) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 1098992669026058320) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 123156108132504) (lf 123151745286172) (lf 123156108132504) (lf 123156108132504)) (node (lf 123709085573321) (lf 1153011673687425032) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706416615636) (lf 8707746009480191049784) (lf 134706416615636) (lf 134706416615636)) (lf 138551552344092))) (node (node (node (lf 4630618117) (lf 1135030259721961539) (lf 4630618117) (lf 4630618117)) (node (lf 12416508055) (lf 116553870213160) (lf 12416508055) (lf 12416508055)) (node (lf 1810635) (lf 1153029266142167052) (lf 1810635) (lf 1810635)) (lf 3244301)) (node (node (lf 112159649513604) (lf 918844280247222288) (lf 112159649513604) (lf 112159649513604)) (node (lf 1630403) (lf 9298086856935755857978) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 882795697656070180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391821)) (node (node (lf 101715094462601) (lf 9298086838244058185752) (lf 101715094462601) (lf 101715094462601)) (node (lf 44535388872717) (lf 140746884276236) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 6789167521225479897124) (lf 69826438324303) (lf 69826438324303)) (lf 13086457872)) (node (node (lf 1368103) (lf 1144027563506122780) (lf 1368103) (lf 1368103)) (node (lf 64327135043605) (lf 1044938476770623496) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693417238545760312) (lf 1062977068025610344) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 10939105320))) (node (node (node (lf 2617319431) (lf 2684583952) (lf 2617319431) (lf 2617319431)) (node (lf 4362543145) (lf 954865381221548076) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 1153011674090078222) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 927828394254614662) (lf 83565836730392) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 125908377182341) (lf 1008918473160097856) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 1044928582776586282) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 1946378251) (lf 1008893184392282140) (lf 1946378251) (lf 1946378251)) (node (lf 8707800064226900869260) (lf 129757338665068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936145) (lf 140750106165284) (lf 17248936145) (lf 17248936145)) (lf 107212584484888)) (node (node (lf 10994520700901422022666) (lf 927828389891768350) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 680007) (lf 720657313635139596) (lf 680007) (lf 680007)) (lf 16846315707) (lf 927848738104918074))) (node (node (node (lf 79791760533807327459983364) (lf 954849988058529808) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9224227824150620029082) (lf 1144024264971190316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 103364831641620) (lf 1827023) (lf 1827023)) (lf 3326247)) (node (node (lf 5704458261) (lf 9371657641756916432920) (lf 5704458261) (lf 5704458261)) (node (lf 1646665) (lf 7822347338732888768584) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 140749837697080) (lf 7047028777) (lf 7047028777)) (lf 3178861)) (node (node (lf 34636696870935) (lf 116553870049308) (lf 34636696870935) (lf 34636696870935)) (node (lf 8781650092016033906830) (lf 846758102933078024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 8707691958588081111082) (lf 16846315699) (lf 16846315699)) (lf 13086556188)) (node (node (lf 1958059) (lf 1008893184392560670) (lf 1958059) (lf 1958059)) (node (lf 2023647) (lf 140748226920460) (lf 2023647) (lf 2023647)) (lf 139104664527037) (lf 138549404860480)))) (node (node (node (node (lf 1335435) (lf 954876383787122766) (lf 1335435) (lf 1335435)) (node (lf 7852204053) (lf 109955994976296) (lf 7852204053) (lf 7852204053)) (node (lf 15101272217) (lf 9002839847275296391180) (lf 15101272217) (lf 15101272217)) (lf 17249067261)) (node (node (lf 13624500363) (lf 927843783054671888) (lf 13624500363) (lf 13624500363)) (node (lf 1564831) (lf 1144016568389730362) (lf 1564831) (lf 1564831)) (node (lf 1925349) (lf 1153029266679037972) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 1253527) (lf 918817891968090136) (lf 1253527) (lf 1253527)) (node (lf 8560262142083443753096) (lf 9371954909019137376334) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845590572) (lf 140753058922600) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3441021)) (node (node (lf 352291) (lf 954873077803057180) (lf 352291) (lf 352291)) (node (lf 14027432137) (lf 6789167505832317108232) (lf 14027432137) (lf 14027432137)) (node (lf 17114783987) (lf 9003074058645175894072) (lf 17114783987) (lf 17114783987)) (lf 878304192522305566))) (node (node (node (lf 9463472261) (lf 1144052854756982908) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974287270038) (lf 1008918473160097832) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1728715) (lf 1153049057351761932) (lf 1728715) (lf 1728715)) (lf 3408145)) (node (node (lf 1171471) (lf 954875276826345488) (lf 1171471) (lf 1171471)) (node (lf 55530505183301) (lf 9371900854828492554298) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 1071946882005975076) (lf 7047258181) (lf 7047258181)) (lf 3440975)) (node (node (lf 101715631349897) (lf 9371900836136794882072) (lf 101715631349897) (lf 101715631349897)) (node (lf 100344237589254090412032012) (lf 122606285127700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943823) (lf 846774597486788644) (lf 16040943823) (lf 16040943823)) (lf 107214866432016)) (node (node (lf 1368199) (lf 1135030259721961500) (lf 1368199) (lf 1368199)) (node (lf 102762974708232082422267924) (lf 1153025967338799112) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389615723) (lf 140753864458356) (lf 8389615723) (lf 8389615723)) (lf 112163272884264))) (node (node (node (lf 11208302727) (lf 109955994845200) (lf 11208302727) (lf 11208302727)) (node (lf 1531963) (lf 109955995140140) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 8707691943194918322190) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 44531361882121) (lf 918817891967795224) (lf 44531361882121) (lf 44531361882121)) (node (lf 8412670170696942895236) (lf 1008919572671742016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 828760198708920370) (lf 7449944167) (lf 7449944167)) (lf 3318163)) (node (node (lf 10671579275) (lf 4295295004) (lf 10671579275) (lf 10671579275)) (node (lf 61028331806735) (lf 140751649669156) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941737) (lf 1153049058962374692) (lf 1941737) (lf 1941737)) (lf 107212584779800)) (node (node (lf 12550758539) (lf 1144001175226777630) (lf 12550758539) (lf 12550758539)) (node (lf 974919) (lf 738678309214519308) (lf 974919) (lf 974919)) (lf 1711436586065756268) (lf 1135014320964337722))) (node (node (node (lf 83572078723204) (lf 2953117712) (lf 83572078723204) (lf 83572078723204)) (node (lf 1548474) (lf 1144026463994478636) (lf 1548474) (lf 1548474)) (node (lf 12986944728738600517712) (lf 1062937482922655764) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326251)) (node (node (lf 117108257235077) (lf 837753097467297816) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729259970569) (lf 9371900862525073948744) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 127555966599272) (lf 128108541542600) (lf 128108541542600)) (lf 3162479)) (node (node (lf 10551960982613777367054) (lf 102258876825628) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535523155985) (lf 738678308946083848) (lf 44535523155985) (lf 44535523155985)) (node (lf 958579) (lf 140750106214442) (lf 958579) (lf 958579)) (lf 107214866432028)) (node (node (lf 1564815) (lf 8265042151815214858270) (lf 1564815) (lf 1564815)) (node (lf 9076798002143725928598) (lf 8560027917512914272268) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9445872513900345131196) (lf 918844288233209928)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008922871206674467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460663029780) (lf 138546786959400) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 761883) (lf 936852085981970444) (lf 761883) (lf 761883)) (lf 141304291885280)) (node (node (lf 15944059559941) (lf 1144016568389681168) (lf 15944059559941) (lf 15944059559941)) (node (lf 175926223028280) (lf 9298059835337991585850) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 9003074038853966594068) (lf 1925351) (lf 1925351)) (lf 3342661)) (node (node (lf 1302679) (lf 1143997876692058136) (lf 1302679) (lf 1302679)) (node (lf 15772262603) (lf 9372081019704308629600) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 140753461575790) (lf 15906726093) (lf 15906726093)) (lf 3383707)) (node (node (lf 1466531) (lf 927853678659469340) (lf 1466531) (lf 1466531)) (node (lf 696403) (lf 846777894142672904) (lf 696403) (lf 696403)) (node (lf 2023655) (lf 140750240579646) (lf 2023655) (lf 2023655)) (lf 918841536971112478))) (node (node (node (lf 10000375941) (lf 83565836697616) (lf 10000375941) (lf 10000375941)) (node (lf 1515577) (lf 1008922871206674472) (lf 1515577) (lf 1515577)) (node (lf 2056347) (lf 738678309348737038) (lf 2056347) (lf 2056347)) (lf 3522833)) (node (node (lf 43432789794827) (lf 1008922871206674448) (lf 43432789794827) (lf 43432789794827)) (node (lf 97926681115941660810297348) (lf 918844280247222336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 828753601639153702) (lf 7315693605) (lf 7315693605)) (lf 3375445)) (node (node (lf 7969714099905612644488) (lf 86864103194652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 130305886871693) (lf 122606956314666) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958119) (lf 8707691955289546227748) (lf 1958119) (lf 1958119)) (lf 112161125400592)) (node (node (lf 22542605918217) (lf 86865713889310) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834406084) (lf 8781587002582412951560) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833403) (lf 1153055658179723332) (lf 8523833403) (lf 8523833403)) (lf 13086752812))) (node (node (node (lf 13356032135) (lf 123151744991248) (lf 13356032135) (lf 13356032135)) (node (lf 103916399648939) (lf 123151745286188) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 9002947934765865107470) (lf 14832804045) (lf 14832804045)) (lf 3473695)) (node (node (lf 1225023080250851336) (lf 1134990677302804504) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 6912860231) (lf 1135023662652096576) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 1071954578587369522) (lf 15638257863) (lf 15638257863)) (lf 3490145)) (node (node (lf 837756402512576650) (lf 123151745089564) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100949364644900102929432590) (lf 6272523563778688778248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248886993) (lf 1153022670817132582) (lf 17248886993) (lf 17248886993)) (lf 954846689523687448)) (node (node (lf 59926403964965) (lf 7600896314765679738910) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777875) (lf 828750301762093068) (lf 1777875) (lf 1777875)) (lf 141304224768245) (lf 109964249595968))) (node (node (node (lf 109961364447366) (lf 123151745089552) (lf 109961364447366) (lf 109961364447366)) (node (lf 16912982202) (lf 1008922871206674476) (lf 16912982202) (lf 16912982202)) (node (lf 1585320401457315920) (lf 846766899831537684) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506485)) (node (node (lf 954846693886673028) (lf 954846689523761176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99135754527523827993837576) (lf 7822347340931912024140) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449960491) (lf 17181409440) (lf 7449960491) (lf 7449960491)) (lf 3375481)) (node (node (lf 8191210140627843104910) (lf 954865381221548060) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 53331750395977) (lf 1062937482117349384) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 1098981675117740082) (lf 958565) (lf 958565)) (lf 112161125400604)) (node (node (lf 1466419) (lf 8265060166213724373022) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 6789167508031340363788) (lf 729173) (lf 729173)) (lf 9445872510601273245884) (lf 1135017070347386952))))))
set_option maxRecDepth 524288 in
private def p26708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5cc331c6950cc53a6622584071c82049c74bc6dd1d2b1c143224e938d121a4438f86e10cb21b7c0b9841f08f53a465b6817296532ca438e4e8f88e63a2a746c3851a213a2e1498dce9d1311cc743c2930cd53a161d2845f07853a0e1d283c29d030b0c1df4e7f874a0efa73ec6e10dbd39ee0a881649cf3049c73bc1651ceb2e6432146f58296042437a81729ce7375c0934e71821238da040c283054501fe03f8003010139be238829d0c1d39b62388543053a184a735c6590e3e39a634482a29ccf0f3423d4e6585322882731c5430c1939862d885d89cbf03b46f4c39f1bd139762dc85d88a6b14d429d84ae9c3b11a470e4e5b823e05f270ec47b0db21c7c32c871d1c39396622b8e209caf1b8432a81649ca3090c7284e2988020e7c7144e558542394e36f86e10d2139461cf8401021203bc09386410c861c7c38a86590d8205cc20f83b49c9f1b64726c71f0e39392e23185270bf538be0798e2e9c8b0a3c2398e449c9307b41354e4783b212ba722c11f1b9d38861448e209c8706e411e4e339c661952720c40708f538fe302871d1c7b1c7c71dc689054138e638a87129c6f11ac142815302e538d638b86c3076938ce37087190bb138c6051806916b51a8e36087150d451b0e38286c29c5f11441cf83fb076a37c46e64e2d88d216cc37e86051c571c4c38a87209c530ed40938e278d821c543214e2188d216cc37e87130e2a196c3908e1d82e60f6c3024e0b8db211ea6f4c3b50d861c1432881649787176423d8bc19bd21c4a5dec4270bb12e8e2b985d8973b37ac0b24b998e2a193a5c9c5a917171b7c370870896db0a845b2c65916531c7c3444b27822e167411b46fd8b66176237ac1650cb21c7c326466b8226373a0d2c46d1c1500d601a81a48c57117c16183c089cf0944206812a80e301c4335870d0c55139627384e507ed19ce2e686678b3a183a325c6170c25146e38485038dc21922258c4d1077a1642181c4c7060613da016c02d173a074c5c584b1041e2f020e8c19304b2077c0e844b1978612045d640b58a0602340ed40b18162001405a402d805a2e8c5d68bc303a62e2c10a8bc1090317a41404085833e02121aac4d10b15089e1f183e509010216072827e806311641e1402d975a08945c98e210402080c114822704ae074c5c58193164e2ca4258825f04c609845cc864b010a2ef427d81d10ce619dc37e86870cce1bd40168b6506aa00c401f8281016604042308dc68063074c5c58193164e2ca45b88031043206945e081c11776131470e4355864e146c0e7c5d3050100b60e98b8b03262e4c0e886730dfa199c01681a503820d52042c1d31716064c5938b2916da389c5b2802d010a073c33986fd0cce06940e085571775389e7148e2a96db074c5c58b711c4e08645e0464b9c42097c5cc826104c6074c5c58b2716522db40ef8b65177a38a432580b09c5700fc059864b8c960a02706c4411b8e0cf4059469d8dae1a725b6c1d3171607747064085810a020c5cc81ed16d9199637786649c530cfc1a484409c4f17bc1404e1d84aa162c2c784611c39389609982549c3b104c70e83c09c470cf42204e2184ee2eb270fc2e5003d130615583af057d12c60e98b8b09822f042b681d3171612c425f8bbd0bde162a70ec30307ee137c27b4e1b88220fda283c0470a0d38660ae815b003d1bc637e86f09c2f01040d6c1990359192e2f985e51b8d18a6314864a8bff10ec1a845f78bee10c42ff4e1580ba0fda16cc2ad05b1069e0cc8041034d189e31386f48ddf1c3433544e38dde14621b2c2af00ba0d9427182ec9c1b38345cc41d189f607420ddc4af003e06ec257801f0b3e048411d4bbf85d6007a5dcc56d0b1519c6156804909aa0b52317c70d0ce10d565dd856117850d3e1aa842f069d188e31786218dfa1a6a13fc56d0409074e0cc81ab1772384c0d4804516e201045b28021055612c426484cf09a62eec5de8bc106660ebc16086970d361884311866b0ce21bc45df8b99032e13ec04281e103a6146c12b85d304fe2eb25dfc1ef03da07a45df8b6d1726135c02881b5832a06d2709c199034d06ae0cc804909aa06aa708c50b012e076a707c0e50ada097c1024e0d84be2eb2705c459081e12220d8c19700a206c2704c71f0cb1381e26685f4862f013c18b4e058b2a16b4241c2a50e061c14346448188da120c240860d08760d9a701c7071c031bec3534dff88da0e9420783f69bfb11b41c5831d06d137ee2378de086170234055430386160c0c1fb4df98ba2173c2574df79ba2060c0abc157003d0c5e26c81b286230c5c1f183108a0f0ab41de84d105b114162838505088137d620c81429be710640a24df18db637be38a86c09bdb1b0c38286509bd7193c6f4c7150db5379e18d833687ab0f6c1ea86049bcb11bc170831d07120da26f1c46d071e3786170836c9bbf11b41ca845b090d377618e834a83f711c42ce85cd0c2a07ec1384ddb8b9a15bc1024dd98256375e32c871f0c811c9623581530b7e05d4330c6050cc21b843924dd582a2096a136c50b0881051e0a383e7027909ae136843f04d5374e26b84ff0a65374608c8155030514a612282a08a43148429484ae9b9f05640be4dcd88ca0fec222847a9b9705f40aa80f89b93111c1c1833688ef111c2328383080e11da6e3c08b011e11026e2c1930349) (q (ReplayFast.packedGroup 6 0x367c4788251143e26f45b2c28502120a845b28e36943f287c51087af0c36287c510859d1cd9367e50a8f091426287c51087af006206144de82850532186c6cf4f0d9c721a2a73cc45701d639e2785ce75024d3c2650f8a210f5e3c1e23682910c3619ca0fdc29102b207ec77e466188d2198250fca15143e284c782c59508d20a1c2df8b290c09287e50f89549e07103422b839f01da15ec1da8f019db216a271fc4691c7d287e50a85950f5e00c41228f01143e115c2be86fd1c5a1c4c1448715137a1c040c285a9081a23c2780ca15048a1ebc1468f010c3a362a780ca150f5e00c412a8185137a0a2430e8d9e9dff16cc77d464b873e03b43254efd88e6047c0ac81829df715f45e14ef982a23aa277bc3f307e208da77ac0a302c53bbe2ce8a1988e22862732c31d08811ebe3d78a210b3a11c47328eef04fa28661488a189ddf1ebc5108eeb8b3a3ab62388a1d8b860a6477a4a1b88e20a443d8c6170ce51ebe7328281143a119450a89551d761b7c37087090d22165420280310f5e1ec4294828305120a1c4de8a1308e6047c0ac81830192030c1228ef3032216a450d8573074a118420983c301ee03d400f4e659dde284c50e846512aa112c75d86db0e2a1c4c7568eeb0b3a11c473285c31deb185c3074eef9dd616742388e6514313bae50e8a1508ca28842ca8eef142616fc1438eea9de710146e6858117253bbe5108a1d08ca25542258ebb0db61c543898eef143e3bc62be86fc9ddf28742328a1512aa3aec36f86e10e121654732840500621ebc3d885c91dde0a244de8473023e05640c1826f04e2024c06482010322007c12285a90ae6160450d83a508c2104c07b83c29ddf28742328a1512aa3bb675d86df0dc21a442944e659cca0a0c50e84650b2a0a3450985bf1dd7181438e871f0db23aec4aa4eb988ca11242d98eb89dd3196438e8173084e18126f4c0f308a216046f44ee78e2a1c0211ac1e9046708cc1fa82349db7195437087188cc319840b94ead943e3a2e2dc8e218afa17625a3c39f0c9715ec1da413d852219ca018cead142a255409e846d0c9623c47108a1f168e26f40a58e5f1436103c2458edb0296397c50d840f021211ac1288595051216cc30280310e0a1c8a72fc457081a15ec72f4b47942a388450f864b11e2094409e846d023e3a2c509827d0b7233fc5a38edb1dbf16541438e3e9da7103422880ed1cf1388650a864b11e2094409e88771c42105450b807f00d209545bd4e2188da3ab4730464b9d5a04f423684171da6255450a8a1f08ae192c4de814b091615f47108edb8c362882769c13d08da3ab420b8e618c3a122a325c13d08da3ab420b848b022e255450a8e8b1426187450f827d168e115c122857d1cba1c4c38a868b0e42192a594cb29054504f64aa8a15143a119475d86d90dbe1c7c37086590e3a1a4409e88f104a2192c4de814b021238dc0b98a1305060a245108cef88e2167450cc5cd1dc9192e239811f1d16284c76982a102fa0a1c21f8eda827b255450e8a15022e04f44de814b1cc2286432581410826286c122858119dd192e2328ebb0dbe1b84348823f05420a0c1448a210a8611c42ce864a9cc3255450e813d137a052c08b84651d761b6c38a864f089605940748edf12aa285450f8a1d027a26f42328ebb0dbe1b8434886db0e2a1c4c225823f05420a0414182890afa2d24510859d1cc23b962a186149433119475d86db0e2a193c22580e902c904f608b895508ca3aec36d87150e26193c22584731d16284c0a88e7b02ce03a443b80a3143204f450f8e5d0ae615ec50d84131d0904f64aa8a1508e6045c7458a1308ca3aec36d87150c9e112c0a881670dbe1b843488e7b01d21b6438f871d1da606040be88770146286421e809b027a08fc1508277050e33fc30b8a20827b045c756813d0282014c20c807b007a3b8e29383529da70a0c14d8a210b2a16fc3024cef99ca33bc2f48cec9d5b110c4aa8ead1da6116422e89bd1436287c0a583ff0af63b860798de89d5b255450a8a1d08ca3aec36f86e10d223ab44788edd84a20a9a72dc0a302cd10ae219842b1cb53ab64aa8a1d08ca3aec36d87150c9e110c08b8ead137a052c0b280e91dba3b7e0a0841301e6286a76ec955142a28742328ebb022e3ab44de86df0dc21a44218842b047e0a8414182891db728842a1859d0c293ab6219842b1d593b666f787009daf091476ac5810b513b4e08f84730866110c22c845d02fa286c50f8283053615ec5108ed18b2a38b25e1c465080a11245e14ecf88320502342c7150d093b3638085a88a8f151c2cb46cb9c9a1bfa2cdc71f0d960f722cbc5970b3612ba765c41307853b1e3828ec69d9311b41cd8415090d3b1e36e847a8d271a5434946b98df61ae26e4cdc9084a059a762c06902553b0e0348ba88063103438186450b52049c2b9857b00620e9450d4ec181da049a75fc0b101462fba75ec57d0b513aee202844b08f53ae63028e4f08f53ade23982951b9d3ad622e848a9c8f37e47234eb387521102723c28d04de09c41018e469d6301a40164eaf87ae0c02756c29702f93aae22d8399090d00c607480ed0062286a754c0eb02c93a9e28e85c70be93a9626481a89d47112c0b24ea1819a060a74fc44b1c81399e34486910e3e1b8432c86df1cce05ca74ec3a500613a6e72081090dc6) (ReplayFast.packedGroup 6 0x11ec36d87150c9e13bc52b84190ae6382c740858114b93c860668de09c17221422581511c153b1e1cf83b2911736344458a5e9d43112c2348e519d8e1c0a6c6c47308ba105c0c2848a9117024c524803104921654202844b0b7e11a40a88d8d0e3e1c74301852d110a11ec36d86df0e2a1b8432787090b5a13ac2778a5711160e5c705ce5b14b1222e442888b0acd3636202844b08d2382a445c52714b202c405183831869196622585bf08d211cc0a8843308c6118452c8a5d073e11ec36c871f0d9e1c74214860506360a0c7508a5a8c4b03ac44582a6812700c479086590126189422e846d02da18747a083e5081e363412785c91ca20a0c30789051506042407584511e8f16047144e5188d604f44828a830b0239426c6c0311e42093c312861d0cb2024c6c68f209e8b11440768e289b1b0954144828d1b191966312861d0cb13ca61ed85ac9c7b2e6434546598126052c7908e3d0cb210247a44659879a11ac018828902e6196438f868905123cf271ec625082e11b422e84871c7a0dc431283930c4a1174764809308da00c47948f4700d63d1405e86399e1e037c35287050c713d26312845d1d923d1e50d8a6e9e8b04f453e4f299436223a71ec0931e421894018845d1d920a240a582410b2a14a471f868b0d1a107438a87050c9e1b0438181651c7a16b42d480e909de15cc7418a689e43189404980311e423c5647c814b02da3c5420682531e52190c32487150dc2193c3848f450c3216b42ca8a629e8b23e422e8f41081e29747a1c45111e13d06236818709153cde41f86349e4300c404986250c3a3ba21e1c417074a0f0c0748e8114b2221477ac4551de93ba620b845d08da121c35ac88506e211ac764839307323b0c52b8a5b14b21a8405e82dd06361c7c35a4ec39d920e4c52b8f0f14b538f62288f208c4b286c01880931d863cdc1278625150d29fe1448595049e11ac0848e3d1dd118961448595029614a471f88770d161a3420e83cd02121c5438289010c9e1b0438181651e4216a40748a7f0ae63b2a000c0010dae189279fc44b02963a6e2358e9a9e7b09041504f3b8212049a765c3a508c23b2a79bcf371d853ce61448eec9e6f024c2358ebb0dbe1b8434880311e6b093c1534f33911e028c53b4ec3812605b40c68ec29e6311c409e4f2f9bc2296a761ca5f0062024c202844b08d63cbc23d86dd0e0a191479488f9110a185c7618a629e5f024c0188b51110a1014225846b027a298c23d86dd0e0a19147948ec311f13cb636d87150c9e059a795c2490b593ca60848253143d3c9e08b83f69e4b045c09f4a21880a11ac084825314413c8e23d86db0e2a1b04790c39f01e63c82339c3f3027d024e049861d0ce53c763818705176d19ce049867308ba11b40188f1f030e219478e848c8d8f1b843634f218b020ed278fc46d0062105c24388651e3b0dc476483930732272c4e789cd00d63c3c05186ab01c218fe34a863e9e37049474a86388d6b1ad41ad483f8e3e1ad2339c6730062093c22e8e8704aa20fc30e8f1b006120fe12a845d0c3a3b2441f803100fe221c0368ba89e373b2403f8ba900ce01ac47d412d806e02aa092c12d079a0492339c46d00620a4c78d8a630c3219ca78dcf151d0e23e4129840d0b2a03ac2d687090dc21924096806711093c5622e84ef14ae3c4e30e8ec89d0f11b40c28e868127024c4e98031137a2722773c427083a059250ac21102c9222e09387b19d2a1a32049c093023e0a3c50a8ee7051e00c44de82411dfa02dc2e4888b054e1a24345868d0d1e1c7c38a87050df61c7432786c10e061a9431d87b1150e11a42ca80cd14f23c3c53584191e26180c2968f1714e6118c78a85e91d0229fc78cc39f07fe03cc2c0845107693a061d28e809e2f028c1bb80dc9e2b118c29383970bea159c2b984eb0b4d3c4e213841d02ca059c07480f3014629fc5398f11874a18aa787c4ef081201ac16e837b06011ec623987b09e13010c0554eed88ca3bb2773c4731dce1ec614a87b09dcf297c531828f023e285401888851d87112c232840504921654779847b14ba1b6c36f83a508c2104c38a86e10c9e1c242d685a909de15cc52b83bf07860b0c0748a59014605aa760c4630a4e17d2753c4410bea3a9c29383249d23118c2fa40939436024a6e7c2c7077d2ede34682a69443287c32287050dba3a7a50fc0eb024d285623981911b9d284e2008ec0812700c40498a63150e26f6127895588ca2552049c03108d2024c127828d137a25544e949bd8b92056413881ed1df9255675d87bd8dbe1b8434882a68f5f0e446fd409394be272404981bb83223912049c15908e6112c20287bd0f7e165423485c9022611ec36f86e10e120a4c137866b04e2060c04982030402092477985ad0b5229742778573074a118420983c3077e295c220813301ee0b1c28581ba8063255450a8a1f0f5e11b40188a1304fa3c14510859d0c32170c73148f181da0592018ca1f00620a0243bc46b1d2100c63d7861d142a0a3412287af08da23c44de814b08d600c43398a210b2a0a246c682a11c7e095409b86890d1610745db871f0e2a21dc32c864f02ea03440b348f1943e23c41404e6d8dfa367e2d48a179dce1c4a478c7af0062061422e82550c3a28543d78031030a23c41288ec910ee23c450b807f1d85287e7848a13142a))) (q (ReplayFast.packedGroup 6 0xbfc2d782b30ae60efa09ec62b098e23e41e184710126298430d813d149205441d98ec908b2397c52e43b3812629841e184710c56186c09e8a490b72054413e8031098e23e41298a5700da13bc0948a5d08b201fc59283b282531034076864b0d6a1b041ed87150c8604a235ac40d0af6192c327ced90b5518ae2638a5f0322024c53084c711f2119474f86db0e2a1b043258a5d074a00c436f86e10e121b7438286450d42295c389864f0db21c7c36784570d6a09f452481510b7205940b38b450bb610a4074832b0c56296235ac09314c2131c47c84651d3e1b7c3708709078600c447c840d04a63af42e684711dc9192e20684570c951a86206825300da13bc79444c78126131c1fc84170826297c52e8ea514c1131e79783c30126298422b80310c361ad4218845908b6297452c839f0f7e09f452481510b721a8444280b10146307c26383771bc2296a350c3930736221452d8a5708ce0c6c78784290d421c7c36747bf9e5e3c1c1e144c794b229743df8a5709de0ad41c08c31185a131c1684f3388ae3b8275bc1131d6d3cbe7978a5e88f7119423d4f2f8062024c53083c3080a119422b847b0db61c543898f2f1d162922797c24914c215f42e68a61080a115c232847b0dbe1b8438484711dca16a2791c3f306293b962c982911dc93a9623284571e4539462dc8bc294c739dc0924707874a103412984ef0a3616b41ec87070e121bec37086a70c920bfc09282b301d20f0228dc40d04a601b4277812b0a3616b21e1c031078623e42068253012629847618a628787298c2ca809314c211a422b803107860fe420b84130832297c52e8a570af613bc72885a48787298c75283c314bd27260c28140878700c4124809314c211b42ca85b308ae3c4c52e84591e660f342048a570736122444281851392052c79787150c9e1c4c5d183c29e5f11a432d872102e2180c05b80bd0a5a3cba799c0931d86298278fc46d030a19aa761c5950b66115c2be8ec28d6b11b42458487030a1ad44e44f138b2a16cc22b8ee987fe15ec761c5a90e021c5438985d89d4b024c5308eff14c53876235810902e529f622880ed1cf5287636f86e10d223cd24e3c1991d49220e0748e828b8f171c2e284ae8d4b1c1435246599d2e04921f0c5231eb5024e32c80930062271c1f083e5143a220a52ace3d053d220e1fc8a55082a1064208824f11063d34232844b1dd224145418ebb01da1b8c73d86578d2a195a441c24f11ee294452780ed1b9a1b743828645024a019c4414a5594fa3b0c52a8e1d081e093c76f890514de2a0c0368b6788a203b40928e751cf52956761824f07f2295447b8a4b14a2165403684ef081e16b4527870901da1b84324812494fb105c4de8b66938f19640498031138e3bac7aa4a4d88ba3c4a4e3c0310cb229f40498a4d1dd63b0c78f8ec3138e387422e8f40938f295447b8a7f138d293650f8a7d0cb2024c0188ec3149a3c7e30e8b679e3e29aa526c0310126196453e8ec308e6093c5268e1d08ba121c1cc807f01623b7c4828a6f1e6601b4277856316cd38767a88a6a949b00c4761847311ee292c528806d08ba121c1cc807f110602c470e8a4c9d87093c7618465080a3aec77486df0dba241453786e10e0a01b427787090c8a3ca6794812a9d873b0c5254a7d8cb2024c53e8eeb1ead3d6e28e84ae9eaf00c47aacf57049e18747aa4ea18a8a3a827abcf571eb311747644f57849e3d564de8a511e9b3b7c5434a7d9dd629f2539c37314e529f601880930cb226f453e8a6f1496093c76fc4691dbd29f632c8093006229f430e8f1f9ea2294253ec031012619647a68f5108da11742438d8d06e20e4c78f846b049e29f476fc5bf1dbd29f64478a7d017a18e27a6ca551e9a093c7a9c4ef08120a247024e6188da11747304f51950e13bc204824f0b2a16fc1438f4f8b5a1bfc38ec71f08d21c743024eb588da3ad27a6ca51138e3c5630e8d8c9dd3112c232828708f61b7c37086911e793b0e201846514aa093c75d84ef0b2a2e2c2d64e1d81462daa590c44b0b7e05441458a219c3a0f34445c3cb0cc1196601880931116196452f861d1442298c2e18f150cce2722510c0310126222c32c8a5f0c3a1174524815108d216fc1d9c8f900623b2452b806d04a61034442807f07663b0c1c983990d42296c52c80b10e3e115418d80a30d9e2c8421443b388da121c2078a5d073e114407681250c82190c38f87150d9e193c360842902c60ecc18c809b01460acc1a68a588cb323e432c8a63143e28844e44a1f8b86185c333465991f2112c23a846504a6103452481510b7e16547a68e9f13921b6436f86dd023e11cc38f86e10e0a1964367871d0e12191430285ad0b52287c14184ef0ae60f4c52b8429032222140c08067019a049452d80ed0636297452c84111d01222e774888b0c3a297a445cee9111627240498a4902a2112c7a6861714c53ba644589c9012600c47a78ee914bd18e603586389e9f2724524815108963d347318a629bc311c42a083910c2207dc6f04e638b8611c42ce8e629e9b10142df828b1c393d2e30c8d8c9117222c53186171e95382e2398e0a9e97222c5318f498b86199e239829b0ccd3c8623984331c170a740be488b81262924018888b0c3a297c1248e0a9d4311cc7904e0b8b2a101475081130cb2112c23485ad0b52) (q (ReplayFast.packedGroup 6 0x3f6e2ca85a88da71b4c34e82bc8257140c0954425817a10941ae4fd983b209c27ebc0bd02e13f5671c844f0bb119a634f866885ab3a0c73f85f501ee133416a4fd3873206927e8c14b02e53f3e17683f69f9b02f47994ee1889a379c77083b08d5b1b3c3564fcb88b63f261cc84889f8f1934704883f1f3f3e7c0b84fc59b8e02aa7e1c2e9019637f202ec05d05d93f062be8db69f7f12842c542d1856a30bc26882d09f7b37ac23d4fbb9cfa11ea7dcc56b0b153ede293852305a93ed604480aa9f671b942d44fb18b9a18527d7c2e106cd3a665cc8e391d313eb621183388b2f148c2cb4fab86361b3a1fac3f502813ea621e83509f4f0b741ac42d785ae13341a84fa58306032606180c9003d3e8e2d18cea9f4302dc794c38d063a3ca2381c2dd0e0537761c68ddc89c7124c27143a984060ea27cfc3d906b5109621281709e9318647a44f6d8822118429383971e220b0c7b64f9d87e20dba7cdc24b0b513e6621d85fc9f2f02f42614f959e020ed235bce950d6d3e4e1fa817c9ea30e447a84f91823e0a5c0be4b47889e03bc5a34f8f856603a41e04f8d87b204aa7c5c43b06a53e262ce829b0c293e1e19c8f858d62194a737c5c31cdd1c0e05e87029f0701e47c0c00f01f13dfe14e85cd0c1d3df635c865e9d9b101c0778ecc9ef7092c0938f7987b616a27bbc4eb062500f601e8037069d3dd621d83510696010c16b4f7386963dc60448f0882c711545cc86af02c63dbe21283369edb0d2c1a783211ed700fc0554e279c4e04927b4cf190b023c027b3c4230c053d9621386049ec7075c1384e638c32398a386c40f0e1914de25783230a6e0d9a7b0c40d04963b0a7afc5b30b2a180a7aec15903053d6e01c80789eaf005407c46b78cba1adc3814f558b2a1812441c57311053d4617083689e9b0c841a64f478b2a3ae2799c2dd06b50b4e01e82d29e5f0c7c220470582421c12794c54506d537c66f883b08bcb17942204efd889611ec0a586d91c1205c2772ce4f08f53b8635886c49d9b11142c08e109d7702dc1ae4eab8db611e2752c5951d4316cc3024e9f887a0dba74ccee70bb13a4e26882d49d033b641d84591863a0d9a2c6c59109321632733c4010af6113c1da8e291bde0f6c7664e4186360d6a71ac42506b5384623c8df1076937de08c80e68d471a8c17e4ddf8dba3a546ef4de18506060a000c0010da5377e07581249bb718647984dd188223a0a6e7c6db1b9737bc78c496788ae39722d2c9670b4930c60a581091cf11c960958e950e4929262e1860e92cf0f5c17d47258dba11fa29ac5350c190d6618d83588e3f011c16a47158632143c1a841298252259a03ec07d0e1f00e401e83c08e1b116424347058236007a381c4671491189612186248c730dec31c46fb88a23b82232c4651d311be62328e928deb11ac37a46f788ca399a376c4731bed1b9e2398dca89870a2c3924035898600d2370c4651d750c5e0e383168d2b06144a2417588d605d223fc46508fd07560cb81d4857b0aac15e42bf85560afa15dc2ab05750b0615582c0876f0e7c1db435b88ce0d6a1dac39f07690ec61cf83b088fb119423e460588d218120b8c46b02e105de23581768c0f11a4303460388d2180a1b0c46706c10d7e233835e86b3119c1ac435d88ce0d72340c6950d011b4637086d08c7b1b8431e46558dc21952354c6e10d511a6638786988d631bec358463b8df618ea1eec70507b91b9638287028cfb1c1433e46cd8e2a1b32357c7150d5d19ee38a867a8cf31c5433c46cf8e3e1b3a341c71f0d051a1e34386f88daf1a1c376469f8d0e1a7a318c6d70c61124e38684928dab1c3437b44938dca124a369c6e7092510a636a84288da31b4c21446cf8d9e10a2366c6d108510f7636683dc836706540d9417388d605ca23cc46508f130b6208845f1d012d16089817c8c1311a4304471388c21c4a592c3911d4119ae239866a84ff067c13f4571833e376a168c2ad05a10b5e15682d687530ea42b840e78756039a0d4c19903511236236848c891711b4245448988da1222243c46d090d0f1e1d283c687830e941e043c5874a0f12192c2b106490b4e15682d285ab0ab416a436988de0da2247c46d091d0bb615782ec83b706740ed436b88de0daa1b3c46f06cd0db6237836c86df11bc1b7461588e21852306c4710c1918462388610840b067c102418188e606020bec47302f905fe239817e8c1f11c4307461388e2184a360c4150d8129861478efc816b067405a4a5f833a384252ec4151bbd296e2398dd094b3047c14b818388e6060a52bc2e307ed29260b8842506b503fe00780fe91f30c741a846cb8d9616a2442c1b909d11efe01b80768e270e942c38dce8a6b161c2c285348e0f03bc7a342ff89de0bfa2cbc51d0b2d1bc610b82191a711b7e147811f046d04f62c1813c8d8311b422d839509111ad622b84c68d371bc434d46b388ae39ea353c5831e65192637086b2827b0e7c22b813c8c8b1b1c38c462b88da3aaa263c14b02c90f0e2d984570bb104f62ec80f31c6904a60498a6108ae00c426388f9027a04a452e840f0822297c52b83bf88ca390436f86dd0dc21c1438486450d4104a632586c10e2a1b6c0948a57082a297c1d9c4651d3d04a6129806d09de04a217fc3a500da1034129870707b60f5c09586470c921bec37086a70e12) (ReplayFast.packedGroup 6 0x1e16202847b0dba1b9474a8f7a865338e46f7845307fe15ec1d883290f0937c61bf82b51be211e2879c4d30b151c1e28985d68bab092c383432986521752821c447208504fe387813ea1e30a8443b868b084e43be71c8e208e0f40741ed87069c0b0a2487483cd1c0943b618d80bd02e23df41ad4d879b0e3392786cf0d054d43ae14490eb2147382472690a29f5b10747d650eb84a238ea383c44d0e0d43a62ca82a585120a9443b8689084e1c72851c2891eaa109c70e4dd7850a04248518dd709cd439e7048e4d02ea109c7aa50e5881a09442d64d879b0e12146c550e38afa160456f50e183b6125c0d650df855e0e9c1fb4e8187fe3a0286ec1eb03d208ea088c11101cd0fd61f283f4a1b7418c0d484d30be919ce1f186729dab0ffc76a50d9873612223c2c39f089a1b322d7c7850f0e007a2d3c5a7079616ba86bc5451f5d43562ca84531c5b15f47164e819d0216ba869c11500e604fa780c409089a0ad42c08f00a07f0a4c81f50d1850e4332867c595051238b26fdc5451bf5151e307854707ca381a866c595089a15ec71650cb8afa1a9a80ec40d01de4072864c11f052e0602863c3e30911406e226901a9c53160c7144f758c3a3dd283ec03920f938462228e108c47085c311508387c6420a72cc14b1cb141e622d9078a06300ec7094e0b881a40c25a3c11f1c15064e2008b46806b064c01a4e0f833e383a2eec40f0bb91c4e2088712a18b16fc1438f54a1870ffc09e4ffb81e63fea860c5b30512288270dc3a51c3539b6704846b0b7238dc0a983d30d9d1a9e2ca8e6c827b1a9c213813ca17f056423985c908c6110285ec31b210d42ee2c0857d105142e63908e390ba942de20784591cfd42d60538740a1670ab4254849b0826162c73f50b1887e17ea857c28b215b1814855c3db02e542a600580190155429e23883a7055e3c9e2ce8f26a14b17242204103855a0ac40814ee3855a0ac42318ee29d371f8c15a87e89c2f204440082b51055049e12881268bbb11641e045d78bae10742ee453f8296288229cc41d084e3a6a18bc53f0a7212ba0cac195062d13262648e16a147054c70e50a18992427e01d81ac8a3313e428c509d86ae374a0d9c04f0365426e26b84f0a13301440d9c4db0365425e23e847f08360f241ad50958b2a130a849c40508fd424625785390a193cb6796847ca11f11b4239818ca11b06cc845c4f10daf1b5c3375089882e122a311c2131a9902a601782bd0c4602a26e2c0271b89421e16e837906b542160668a608a7b14f417383668a4b117c18e838d0a4a0b2c1a5508387e60c2409f508188060de423c409181c6024400f5077880611fa72ac44b1caa11ea16cc46108c60b626bac4cd09a217da698d0771a9d30066ba8d311802077c5fa4d3183c234c26bacc231a9607746ba507f83c236aa6b8cd9d1ae2078460d507d826201da708c3fb1c2141ee31f86e2a0f30e2c2435077985207746bb507589a606a2340c5810d0134c60f18d30a0e7371c7b54e0788c2161c7038e7ea0e3190c5cc8160a0df054437d506d9e5a11e2755cb991d551a0678c80f30d921a04110506b9a3a078466a4b8b971616b2834c1df18ed3fbe7f78ef8a0cf005408050659b8e05fc055464f8b02193a831c4cf0351418601f810082d31154053816882d71164207848a82c3058420f816aa0bf101423d452388c2148c2c385f4a0bb0d7420d8478a0b703a429a5059888e11e26e4c6db0d5e2e642258dc8a0af02c46145055808a0f1a829c04500920f02828c49d001212ac07c858b1d05055e2fd81570bf1049e2068126a09f15b4826c4cb0b15412e2078459008f39fc0238e82a093117c1e350478b1613441e050459d0639fc0728047808e03e2788c431086609c2308c5c71f71165e1b6836b07e610f40c1453588223c420bfc03f00860f020abc5c30b2e14d208ec119030205fc08e81568a8f183c2a38610a087101c23d504188760d2a81fc15902fd40f61a5843b1d81055666c8c6f041a32aa08cc155023205f26fbc1551bed40ee0849004a0731b6c1d94f0b9e163be27b4c3ff1ed140de1ff8de89c5303bc714503588761842819c0eb18dd40c61ff84091241403622d900c8c9f0ffc32783b4a05f1b942d6502d814611540b3502b882a0e6c2474dbf856a15ec6df4f019e020ec2814c57d1ca138a62278e28a04f144c2ed50258942163a07fc00301fd408e022902189a606b226fc40509bd39ce0848e731c39407e20e847a89bf0ffc206893289bb137c26e83f6a01f403c67e501d8b0211347ca501b856a3b1a322c6450df9285e50b86fca03315f4365c5b30d96181280bc5a917172e2c23c5015881a1b9474a85ad07b6049a809c2b51dc1403e8078cd8a0230e4c246500f841e32aa806c3990919402e2c0857d126940260a8845702cd131e22584c6a00f1be41504fed88963fb4370500581d61192801c0a318313dd6526845d0732149c7ba8e4aa003149c6ee4e2b8b660a2c4b38e2b0c09040e2318527069503f6081800701f93ffe0338a629ffb15ec2d44ffb88a23fb46e64ff99b9e37327fbc1091feb03ac12584649fe701040554ff1819a0dba7f7cdeb07653fb636d8b99098d3fae21784869fd30e341b54fe780ae1efa7f2c2b108813f8e2bd8bc29f3715f47cd4fe18a86184a7efc56b0ada09ba7eec5831cb9)))) (q (q (ReplayFast.packedGroup 6 0x2a9c122857f22da16347dc916506e241dc36c86dd1c1220fc3728e5b0a4a2abc381889ca2cf44b477790f122cd45a67768982a2cf452c8b680bf154e2ae42c6853501d23fb44c1451f895e147c18f81d90a192be62b98b0915f230b48a75159883e11ea896d0f1017e15f4740914b05064564777859d22ce0a0c8b48283225a45d413d8cfd22ef16348b2c43b08623ee41659164a2eb0e3444d8aad017a18e451251679dde02fc878857d22963a04141915922ce45a68b48bc2a2cf0a0c54e912d072e459c2c6916d84f633f28b3c43b086230b41618fb922cb132c1a5515f889211ea8acceef154a2f0c2ce9168a02f101480b51498a8644d2878cf0721e202fc8ac9149154e452c30d858102d62c128accf0721e2091405f90cb154e2d94494450588821414192514988b6443630d9088a1e33a04141902ea197186c806502f8b3a44ca7bcc59d22193a062be824505421a343728e5b21e2107c43b4e5b879a3de26f1ce8110ed33962a49134904b0f6c81740bf817e45222aac61f04f633fa05fd15f017e339405f915f0296115413d8555104a101423d8eed0db60a145cc8e5b1139155622a82450afa432c8a582830aaa0a0c2a1859d22b21852672cce5136e1014223847b0dc61a4c8b0898299cb0914229857d2196452c14189810aab101423d8bc30dba16c437285550b510d561e083551d0520961228ce502962ae4142914b0a52209467840bf9bc602fa8b1cedb02cd457e7779149817e43a489ec61f050233fa894c68b054d43a60d2856502d53f1e05e831b1f8e059a865c57d048a44a474082a09cf3052c084840d1cf13a0634683cd2279378e30d816a9a2b38f41534cef93363d4c4b045558b2644b205fc555017e2bd62c6827b104f15f467e4555817e155455a8245050a054c13d89b308aa458c8a58cf119ca209634582231732285466c457f850644b22aac0bf0b1a09ec2aa857b19f9155605f83ff0b02452437d8982817f02fc8b38555017e111c202847b0dc61a4c4138825136602742948b1d050633ba2aac0bf0b1a16048b240bf8b1a02fc7408af51bc6052c22982450afa45bc690915f1a42186c57b8d21148213bc2bf85a71a2a1c042aa8b991a360cc40b34de388a626c44cb8409048a15f486591751a412bd674080bf16322bd441388251366102404e8de28aff343c2af8d14813b11540a582450b2a0a247d990e90a5238fc2bb857f021a043c344868b0d1a16f47268b990dca18240b281670b5a135c078809c9d030ffc8b6813d0b1a45b405f857b1a4211341ff82452196457c30d899d1d02258a8b6c0bf0b1a1bec8b6409d813a000237dc3ff0b021bea8b6c99b136e09142c08f011a4216548b651758c3626d28b9c10901d6052c22a8e779cee049a8b7c595051216cc71f40bf817e16342be9172817f45bc58c89b308aa02fc6f1cf07163902fe0a58245104a209c2ca82891f660a941508e3f0aee15fc086810f0d121a2c2de8e4d1bc6439c5cc86091622059429880bf01e200028b7d16f0af616348b9c28119f945be2c6858122dd45c61468d00a2df34841ff86fb136e45ac8b6c61b137545ae1228fb28df7052c37d51698b6244b28b3c58d0afa459623a915f1a41458e55a9161850a14a244bc375112d39061ba8e40a2bf3bbc30f510b8b3a0a44885515d856a45727e6c31b1f9945761ff844d0761456e34982a085cb045417251598b62170c55c8f0d0bb1295e2cf8a56a2af1c3c0a14fb18b3a0a447d845a5881216928aac57b1d013ece1448595054a0a841e68fb30d19454e2299026a2a3114c72e514f8afa160458c514d8812113415a83b10b460bea8a5c24502a60a148a483cd10ed45261428153048a14a443b913d0d19451e30e914587261c326f1c5951c9a439c6f1860896db2db40ba46c58b3a0a6489945a587621b146f78e010e021692285c50b0649450e1bb8de6a28337e4220513f85123a921e7c0bd0636114c2358153050a16e40ba83cf0cb60f4c366513d8dca3de289dc2450b513f361bb835a9d3b0e0418d8fcc9c3f103c74e43dd855e387a178c2f107b944e607485dca26f103c0bf9110a26b167414c86149fc3167414c8fe0a22b0944206859505124452899c61b1fc143be87787009bc702dc2968de2844f186c2a083932022089c24343cf88d60f3a876c59d0c190f3e18d80bd06ee43b40b883cf0d9a196a898c61b1d9144be2b990b6866b0acc19a40718b3a0a64309404f832a013c038512d8a861852895c5871d0544a622990f086b30c6c41f86cf079e0d62893d12715260a2455d5127850a0a2c5725125893a12ac2c54fbf892a3efa891c25116c9448669c8d7b041a321a88fc49b0952162a7cac3ff1f2944761b7854f06d10ca623581530b720ca288dc23b04661664102511980d22e0a88bc07f170544562d486ff1c1239347b28e1ca22703941025111881e3a7474985dc85cb0b9470d510f9c9a3d52886c1b70479442e2a48fb0a213125c253858aa20f02f41ad5105846608ec08d8204a20704247eb51018b3a184a87fc57d0f0943f61ba9058815f023405750198b2a406287dc2e906dd43e623782e185c2386a80ec24b20393a06277844d056a3a0285cc5b31d4a144c85c50f7849216a25e0cbc11cb943d605b8dfb872237ea7d6c5fb0a1e3eb219cc513014a0ce286bc39121ad) (q (ReplayFast.packedGroup 6 0x3aac80451cf896e065415e86990cd9434e1be90d2a39b3c6407986c90cae0582025c4110095472e32b871b0df9142628481daa37b35fc6a682071b11393e8498e4f2189182636c86e30d061a4c12d82a103fe46f20b9c5b30512052c0b982a307b618221aec83f1c9a0d728e4c40d04a216a28bec457173238e4359917d1cb9470e32687110d66259c8bec0e922f9411e209845f208e3a12870c25f2386081400a90e0a38f13947e7505d907e382482e51c1888e0e0c23e4f6788ce111c7d54f379e6e3c5a1ebc0e301f10d7e2ce861486bb0d7c1ae83d71ecd441e1be84250db2470488351c5822606140c051c3800e001412f81db094e0812896c02309660ccc17b82bca1f703b47394d6782a60a140ba4ab18512439a065c0cb21f51ae635c828b050a2b6a35cca8f05122ac2212c83f1c12109232fc65f1ace1ae41e4835ea20f11f423f841b2259434e224847ca1830a2480dc37d1efb05dc36c8f7c8223056c08843a98b320ea21fec3fd203542be20c90d29d4f3f947535065874a41927bdc40d1ef50b5623082d49f3b112486046139f3a184a286c31f0a192f062248bc122bd407e0a98e4d1c1216fc8574f7d817a0df480f847f083e106c1e481751efa441a896c3cd2259470620f847ca25b02f4896835ca1570e1483b501f86fa11f40bb86d88e3b05dc34446098e3a1a22303ce091c9a181c304842721551be614486890d221be47268e7d203e0f5212ec25d04750d4e15882ad06a546fe2d985daa1f70c7487d4e3589a20d2a0bbc83f1c1202f40bb817507b238d219ac50f066946ee27a91ba815f010405751bd847e08da8ddc4f3095d46e605b90869fcb0e9c7f251b791422b061be8ac0a36b34d46ac81e117f146ce1c28379114946c624d84a90b1d46be22486fc8223080408850f78b2a43da8d6c0731be93e661a78351077a3e628d5c109024d1ef612287bca0a30c74828836e9d7b091475e51a9863a0e341a8414380c2050a7f4c31d1fd114961d2846f063a0e3429e85249ccb11bc7324f9f86fa02f441f8e09084e108c7cf51a7859a0f02392c38500d21c9219fc343067e0d9a374c6990dd1109605e842507b20d7a8d2c31d07123eba8a0caf10a6a2c4a292c52522813ace2578df91d65417605e8f9e9acf197c70486b90db241726abc1a31aad35465dd8d51037e359a8d1c2e707ed3cae2778f2a9ec738647b1801ea3430a34721519f81da0ed28cec09b02c1465e1419196a337002400d80f8a333371c05945478b86185c2a351978c2e183a8cac5731fb519c674183c7082219c23c2c44501de16043c2519384960924479519183be332a8c1ce3f23060a828c7c6870cdd45360748e7aa14715cc7d94e9387823a4c7414f4f86fe4532412c52910ee20943464e1d8b2a3d3a32ec28505122612210c0451c250bc61288109081211ac2ca90a30512198437f86411c3a10842d684e705e219728c6c2512075462e1448f53854210147a95189883203dc0254f538d121a447268e7d1ea5461e2ca8ef2a30b067c0cd823c9c4711841d285c90bd209847118e7ea3071a2c5cc8ee6a3031bdc1504d018bd234028bfc14b10ed45f62b98e1e9ef316141d4412182423de28bdc6e30d2645828bcc0ef136945d62a489a8a2e3067c0ce826aa2df33945554dd188c237428b4c97d06ea25ea8b3c6170b863b027eac5b91fa945961248ec2899b13342658e7ea2b303a4263512d8d76198c0b84e759cea3cea15cc2b9000143c622b90f09cf3092c73c50f18a2638a476d85daa18f10c48a4500b8ae60f1207fc24901fd37660848dd902e13ff62bd8e509fa70ffc7fe4fc9883e2ef271ec2a31c7a059a7d3c28916532ca48624f859366266c15a89a49eb73b7c4884f53a03e3d5216bc2d70699395620d81669c53115405381669c170a1472a4de39dde26ea63dc43f22912e062278fdc95ef378c1504aeb81d2405254fc44f0af6433a51cc0a102cd18360bf80ac80970b24387817f20a6012a0b9ce6b02e5089e1138541072610bc218836707e21832498c3731f4d249618d8f85066d1ad679d8e750d6914e620282890b2a042485185390db24564330457f880a457a07fc4ef0b4d02fe2bf913d017e116c498857f017e3f4c2c686c1124a402c8758b1d15fa23242c080ef00d231ec5c080ff1eb502fe49282450afe02fc586828921d63b7c4948aa714721634582858122e128e620b80bf0afe2c3422c90d915d63d4c51c49258afe43c422d8fd30b1a2494498c4171f9124963608fd31c16431c2be82450732343c49281091c52230c57b837b153e2c4a492c6c1109624941bd8931153f151454f50f18afe02fc87490f0a0171634122857f127a402c1448edf1a020a3448850c7848a431a878c24522de269c8618b06a18f0a2480c505187d211027dcc44f1cb92be60748fec953f116c1c590c70b21290e00d90508e070b2c85b457fa1e244b4777857f0e06290c2028eed153e09144c1815322c221dc34683db0dca16b42778960953f43c48968eef0afe1c0c52180bf1dda16042b989a5136630b44cd4a43848a02fc55c8af902a6458420488770d1a0f6c37285ad09de290a381d12d1dde15fc2b9828521e22ae405f8aa70b022ad44c18fed01d203ac7428413122115fe777912d21e2452c55c91691dde44b48a59167153e43c455c859d017e) (ReplayFast.packedGroup 6 0x29dc585892b134e03ac12880a10f612c2e58589a69e5b03243764b0b9e5a2c2c3dec7bd0dc13cb601a8f1516193b6e0c28e60806b00d44d34e6781da399a01acedb12563cb42be8edd21862c2c58381a506e20e6c1c988b915da00d45804edb9e5a115c2e991e915523a2c38c8a3b0d8e47ac78c8b0b1db62c1a796cf2d1e8e24aa796c4571e5a03ac5cc8e391dce3882796c6430e0209142be8f471cb63cb449551e9961a3d1c05f91e89e8f09142be8f46a3db056414184750ced47ae56989bd134d377e1288ddea3d3391450150059cb640127a3cfaf030a280c45c814b1e8e28ec15386890d2638240b88fd7016e2c0438585a709de37ec5764faf92aa2c2a76dc45708b2174c0d280bf0736280c089813f222203a47448aa91d163b6c3594f4787b60f340a5845711723ebc0b38f470ca13ebe0508a769e5b03ac09346078512181a330c44b02a20284796465b87a60f44330438f882a0e3c7f58fae87ab1c8432d85bf07aa38da304c1510c11415611f8ede8093012482a4f89968e10fc7c451e7832206340898f5ca3cb114407682850de90ce618d8338a3c70df472751e19ca647028e2c63f01b9467e1ff86cb8af61654365502788ae409a8a1c44b01420502763c0ed1d8d43fe1448f3ea06b38a421391529dbb115c07590fe9c0311448cf4d1584a2396c093466981d6090c33487b19a2a0582334c0d70c8f0a9c3d8812486031c2c04fc6931db900d612882dd00d2102c07581250c86191c5cc867b1c02058411082fd06023c3c04f80a1097200d433482c08c2740d43095083829640b2817c0e902c1404e0828e8e9f8f115405191429f8311842204f9d82963e727ddcedb07853ee608982931eb93e56204857b202505060a0847c810302dc04081828da316e41cf857b0da21c647dc4d518296028c1bb8fc68c7b18f434840538226014a0cdc19f033608ca694cf951a52071c6a84f958342072c6a84f3786363cdc1ad4b8b849e13bc2ca8b8a9eeb117c161834a8c2b0a740668615087610fc1b783f303053b46227857b1da1196632c847a9ecb16041258f949e8f1b9475e4f2f8afa3dea793c19f033a09d2701ce031e1d3c862be85811411375634f862d00dd35ee17b80a8990f11c47934b9d8b02229a183c30700b20bb2461c5951da92306144814b0b6638fc1ed88768de31bc464348bf917e082c10a8d36917f34e41078d7a8de31bc46c4448f830a123a45dc0e9173922de2898c22914f217445348b18b72375244cc58d1f8121763de885c91131a4c43ec245054d217642e82f120be22fa42ec2f1117e112c42e486f880a3d1a422c3cb1f7511ae36c8e0902a60a1471b81050c1110a663d8b468657063405f42f185e22224437832b1182448c422841711763982195c87d05e22224437832b108a09345b2432b9e42230c17885b9111221bc142815308d6105c12782a110ee2174345869307a6115c30d862b173238e40b385db08520cac45b42f191320bc446088b111863c86444886f1dcb16cc1448595048a38fa458cf0711310bc622e888910de187452688b11436230c7729089108a0bc40a5885c9dcb222445d886e9d270614089861b1e42422257acf2f095d22264448417030a2bd473088c095eb222474381850ba62bd2029c185082e014c8e24889908a094444488991dbe230c14d902e911321744228f07118622247b088c091133914422825111122eda029c05302f92f562028ee521891be634486f90dee39341e58f6487d716541288e3e875736cc6a781df1aed0d461f583ab086e060c1a5835100860322444c6e5114e048c0c381910c3a3a4c128840d1dbe165444c85a90b9215cc76088b717aa222271ac3990a4e187422e85fb0bee3dd421d8e349ecf094476f4f0b81d6090c78548bb90ba187422e816d08d6052c0c384170c56121c45b8371072622ec18d90831ece2222841c889116e217430e80a7016209dc6ed88c31f5b0a341448c2a9ecf02c40538b2b014e1154714864d0ca61b3c35885b11f593a4e50f88c297ab048c0c8812301fa21740538327016203ac30e8bd499c31c3c74946d388b21c3c8884677823e1462313c37520b23d9c36c4519832205f2270c2ab0da50c0e19682f5057907468f189c703a20c0c8f086270a32138410c8255022e08945a18ce1098a19dc27b448f882e123a33bc41921060fda313c225194d14661128b40860731ac1128c6683a3478c4e391e518ca319c0e8855718ed07461158c71097e138411781e903ea31a463c81df03a219dc3138b35166e158c1818c7518e60cb428c51e5938e15841068cb8870f0d5c1c3425999e2096466551e3846247862b08cc4a3bf2b148eec37b15ad476e006800500f535fe6bf8c7f1a9a084469b4d7f9afe320c1078c909aff08641068d7ea3b3003400280768ceb00dc1854631818218c433a435f823e0d7c21f8182a22f0a742a480cd0b2d3b162058ec480e710641ee801f00e60c3a808c069222d389e30e9010832703bc7138192924b115470f90b701d20acc4928160a3af31f41068ce29b03353c649820d1b014756262858aa3a7038c0af51d188aa115c5844b8b880a2e2a83dcb990db611f25d1c383014a05168e08141a0f60372048cba31c3d014e0a2814100a600e4048500987560e9408045e58be6179209fc41301ee04fa755c4530146))) (q (q (ReplayFast.packedGroup 6 0x33481f45158cca3712283c2511ccd0b2620a8129059240ac526839b0c36069424488cf12e625d4128840d12de02fc3658941050610aa164c6c1025240ac526839b0c360694283851504a2149454489d515020a24164452584a202fc73389d08a2b02fc47145078a0e240c47e890511fe434472288f68a0f09442838a891cce2a0a283c2511dbe141c7228a528a0f094476f8e671c8a293a27dc45108161a8c76344f1848603bc79d44d985364402267c59b0d7e4572264c0bd06f60b7408486b71d8913060518f948927028c5e24491a0a640821dcc009233644421a2c01d001603e488843419bd640b2136c26d04e90cf62319000860b00e47c1417182e21b641e6847885b32e6481642c98296100487d426388be14920afc019003a057c7f241af81e606ba118d06320ea17da0d8c4111cfe3a0c16486e6835f1144327419780ce054c6ec4049a0ea0124709415788aa354209dc14b1ce504be0c3816a818311842e1815681670e6c386408981120de4539408994d60dd45324055811204bc0f0805517ae02cc6578cab16762ce415d4057810e0d5c31881d480ab0154059812f03c206ac5f18ce70082408468484c90b46341202ac0b3025e07840448055034e06ac5f14055832e2f5c657805519620d04058405580862cec59c80c116ee01540d78ca300ae3f9c03d813b060a08c41fb41af845a30fc02884d9036a19bc343909d067a32da060c4b305f2030461f81b103e6328c0d781f9196d06be26b81ae8363071c13140c180c202dc043804d01aa06c465b83571ba60b6406041b196ee30fc17c81b103ea328a19ec551197106c626c81c709e21b5c0d8430989b60d5c060853305b31a1c31942bb808602c413b828101560d142e48dc6832f0aec0cb40b38166022416c8196860f013401484bd05ea0c0c06a8dd485b302cc09781e10577271c0d38be6832f32cc2b08cb8816704bc0f08089032e0bbc17b80b3034e384c01d8b5a81672f5c5bb8037016507162098e7e832f07140d381968557015c7f3807b022e3b3a0cbc12f038a12f415581e109f6065c83a8e1320622fb40228b5b179e068434b86ef032a2f640fa8beb09ae15dc24941c5825e07840448bd70162022409781e117ae071465181f3187e12f419381f5196e0b6415e82bb004200cc1d68c6520ce02aa16cc6970daa374c65c83570aca32c20e2c089038a2ddc0e8c1c703a107160e284d9011204bc0f08bd7097a08b461f80b1064e014415e86970dde06d20e2c4d9011204bc0f08bd7097a0084014803316ee319405880ab1f6a0c9c00a91d9187e04d458581c5036219b434c82bb075a0402131c1f3194508b601b8fb483a3136417b84bd035f422c0ca41a180661302097c089194a04bc4e38cce825f02246528421025e2de40448ca50356333463481a717b644b434b86ef20ea334c0d08211198e08940ca8cba834331a410b8cc8825f02248188ca48167476c05540898a1e2bb425f81df03c62cfc5ed80b316f200dc0d08055011201ec03f8059026a04ec1fb892b041a08a46634089806e0224055405580aa04bc03b408985de135459f8aed0116023c04491d91ea231040978135027606bc29582791976139411883f7060e098a0d7c54d061207441fb81af045a07f2131c4eb04c632ec13cc1c109b20144846426383e207d41128567050209dc2f082748433178c2f88fc483430684585850f0432084c495421983be078c5ed80b316f200dc59f850f15da135405880ab002a040407c845f0826371c10c834104c639fa10cc1df03c62f6c0598b79006e143c05580b106423dd48ed40b383be02cc2b08cd481c71a6c28a40b38a1e06840598a030a56038c5808219064e133a10cc2f70396009c25f82bd0d3a1bcc37584f1092215f428a40e38a1e077c26a8b3d050102ce0ef81e317b6143c10c8c6909aa010c59f8aed01c62c041078cc701ca0a0413b810108c217241dc85f51b8e388c05940e38086141c1de8345067a0404071844104c7178c140421983be078c5ed8b3f0a1e2bb426a820d0432331c66984d104c6010c140827705b2098470642638bc6098c13c4b3d8bd23352501ca03195d2c2e65481df19912c0666981df1a352bb659e81df1699280e68381df199924ae8348c688a57333c0ef8d1289ab464467c44cf8902133c0ef80b117d2156c5f744cf81622f6a240c4810a56077426a44818902133c8188b7f03c22de2267c481099e427c2ad8b828a5732940f0892a8903120429581e103ba24ae65a855b197114ae2408ca509ab078c668855b19a9134e19780d7115d1206831848109a601844e381a909aa108429582551e4a106449581e118d2334c6678ccd075e0ccc17b8ae89257346c683892b18ee0ebc5748671814a229a269ca030b1a17a483544818ce2134c501848120d5134e26984a70ab633fa495cd1305ee341a338c4210ce224ac23080d715da156c2ae8d10925719c4230892b15db0a04501452b95da07842958cd295db346c7d18d12940733e40f08cca925706ac1e284110aae156c2ae8d0b1a2e344417b832f115d14ae66485a3199d129e2f7858b094e14aa31bc035134d18d605e814b0142037431a863720ba2e6472a40359256280c01a86fb160d28ee0db91c6806b09147d7892b140600d458688b9149a451c5768b01017a18e451d492b9172) (ReplayFast.packedGroup 6 0x62a15cc29b06bd057e333815e856f16e4156815108ae397c3f485dd216e03a42b98e330d650aa620b8c868177116c1cc80ab069902e616e877b0e52119c15682a90016006416b87e3015a0c6c1bb80a308aa1ab42ee80e91dea193441f83590d9e0d6c298852f07420e8c59680b901760adc15c46ad8fc6115418d84670fd23a6c1cf86ad1f8d206e3bd87e301460ddc3f887df1f2a1fa41a2c6f306890b5e00582b10032116c3158a5d0732103c05582d6903311c42e1845d102f287c0af47e588961dea3e7c3fb1be11f0e3b380690ffd1e8645f91bc8f07084c66b4493817a124a3aed0a91dc5196e14c846a87ab0a1c1ea865b0d991ad67388e090db2479435a46e79cfa195453e86b59b9a1e2a320c7830d6a1e84320881d10321b9c7a4881a8dcf1f0c3ae88190dce1f9444687cf04a20ab43598e670ca2205c3728e95216e15cc68a488d8d6a1e843e1875d0fca0944320881d103217343e2845d08b21e0c40d8e67102d1ad63e1875d081a1f941288819111a206c3c186e70d6922360b68641103a2064236845d0b86057c320881d1bb62062320c8190f861d743f289030c8222343d091ab0dce1e0a446c8fb1036206422e892b0f9e240c32686ff0f861d743f282ad04a2165420685a90ae642dc4464903903223ec40d845d0fca393448187a1125643143e7492b8b921f12481ce090f861d743f2810905123f443c148fb8f861d743f28903102e24ac38b86e511f524ae4818817089e15ec37e4903855a206485b857312061f0c3ae8783078616542068d9e92071f0c3ae82510fc923ee12885951fa5206647d881d0f861d743f288190f060ecc87f86d90f42393448181bb0f9d240e86287e491f71f0c2a7881911f61e8247ec18b017d23ee3e1875d02121e0c3e18ff50eb9223640b8a7d0f05221e1cc81028f871e0c3f28887103a22343d082890f86206415686fb0bee44e440b488d910e20743e188190fca06147228f050f9d221e3e188191007105c85347f99fa615ec7ea87008f871f943c183a7055e1b8420286d90db61b747048e4d1bde1a943e187cf218a20742388c870826106440b87f91ffa206c2e18a1f0f42057c71b8e0b08c60f647a788028f871e0c37086dd0dca1b6c6f786d91c9a10143e1881b110e1e843f28ebd1e32164c40b84130dd5221e40d87e5227e3bbc40e47c38f0617243e187c50f420ab437d8fed102e03a4432c41307811f1623981591fc91f0e3c186e10db637bc2308f19102d1bce22c90b289ab135465546eb88e6047c86f46e7855a03a407685dd102d1b5e5cc9082886b10e421a83f68dab2fcc5ff81df18251b2e21990b08d6f39d40b0469d88c239fa34dc0a7014222e234cc45d090d0c2627c8308834312d417b81a08d0f37cc20c8f228797457c1e58ea08cdf102476143eb8b7e0faa323cba9060a32322f8c0f10be219ba1eec0eb0c8d0b1618a8311058a0f72337ce63012625d2093c64d0ca220fc74a835b07b2049a332c277185117c607880930be118c60668f288be318743328631149a21444b4806904aa17c2336c0eb08a23d92097c61d025d19963188093119d193e30e862a8c6708041374631812618c40188129049e381452684ef12d118c60498f15128117de2ca8245230517c6091803100fe094c5d440f181e204a22f1c1090549157e07491aa81e30a0428a8a85111a25cc078890304a219a412a8d8683f70a040fd451581e2240c2af851513a9157e07884750abe06ec529455f92e6112c0788fef1205153e14d811f18f61462113c61b044d145e2cc8203046d03c62f18a8501e23fe44b9434186824702078c5e3150a223454089730be229b43e287c301e203a407b80f5057e29d4161845f0a2e1b6c5cc816101360e5c7a680728a2f178c3708a84857f028c8e08deb02c103c614085e3150a22344b98a810be229b429a8a7501620e0c05191c1183e30a45e986db072215642a7855f01e21abc53d8c23184a30847e384f90966145c34d82be8be322342f18a85215600c42f18a85111a1b7435286e5070a100c03584ef1d5e3caa2f1c5f1030a27542f18a75111a25cc05181290162091437d82811852302c540861b0266387c8518a888be3178c53a888d12e6028c058828117c1178e2d189d5111a04a422d84170732121c30d8a890512178c8738e688bc702dc05e8f2914f5168e20b8577830a3f2a28ac1091fea25ca164c515036509f62bb82c904fa168c0948a4d017d168e09486c10bee178c2f8845d08b2168c4b945f78d8202c420b8a4d07360694244842f086617dc094863105461a2c5cc86891c9a3a947aa8a75084e40b2318c8a71da222322fbc28321ae2d1443289cd139e028c1bb8be484fb0b2420b8e610aee0b24815827d0c36223a13ec6c10bee18c4058861b12ea275c0518be11d1209f2318ca77139a3adc13e861b19fd17de09485f108ba02fa2f8c41721b1178e74489408bc3091446145a392d62594868896e8aef25a416484171f9629942bb8a6f0c36168a2bbc1290592105c7308a6d017e272c7e58a6521aa0a0c143866b14950b2616485770c3605ac53490cb14ca175447d4577859229bc47d812904a216542bb8399201a069430e8a6914da3c0c4b445778592299447d812904a225a476f8a4b0aee18742d1cebf110d15de05f8e45139514ae2a48f888a4b)) (q (ReplayFast.packedGroup 6 0x57c0c4811300661d2a0c4c7f5105620e43c985070ed1040e08182190f4e02e43cb81890f5a0efc77f87aa877f0efc156876d0dc21b6c6f783d51e3207143d143d588c23c643d143bf877e286c3d685950ae610143b6879b048a2e4c37043bf8ae612a424d87ab0b120c3c3d685b31785040e10c87a70c82040c3d587511dba1db20c4c0b91dde1e5a081c7a703120dc41ba81030f3d06260c4879b0ea2185c3d687a72126062c1df879d07aa3b343d143bf8eda112c3a885950dba1b948728251080a0ab4005801d01f203ac63982f70cb106263a8800b003a1db41df879d07aa1e8c07d80ed031231f21dfc7510f4e1db422583bf0f2908663cd824508fe1eac30e80b90f2e11b423f87ab055a002c1d38019002613848d885dd05ae1c340b5813302620dc46c38ba90e66033c10c8c5901a23062270c3b102921db415690b7206e1e8a23fc2ad001600742e9847f0bba1bcc07c447f8f3609143cd87a30eda141c3a884171e26429c3d644258fc60ddc1b9873c87f71f2c15a87cc876311b415883a708ba42921adc77701461f3216fc2930103479c81f403387f60df423e86e30d261b6c71c8def0db220fc1d88e110bb2175c01984230b6e16d425e8081210e0d6c16f84e0828703a40a141718896052c1be80bd0cbe10940b84471889623c2201c44b1fdd0f562088461055a002c00e80f907810f460ab874287470ab41b982b51b7a32542bd80ed0f1d0d16156875b0eb21d9c3b183730af60ad46de41978ec615ec3b3415f905615ec41c40b982be02e40cb8640855311648984197868a0aa41d183e508220f442258bd507aa1da43b18ffd1d5a065a1eac3d10dc21b6c5cc844b17aa11d41288b6514fa1e8c2a7882a87a311d4005801d0032004c3a785af088a1ad43738bd50eda1c643c98a1f1fba1e3a1d1c3a30e9e0f542ce86eb22461db21d1c2ad02a21b8422586d90db61b745ea8e0917321b940b280e9074609441e88b6508061bac2c9859d2392402c4154403855a1eb43d190c707810e8e3b484710b3a437c37581051c6e1d42154c3a3080616740a882530eca11fc208882323ca397c15487a688ff09443758b650f4d094e156800b055e004c1294403855a002c157801304a620d47b3876487470ab400582af00261e2c129c4150736094a1a2c3a7055e10646438403068a1e2c3c98a4d01761e3c1d18780868b100c0a88345218a1c845cc81511dbe093c3dc8735205a02ec3db43458806119c41a8a4d01761bcc41c8637068a20aa201c3d508962f544de87ba87ab1cbc8f1879287a30ab4157825114fa03b45b38651202a01847bb4197874e0abc41c81970ecd0e7622b86b30cae1c6c72e42d7855a002c00e80f90bb90ade6ac8c3903ba35e20afc0b90c820adc16b839d02bd0d16226831b0da1057e397815f0f26431439186a51e1e1dba0afc0bb08da095c30d834508ba170c0af43458f020d143c782ad0952126c3c385891b7d0e8e86287211c720ab4005801d0032004c86884530dfa44bc2d7439d8d8a02ec1ce8455063602ec0a8846707461d2c2df8287218a3d9c1ea87210e5a1ccc3668185052e2d2a1d1c45502a20ab48168d510c9a194c72686b1218a3f1c3d68e170bba103c07483a30ed23b6c37943a384a201a4531439d9e0a20421a9c31b06e6115471480a71f0d02ee156800b0562006405d42d7856e02e432082d71e0a200216bc77d0e7a0544233800b0032186c16b87f7015a0c6c22a902d01463544326879d06a6287c3ff43538b722cbc36742b781720adc3be87fd0dc21b8c349835322c21e721a9c7fd08962f544008a1f20521ffa15bc0b90c820adc201835321fa1b6c5cc839d02a240b41d1874b080643f436c883f217a02dc498852d0572100c87e86db173205448168733080645ec87e43a3a1fa1b6472685bf050e18141e88626873b0adc1a986410172100c87e86d9107e24c429690bd016e3934223831b218a1e4c7f08e4d218a1e4c30b878f1cda0ae43b643538c820adc1a9874121561b743528f0f0f6d0d4e32080b9056e0de4201839d02a2112c23f86db173238e473d816701d2026c77183a301423b8c7278515089616e47fe85db0a1e0d4c218845f229220aa1d1c2ad0e8a39447fe85732092229a1cec64101720adc1bc82571c9e1e4c23890290f1e118c2e18816856f0e74406864101721d0c15b87290c821d0c1d187a7050a3cf43dc43a38d5a20d450f883107421e2c22b88230af6397438c86a907451ab686286ad0e450ade3b280691bae1e9c15b87298d1a1ab635283a39e1e1ee215bc76504a20a8414382b68743117c859439d8c820c9c1b9839d0e86002c251849b002613dc3dc807b09de01ac5dd430f874e0abc2098c86856f153c41a42a9943e20c2129c077061d02e639d864101721fb41be877b0cc204a20cbc419190d02e61d382af01720aa405c82570eae1dec15b88190fe102e639d86410fea065c3ab85bf0ef6054415b87f10c3a293405c87de832f1cec0cb8641001612a400c849b030a105c7e58e610ef61f8c05687f10de60ddc05187e90b12206c2bd839b1865065e39d87b50c821e6c05e81970eae094c3f68803212a1fd2129c0bd032e1d5c1d382af06fa10147be83a105161b743fa86a5190e3c3c20c87de832f1034129819687431f9423c435f8bba408c85b435988ea) (ReplayFast.packedGroup 6 0x230472c8251032d0bc60198103006a0e8c07dc16d11fa1fb201ac0330206094c01a87ed106203ec7728834806b1904019810304a605b425480190936004c3798589019e00d43f887e90e7615ec05e8c4918c6121462f837701761f8a01ac6f3006a1bec17840358de6105c1a984571aa202ec405857b214e396401a4353817602f40058019015a0d4c407837701462f342428bca86a7002c00c80ad0e8a124c407434587fe0e7c23382dd099d094e3bd810300661e3c1298ee50f25094e05c82531e0e1e2a129c103017200cc202877b0f1e457c36c8e4d227e3bbc3c9410384a6040c094425384a6040c01986410ef61d741a283d110190d161a2814b080a112c208906c84a700cc0b681030c82006400980cf0ef642a42e985f1110e18741a2873b017a2f32081c0b90b92174c019816d0c820ab400584a90032126c081845d0c3a0ec44438a4d0292094c056832b06e217c41a286350e821cf41a9850f0bf617d413290210b1e09142ee86d51c4a01521a2c0a121690cae22e848d0d32105c0c34253949a221c3c0877d0e5e0ec40a480bd1d3a1aec33181751bb60a243c94103806619040818253055a0c3c3c98ff91fda20ac07480eb08c20f042098768861f0a241228f5284a720d4144878b0296094c0ba80bd0e85094e1448e6a8207286c05c40fb861e1bec41140b981721f2407d803302da190439b81030faa0df47be9107051214b43ed91350b860caa081c7370f92040c3a982510992094c3e54103874e0abc20b87770296040c64387da820702f414481750cc618743938ea50fad03ee01980b902061f540b686410032004c067873701f6061c05e84170c561cdc0058019015a0d6c5e64103806611d40b6818d01f700cc0b680b90c82006400980cf0e6e02f4625403387aa110c05c83450ea61ddc01987d502060b5c3e880ed0016007407d82ad192e02ec52683fa87ab02e41a280330faa1874081c34501721f5c05c83450206110c01987d507aa1f6c3bb8f610ea50f563bb87530f9209447a487d71cce0e8c3e843458066110c1a2876502060ac41d383d5217e086440685d510450f561a280330f16110c3b2883107aa208c2bd80ed0c961b246f786290e0234543f643d582060d1401988310f16110c3b2800b003a004c3a1911f01f20f54075857d0ffa01e40348b72868b040c0ac8443076239141a283a3881e0efa1a2c6410176094c260800b002601e400e80fb0952126c2c4847f090a0d141d188a710161fec1bb8eb0874710943c083a30ef910962bd850701da109464d44c18ece1d143c78829101e1ffc3e1837705ba0ad427d447f8016004c03c801d01f612a424d858908fe1cb43a78763068a1d6c3ac8371098111fe0058019015a11fc3f4885d0f0e202c3fd80a300d22daa23fc57b01de3282238c00b002601e400c80ad0eae1f8c3bd873b1c621f7a221c10308863a1c08184431d1200cc081844305620e9c3c5874308e220c485f8219101a208c05191cc88e300cc3c587ed08e220d415685d30c3e447c12290c31d8615f441183f91b3204cc1e244719dde110e0818113006611cc05c87d5082e437c2ce80b9082e061432087db1cc23f2c3eb86f30f9a1f44221848906e20e6c39b87cb06b63e52221c42b05063b42208c37d06ea1d021eac21908220efe156800b003a03e488f83c4827b101409e40338206101405c8641055a0abc01987c9077e1d4c12883d50886018423f847b0dba13842b984710fa2104418983c509d62baa238c03301721f243a9840504a211fc23d86dd1d2a1b6c5cc8777142604143bb875308ea0a5c28c814908e1138620280b904a211fc23d86dd0dca11cc15791c91cb6164c08f8e1b0fa23d143bb447f88961dda221c77704a21014156844b0dc2196436e80e901da1b9474a87d109ce10448058e5a87ab1f2c3e48753088609443bb837920ee1b7437290050eee112c1bc875320ee1b6c6f7840507aa0bdc76387d1055a002c00e857308fe03e41e3447f8b42112c1bc90770db637bc20282f71d8e1f4436e86e508c23af43eb444384a21ddc1bc90770dba03ac80a43d586f2377c83b43bf820600cc05c87c9077e093c3d943bf806602e43bb86e10dba1b94089840508e60efc2d485a70b26437c20c87cb09de1eca1dfc03301721f241df87db0eee1b8436e86e50226101423984430b5a164c86f84130fa215ec1ea44438ae60ab42d0857d1de61f5c3e8846103890f5650f87d6877f1ddc37086db1c72101422586dd0dca0efc6e587d0877f165415684131de21f5c2308e7f0ae644ea019ceef006608641df87f11dfe1fd21dfceef00660efc3c983d50f261b8437186930ed209448f682a087ab1b8436e86e5043220e420284730226104c86f85931d790efe0198219080a19041df83a12166110c53080b708f61b7437186e50c7e0f5423f87451e2e203a23fc595080a3af21eac5951d7a1e3a1dfc47503750866230892a806700cc3e285b112563bec10c415f8af60f0a019ceef080a1904019815f1056204487e86db1bde3c643c9415f806619042ca800b003a0064009815f077e16bc1228ef2877f057c7fc880b06ea1f0453080b7228621720afc4050fc61dec3f48dcf21f900ce2218eef02b2190415883a7064e42fc019815f04331e3c7fc882882bf16cc85d8bc280671fd4395882b1072))))) (q (q (q (ReplayFast.packedGroup 6 0x2a540a8864b11761b8226cc54309b218562a180710b861854090861b15c5185609085c313e2170c09084650b9610c47fd8adf15f210e2232c6610c2a197c12585c30b9a112c07583b308ca1b6c0848b991df22792330c6150cbe150c09085c315c6170c4f880eb081a092c09d82830c36440230ac65f0242172c2e185cd0862198454a8ae302a2188c14d840d1bd22b7c2b891130c2919862e185cd089640e45cc8ef91529197e2e181211239192e21c8adf01e6163413d8621a1c6324212dc185211109660c58cfe8243096c12c81210b86173413d85cb0b6210c41228e810afa0a843458e391c42113c22b864b0c4204cc09c83550d5118862e185cd04f6096412282550c95160e3108d6284b709642e185cd04f6096c6784259824210fc3308b4704b2173405f89430b8609ec8148cff0c36253a12cc661024202fc09084570b9a160c074843f0cc22d1c12c85b10cbe1a0e2be8e210e321c5c28186e51ef5197e472857d0739160e2c1843f0cc22d1c12c81210b86173413d85b10cbe31bc34180eb017e3bec4754683887e19845a385830cbe04842e680bf128640a44a7465f8b96170c21885708b0710fc3308b4704b204842e185cd04f603f432f858d0b05197e32f903311d20a1448645838b06324407980ef11a20a1446546618cc209642a18283087e440430d86768c4f047c2e585cd2226189a330c2590316186c12c818b0242170c2e6827b0cc2103c44c466184b2062c2188f408cbf25fc142894c8c2b10fc30a86768ae3103c1aa42598b3a0a0c09085c30b9a09ec2e585b1086209642b8865f0afa10e42c68c910cc208fc35086a90d062f0c8998a068d07115c0c28efb0d062aca354c94d030a2f0c4d846a18b9a16c42278fe301e61a844a7861b1b6d1a860c289810d073c347454663927e06144af4661848a362232fc1210afa0a142e685cb0506167412c85710242170c13d85b1086210e42c68c910cbe3f8c07991331301197e2e685b1178636dc30d8ab28ae3045c8898133046d096609080bf04b210fc5a381210b9a250c22b843f168e17342d884311c421c6473e86e1221a278a12cc43f168e170c2e6827b0b9610c41428259222610e42c68f2119f910e6209835484b3045c2ce82830b86173413d823d19b207a412c422f88ae16c42188b991c72059444185d8824315c411785c30cbe0a0c090859d08721b6c3708660887315c42e685c3045e197c09089e50b3a0a0c5cc8def1e32282421c88ed1df2112c330d133141910e62ce85c30b9a27940a885cb0862104c1aa80e922663a8c50641218506172c2e185cd087210c40a582850df6167455a86631732198448881170826321c1aa80e922263fb40b28121164e08f455c8455026606e455384890d820e2c17646618b9a170c2ce80eb1fda1982331c5cd0b861b6c3708661a2662ae232fc22f0b86173413d85710cbe0914330829904aa3612330c6fb1dda172c2e185cd08621b1458c841306aa444c14c8b27026633c232fc5c31dda1b14506464b9b0a182c6c5464182660d522b8c29b087e047c0c1859d0ae207cc11e46158536047c0c286268ae315c4003843f0b86173413d829b023e1852313c59d04aa08da311c43f168d096e3058cfe845f08bc14c859d0b8616c42e6827b1306172c882823f04b6254408f823d0ae2001c21f86158306030c0fc81ed2202384c2ad86148c43072c693461581e202ac600425b82da0a140a9829f19e21a240c38683022e096c0ff823c845f170c2e6827b12c209042e185cd130610fc14c8621045e18544a88153050a10ec4308cf116da06340fa81f3017a44044d6848506d518866c2828512a2047c30ac1f30305014e14b80528b6f0a4c7d245078b7e0a1c1508e3f108a1a42196c2f70a0d00fe01f900886070354181430981a60c22181c32d060516d626d90990a67463c29945ad8c6e2b4a269c2f509a5169e3728e950d410856378862318fe085464845a1865606321c3d02915a10c26028830886070c0c17a86210d7a0e1a184c083061114562bd915c8a170a2437c45078052473a273c3831d55138620587248207114c081435982da0d62267c4011d8d132620786d2860712f418144c1888e1f3a24bc4011c01124e2b491d4891b112c8e8447f88ba389a1eac5cf07a902fe2e980be82430a640904097812e142a221c4611f310b5620982d4884b11bc828441188123caa1fdc40d1f350f562cc8f7887a3167c8d043b1848a464a1d4c459226d05161c181448747028c2298b991c7240b40b0842701d202421adc14b14710d4e0dc823a8673173c1d442f183462e1c69e81c71a490b0622f91a684a72ea40df8d42832f06a47098497000a076a071c4bd01c60b020c4c37d0cc1040e1bb833881f708343c140b98a92185201ac54902260a74066861503060fc474f4033806602e40818253006a03ec3f88eef1e7220e207dc18907b60f4c32080330206094c0a580350dc21b6470480fb0dba1b9420280b91d7a3bbc37086db1c7210143fa85b30c4e1f8c1d087e90af646ba0c4c253006a00cc320810308ea05b40a586e10db238247eb818d017e1cea07dc16d06b202fc3ab91030e7500d6019810304a6052c01a80fb03121fc43b3810904a20e8c7698828831300cc1298035031239e43ab41898066040c129803501f602e41788f070312) (q (ReplayFast.packedGroup 6 0x2e6481a460582a238a229ec38d067a35d429e44df88ae0d6c2be91ca879702842714189929a23a45058f611411027e029809f02a60f2c26f8a1f0311137e1e58405131a253426f89b322ce15cc8a544df929a16742dc865b22bd0f2e4c689b5050e431439386931e7a25720c4d0291365054e26f8153013e014c30486050dee044c3188297114e0f2c0c446058dee112c50f8631114e2f540c4ca8303122c4a1e5c44b050e181423e837d07962c423b4c119019206023b3c0a11c791bde0948631114e062456a4153813e18240a9450782a2112c14286f70545054e225876702a6093c4e08b211481054e0a9850714151d9e4f68b2115c11826090914889bf027c20184de8c0b1b6472685bf050e18142c986088ecb282c7b389ec89bf027c48c8475032616747759149053224d426f854f0b62457c23588e88ec7054451c435d9c720d723adc0b70dd91d662df85b91639064e225891917aa24da04fc09f12fe26344538eef136a09147a98289129a42144d4837d054e394c849409f813e064c8a4409f813e1d64029811708962adc548876313c2229c3ad847d0db61b8c5cc86930da2293a3adc38506fa1d6c54d47639522112c0a5828914421b8436c8ab1016e3ca45558f9f114d1d6e5928aaa8eb3027c3ac87bd089611d44f68e890526479c4538129016e03340508ad502830df40a047598f7a052c37086db1732112c4538579947204a21eec18d19fd0dbe1b78032813f11d404f897f0376236c4c6894d02e314e44da88a71f6214b48839174820b2a4437086d91c1211d40c589e121fe04240a580bf156e2ad445385c31fae45ba04fc09f15221b8436d8b9902e2112c23a80eb1dda3fd47f68165050604141ee89e0813f11d40dd81710af20ecc04f86e28af33fdc4f6424d849a0a9a0b8c475121a05c449a81bb123211d40c580bf11d105c623a81bb123211d40c588e907d624dc7d8852d0a9205c445343eb851a112c28582891a0603f463882a119e2085c68043dd829214620b9c0a102c105c646d88e902e224b2029cacd048a2b340298b0312aa2682029c0530c362b340b983eb1609014e453805313fa05cc58283dd030a249c4d08f611fc22c1a25dcec90862199a1eed02b15d20f74808892687bb014c25d89fc871f15141c7405380a62b320b9c3dd160e05cc56643dd8b86186456683dd0cce27f21eec9a100a62c0c1ee8f39160d0f760298b030b3a3bac582857f2292286414c85b108d62a8a029c0530d8a2c1a0b9c8a702e6014c4fe4173934212ec4938a4d15d201a412883dc80a743ac4938053160a229c25d89fd082e15e40b98aa28af312ec4fe82891342229c14685d30c3a17c405880a1185512ee5668f15160a3a4c1f5c053160d0d760a888b108ae28544b341738c3a1a641c985951f2e2bfa029c17300a62a8a0b9c75906ba2c0c74389fd02e626821aec35d13fa3e744d0435d88920a5c08f8053154642147ae88a715fe02dc1be90d30db21b6c1ae8e390a5e14c48d791bf07d6450c4d043eb900a20242bc84ba80a70a1c029886f1605014e1f5892720aa202c40380531f4e27f23acc9271ec226823a9cdaf1a92078c610475184be08ca3a5c2650e8b025c220474388b6399230ac01b001204cc07c44d98c2a136446941cb9766353c0e58db08e8330a46d981e11aed1cf60f08ba48dab0a4c36a4737852e1b562a285968cb3101c32c46b38d6635bc36a81dd1a7d1cd6209872d874a05fc8cc42738b9209ca011c2f700450d9e15782b106ce00ca044c08914f229c41bf8a6680af13fc02b45c78a8a00cc18b453d887614f42e3472b874a3f020b4c0f31e3237b40b4472980aa33aa08ec0c902391c9620986f08e3f446c11d80e507e91be602a8cd08de311840d584910d391bae23083c689ef40dc45344dd89ba13da373c015000e02aa369c00520cd1ade05091cc89c7092c075840d0d6d045608a91ac897712ec27146d1889628e41519143029202dc6f046cd88ae39da35ec44f0b6609442ca8ee88d6b028c32a86491ede40b21e5c2a30d121a447268e7d07950ede2c08ed51db20eda359c6d503c2078c69746ad88c244aa0a9c153050a4602354c11f052e3e9225ec4571d31102e85b871f1c3d0ff66f683fc809f102c3528e951f1a0bf2017c4bd005e0af2011c1c70046013a350c05517d233440ee8cb48cc3112c83d81608cbf054422b916312cd011e20780468c97000c7c0424781d6091c7ff462782a240da2c1c5831721185607980eb1231172e0028f5688cb045c14dca3b0479048630a8465032604847f0864b0b96170c30d815108ae16c42188627087203a414d464b8c2a11940c9815108ae04842d8865f0c960a6e14d81648cbf185423281930242172c2e1843108ae3a2c86187190caa3be4359891901d215c2272c4e50479192e0758efb1235189e871862707fe41ba313cefb15b9182e30587a08537195c38d8e8a8327119430a8457024217342d884311df62a4c30d8227151e064c20b825b0c5627644488d511519064e09085cd0b6218542328efb152610c48988a8b0b96170c4838e7904962764448806903262a442b8829b0c4d18560908fe108ca17344bb861b2052263a305c1331afd1366077898c88cb170c2328121132111962328615022604842e585c30b9a10fc21884d90c1605f40c28ae30896) (ReplayFast.packedGroup 6 0x2984061860d0502307c2428c288537165412285291c7e1a2c21382d8810b061c1d8857d0109098e1498794810b021407484bd225102160ac801f08b2182470f85710ae6173c2b6856904c602141418510810b02141504263847e1b7a042c4570d121a2c7268b991c723a942ec85ad084e40b40c9884a803f061c131827b081e116400f90b7208a09540d587a0803f103c131801f01d20efc14b811f0c960e6423683a5077a021431882ed07620a6a176c2551dee08dc249830c85373efc2b982ed07ee164c2cc829b209a1c04341834e877f007c07482630c120efc6168573097a1a2c43e43bf81d215f41ce84bd0e02190c68a89130cde24220adc3f10b3214da02fc0d70f61007e22c840f14860efc23683a51c3e15c416085350ada15a46fb811f1bfe0a5c08f823d00be28ec00f80c50dd9046e22c840f08da0e94822804706721c0c0ad811b09c90a6e8e485a90812248a131c1870732103c1df84591486098c61691771f7e0b0c14d450586ae16d2131c39908b2103c52183bf030e0564147826302ba14147df83bd22ee0a6e0ac839908b2103c236828120ca391c266834e82bb116423685dd1c3e0a6c1658fbf22120572272c26d0b3e13920aec15d06423aca282c459008e056c08d868485371164207846d074a387c2b882c10b3215b4382829a85530aa4113840f02fa186c22c846d074a3c1c64390ed0a760bb4001800d2222474c2824465851209142fb852922fe03a434683cd1c3e1b948ca423b822e1164207846d074a119451d82030c8208ea3d1caa722e62792298d17d050a14c2337c2450cdd1e1e0d5835e853f028c22a8787053d0386034837b01c11a1622c840f074a11b438190450d091e7e694802c8f3b0e9429a84390ada119205cc59d01711e5e21f86a8812302443454795819a15141c985968f0f1a2c348876f97321ad47c781608ecf03d4088409188ae2e6471c902f01211d9607b8117052e1da408980f701ea04cc79681b722351d86293875f872e1d660398f748183185c060474388de167c8d140c78a8a098c0ad80c68daf11dc0198a6102b2104c2a1811105821aa2039c3210a6a0b0c1cb80f500e50a560ac85cd052a3c9c10c8546829f053c153436185b60d821b9c31b06e50d862968360863f0c7c8dd451b893612a428d40c19e6209dc06046cd8c2e03021b7c2af05620dba342c339051a0f44136468397324672136cdf904da12ba33bcfc31c321d0a333cf35148918f6424863d11391996453834102a50dce1b98f328c8b03dc160463d850a3cfa123cabd127a2c34523815108aa091a311cb991c722ef48164605907e3cca2c8c159052616422f1c0a316110afe8e082bf0682178c36d80e9084e0acc71c900b0bb1178e0518dc9238116467938fa48aeb37e457a454381ea03dc06445318d160a821b4c369006514be0a98b188287050c06c446788ce3eaa1fec86d10d6029c1fe451b8b8e0ac47f880328a33078c5f043fd87fa0582288c28104dd141e52a8e7a884b15cc81e433b867602c2065c14b0512141a063c5c908c6032c70c801f018e1092283c7670be10e2e1c5859088ff05cc2f84477819a3ee21f5c0c91f710ed60a4835d852e19da0c4c645076905f630d862a829f196c345414d830a3ada08ec38b11f1046614e852b023200cc08e40df87ca0f9c06f4105852a056413a40df8c1e10fc0be409f8c46199a031c06906f6037a012c09f0d8a0094082809f114e061c03188e90e2a24d430e832b08fe0dc4496863511fd018e0128187013e018c453861d201a3afc0294063881a041412880250ede041401282510b2a178c0c44025820a027c0128a4d114e018c49b89211e0a243447f80a1210a298449680b706f60914153863d01b9018e0828251013e009445385d307d500961ae88a708ee24dc8428a61125a02dc49a81050ebe1d8447f88f50142115c12782a70d121a2c3478e4d173238e431d8f5f147205848df83c301b214c4297814d029e14442ba802500c6000223bc10504a2027c453819307d717c405082a70d162e640758160832709442be80eb0602064c72d84270d990d7608283eb126e0d7449a43eb820a0fac55a8f6716390fae7b08ab70eb2064e22b80eb0d05041604f86c515c2041448c88a70326092c8428a6115aa02dc7b08adf149a2b0c094806906f6028426c8f1b01b5064e48c81930252229c050861d07d602c433243eb84ee38d20c9cf6115bd0416570891913da04242ca810515be2934561851b145d04163c389ec813f027c1f5810508ee141c0c981bb1219141e04f810507d611dc37086db1732112c14b867702923aa223bc93303761a1204fc10515ba112c82f86db1732027c08f82970a320564548860502510fae2a781058316150c2838477020a0fac4748a07013e1b8436d8b9901d6058405389d087d702fc36b8933126a0fac49b46d782123fd48758b1a8a0f11dc283876511d1041648681051565141e28391231265150e23b85431f623bac36b879511d11b5e38a893522462ad223bc8a712322b744f6809f0dae11da3caca0708062782390c29501011a165598f6716350d764868287218a1c845cc868506b91c560b68187017d176e38a85da8f0f39e448c46d78dae1b6a3c1c23f1d851dbe58e8c3114151c9e1c0802c828b028c0a246f7887610f4137465b9c72))) (q (q (ReplayFast.packedGroup 6 0x3c54093425b829a174c0938417020e007c743861d114e1a64079839b07320ff42f8414d803e041c0938b9d0b1a05340c28e8722d90536083801f114e114478c90370d86109c38b8e2110e5049e00f80251e3222243644107848a007c08385951ed20094093861d149a36344fa82a70d1a1b9420889c0824f007c12281070b2a3da40128f050b1a05340c2812704f6209c55a414d848a16547b4825a824f007c12285951ed23a1c0124107824e041c0a6829f05520ffc2c091cd20de028c31b8f4b13b90aa60a6801f0c3a36347318a0a853f049c083814d0ba60a7c8e680a10be10a7e00f861d1b1a286c505414d848a007c2c6814d04f60a7c0798581192233f40998d88853f053413d801f00a6028c14f89e11e42197c504429f803e16340c28cfd0afa3a4c58e414d853e114478c9037239a1b0c21380a30e2e18dc710814d14010a7e00f8e871e0e282a093c245003e116c09385951ed200941cc84170912193c0c2825b9e4228241e188890e35049e00f8107082e049c2288f19206e1b0c21387171c42193c20b857702fa2842093c4171f9605f40c28a0a820f007c012845101e63c6481b86c90d86109c32b87171c4211fa060c3990655017609f805c803f096c232801e80bb044c083401f824e096c060801f00ba3c1430e8d8d10cd049e00f8a4d04b63c1412280c100ba007c2078459024e18748a384871b1a277c1b889dd13b611540518409124a15cc7ed87010ede1c2212dc01f149a007c731825b048a030400f81270c6e115414f889f050a0aa40748506855322d48a388bd05ba103c22c861d090e0dc420485dd0566220427782fb22b61aaa14fc1270c6e096c0ab82450182007c20784590c3a451c24386b906e20a7a12dc2a90182007c12d88750e661cc417f425b80ba096c00f42a9803e293400f91470182017400f812704b60aa44f38a050c6e27ec0a8902d0ca21a9478789c48553170c15442ff84ee1b3212dc4590c3a096a083c2970ed1030600f8a4d024e041c00f85c900ba174c2078459074a11b430e914705aa00cc2f886f10e6a088405080a70e7e21b406084650d3508862e48c2917f217bc61c81df0e963012093c01f0217103c32741079d0e0172032c2891c39012e14685c91d06012c2f48e190c660b6202ec245003e04bc7a4840f08b218742438371228e18ac76482d707720ea41fb805d085a1154253840d05fe054476f87470e9222d445e831b01d63be47858a630c9a1944329812707a60f6c083810b00ca20fc33e86e50d62119c49885b10b8213f4291840b0ae608842d584b909da0bdc00080831bcd0bfe207801f0c3a1164764889305fe21e2253c84b1dbe21021fbc01f025e3d2420784590c3a18ac76482d707720ea402e825507ee400c31b8edf153203ac034864687ef400c31b8edf1215017608f9147081e187431584591d92174c1d2846d02b21724530828f07aa110429185f10de202542728097064a127c28086b3045201741fb442d91723b7c44a4305860a13221d4c40f08b205fc05685cb07510efe24a90248747033436a430380520c0a1a8c2af0a3504162e68104805f0ccc017431788a2133a180c4130c890b962168350855700dc15542d9a2e23d8a165c3771e6d09e625c8278845f132c253409188ae0d6a023c849017e20f200fd0e90122011c00f8185045e1194439422f8122011c00f8185045e119478289e4845f011c2328091048a0b2c2b98e1f01d208ba165c01f048a0b2c70f805f81d204c4099805e8597024400f8185048a011c7df82cb13f210241de42cd91121c2a165c091003e06143d482cb048f11648c4828d0de611b421c82470b320b9470c4091808e115c122857d1e1a1bf202fcba71b32017c2428d90808f182400f8185008e2844464824501222af413d914b22c215cc344868b1c3e38245cc80e9026204cc6b3816101a22e7a048c0470c12232404882cb1c3d0246023860911920244165c0e9048a08be153868b173211fa048c01f008e182408b88c9051a091441b86f308b2177421c82b30b9e15b42b48511047a06dc70c82cd23120a9c2d68afd0d2211541c086b4808f0914117801f030a1824023889f0a6221d2023c22f0c12011c2988091144d0a6e2b68438812315f4153868b0d1a0e8c25e86e50c6e03a407f8090808f007c0c2822f0c12279c2dc804713ad08be122822e848f1bcc22c85dd1c3e10e416386110ada14420aec28d074a177470f815d05963efc3088676845f1824153868b045e16b41d1865b111d08be3458b99051a115c00f81850de6182420783a50c8a091c0a5822f02ca03a470f8535224a19dc0ae42478d1a1b9434589c50afa03fc25e905b13f5024629a8aa0810b37e418b851e808f0a9c0508090803f182400f804705b209141df82470f463d9c04242478c12011c00f82d9048a0efc12385951ece227455383010cd20a6c05191c9050615cc3ca8925155d091e304801f008e0b6412388c8877f3d6c49e42d983260b641768287121609140a788f685db165422b8e2c85b3244c2d6884b014615f432f4047808e061a042ca1122e616b2023c459010a15cc023829314b6103c22c904505023922042c609003e021416c840d048a0bb41decf1d1fb50bb646485ad01d60c047bd80a320e10b661498795010a007c22c840f1252212449780a306ee) (ReplayFast.packedGroup 6 0x3ac25e87010c863dea04ed03715b901d670180fe80bb0e440ad90f88097000409440478826045c21c8e830b3215b411b401f852e044c215805c80030004025918d003e167402385c30002012c084814b04a2465c43b401f803e000402581090296094443b8289150e0f2c46340478096007c000812302da062c05f814b01e2011c22586e10db601d45cc8a391dde18f203ac04b003e0004091816d031644f202fc0430695012e3de860900ea012c000801f00bd012e02382770002048c00f835d086610fc000840d04a2012c09385730bf2156c2fe40758002048c00f81bb003e274c00080eb04a20a9c3458b9902c20284438405f941e3d9c4f1404b800210341ed8624808f000400f8609008e3d9c0c98b1e808f007c0008123008e2ae458f90eb03762832023c193000100ae30b8a4880031ef4025805f008e091403a82890296165400f8e3f05420a948c18af7083a16f42dd86890d160f34086810f01d215cc30390e71732209426b8167096a00ac0418ecb0df6207c410800080eb0a24772814b003e20b441786fb22fe17dc57b8b19079a03a42b98413013a3a14584404b803e01d44e1824f00be16547b48a0701b2118402381170f4e1e940c6813f1dbe0a9c4f1868b0d1a2e64372841113ee1d84438846108261e9c3d289ff0146058407490af0162012c5f740d98b2a007c438824f01b1017e304805f003e231a02fc05f00ea007c0c680470222182405f801f224e2c7c55d86fb1636104c00f86fb16361184122814b10ee0a848a583cd07b21a24345868d0ae638245cc86a50d3a3a0c0ba902d056603a431b8161185a034c06882fd15f5044600f80750c12283a02fc075003e0634023811502223bbc122814b054e1a2c5cc902d0c6e045c00f86fb1636118409f88351066031c3b08a87162e017c57d4111803e01d40c68111022b3bbc50780bf163d044650d8a0e81b3007c506857d024e0a9c204868b003e28342be84571bde3c64503801f141a27dc25e862301d214d44ff40758f7a045402382450b2a3b7c14b8113003e01d43e98a250faa3da412d8765156501d62ca82a9052e007c0ac84771f72053c05b85c91e4e01d443f8a3d1ed20a9c51f868f0dae18ec78b8a3680eb172423b80330226007c153868d0dca01d47b48411114e22cc3b384612312164203ac2a70d1e18ec345867b0cf22e640ac82970b923c9c7dc80c3016e11dc01981131d1e02840b080d901ba03a4030806b06e2044403a8139028602840ac82970b923c9c019801f1ed2068c5878af303ca079c78b81cd0a1e014c13a82e5217e0b14101831e8287056414b85c91e4e11dc019811308e60e9435682fb07aa11842b984e5034607fc10e4075854e1a2c5cc80a102c203a4347863b0226007c0a1807508263da457942a9848a007c76f82a914a1096e00f8f691566226c153868b0d1a1a3c5cc86e50c76104454e8535154a40b40a48183016e033412d42a98126053e7dc80b708ee0aa4153801f229e1a2c346814f1c721b9419383c31fb60ffc29742a982263a3c0ac8297055212ac0cd8f270c2a10c421c42a99f7202dc23b86d7054e053e00f848d0d161a3c5cc8e390c76053c1548e2111890aa600f848d1c422c5478b8b08829f123421385b302ce178c4624115808e0aa408a8609137a220437086e30c7e1a4c36d8b990896044c3688a3905460df41c282a702920a0c11f8183016e03340a1841915e1045615480470c12007c0a788c680eb044c08a8df500c201d43ad80d8829f028400f88351066473458d8413029e118437882cb04ee0b345fa81a314890b3623986e7053e05fc3cb42cb803e20d4419811302b211dc7dc86d70ece2c5c05b86370b6e0b2c8c482dd15f5053e00f80a1239a2c6c1228833163e053c16686d70c6d0aa63de82a885ff0d4479642fb88ee00cc7dc841308c2150c74142a98c120aa2166c01f15762c7c22b8e8b0e361a4c33342a9803e2a1a0a1c0a10286058214fc0b108be419214cc5ef0be63a9a12dc89b155a3c5c552411d88be3a1473290470b321e72023c0470f7a096c00f8901108e23ac050814b051238f4151841d0239096e00f825b08961b845ea86db17320a6447b8841076a28e214cc01f0375096e00f81911e0a39144874047803e064414c82a908961b8436d8b99059a096c4258eeb008d096e14f8eeb04b623943b188e2859b0aa437086db1732112c14c801f03220b34777890506b623ba166c84b1436011a154c299003e24ec475859d1d5a096a14cc01f03220a6422586e10db62e64154842910950aa600f81911c8a153c14fc9050ec6244a14cc54f1275096e00f816d031602fc49c893d0dc23bbc8a482990b3a24442d8846a831318741c9832a81831874060411da21e1a22083c3ff0af60622065c23f0465017e1bd8634803f007c08386fb004a105c453805f08ba1874526864f090e014c1c98157102a204c5778e6308120274589405f803e041c37d88a7048a017c2ca8ee5051238fc20e80ca80bf1b1400f858d020e1bec0128245163a02fc2be825b00be047212dc01f020e1bec2be8a41059a03fa08ec57d08ae041c37d814b048a21f4344868b0d1a38245cc8e390dca40b40b385d71cb618dc04d850f1fae116c08e9140829b0914093c2cd0b51041e083801f04b6049c45383ff0b0241bc4334127829a)) (q (ReplayFast.packedGroup 6 0x1874060410d99f2146465540c78096007c091809d018e03ac649810d00020442086c5cb01fa1c343c38d4f1ed630a4081c1e30aba36ca063c04b003e0274063861e818300044548191014231bc0608be0818f048c06380fd01d6000408140c7821a03ac09180c70b963dac3c3840f08b203ac09180011ec222ac206824b01422fd40b086510dca3f6c2b9820f208a3022063c787081e11642368e1f0ae215ac832855b018d040e2c68620818f31fc64781e317a503062e58f6a813b007c025809d04ee048c00081bb13de138c05088a8813b027412580c1050203ac091811502760a0c0a18187050209dc20782d702d6055c2f48e852336046a060c28104ee092c091814302b217241478f27023e11743e2846d01d6048c1d2840f07aa1cac06085730b0e13940ff821f0cfe19ec281810e8183103c0ac828f1e4e1f14822811b04ea421404b409d850209dc00088ad049600043fa87f308ba11b407581230142138c0b091cd13e61944570828f02b2047c3728e95074a103c1ea8f7b024a15cc034904515921c4c2724045a062384c02281468123104c0d584910389011e2cf8352803f012c0238001003e2b3c053891b016202440c68be117de09dc14085ed0bd617a409781ab038a473456e40918096007c023800101222b740008acf014e4732048c091008e000448d801f0096104c378809d0162000456780a704ee05745fa409d8002011c025891b003e024420986f10b9211cc0ac872b08c20e940588001159e029c3f5828f05f611dc04b82210bd209c2048c04b003e02c4023800111522b3c053815b15c60a042d985131852409c61187190ab2192460f810307022b5c5928ac4803f011c000801f13de052c04e80470002012c0ad891b003e27bc06088a9082602443788595018e2a4c7cb84c31f422b5a063c413000222a405084630b9205942e483010826000445480a108c61fb43f58527018e2b5c05e815f17c22d2414f415f8bd2057a0b2cb5120ca2fba0afc5c9074a3b2c09790731f6a2cca060c01f008e063200fc0470096007c0008add0d6e22a200fc0470002246c06080010fda1fac00f40c18096011c000891b0826024437884630182057c00088a901421fb43f5825a82bf000445480a108e6172414f8bf902bb068c51840c1800222a4050841308e6118c7b68527158a0304137815d23524772060c0010fd609dc2f482fa8123011c048818d227902460ad804700022b8c025809115ba03cc0af87190caa05cc4544091808e000448d804b02b60244060415d8aca307a060c001115202841808413022611cc1408ae318520a7c7da843f03060a0c17640918c3e011e0ad804b02d2011c04880c082af103c75a82a501621e1c13b85e90bd604be5eb8bed0d42083c12f8bdc818305b406081890df60004453805302ae2b52060c61d0f0e02c41528c2903ca09da048c16d0182011a047c0e520c1011e1408001011e011c871858d0551011e140808f01620a940ae84590f0e43a40238bf50002068c26f8a32811f052c000808f21c6163427b82810002028461386e720c2324404880f315bd02467dd8090811f02ec1cc815d082e3f2c315845b050211b41d287870602011c097829f1f6a02ac045808f22ee005c70f8703185a15441b5860b0ade444c2ba82690b3e08ea097c0a1050200045958bf5025e068c519412f829611a422b85b30122193432b86cf0e36176a023c14b000222ac0978047112105760a580010eae1d5448e85950afa115c2d98e2b0786241c38c86550d8e3c6448c840f02ca43c4074815d122d05a60ad804b02d2105c123829b05823982152c00105490b06000818510d21adc4f6429b848e000414090e30b1a0a6c67e42a9800202c461382a58142029c451429b800206144f890c313d9091e8748001030a21a405082470c3a030482b8001082e1bc443480a108da09dc2e4829f03c909be37886e7053e17142e485df040a182a123c00108b20a044f884570b660bb42be865f0bb20a0c4ec87190caa05840b380e90292073421c8e1f0ad609ba0b4c00111ce05a448c84d91e321b2432b800102c20284421416982d2103c378845d00021d543ab884301421874123825b84ee0b3461442478002210c050840f08da172414f864f03cb103c2e48e07074a11742368a4d228e088420541698002247422b85b305da15f42ec82830e3219543638f1912321164000891d08ae0a0442180a114721d8c0b08149120e03a470f8fdf0ae1056e025816902b607920f3c3010ebd056e000891f082e079c00088ad02da18740ad832a83cf00040a588ad206e2b8422c80a1082e1fd43f9846d15ce0a0422b857d0122195c38d85d90bae1c1c2d8850f15a60a7c18083992352307c3ac8adb06f62b220b4c04b02d207960008ae482d3000448f800113e600047438a9702a206143fa87f30b462b4c0b4801f15c104ee084814b0dea04ec20e888a839b104c14d8e8282bb14d4160815c808f073445083a5082e11b408b8a5708b2011c09984390956091a0e6c04708121e0a023c45705da15f414183c3008e1c640748e56832710248b2415b800218ac1c985ad02ae2b6a097d01f238504560918001022a04bc4f6414f829e21ec03688a0829f01a40338a288287009408ac5950cd904465718f6115c9043e3808f7a821b000457380d98afa) (ReplayFast.packedGroup 6 0xe3c06083770b02370a060c00101da2a7c4a540978002105c4d28053085215ec08383b5219e03a411f80c11291018e13b806308ea025c00f88d2812f018c0078475012e10b404e8992812f018c00783a908da11d404e877b0ef226244c8845d0b92175409480b107b20294598870d02d6103c70386f1030e2fe40ac8a61023e0a3c1ea872b012e1394602904503be08bc61c406380c6000400783a901c2174c38a82dd081a058431b89af07261754176416180020a6c0b042ed8e1a26d216ec00107fa098c46c41af88560a9a0b0c94904c6267a070c0630002003c1d4824502c2038447089af054e451c228868c82c326b446f89a50726175438689b281c30914000800f07520a0405885f1054e1a3437281af133e451c461805280c7003c1d481610502174c2f88245054e1a3c31d8063000218dc47080a501c1018e12284090b920bbc2ca83bd00c615cc2078e070815018e000806311ae236c1228f0080c70944153868d0d1e115431d8a61016e018a14dc453086d0586000800f075205842e985f101623d644ca8245035f029412a8c1882c3003c1d481611d920e6c22c81af06ee06bc00080b1186a12e405288cf12ea1af407841af8002269446b89a70d7a014a0b0c001132a23544ce899b08a604962068436801f0ea400784170c5503be12282890906230a076c9ad00022b62062c9f10002254205dc0251365013e2c68dc2801f0a0422d83a90c9e149c1cc900d07c61684007833d235237f402180c50155003e1d4900d05020e642d0864f081e0f9422d8a5d001e0f6402780bb01da189c48340ed8a4e03b407786c90cae3d0c0b0815101362a2c547834f0566224416e806906f613ea077c527062e125c159842481770f642938f7f0b9204a407e8e910ae602ec35b8842817703b424b86c90c52195c0b080a1090e22b42408595024a1a040d782f903c63262027c98711a621544c5837b049603f426c82551911003e00083a9201a0a041cc85a10c9e0f9452e800f009e234441d88d511b20dec05d8e6f11c102ee14382971b75013e1d48281001e40341cc85a104a2013c7a48456809f0ea4140900d0732168432783e51cde09441d4800f0002193c2078a5d017603bc76f804f12fd03be03480010c9e103c1cc83a914ba26bc1bd80fd22f201fc5b8404f94ba094405d8399054e01a412880010a4e1a243468e4d0dca3a54762812507b6396c8728573075e13ac760804f0ace16c41bd852d0c0626ba05dc00108c9003e000900d07321684327840f07f20f9c1f283df0176149c52e90bf1efe17241908e910ae6003c07788e10b2a0532077c0fd0002094414d8863090e229c2ca80ef193a0edc17a8b748537094407e8001077a26748bc89af05360dec5b8400f825a003a01ec475003d003e176803d00f2003c2c84429889e10a2215c42b0d1504ae206825117021fe438c83db025512f623a861b003d05a6000818502d2250a25cc0530ce225ba25ac0010f0112ce3f080010efd129e4f6800112991246448800110a512364348001109912264f48001128d121e450800110ad1206125884288ff12045f4412f825e2b9a145c28b10d104be09789f088d73ec4530852d1d7504ee144813a88cf099c3a244559d2a1b94128800108a21154461894c88cb267476f897888a33a54372800108a226d222bc00110c63b7c4294455800243ac8bc91aa88a316040778d14885b165400f88d3085a2622145c28b112110fe2298439881210de2d9859521de3af2216c57d07f6114c50b442b9c72454a214c45300a510060008ee510990fde1fb8b6087fb000446f871511950fde39e8b9687b300944c643b987720db21e9cb7f16ee078c5ad43cd96ba2da40ef8b5e8797262c42a837713110f0e02a8b7e87730dac1f1842f09110ed6227857b07fe1a9a02bc04d00ad0ea630e8280872304242038efc87172e245b7820d17350da61bb838315ad0d4e1a9878886c7000443d435b80b20c321a9c0010fd50d2e15782b106d1025e1b1809686672f4c60e83af184d0c7e0f18c28801b000c00680aa85fb02347f942fb9ae641fc60f42f383d6366a176c4310bfd0b962188f8a85af10cc7d442cd831a0452165c18d09a90b261648da305f22eaa164c2f305ea2eba109c2131a6e082463f4213840e084c641423b847636aa0dfc1bf0b050b0662d8bc903c6313215ecd451b3a078c60d41bf837e07040e38b88837f35245d781bf1ac50aa66d58d4703c6307a11dcd7303be351a041c08301a208ea14dc8e100d226720a1c143132109e66558c4519ee09e466040cf87160f8c83c405b819e016c70a426f89f2141202dc05b019d06ce26d8533036509a60df82c884b70bcc15e86e92135091e09b81908153020c06982f3065e12dc054423b89660ccc6bd4221909e23340348958843f100427841e5886610c414e8f930c1d06ee1bb81771c7505a6782895282cb210c48a806b11e5057e8cf896082bb467c4d2415b934e0ad44ce41578cba25dc1458992828f215405e898a828715ec4c6413b850e219a08dc11b15a60a14554412f85160a2454a411b85120a2c546410f80aa3462081d041069e0d2c21b90728183044c4e4401f821e027400f804b024603ac64980fd0b963dac0608c290e1a1e1c0818d4e822b015467c41118a123002087c01f01d6031c04e81230096)))) (q (q (ReplayFast.packedGroup 6 0x3fe45704035804a036c01a80dd01b61b8436c883f000204747fc815315aa0e0c18d846a81b7028400087f301b5037602e8001152a04f454840a1804a044c239844b02a2056406e841901e605140d885c9043211843959189063202848e0838301461b6c357833705660f0407a85908143054406e80f3028a06c400080251eda112c7dc8b25025202dc56580a102810516079802501ba054430080010e72036c230918904321d9c39c83ea81e70474012815101e6054c7dc80b7028903ce08e8dcd0db62e64000812901e605ca0a4c28f22e103760a8802508ee05dc0a88025089600040a4847d0dc618fc7dc8129016e028406e41b182a2180406d8293050245c20bbc151004a11dc0a881770b92056401284730896000408e872b0632228445290810db220fc0b1d1b91f71054602e802508e6112c00087c7057e16540a8905f0db606c47fc8a9100e62a341c180a302c615cc80b8249144506c602e80010896417c36e86e50b2a2a2c2088a2282c7104c765869d01d20acc0b1411d914e2e7471740db80ba009423980010362036c54b8ae702b215fc36d8b9905160e942098efb1dce027c2d8828f01d204742d6428b8002036c57390c315c1036e0d88025022611cc000828b08260afc0ac8fb908ee02dc01985431dfe2b64370837d0db21b6c371883f0d5e18fc18b8ac70a6a2b440518e411f8e036c16d82b300c2386c189849307890c5e1d28373210e2b4418c845f208e173c22042bf80ba000477f8a948517000477f8ff915bd06c600088ad02ef000477f88aa82a30174248409f88960afa02ec151089600040d8817700ba1ce437083410db6027c3f0405d82ee06c4239802500e6017418b86e10dba1b9436d8b99080a05442258a1f068200042d68e7b01d23b2c1458a2a862f05440008341070d01760008473004a06c40bb807311461cec1d284050832095c0898a57205222ac3898a1f00ba22b445290fd0dba1d943728ecb10f60a2e2b990f680e7106416a839708be0b0c6168073069a45dc14f41b1800206c422586e10db62e643b181288363000424386e120521b7445586e5143e22b42ca841110f505de37086db1bde054478c8664829346cc8db409f9732453429a4025804a11d400081910896027c7228b47029205dc1d984030db622445cc857882ef000448390290c2e2472012c475032200040bb8e450516047c075844b0766100c36e88910dca3a5412587851ef61964012857300d21184545829703610a2e23a855482ef000423a81911c8a241c0bb81288183104c060413b82760a2a039c2b100e50b563ae82d485a30b44725405781aa015a17ac0010cb906262c3818885db003c71a42dd895a0d42039c30100e50b56180876085a31d7429e40c9819a00cc06442cf8ba23f6214ec52708c63ca41c6833d1ee223e2117c31d071237940f2cf7311f1062616786ea82ef112c0bb8842828f0a240a34177880a3ef43b141698f1600043f6416192a600044f9415b980a078c69a414d93de00044a741478d12142c7048e4d083e1074856412795ce00044dd4105819a216a06fc19f033a04143e340b386b202fa052c0551a39025e14e8549019a184a038c54900e1019e14e81e501be122a007c6c5001d013e027822100d62352031cbb505a636e2027c12300ce0882007c03d009e003c1d4806310b22134431885505121654200824510c21174195837101de115c71f82a1114e1724213841d08461a2c57b86af0ae642dc19a85f480c7013c007885910c62154031827b10c2114c86a84370506103478f883a80c7215412288630b2a003c42c83a91b1a20ec206901d114e115c1d4840f0b92381c0078a4d081615cc093404f809e018c23a801f1325018e0278063012e029405940c182623382052c475003e0ea400789890252029420b8eb50d2a1a641b88a4d228e261c4c5814701823a72059c097009e11d400f898d0b0226340078989075204a405880a5187629341688986812f013c1d48063001e025c386816b08ea007c4c489910d2a114c2be86fd0e2220fc1cd89871d3a0e4c4c54097809e11d404e8991131a0ed41248956809f0ea40318001009e1c340b58371030a025c4a982810166055c00085290d1205dc8a389ae81670ea4000800f0c6e116420b846d0b921cb44ba86f1014a02ca060d1c50d7502ce0008bf90346258a04bc0630752013c0b581850e1a0dc41408097016605a40c482890002091478282a10e3a25f2059c5d3075205ac0c28459074a105c007846d0b920b5439686f10be215cc2f780b3014a2fe461c81df180a09948a38466816700048b58948812f0ea4059404f8002018c1d4800f009e025c31b89b5133a056c0608d8d07020ffc4ba80a50b023b840c489ae8183003c31b8001133a0e044da844d02b626ec2bd85a509de258a04bc00100c6105c1d480971b1a1a64060814d1e0a25fa0a6c0630752105c75a80ef02d10306000800f0752172405880c1094e12e47d640c188ba1654060855d0be903061ff85730299025e13d800f00c6025c0278e87018200044d9843f132d03060078097089a0304083c3ff086d030607780c4809f293406083a91d920e6c21790d7075200044da89bb0af6003c31b89af06ee013a060ca4d04f6000403180c113663a1c070cee5094d030600780630752025c1cd848f0b1a) (q (ReplayFast.packedGroup 6 0x25c2318527045d025e2a0861e80bb04a403380e7128201744ba91170a56121404b405d814e2594143805d0be1029e0738941210a019a02eced100b9019e08c85f10252019c4a080a712ea1c5420b817d014e25d4094885100ce25044b681190be225ac1e7813e814f04a40338941014e0462033c12b12ea04640338185119e04a42f886bd00b904ae08c8067030a233c0948851025625a430d84ba825701742f88069025604fe783896480cf04644b6885100ce09f409485f10c3625d402e813f12d63f2c2d183e7119e3a3c034812b12c9019e4b6811904fa04a42f8806702d625d404a900d12d604fe2ca857b21a20d148098964823304a4428897112da0df484986d91c9a18244ba8119218a259208cc96d0c1225d44288971023225041be90930dba1b947228595048a3b5406480948233441c860901b0a5a25d41428fb112c9040e0c881808193012c4b881030252064408c812912d6111c2028771019203c40fd843712e903263b38a6100060322081c04b12e204a40c8810302332594782902912ea3bac078410386021dc4530876701910176094809500ba000442840f7a27e445439185731d2a157c70f405d81ee05cc02e84590226061409f8103025200043b8811882070174094818504fa10242f880010b4625d414d896a80bb11642f8805d025200044678969081a040c4b58453226210dc0a241038252000402e8177119e09444b4840f08b211b41d28395058630b429a8103023e132c52b817f226205120bfc0010ee61dc40078edf12ca0564723417780ba061c13e405d82520004467806900ba0bbc207800f0c3605f41828bb280bb051407b805d02e704a4000894080bb05cc20485f1025200041288edf12ca098c4b6837b14c2017421b80b70dfe106c3024173825200044674145825200044ba40f782520004073c0a701ce3c1c4ba40e78be200044b282851d01029e77285f081331a24348883f1cfa425a04ac129000225ba049ceeb0b3a045c0cf8199230a0a44892827b0123182c8074089959e00044d1407b8fe61fac3bc87c7004a2c843cc405b804a1de200ac05b002a0b8c25084a3093e12948dd859f092a022403d8553110902262cf854b110901ee2e3856680b7128400a82e30946127c25291bb0b3e1544442401580b601ec230809108260e9408b87430942127c00180892226081476583c1002a15cc7db86e703b63004018809312d225b403a88508113129425084950b8e06e402d859f0946000c23085c90ece0a3416c82eb09d215842ab85fa80b701ec20983a5022e1d0c2518089094a128424a85c70372003c2cf8277031a1724146826104be07f402d83ed09d215845a8405b874a1cac04a805a8113000c08b82770b921d9c2c8407b822e167c7218297051a01ec2ae855b04ee029c67f407b851a09dc04481eb052e129425084950b8e045c2cf80f7045611840488003082602642fd843505d601ec058810b031a32e468f8cc51a3a2e0c26a84bf04d1026625284a1092a171c209861d0ac213a41f680990bbe0a7a04cc46101220634807408983ee07ac1468297094a128424a85c701ee08ac230809108260e9408b87430b3e000c2e98277180217c401880990aca158427482eb00f61e7c0448443031a19ca04cc59f094a128c0018117082611842fd86cb087610d40738099177d03de2cf811701ed0446000893e81ef06e411c40a78b4218740c6400382e603dc0c4846123120e9408b8413028a05dc26e8ecb0ae608fc829817f0e1e0c0400185e70c3a185c0d887530aca0444053800112c6257c20283bc814f255c5188a2b1452029c1bf8c1e8223044400081a31712351c00282f9157d04460d18b891a8e001417c8994800b2fd46a583311a8d000e0b984610826414c0bf80050ba6000c2f8870d037a157408885fa837b11842e4855d0bf5000e07b8ecb02e611842099053000e000c13f8d80836304a4049803112e225ac4ba81b112d1000e07b8461022e05140b9841302ee414c09f80091b02088c0018159031906c6223837f171505ce07b8461022e051413b8177001205ca0bbc461022e423c09f417388c2104c1e082ad1d9617bc356828d07aa172408b8003087a099413083d12121000e230918906020014001841307820ab435683d50b92045c1d2872b02e612bc136832304523f3a0b9c49f0e860c920b1c20f19510516209814482bf07bc0f6836e82a736cc18f8d4e82a332e468e81e317dd051607b91568283045c38f82328243112c29f410b82160bb208ece950dca3cba07acd5f172a072469640e781ea039a079c1bd171d0376012801e81b711d406340a19ad2071c6e0409f82be258a02ec59507f500d665382091951009601280dd08ee037422580f3014201741be847d0db220fc235805d01ba00d40508295024205641d284730002108c18c831b0882117c77d8ad080bb037423a80f301421c8401a829500ba000406f802508260e942398ad9013e2b2c7d88c8700e60d92050c0f301ba056401280350826028423980010fe6036c56d86e108c21724395837d0db21b6c18c883f0d5e058c564807315a6028c7e382b3078203a433040f381ba009401a8413074a028423a8001115a0a5439088ab114a02dc2bf8efb0db2108c41f8fb106c2321a06ec05d000202843048a96806b00d450f80a10002) (ReplayFast.packedGroup 6 0x2c4ce90ab10c5029e50e8dcc80e301c4775827a80e30524000830f130900ae01580a7016600040848071028d042600080b302e2236a059c001001e23744d88243043e3a5434682a105120422053c02b01660a2405381098002003c77789b8816700ac05380b3001e029c00088dc81673a04000800f136e286c87589b8814f02cc053815b0486462c0008de2814f056c121918b02120004053886309c20a9c4ce86911eda39f482189a6814f05141418009014d056e0008147861e238450d80b30002237a015c02b05ea051a0a4c001001e2602015c02b0506051e000800f13020514468402b8b3a00ac13d4145880e04241219006827f286c13b412b8002003c4dc412998aa03446064119801e0d7207dca930002260207cc28714c2260207ac4b704b503ce08f8a56807f3dac01f86d308be371a070c61b131a26d407089b281e32dac6178bfd065a30da03cc1ab20c6069c03c40e790fe0094427402381a2008a005c00b03cd037e005826c810b002c04240c98016164205cc00b0d5102b600583e0814f002c2a340a38016391a04bc00b0dd9025600585208127002c2574091856e46d40ef815a80f7467c4cd407985ca436a033c0c50a26016e4f58001129100d602d80fb0069016e6358c6d040e3192025c55b1a8500ce07a8253038603ca00ec01d006635f41088d968067007410b82091b05007664f8c850416322a00bc0551a19002600b8009003a1d541258779004a40ec3cc401d802e002402d80170f3200743f780090ef23fe437087e70db62e640258573012600ca025d1591d9500ce00b800908ea1fcc03d87790dc21b7437284051fb608fc146819a803b005c00480931dfe1fca00cc449080a10da00bc017000200243048eff0f21005e00e80010012012c019801900ce005c29c876a80cf01e400087748033048c00c40338012012c0918033003311d4018806703160062019c07900120004048877500661daa048c079002e287c3ec4017833a067c00b407980023bac782879080e3373474b821e8097012c00080090ed6019e0008067143e1e42033c245000206740cf8f050eea17240ac827505063d4a025c0010012012c3ba80338002286c019404b9e0a00043a680930f2100ce1878790803b00043c6401b822e08f200cc19d00aa00642f785e9014900660cc819f003217ac68d8cb5041e337200cc199033e32e4671820f1a4100460e38b8480130d4c00784ab0332006c004849d033e006407c8d7f0b16004400080190e9a00cc7a48ddb0ed6448c3ba4019812600ca008c0330fd6024c3bc800f0332006c004819f0eaa03e40758d7f02aa15cc0c380df002218641ce87ee802f056413940118036002400b818501f2004200bc16b003900463bc800f033200240cf8011030a1ce43aa80eb002e29743ee80790031005e0048017096602b40518bd28067012c033803306a60004038876b012243ac3a6409180021dac0078199033e09147d98573012101c6000800f02922ca43ba401d801e066400d8009033e040400e8d7e806700cc033c7f300021e42019c3530066012e00f8778806706740cf800f050609ac00082870ee90076255849d0b1d0066034838a802710c4820400b82be012c00980c9001600643ae80ad006600748a3849b006206b413b8219031a1a82025c15f00e2002c00c80130eba02b424d81ad00b9004e00987f100021e3a009c04b02d21014009806700021ddc2be8bc080cf004c0258169080a025c03387e30ef6139c3e440138066442c02580330c3e004c23b804b012e002c00c8067015a06345f780950fc6028c3bd4095800202fc3b640138096187c04b80670066002c1588013014e064486b8079017211c2025c01d00660ac415786f300960e4c0d2911d019a061a033c067012a039c0b4801d0742029c2068033055e0d0c19f834b0a5a02dc078878f22be1b647268f5f0a921e4a078c001004a0e443cd40e7803a117c01982ad1bb9025600e8033055a0ac422f809481930074230803308de0ab400582b1074e17bc2f281c507ae0f1a038c54b0191012e00e914500650076033804b00660ac40b48071003a1fc43f487e30af6130486b87de803b000400e8071096a0b7402580330a8a0ac486b81190952126c2c480e701e2187a08cc00100961e3a078c16901e210141b3837108f21b6c71c9151023213047d887d082333ec43e540f1809611142248828803b012c005801d0032004c3c7857b0b5d039e0c68d20819315741b3404b8096000403381691ff21fa2025c0670192002c00e801900261e4c2d7878b080a373436e86e500961dea033c0330726019a064c5c319ca00ca05cc00122321df2053c75700021d3a04bc72f00021cea04ac38d069901c6019838d00cf15141b3405d980200c2025c5951dad00c6025805d12e2019c0188129031a032404a8445017242144ba8bd512c900c60188975012e01c4033403180ba25c4053894102520a240a38030814f165404b805d12e2101403387711c8a04a413b8965050e2f5475c844701e20b444b540978252025c02e897110a2029c4b58383080a416437186930c2e25d4727896501ce250414480319e7a00c2073c52500cd025e02e806701e2187c04b80bf1f122502053c05d12e2019c42880a712d20e141c680e7050233d2073c29d00cd029e02e8067234a))) (q (q (ReplayFast.packedGroup 6 0x11b412880f71dbe016c4bd80f302b2028c24c84f5058e01641aa40658c3a000401e89a500ca02fc02d807311ae094476f8e4512f501ce05f805b00022654204824520320a0c143866b12f50196000803d0c3a2694242806500d30614772894880cb000401e8995001e235c12880f71dbe016c4bd828f10b201a43ca899f060a0dec5d6403d807a048c03e403d80ca000401e86c5021601cc2d1848d10c23b94431407380ca000401e883a80cb00f4362810b08ea0192027c06b0002013a01ec03d0b4601f202ec55b00b900f601e831d08b60e647948545019e156c0f2403d807a1b1408580da807b01d44a28245007a01d44a284750d8a042c04f84171f961dac4a5846d02d60a9c253868d00e61a942448f0f0cc501d606380bd007a00c42be810b0ef20e64007846d00fa255c03d81a300ea35344c380730b19031e05e803d048a15f415386890d161a347048e390dca396c7e48fd6817b00f4362810b017a036c772898a817b1b144d7800115b500f608580ed0216031406380bd0d8a042c23680e1024e1b040c3803d00020a243c690e700e61bfc2f089b281c3266c0008ac6818f031c08580c4818f0dec36283990216003c05e803d000226ec84a828913060a346cd403d82162644362803c813f027c1fe40c193520dec4cb409f8e2a018a03ec09f006201f4085800f076209540608d39018e068c07488cd12c2255c08e8bb6818f003c10a85dd0b19030600780c1096213445dc91208183003c10a87a101fa0394825409f80fa042c1cc84bd04aa003c38680fd0b1a085203ec39900f706ac0d39063069d0166188830d00b241f2035c14f02c90196063885480c705c40b04005872615140f6836d06d60fcc21e800503d6060a002c07b000a0e4c2a281ed02fe18741b5842f1fd20ee46fd822700c60194214806b091210e40b0406b8a8a07b47f482271bf60e4c1dc836d06d610bc0bf861d000a01ec031806500c20c6416d800f00d63b942d6406b800201ac4ce899705124332035c00100d6218c4da838108120ad4351851480d70a24035838105e501ae07088a680cb07b46fd85451fd20014113839307720dac217817f0c3a01ec03182d30002003c4d2899b1f0a21841c08da080c70004060806500d6031403188de80d70194000806b11ae018c02d406b8002114c035807d00c6235203ec00100d61024031843711c101ee00283930a8a07b40bf861d07720dac18c842f06da0ba416d83e31fd237ec113807b1312264c4c38991013e2514070898d018201f2070c4090b2a16cc2348453073e145435f8e4d0d9e166c0b78ea4813f0e4c39b407b844e00f2032c001049e01ac03d88d511c2237c20484ef0b66019203dc00114fe26742d3868d049901ae000816d1195018e00090eb12c500161c9854503da0db4002823f07e20fcc86e4005872615140f6817f0c3a0dac21e8fe91bf6089c0028a5900c6027c0358a35146628ac03d89be813f122455f8ac900f62b1a035c06b0b5a064c568406b80d621a445688ab00f7052c2d990f10061018e42a8989130e01ac4ab4005872615140f6817f0c3a3fa46fd8227000200141d6807b05061e5403180e1006101ee04f818100f60574035c06b0e4d04a600080c519de26ea070c0010266038431b896322aa2672070c001051216cc0d7815c80c7000406289bb134a25847c2899b10c20a241c0806b00c5001600083930a8a07b40bf861d06d610f4217836d05ce0f8c7f48227001e067405880e105061e540948031000a031414489ba800b00040998289014618dc4b189b5009213340d180048267058402d85b3035d04a600082f5128605cc4a840e1872615140f6817f0c3a0dac21783b91bf6089c007818103d6297c3ca86f7030e03840998129174104ce09981cc8303121c427886310c2102427785b31c3905760ae85ac80f701ec4ce417f86da0dac1f18fea82fb00944ab408789fe021c0ea417782b209da0b9c173205205320b9cedf02c2174c12b827b0002089c30d894b19fe362c0c38417026e05f42468bb300b60ddc6d6839b091201ac49f416b876a05aa0b8c00112a205cc0b886bd094d05ce0008951003205320b8d0e902db048c0c3416b8d8a058209ec03f016103fe454802510a903660b5816d027a05c423784051dfe15fc2be80d915c2247c36e81170dca28d412480ff0b522b242c982e082e305ac0b680251dfe15fc77d816115b61b647cf88ac82db3bfc4c9416b8ba63bbc13d416980a6229c1c18377161d058e49f802b12ad057e676816319ad056e66d820f1a1d05260188055011a07bc0d381ed03d209dc14080b1015604b4132826704be118c021814902b6110419d81690346057c1068c6718f230f41378c7482d332dc6578c3f16ee0c0c658415f834601540f481ed1886337c65e84f90a0a336c2b291d682b72ce459a820d1681052659d8b37041a2d0a0a3c25f04ed05160a28d3303c6300a0a2c1df03c22fda077cd6d1b2607846084071a1ba1a82015c02b04ae09da015c00b0002003c4af80711dde01c414680010016003c015816d13720a2474080ef136e26c4018872503460634656410984ba08e2059c04b0d65002e03881cf016604240158001061e258c79a86911cfa002a084c001061e26ea059ceef00e1002e20280010012373423d89b5088e00541ea8637012a) (ReplayFast.packedGroup 6 0x1e7a01fc17d146100d60088003001e00c40bb827705021724149808103da09d4100811f019202dc017800b00f2006a003c0310006004400380b7005e002c007828100c6006e06e898f17462622003c17714b1000e008802f0016003c01880030a5a152c0f781f503f215442a985450a9a001c0d1801b006a034c1b48073035640c40d380f0806b354c050903103a5006e6308c4f18a607840d38bcc800f003c51889bf220e28b2001c02f0022003c0188003000e068c5188a35230e28ba003c0070036003c01880730ab600ae01580908037001c007818d00621574015856502a100568ef83851581000e0038011005e003c0188003002a006c0c68729199232a429381dd01622f7a00dc00f0c3e350c0d18a31146a3bfc5194015801e0a0413b818d03ae097c01a815f1ed617bc0514003802200bc0058009001e00c412a84130006006c1408277031a3b2c23080150b920ce409a80ad0bea159400e830b04be01a41e9808701ae056a00ec0550d422d3c14f401b84aa006c004800f00620a0413b818d002a17bc2c38585010a02c4350401b874a00240f581e9003a383c1dd801b050209dc1f785990b3e161c13280de803b0954209800905021ab400a85850126076413b400384aa000c1404007800e0074018803f0502069c831806300aa11fa00ec1a909321084818800f03d607a4870801b07ca09540c68f248017002c456401b80360952003c031035212640d3906320ea108481881ab138e003c00381e921c20074037818d008901be0c78ce919ce32fc0e88b7a805f04fc1404011805e004403a806f0062068c007807b010615442b28091831a021e3508bd7196a32dc65881ed03d230fc1848ca2810700c403780750022068c039407b8346156c039ccb9007f003c0c6402f802201d4018806f034600ae007828104ee063405885c91676149c01f81491969004603a802b00de090401881a3000200240078177050209dc2e48293010207b40f981f9019a030c13a8011045a02c43738fb50a4e01cc03c802f00aa064409c8301009a1594053879f058a0304453404d8346159c0268d571646071c5a940798a4e158474882550ada1314180858e80e7068c17885611a8500460188277001e0a4c04081ed00ea01bc12081a3016600c4007806f0346090403a8277052602040f681f3019a00441408177018601e41ae85c9168a04dc017855b0a4e14742f9832500e501e62ab80788023143c02a86b3032204dc00880798ac20242008c50f002100a60178011805205140f080111a4501d61408063035641d421086eb005601bc05388a700a6478479a406388c601e42b2807a8057003c015814d0106018c007807480c7018c09181770231018e043806f006205dc0d18001001e0a0413b88dd0ba617241498477010226ac05b81ed04ea07fc1208001001e3cd431c868b0d1a19ec372821d0436230c2b980e900c5021e0958083943e0a02037c001001e257c000800f00de02dc04180cd01ce256c1be809910f9020e015811080df0004007827705be058a026c00f01620a0413b818d067642fa017cd2b1aaa071c5c6402997ee2fc40e383cc800f1acc077800720620fda003c09b013a1acc01482f7013e001c0f0802f1ab61a7c3168421190207cc62880d1009a020c075806e800f2fec5ff9075084206a47098c1717a212640038211034207cc603869703ea2f1c102862f182a095c043409f8136074404ec6b3013a07840d58d6a813b1acc0d58c0e81371acc6b7903107ee026c83a8d96813706ac6c78573084206a47098c8b003a126400381a1040a1a5c12b86ef0c5e06546ae81f303ea315c0438d94812b35846d081d11b5101f61099120803320ec0008842801701f404e800b001e0644722848d0056210c7fb88548017027403e800b0032027c012844b0012003c246818d1156052c7fd8031114e005439283d50dc21b6c5cc84c702ce03a404d82a51d960254051c5e902a1027e03e800b01b1006642a800b80fa0004005801910c1002e03e809d04ae002c246800114c2041404e807d04ae002c2468a61016e0004004809f1e6a213a04fc0010d22026473e837506f2373442c848705aa229a04ec491013a003c78280fe813b04ec04e8f0510d102762df807d0056048442a407d801e180403ac09d10bd01ce5ab8b59088101a65f68bd7041e2f72032c0610662035c16488ae80c726644d88dd1136d016e0cf856d0125016602c805b006216cc12281ae80b71874122859500b60164000806513663c04461899b0dfe382472690c513063a1c06282891eaa2184213806302ea43d44d640658c3a091402d8601000201944d683930a8a06940c280c5051238ec87380b70f5e04a2032c61d0002016c430805900c63c144c140639d0e031412282890375016e02c861d0c02000401e800f08da016c032859521d6407403180bb074a116420788611e0a260c0ac8263052626b416783771c8a298424280c30c1a0c9422085cf1c924114879904f055200c2032c05908a6049402dc0590c3a000446f85b308a615f486a84371c42433c14383c90e22232c4688a61107e098c05b883b1f9a236202cc61d000200f402c8053134a10a4000810713490166032839b034a1874000803d134a016403488d680b3000401e861d134a12cc032839b034a103c22c83a5001e)) (q (ReplayFast.packedGroup 6 0x240d580031dde271c8188005031a002c11880630aca00da005c61f005500160049031138e001c0f481ed0356000c23a803d000a002c2b2801f005a01141e5400b8356369c6b28c5d176636c40118c288003001c0f681ef006200240d58003001a00f400580af002200042b08563001d00065308187007a00dc5be839b0001004600381970011003e4e38566801b001c0f481ed03de000c006818f19f2311467f8cc119f613e42b284db00a233d40da83570a65003608f801c800f001c2a8854d03ea00240d58003206200aa003c00f000e00ec018400b8356428401c4001809e01ac00c8487000201b411040078ac2159401880090356000c005800d059a0a4c003815907460204138804903e6004c0079075206210840168311006900362b08565006200240d5800308ea00f41af861b01620bec83a90310842007c18882c900360ccc4cb400b8aca00c400481ab00060034007834f05f6002c23a835f0c3618740088015002e007c4c881431312264c21490b8802f187430d800100b20a8c4a98637136a261409383290d15005630e861b002a000402c82f512a500560978015054a308c0338513023500560ab8944802315842b28031001206ac0018185052e00e43ca8311059201140088986801700c40018565001e0bec00481ab069e0b34005843d02f605e46b8836b0095002e018800903560d3c0018a59052e03346b880250002182401f828712f6002c07d400f801206640018031008202c43738ff3007a022c05c82cc801b000c08a803080170e0c44b4009801200bc010855b000600c42b085650476005c007800b022e009c05886e7001a0b2c3188297002a0bfa013c017022e0024010855b0062000c0178565001e002c0f981f1036e02c41658a59012e10cc21e805e80430084019855d0a96155c005800300520c9c1a38db103962ecc6a78db51b4e36b401380f48067002c1168017001e000c019813121920f72019c021002e00cc0058003042a01f42b680b109960d24293834710ca1622019c00b045a00842a5802f002e000c09a813702aa088c11281fc80430084017c0170246002c00181ed011a014c02380330ac2158c784802e805b36ac04a802c8067002c04680ab0086011c02981e9000600ac00b800b011a02ac02180b1008e014c0f481ed001e000c2b2804d08c600cc7dc818d19ea0b2413c404780a607a40f68017001e002c2ad8557016a3ee4058818d008d014e33a800a809b187c8a48eef0a11011e19383471a16345c5c1832d198900a6058800a802f000c00b800f04b2005c0078003023e0a5c081802902f233fa014c00f06b9005e007800b000600c42b2855b0ac2005c030819109aa07a41858043062201ac0278001037e213a00bc00f0016000c00681910f7e2df2007c0290017000c01880170aa215942ad805d055207ac0f682bd008e002c00781131f72060c2cb82d700970ae40128001007e03e41439168804b0f2c07f802506d20222023c0310006005c2ad805d03da0b042b282a90aa200f430e8005008a0f2c152804706ae3092023cacb116e2b62022c61b007a000402c803f935e218c1bb89a6802f005c2ae8557000600c469881ed03d236c46148d4f1b5a31746b280d303820d8c427403b80061d0201cc03b00fe01dc1cd841506b500de67b8be1188a33cc67a82a5015100d60b4801b0665005601b80430622005400081bf0592256200ac01501fd00ce058830b14be017a017cdb31b5a369c62e8307176500ae6d98db11b4e35940e88bb2805300f4058402180060eac018401d83d607b4081401b8036369c5d5855b0ac201946d2401b89a60cbc5d88b6f075e014a00bc00302a600c2008c001054a01ac5b1400f831a0432005c1910219001e1498f108007000c003803105020ec400582770b9240c411f8009022e0a3428b8047015a003c209801d03d21d42007c28d022e40c400783ef07ea00e409e81010d42080411a400f851a40c40388109046e023c155400b8022003c01482490005001e0018249000e000c11f8011005e002c007801b002e156c2ae83b1005228c43438e8d1451006e00181eb03d2006c1d8823f0196097c0a04017802200bc005800f0062005c0fc85530052008200bc02f0022002c0078a310062006c02a83c30df2043c27f80a50aca008400b81f306fa06cc661401b802200aa003c003002200bc00780310ac2155c2a68563000e006c0f680290149006e005801b005600840f58147019500ae0078029807e063200dc1e903e6006a010c01700aa0f0c06a8c468037003c13b803f04ae063400b805507861be40878057188d001e01889c70ac615342ab800f0346001c0f981f104ee02040154007938e000c11f85610065000e008800f0062000c2398177000e0a0413b85d30b920a4c04081ed03e607e40618275007e068c00d8d4116aa34bc02584ff0d6634fc7da812d057602c401082f11a760c9c28684630ac2038c2fa83ad098a0efc02d401b801e0044001803f006209dc14085c9052605dc04081ed04ea030c06681f903e602dc0038473005e002c0048f91048e064409c8045006a005401484f309ea080c042801a8053068c13b82810b920c5418883e9057600a42ad8298808b068c2ae85630aca01340144035800605dc13b8f91001e0a4c0408247002200fc0f98007006a) (ReplayFast.packedGroup 0 0x920c6002400382fd000e00240cb800703da00047dc81e90062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26708 : (runProg 6 (evenMask 217) (s26708,get4 s26708 0) p26708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h60 h64 h78 h87 h88 h90 h91 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26708 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z1292 91),Z5290,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2246 43),(R Z6962 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3211⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4798 u72 72) u84 84),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u90 90) u96 96),(R Z5497 u86 86),(R (R (R (R Z1571 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1571 u78 78) u86 86) u90 90) u96 96)⟩,⟨Z2479,Z7217,Z2479,Z2479⟩,Z3570⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4961 u86 86),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1862,Z5822,Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R Z7375 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3859⟩,⟨⟨Z775,(R Z5143 u78 78),Z775,Z775⟩,⟨Z2062,(R Z6777 u16 16),Z2062,Z2062⟩,⟨(R u60 (R u26 Z2962 26) 60),(R (R Z7704 u30 30) u64 64),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z35,Z4675,Z35,Z35⟩,⟨(R (R u26 Z1333 26) u30 30),(R (R Z5326 u84 84) u86 86),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u45 Z2307 45),(R Z7004 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3318⟩,⟨⟨Z261,(R (R Z4859 u72 72) u96 96),Z261,Z261⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5724,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7292 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3652⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z5023,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u109 Z1925 109),Z5953,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2768,(R (R Z7397 u16 16) u64 64),Z2768,Z2768⟩,Z3882⟩,⟨⟨Z883,(R Z5166 u78 78),Z883,Z883⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6840,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z3054 60),(R Z7776 u30 30),(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4740 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1424 26),(R Z5407 u84 84),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2328 109),(R Z7055 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3432⟩,⟨⟨(R Z323 u23 23),(R Z4892 u72 72),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1756,(R Z5754 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩,⟨⟨Z614,(R (R Z5058 u78 78) u86 86),Z614,Z614⟩,⟨Z1982,(R Z6250 u16 16),Z1982,Z1982⟩,⟨(R u120 Z2821 120),Z7450,(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R Z4020 u72 72)⟩,⟨⟨Z993,(R Z5202 u84 84),Z993,Z993⟩,⟨Z2203,Z6872,Z2203,Z2203⟩,⟨(R u45 Z3124 45),(R Z7836 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩,(R Z4348 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z4766 u72 72) u78 78),Z141,Z141⟩,⟨Z1498,(R (R Z5471 u86 86) u96 96),Z1498,Z1498⟩,⟨(R u109 Z2361 109),(R Z7169 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3465⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4920 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u107 Z1815 107),(R Z5778 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z7351 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5086 u78 78) u84 84),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2022,Z6721,Z2022,Z2022⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z7533 u30 30),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,Z4099⟩,⟨⟨Z1105,Z5262,Z1105,Z1105⟩,⟨(R u107 Z2227 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3188,(R Z4558 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4627,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1310 26),Z5301,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6983 u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z4807 u72 72) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1582,(R Z5508 u86 86),Z1582,Z1582⟩,⟨Z2483,Z7251,Z2483,Z2483⟩,Z3614⟩,⟨⟨(R u43 Z519 43),Z5003,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1873,Z5830,Z1873,Z1873⟩,⟨(R u113 Z2725 113),(R Z7381 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3863⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z5149 u78 78) u96 96),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z2076,(R Z6784 u30 30),Z2076,Z2076⟩,⟨(R Z2993 u124 124),(R Z7739 u30 30),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1390 91),(R (R Z5373 u84 84) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2312 45),(R (R Z7008 u30 30) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339⟩,⟨⟨Z269,(R (R Z4863 u72 72) u96 96),Z269,Z269⟩,⟨Z1678,Z5731,Z1678,Z1678⟩,⟨(R u113 Z2518 113),(R Z7297 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3658⟩,⟨⟨Z589,Z5034,Z589,Z589⟩,⟨Z1949,Z6008,Z1949,Z1949⟩,⟨Z2777,Z7405,Z2777,Z2777⟩,(R Z3934 u96 96)⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R Z5172 u78 78),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6847 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7782 u30 30),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4749 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u60 (R u26 Z1428 26) 60),(R (R Z5454 u86 86) u96 96),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u45 Z2332 45),(R Z7066 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3437⟩,⟨⟨(R u87 Z343 87),(R Z4903 u72 72),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1772,(R Z5760 u96 96),Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R Z7322 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3715⟩,⟨⟨Z618,(R Z5065 u78 78),Z618,Z618⟩,⟨Z1989,(R (R Z6260 u16 16) u30 30),Z1989,Z1989⟩,⟨(R u87 Z2833 87),(R Z7456 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4047 u72 72)⟩,⟨⟨Z1003,(R (R Z5212 u86 86) u96 96),Z1003,Z1003⟩,⟨(R u43 Z2212 43),(R Z6892 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3141 109),(R Z4516 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z4774 u72 72) u96 96),Z159,Z159⟩,⟨Z1505,(R Z5475 u86 86),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3496⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R u107 Z1828 107),Z5790,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7357 u16 16),Z2626,Z2626⟩,Z3794⟩,⟨⟨(R Z696 u30 30),(R (R Z5093 u78 78) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2044,Z6727,Z2044,Z2044⟩,⟨(R u113 Z2921 113),(R Z7556 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4120⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(R Z5268 u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u107 Z2232 107),(R Z6928 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3197,(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4648,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1317 26),Z5312,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2270 107),Z6996,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3261⟩,⟨⟨(R u65 Z231 65),(R (R Z4849 u72 72) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u91 Z1611 91),(R Z5711 u96 96),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2495 49),(R Z7263 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩,⟨⟨(R u107 Z542 107),Z5010,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1886,Z5841,Z1886,Z1886⟩,⟨Z2752,(R (R Z7387 u16 16) u64 64),Z2752,Z2752⟩,Z3873⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R Z5155 u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨(R u120 Z2081 120),(R Z6797 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R Z2998 u90 90) u124 124),Z7757,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1395 91),(R (R Z5377 u84 84) u96 96),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2316 109),Z7022,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3388⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4870 u72 72),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5737,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z7301 u16 16),Z2522,Z2522⟩,Z3675⟩,⟨⟨Z602,Z5041,Z602,Z602⟩,⟨Z1959,(R Z6098 u64 64),Z1959,Z1959⟩,⟨Z2804,(R Z7414 u30 30),Z2804,Z2804⟩,(R Z3982 u72 72)⟩,⟨⟨(R Z959 u23 23),(R Z5178 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2176,(R Z6854 u30 30),Z2176,Z2176⟩,⟨Z3105,(R (R Z7790 u30 30) u64 64),Z3105,Z3105⟩,(R (R Z4256 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4753 u72 72) u78 78) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u60 Z1432 60),(R Z5459 u86 86),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2336 45),Z7097,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3454⟩,⟨⟨Z354,(R Z4910 u78 78),Z354,Z354⟩,⟨Z1778,(R Z5766 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R Z7328 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨(R u45 Z628 45),(R Z5071 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1993,(R (R Z6292 u16 16) u64 64),Z1993,Z1993⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7474,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,Z4056⟩,⟨⟨(R Z1064 u23 23),(R Z5216 u86 86),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z2217 43),Z6907,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3151 109),Z4532⟩⟩,⟨⟨⟨Z164,(R Z4779 u72 72),Z164,Z164⟩,⟨Z1516,(R Z5481 u86 86),Z1516,Z1516⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7180 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3517⟩,⟨⟨(R u26 Z476 26),(R (R Z4937 u84 84) u86 86),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1847,Z5801,Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R (R Z7362 u16 16) u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3813⟩,⟨⟨(R Z746 u16 16),(R (R Z5097 u78 78) u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2049,Z6758,Z2049,Z2049⟩,⟨Z2942,(R Z7597 u30 30),Z2942,Z2942⟩,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R Z5275 u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u107 Z2238 107),Z6932,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3203,(R Z4584 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1327 26),(R (R Z5319 u84 84) u86 86),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2277 107),(R Z7000 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3293⟩,⟨⟨Z244,(R Z4853 u72 72),Z244,Z244⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5717,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2508 113),Z7279,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨(R u107 Z551 107),(R Z5015 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1890,Z5855,Z1890,Z1890⟩,⟨(R Z2757 u56 56),(R Z7392 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5160 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u120 Z2089 120),Z6812,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7768 u64 64),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩,(R Z4214 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4732,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1410 91),(R Z5395 u84 84),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2323 109),(R Z7033 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3394⟩,⟨⟨Z304,(R Z4882 u72 72),Z304,Z304⟩,⟨Z1744,Z5745,Z1744,Z1744⟩,⟨(R u49 Z2526 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩,⟨⟨Z610,Z5049,Z610,Z610⟩,⟨Z1967,(R Z6234 u16 16),Z1967,Z1967⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7444 u30 30),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,(R (R Z4010 u72 72) u96 96)⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z5186 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2196,Z6863,Z2196,Z2196⟩,⟨(R u45 Z3115 45),Z7797,(R u45 Z3115 45),(R u45 Z3115 45)⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4760 u72 72) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1477,(R (R Z5465 u86 86) u96 96),Z1477,Z1477⟩,⟨(R u109 Z2356 109),(R Z7136 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4914 u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1782,(R Z5772 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩,⟨⟨(R u109 Z660 109),(R (R Z5079 u78 78) u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2017,(R Z6348 u64 64),Z2017,Z2017⟩,⟨(R u120 Z2880 120),(R Z7485 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z4088⟩,⟨⟨(R u87 Z1083 87),(R Z5258 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z2223 43),(R Z6918 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3181 u30 30) u64 64),Z4550⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4788 u72 72) u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u96 96),(R Z5489 u86 86),(R (R (R Z1567 u86 86) u90 90) u96 96),(R (R (R Z1567 u86 86) u90 90) u96 96)⟩,⟨(R Z2457 u16 16),(R Z7185 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3528⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4956 u86 86) u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1856,Z5809,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3825⟩,⟨⟨Z752,(R Z5139 u78 78),Z752,Z752⟩,⟨Z2054,(R Z6766 u16 16),Z2054,Z2054⟩,⟨(R u26 Z2953 26),(R Z7629 u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z5283,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2242,(R Z6945 u64 64),Z2242,Z2242⟩,Z3207,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4624,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1293 91),Z5291,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2247 43),Z6966,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z4802 u72 72) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1572,(R Z5498 u86 86),Z1572,Z1572⟩,⟨Z2480,(R Z7239 u30 30),Z2480,Z2480⟩,Z3589⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4964 u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1866,Z5823,Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3860⟩,⟨⟨Z776,(R Z5146 u78 78),Z776,Z776⟩,⟨Z2064,(R (R Z6778 u16 16) u64 64),Z2064,Z2064⟩,⟨(R u26 Z2965 26),Z7728,(R u26 Z2965 26),(R u26 Z2965 26)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4676,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1387 91),(R (R Z5363 u84 84) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u45 Z2309 45),(R Z7005 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3322⟩,⟨⟨Z262,(R (R Z4860 u72 72) u96 96),Z262,Z262⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5726,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7293 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3653⟩,⟨⟨Z565,Z5027,Z565,Z565⟩,⟨(R u109 Z1930 109),Z5970,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2771 120),Z7398,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3883⟩,⟨⟨(R u26 Z894 26),(R Z5167 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6842,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z3067 60),(R Z7777 u30 30),(R u60 Z3067 60),(R u60 Z3067 60)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4741 u72 72) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1425 26),(R Z5410 u84 84),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2329,(R Z7057 u16 16),Z2329,Z2329⟩,Z3433⟩,⟨⟨(R u87 Z340 87),(R Z4893 u72 72),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1768,(R Z5755 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z7316 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩,⟨⟨Z615,(R Z5062 u78 78),Z615,Z615⟩,⟨Z1985,(R Z6252 u16 16),Z1985,Z1985⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7452 u64 64),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,(R Z4032 u72 72)⟩,⟨⟨Z997,(R Z5203 u84 84),Z997,Z997⟩,⟨Z2204,(R Z6873 u64 64),Z2204,Z2204⟩,⟨(R u109 Z3134 109),(R Z7842 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩,(R Z4362 u86 86)⟩⟩,⟨⟨⟨Z147,(R (R Z4767 u72 72) u78 78),Z147,Z147⟩,⟨Z1499,(R (R Z5472 u86 86) u96 96),Z1499,Z1499⟩,⟨(R u109 Z2363 109),(R Z7172 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3467⟩,⟨⟨(R u65 Z437 65),(R Z4922 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u107 Z1818 107),(R Z5781 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩,⟨⟨(R Z693 u16 16),(R (R Z5087 u78 78) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2026,(R Z6722 u30 30),Z2026,Z2026⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z7534 u30 30),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,Z4100⟩,⟨⟨Z1114,Z5263,Z1114,Z1114⟩,⟨(R u107 Z2228 107),(R Z6925 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3191,(R Z4560 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4628,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1311 26),Z5302,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2251 43),(R Z6992 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3241⟩,⟨⟨(R u65 Z225 65),(R (R Z4808 u72 72) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1588,(R Z5708 u96 96),Z1588,Z1588⟩,⟨Z2484,Z7253,Z2484,Z2484⟩,Z3615⟩,⟨⟨(R u43 Z521 43),Z5004,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1877,Z5831,Z1877,Z1877⟩,⟨(R u113 Z2726 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3864⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5150 u78 78) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2077,Z6787,Z2077,Z2077⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z7740 u30 30) u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1391 91),(R (R Z5374 u84 84) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2313 109),(R Z7015 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4866 u72 72) u96 96),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5732,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3660⟩,⟨⟨(R Z590 u16 16),Z5035,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1953,(R Z6065 u30 30),Z1953,Z1953⟩,⟨(R Z2785 u86 86),Z7407,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3970⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5173 u78 78),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6849 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z3076 60),(R Z7783 u30 30),(R u60 Z3076 60),(R u60 Z3076 60)⟩,Z4248⟩⟩,⟨⟨⟨Z87,(R Z4750 u72 72),Z87,Z87⟩,⟨(R u60 (R u26 Z1429 26) 60),(R Z5455 u86 86),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u45 Z2333 45),(R (R Z7067 u16 16) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3439⟩,⟨⟨(R u87 Z345 87),(R Z4904 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1774,(R Z5761 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3716⟩,⟨⟨(R u45 Z622 45),(R Z5066 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1990,(R Z6261 u16 16),Z1990,Z1990⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z7457 u30 30),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R Z4048 u72 72)⟩,⟨⟨Z1005,(R Z5213 u86 86),Z1005,Z1005⟩,⟨(R u43 Z2213 43),Z6895,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3143 109),Z4520⟩⟩,⟨⟨⟨Z160,(R Z4775 u72 72),Z160,Z160⟩,⟨Z1513,(R Z5476 u86 86),Z1513,Z1513⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7177 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3498⟩,⟨⟨(R u26 Z471 26),Z4932,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u107 Z1830 107),Z5794,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R Z7358 u16 16),Z2628,Z2628⟩,Z3799⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5094 u78 78) u86 86),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2046,(R Z6730 u64 64),Z2046,Z2046⟩,⟨(R u113 Z2924 113),Z7590,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4122 u78 78)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R Z5269 u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u107 Z2234 107),(R Z6929 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3199,(R Z4570 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1321 26),(R (R Z5316 u84 84) u86 86),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2272 107),Z6997,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3262⟩,⟨⟨(R u65 Z232 65),(R Z4850 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1612 87),(R Z5712 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2505 49),(R (R Z7264 u30 30) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩,⟨⟨(R u107 Z545 107),Z5011,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1887,Z5842,Z1887,Z1887⟩,⟨Z2754,(R Z7388 u16 16),Z2754,Z2754⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5156 u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u120 Z2083 120),Z6800,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2999,Z7759,Z2999,Z2999⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1407 91),(R (R Z5380 u84 84) u96 96),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2317 109),Z7025,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3390⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4871 u72 72),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1731,Z5738,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z7302 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3677⟩,⟨⟨Z603,Z5042,Z603,Z603⟩,⟨Z1962,(R Z6108 u16 16),Z1962,Z1962⟩,⟨(R (R Z2810 u23 23) u56 56),Z7418,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,(R Z3984 u72 72)⟩,⟨⟨(R Z960 u27 27),(R Z5181 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2177,(R (R Z6855 u30 30) u64 64),Z2177,Z2177⟩,⟨(R u45 Z3108 45),(R (R Z7793 u30 30) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩,(R Z4272 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4757 u72 72) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u60 Z1433 60),(R Z5462 u86 86),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2337 45),(R Z7106 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3455⟩,⟨⟨Z357,(R (R Z4911 u78 78) u96 96),Z357,Z357⟩,⟨Z1779,(R Z5767 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R Z7330 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3739⟩,⟨⟨(R u45 Z634 45),(R Z5072 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1994,Z6294,Z1994,Z1994⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z7478 u64 64),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,Z4080⟩,⟨⟨Z1067,(R Z5217 u86 86),Z1067,Z1067⟩,⟨(R u43 Z2218 43),(R Z6908 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3158,Z4534⟩⟩,⟨⟨⟨Z176,(R Z4782 u72 72),Z176,Z176⟩,⟨Z1517,(R Z5483 u86 86),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7181 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3521⟩,⟨⟨(R u26 Z478 26),(R (R Z4942 u84 84) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1849,Z5802,Z1849,Z1849⟩,⟨(R u120 Z2660 120),(R (R Z7363 u16 16) u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3816⟩,⟨⟨(R Z747 u16 16),(R (R Z5100 u78 78) u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2050,Z6762,Z2050,Z2050⟩,⟨Z2946,(R Z7599 u30 30),Z2946,Z2946⟩,(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R Z5276 u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u107 Z2239 107),Z6936,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3204,(R Z4586 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z5321 u84 84) u86 86),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u45 Z2299 45),(R Z7001 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u120 Z3298 120)⟩,⟨⟨Z247,(R Z4854 u72 72),Z247,Z247⟩,⟨(R u91 Z1617 91),Z5719,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2509 113),Z7281,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5016 u96 96),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u45 Z1892 45),Z5856,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,(R Z7393 u16 16),Z2759,Z2759⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u120 Z2092 120),(R Z6830 u30 30),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3042 107),(R Z7770 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4216 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4733 u72 72) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1411 91),(R Z5396 u84 84),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2325 109),(R Z7036 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3395⟩,⟨⟨Z307,(R Z4883 u72 72),Z307,Z307⟩,⟨Z1752,Z5746,Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R Z7307 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3688⟩,⟨⟨Z611,Z5050,Z611,Z611⟩,⟨Z1973,(R Z6236 u16 16),Z1973,Z1973⟩,⟨(R u120 Z2818 120),Z7446,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (R Z4012 u72 72) u96 96)⟩,⟨⟨(R u91 Z982 91),(R Z5192 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2200,Z6869,Z2200,Z2200⟩,⟨(R u45 Z3117 45),(R Z7807 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩,(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4761 u72 72) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1489 u30 30),(R (R Z5466 u86 86) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2357 109),(R Z7141 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R Z375 u16 16),(R Z4915 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1784,(R Z5773 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R Z7347 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3759⟩,⟨⟨(R u109 Z663 109),(R (R Z5081 u78 78) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2018,(R Z6715 u16 16),Z2018,Z2018⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7491,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,Z4092⟩,⟨⟨(R Z1093 u86 86),Z5259,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z2224 43),(R Z6919 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3182 u30 30) u64 64),Z4552⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4789 u72 72) u84 84) u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R Z5492 u86 86),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7186 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3564⟩,⟨⟨(R Z507 u78 78),(R Z4957 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1858,Z5810,Z1858,Z1858⟩,⟨(R u49 Z2688 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3830⟩,⟨⟨Z753,(R Z5140 u78 78),Z753,Z753⟩,⟨Z2056,(R Z6769 u16 16),Z2056,Z2056⟩,⟨(R u60 Z2958 60),(R Z7688 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u87 Z1190 87),Z5284,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2243 43),Z6949,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3208,Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4625,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1305 u90 90),Z5297,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6970 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4803 u72 72) u86 86) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1575,(R Z5501 u86 86),Z1575,Z1575⟩,⟨Z2481,Z7244,Z2481,Z2481⟩,Z3591⟩,⟨⟨Z512,(R Z4965 u86 86),Z512,Z512⟩,⟨Z1867,Z5826,Z1867,Z1867⟩,⟨(R u113 Z2718 113),(R Z7378 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3861⟩,⟨⟨Z810,(R Z5147 u78 78),Z810,Z810⟩,⟨Z2067,Z6780,Z2067,Z2067⟩,⟨Z2978,(R Z7733 u30 30),Z2978,Z2978⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4685,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1388 91),(R Z5368 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2310 45),(R Z7006 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3325⟩,⟨⟨Z263,(R (R Z4861 u72 72) u96 96),Z263,Z263⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5727,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7294 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3654⟩,⟨⟨(R Z586 u16 16),Z5028,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1939,(R Z5995 u30 30),Z1939,Z1939⟩,⟨(R u120 Z2772 120),Z7401,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3885⟩,⟨⟨Z906,(R Z5170 u78 78),Z906,Z906⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6844,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7778 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4745 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u60 (R u26 Z1426 26) 60),(R Z5411 u84 84),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u45 Z2330 45),(R (R Z7059 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434⟩,⟨⟨Z341,(R Z4896 u72 72),Z341,Z341⟩,⟨Z1770,(R Z5756 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3712⟩,⟨⟨Z616,(R (R Z5063 u78 78) u96 96),Z616,Z616⟩,⟨Z1987,(R (R Z6257 u16 16) u30 30),Z1987,Z1987⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7453 u30 30),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,(R Z4044 u72 72)⟩,⟨⟨Z998,(R Z5207 u84 84),Z998,Z998⟩,⟨Z2205,(R Z6885 u16 16),Z2205,Z2205⟩,(R u109 Z3137 109),(R Z4364 u86 86)⟩⟩,⟨⟨⟨Z156,(R (R Z4769 u72 72) u86 86),Z156,Z156⟩,⟨Z1500,(R Z5473 u86 86),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩,⟨⟨(R u65 Z440 65),Z4926,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1819 107),(R Z5782 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3765⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5091 u78 78) u86 86),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2041,Z6725,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z7538 u30 30) u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩,Z4104⟩,⟨⟨(R (R Z1116 u24 24) u30 30),Z5266,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u107 Z2229 107),(R Z6926 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3193,(R Z4564 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1315 26),Z5305,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6993,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3258⟩,⟨⟨(R u65 Z226 65),(R (R Z4811 u72 72) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5709 u96 96),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨Z2485,(R Z7256 u64 64),Z2485,Z2485⟩,Z3616⟩,⟨⟨(R u43 Z525 43),Z5006,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1884,Z5837,Z1884,Z1884⟩,⟨Z2731,(R Z7384 u16 16),Z2731,Z2731⟩,Z3866⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R Z5151 u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R u120 Z2078 120),Z6789,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7747 u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4701,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1393 91),(R (R Z5375 u84 84) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2314 109),Z7016,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4867 u72 72) u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5733,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7299 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3671⟩,⟨⟨(R Z591 u16 16),Z5036,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1955,Z6073,Z1955,Z1955⟩,⟨Z2787,(R Z7410 u64 64),Z2787,Z2787⟩,(R Z3976 u72 72)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5176 u78 78),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2155,(R Z6850 u30 30),Z2155,Z2155⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7786 u30 30) u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4751 u72 72) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1430,(R Z5456 u86 86),Z1430,Z1430⟩,⟨(R u45 Z2334 45),(R Z7073 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩,⟨⟨(R u87 Z346 87),(R (R Z4905 u78 78) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1775,(R Z5762 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2554 113),(R Z7325 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3719⟩,⟨⟨(R u45 Z625 45),(R Z5067 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1991,(R Z6278 u16 16),Z1991,Z1991⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7459 u30 30),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,(R Z4050 u78 78)⟩,⟨⟨Z1042,(R Z5214 u86 86),Z1042,Z1042⟩,⟨(R u43 Z2214 43),(R Z6900 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3147 109),Z4524⟩⟩,⟨⟨⟨Z161,(R Z4776 u72 72),Z161,Z161⟩,⟨Z1514,(R Z5479 u86 86),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7178 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3500⟩,⟨⟨Z472,Z4935,Z472,Z472⟩,⟨Z1833,Z5795,Z1833,Z1833⟩,⟨(R u60 Z2636 60),(R Z7360 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3800⟩,⟨⟨Z724,(R (R Z5095 u78 78) u86 86),Z724,Z724⟩,⟨Z2047,Z6742,Z2047,Z2047⟩,⟨(R u113 Z2928 113),Z7592,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4124 u78 78)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R Z5271 u96 96),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u107 Z2235 107),(R Z6930 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3200,(R Z4572 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1322 26),(R (R (R Z5317 u84 84) u86 86) u96 96),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2273 107),Z6998,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3263⟩,⟨⟨(R u65 Z233 65),(R Z4851 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1614,(R Z5715 u96 96),Z1614,Z1614⟩,⟨(R u113 Z2506 113),Z7272,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩,⟨⟨(R u107 Z547 107),(R Z5012 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1888,Z5845,Z1888,Z1888⟩,⟨(R Z2755 u56 56),(R Z7390 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5157 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2086,(R Z6805 u64 64),Z2086,Z2086⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7763,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩,(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1408 91),(R (R Z5381 u84 84) u96 96),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2320 109),(R Z7026 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3392⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4875 u72 72),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1742,Z5741,Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R Z7303 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩,⟨⟨Z605,Z5045,Z605,Z605⟩,⟨Z1964,(R Z6170 u16 16),Z1964,Z1964⟩,⟨(R u120 Z2815 120),(R Z7422 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z3988 u72 72) u84 84)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5182 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2178,Z6857,Z2178,Z2178⟩,⟨(R u45 Z3111 45),(R (R Z7795 u30 30) u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩,(R (R Z4276 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R Z5463 u86 86),(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u45 Z2338 45),Z7129,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨Z360,(R Z4912 u78 78),Z360,Z360⟩,⟨Z1780,(R Z5768 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3741⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5073 u78 78) u84 84) u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1995,Z6310,Z1995,Z1995⟩,⟨(R u120 Z2877 120),Z7479,(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R Z4082 u96 96)⟩,⟨⟨(R Z1068 u23 23),(R Z5220 u86 86),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z2221 43),(R Z6916 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3179 u64 64),Z4536⟩⟩,⟨⟨⟨Z182,(R Z4783 u72 72),Z182,Z182⟩,⟨Z1518,(R Z5486 u86 86),Z1518,Z1518⟩,⟨Z2435,(R Z7182 u16 16),Z2435,Z2435⟩,Z3524⟩,⟨⟨Z489,(R Z4946 u84 84),Z489,Z489⟩,⟨Z1850,Z5805,Z1850,Z1850⟩,⟨(R u120 Z2666 120),(R (R Z7364 u16 16) u30 30),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3817⟩,⟨⟨(R Z748 u16 16),(R (R Z5101 u78 78) u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2051,(R Z6763 u64 64),Z2051,Z2051⟩,⟨(R u60 Z2947 60),(R Z7601 u30 30),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4146 u78 78)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z5279,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u107 Z2240 107),(R Z6937 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3205,(R Z4588 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u26 Z1329 26) u30 30),(R (R Z5322 u84 84) u86 86),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u45 Z2300 45),(R Z7002 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u120 Z3304 120)⟩,⟨⟨Z256,(R Z4857 u72 72),Z256,Z256⟩,⟨(R u87 Z1618 87),Z5720,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),(R Z7282 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩,⟨⟨(R u107 Z556 107),(R Z5019 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u109 Z1918 109),Z5862,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2762 120),(R (R Z7394 u16 16) u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2097 u72 72),Z6833,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7772 u30 30),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4734 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1412 91),(R Z5398 u84 84),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2326 109),(R Z7037 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3397⟩,⟨⟨Z309,(R Z4888 u72 72),Z309,Z309⟩,⟨Z1754,Z5752,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z7309 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3691⟩,⟨⟨Z612,Z5056,Z612,Z612⟩,⟨Z1976,(R Z6242 u16 16),Z1976,Z1976⟩,⟨(R u120 Z2819 120),Z7448,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R Z4016 u72 72)⟩,⟨⟨Z991,(R (R Z5193 u84 84) u86 86),Z991,Z991⟩,⟨Z2201,Z6870,Z2201,Z2201⟩,⟨(R u45 Z3119 45),Z7821,(R u45 Z3119 45),(R u45 Z3119 45)⟩,(R (R Z4330 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4762 u72 72) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1493,(R (R Z5467 u86 86) u96 96),Z1493,Z1493⟩,⟨(R u109 Z2358 109),(R (R Z7144 u30 30) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3463⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4916 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u43 Z1789 43),(R Z5774 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7349 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3760⟩,⟨⟨(R u109 Z664 109),(R (R Z5082 u78 78) u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2020,Z6716,Z2020,Z2020⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7527,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,Z4096⟩,⟨⟨Z1101,Z5260,Z1101,Z1101⟩,⟨(R u43 Z2225 43),(R Z6921 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3184 u30 30) u64 64),(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4793 u72 72) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R Z5493 u86 86),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7187 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3566⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4958 u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1859,Z5816,Z1859,Z1859⟩,⟨(R u49 Z2692 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3854⟩,⟨⟨Z773,(R Z5141 u78 78),Z773,Z773⟩,⟨Z2058,(R (R Z6770 u16 16) u30 30),Z2058,Z2058⟩,⟨(R u60 (R u26 Z2959 26) 60),Z7693,(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩,(R Z4156 u78 78)⟩,⟨⟨(R u87 Z1200 87),Z5286,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2244 43),(R Z6958 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3209,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4626,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1309 26),Z5298,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2249 43),Z6982,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z206 1),(R (R Z4804 u72 72) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1576,(R Z5502 u86 86),Z1576,Z1576⟩,⟨Z2482,(R Z7248 u30 30),Z2482,Z2482⟩,Z3613⟩,⟨⟨(R u43 Z516 43),(R Z5002 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1870,Z5827,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R Z7379 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3862⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z5148 u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨(R Z2072 u56 56),Z6783,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2989,(R Z7735 u30 30),Z2989,Z2989⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4687,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1389 91),(R Z5372 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2311 45),(R Z7007 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3328⟩,⟨⟨Z267,(R (R Z4862 u72 72) u96 96),Z267,Z267⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5730,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7296 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩,⟨⟨(R Z588 u16 16),Z5030,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨(R u120 Z2774 120),(R Z7402 u30 30),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3886⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z5171 u78 78),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6846,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7781 u30 30) u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4746 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1427 26),(R Z5417 u84 84),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2331 45),(R Z7064 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3436⟩,⟨⟨(R u87 Z342 87),(R Z4897 u72 72),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1771,(R Z5759 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z7321 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3713⟩,⟨⟨Z617,(R Z5064 u78 78),Z617,Z617⟩,⟨Z1988,(R (R Z6259 u16 16) u30 30),Z1988,Z1988⟩,⟨(R u87 Z2828 87),(R Z7455 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4045 u72 72)⟩,⟨⟨Z999,(R Z5211 u86 86),Z999,Z999⟩,⟨Z2206,Z6891,Z2206,Z2206⟩,(R u109 Z3139 109),(R Z4514 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4773 u72 72),Z158,Z158⟩,⟨Z1501,(R Z5474 u86 86),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7174 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3491⟩,⟨⟨Z455,(R Z4927 u96 96),Z455,Z455⟩,⟨(R u107 Z1827 107),(R Z5788 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R Z7355 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3773⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5092 u78 78) u86 86) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2043,Z6726,Z2043,Z2043⟩,⟨(R u120 Z2887 120),Z7552,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z4116⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z5267,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u107 Z2230 107),(R Z6927 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3195,(R Z4566 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1316 26),Z5306,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2269 107),Z6994,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3260⟩,⟨⟨(R u65 Z227 65),(R (R Z4812 u72 72) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 Z1610 91),(R Z5710 u96 96),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨Z2486,(R Z7261 u30 30),Z2486,Z2486⟩,Z3617⟩,⟨⟨(R u43 Z530 43),Z5007,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1885,Z5838,Z1885,Z1885⟩,⟨Z2734,(R Z7386 u16 16),Z2734,Z2734⟩,Z3868⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (R Z5152 u78 78) u96 96),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z2080,(R Z6792 u64 64),Z2080,Z2080⟩,⟨(R (R Z2996 u90 90) u124 124),Z7750,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1394 91),(R (R Z5376 u84 84) u96 96),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2315 109),(R Z7021 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3375⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4868 u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5736,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7300 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3672⟩,⟨⟨Z599,Z5040,Z599,Z599⟩,⟨Z1956,(R Z6097 u64 64),Z1956,Z1956⟩,⟨Z2801,Z7413,Z2801,Z2801⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨Z936,(R Z5177 u78 78),Z936,Z936⟩,⟨Z2175,(R Z6851 u30 30),Z2175,Z2175⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7787 u30 30),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,(R (R Z4254 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4752 u72 72) u78 78) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u60 Z1431 60),(R Z5458 u86 86),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2335 45),(R Z7081 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨(R Z348 u72 72),(R (R Z4906 u78 78) u86 86),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1777,(R Z5763 u96 96),Z1777,Z1777⟩,⟨(R u113 Z2555 113),(R Z7327 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩,⟨⟨(R u45 Z627 45),(R Z5068 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1992,(R Z6280 u16 16),Z1992,Z1992⟩,⟨(R u120 Z2874 120),(R (R Z7460 u30 30) u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R Z4052 u78 78)⟩,⟨⟨(R Z1063 u23 23),(R Z5215 u86 86),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z2216 43),(R Z6901 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3150 109),Z4528⟩⟩,⟨⟨⟨Z163,(R Z4778 u72 72),Z163,Z163⟩,⟨Z1515,(R Z5480 u86 86),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7179 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3506⟩,⟨⟨(R u26 Z475 26),Z4936,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1837,Z5796,Z1837,Z1837⟩,⟨(R u60 Z2648 60),(R (R Z7361 u16 16) u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3810⟩,⟨⟨Z736,(R (R Z5096 u78 78) u86 86),Z736,Z736⟩,⟨Z2048,(R Z6755 u30 30),Z2048,Z2048⟩,⟨(R u113 Z2937 113),Z7593,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4128 u78 78) u84 84)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R Z5272 u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u107 Z2236 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3202,(R Z4582 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4652,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1323 26),(R (R Z5318 u84 84) u86 86),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2275 107),Z6999,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z239 65),(R Z4852 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5716 u96 96),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2507 113),(R Z7277 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z5013 u96 96),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1889,Z5846,Z1889,Z1889⟩,⟨(R Z2756 u56 56),(R (R Z7391 u16 16) u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u120 Z2087 120),Z6808,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u107 Z3037 107),Z7764,(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4730,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1409 91),(R Z5392 u84 84),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2322 109),(R Z7030 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3393⟩,⟨⟨Z300,(R Z4877 u72 72),Z300,Z300⟩,⟨Z1743,Z5742,Z1743,Z1743⟩,⟨(R u49 Z2525 49),(R Z7304 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3683⟩,⟨⟨Z608,Z5046,Z608,Z608⟩,⟨Z1965,(R Z6172 u16 16),Z1965,Z1965⟩,⟨(R u120 Z2816 120),(R Z7435 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5185 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2179,(R Z6862 u64 64),Z2179,Z2179⟩,⟨(R u45 Z3113 45),(R (R Z7796 u30 30) u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩,(R Z4284 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4759 u72 72) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1466,(R (R Z5464 u86 86) u96 96),Z1466,Z1466⟩,⟨(R u45 Z2339 45),Z7133,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨Z366,(R Z4913 u78 78),Z366,Z366⟩,⟨Z1781,(R Z5769 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7343 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3756⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2006,(R Z6346 u64 64),Z2006,Z2006⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7482 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,(R Z4084 u96 96)⟩,⟨⟨(R u87 Z1082 87),(R Z5221 u86 86),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u43 Z2222 43),(R Z6917 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3180 u30 30) u64 64),Z4548⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R Z4784 u72 72) u84 84) u86 86),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R Z5487 u86 86),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R Z2456 u64 64),(R Z7184 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3525⟩,⟨⟨Z500,(R Z4955 u86 86),Z500,Z500⟩,⟨Z1853,Z5806,Z1853,Z1853⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7365 u16 16) u30 30),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3818⟩,⟨⟨(R Z749 u16 16),(R (R Z5138 u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2053,(R Z6764 u16 16),Z2053,Z2053⟩,⟨(R u60 (R u26 Z2950 26) 60),(R (R Z7604 u30 30) u64 64),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩,(R Z4148 u78 78)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z5280,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u107 Z2241 107),Z6941,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3206,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4673,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R Z5325 u84 84) u86 86),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u45 Z2301 45),(R Z7003 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z258,(R Z4858 u72 72),Z258,Z258⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5723,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2511 113),Z7288,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5020 u96 96),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u109 Z1924 109),Z5868,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2763 120),(R (R Z7396 u16 16) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5165 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6839 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7775 u30 30) u64 64),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4736 u72 72) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1413,(R Z5403 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2327 109),(R Z7053 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3399⟩,⟨⟨Z315,(R Z4889 u72 72),Z315,Z315⟩,⟨Z1755,(R Z5753 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z7310 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3707⟩,⟨⟨Z613,(R (R Z5057 u78 78) u84 84),Z613,Z613⟩,⟨Z1979,(R Z6244 u16 16),Z1979,Z1979⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7449,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,(R Z4018 u72 72)⟩,⟨⟨Z992,(R (R Z5198 u84 84) u96 96),Z992,Z992⟩,⟨Z2202,Z6871,Z2202,Z2202⟩,⟨(R u45 Z3121 45),(R Z7832 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R (R Z4332 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4763 u72 72) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1497,(R (R Z5468 u86 86) u96 96),Z1497,Z1497⟩,⟨(R u109 Z2360 109),Z7161,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3464⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4919 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u43 Z1801 43),(R Z5777 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2604 113),(R Z7350 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩,⟨⟨(R Z665 u78 78),(R (R Z5083 u78 78) u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2021,Z6718,Z2021,Z2021⟩,⟨(R u120 Z2883 120),(R Z7530 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z4097⟩,⟨⟨Z1102,Z5261,Z1102,Z1102⟩,⟨(R u107 Z2226 107),(R Z6922 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3185,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4794 u72 72) u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),(R Z5494 u86 86),(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7193 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3569⟩,⟨⟨(R Z509 u90 90),(R Z4960 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1861,Z5817,Z1861,Z1861⟩,⟨(R u49 Z2694 49),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3858⟩,⟨⟨Z774,(R Z5142 u78 78),Z774,Z774⟩,⟨Z2060,(R Z6775 u16 16),Z2060,Z2060⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z7703 u30 30),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩,(R Z4158 u78 78)⟩,⟨⟨Z1254,Z5287,Z1254,Z1254⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6961,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3210,Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26708 ok26708)

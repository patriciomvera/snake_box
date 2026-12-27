import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s27388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 138550143057966) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527527676485877768) (lf 8707709956493916209164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282196222757368004648)) (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452239) (lf 954873078608461896) (lf 16040452239) (lf 16040452239)) (node (lf 61028331806735) (lf 7231970434992514236436) (lf 61028331806735) (lf 61028331806735)) (lf 2105581)) (node (node (lf 9346855575561) (lf 98965710602256) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437260579116744491030) (lf 1098994318964588586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777863) (lf 8560090982201348735014) (lf 1777863) (lf 1777863)) (lf 17114816699)) (node (node (lf 10268893333) (lf 9297942726354516951070) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 8707601867903835865096) (lf 34638576148527) (lf 34638576148527)) (node (lf 8657838161) (lf 9445777904215524180028) (lf 8657838161) (lf 8657838161)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 139650057355316) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7969930299079227113608) (lf 8781388847497343172622) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9224444023324234301610)) (node (node (lf 11476770955) (lf 98967590559796) (lf 11476770955) (lf 11476770955)) (node (lf 32439284424723) (lf 950367282910494732) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523155985) (lf 9445804903823055896596) (lf 44535523155985) (lf 44535523155985)) (lf 68727597867123)) (node (node (lf 114908697043081) (lf 11543969816) (lf 114908697043081) (lf 114908697043081)) (node (lf 12215287960) (lf 1099000917242314812) (lf 12215287960) (lf 12215287960)) (node (lf 8120901717) (lf 9445795906519405789222) (lf 8120901717) (lf 8120901717)) (lf 141304224719037)) (node (node (lf 4093878293) (lf 1409064) (lf 4093878293) (lf 4093878293)) (node (lf 105015642808479) (lf 7674647250169005228040) (lf 105015642808479) (lf 105015642808479)) (lf 1892515) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (node (lf 8634004080183119200394) (lf 9445579720543152078862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980484269)) (node (node (lf 112709673787525) (lf 13826023502) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 1153044109683851278) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027432081) (lf 8781415881189735350308) (lf 14027432081) (lf 14027432081)) (lf 1135041812513849524)) (node (node (lf 46731190542357) (lf 1409052) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648923) (lf 1071979320820219984) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 9445669807928862441514) (lf 1810643) (lf 1810643)) (lf 115457138711701987074490430)) (node (node (lf 6509813777) (lf 112156629106728) (lf 6509813777) (lf 6509813777)) (node (lf 46734412128261) (lf 8707800026287440527368) (lf 46734412128261) (lf 46734412128261)) (lf 7852564517) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585063) (lf 138552156323916) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871693) (lf 6272640663966070390804) (lf 130305886871693) (lf 130305886871693)) (lf 16040943823)) (node (node (lf 87420906365067) (lf 9663905808) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148170901) (lf 950352991003951142) (lf 12148170901) (lf 12148170901)) (node (lf 134704470204565) (lf 8781532974780047196196) (lf 134704470204565) (lf 134704470204565)) (lf 13872528070710259515496)) (node (node (lf 954846693886673028) (lf 13825064988) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064504349) (lf 9002641686692668473352) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389402717) (lf 9445831941913494585394) (lf 8389402717) (lf 8389402717)) (lf 70927023841377)) (node (node (lf 10773348927598900822020) (lf 14228488276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302198343) (lf 6125057699778824273932) (lf 5302198343) (lf 5302198343)) (lf 7449927719) (lf 3244349)))) (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 95665565466670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 9445615748240659480588) (lf 110514274869385) (lf 110514274869385)) (lf 128108541542600)) (node (node (lf 684626317392527492) (lf 3473791) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 105015105872015) (lf 950373879711924232) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 9002857866071852417044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105553)) (node (node (lf 44531361898505) (lf 109960827043856) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292339) (lf 1153037515030003762) (lf 12819292339) (lf 12819292339)) (node (lf 2023635) (lf 8560136018197622521894) (lf 2023635) (lf 2023635)) (lf 70926889558125)) (node (node (lf 14563877013) (lf 100066161770526) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705583) (lf 6272640657369000624136) (lf 69823216705583) (lf 69823216705583)) (node (lf 942181) (lf 9445804925813288452156) (lf 942181) (lf 942181)) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 102266795671606) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 8707610878401625505806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1639378441399517284)) (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 1098994316951322636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 7010510435711887654948) (lf 53331750395977) (lf 53331750395977)) (lf 66528306045013)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (node (lf 1474712) (lf 1153044112770859068) (lf 1474712) (lf 1474712)) (node (lf 8120901705) (lf 9445534699940041080874) (lf 8120901705) (lf 8120901705)) (lf 139104127525053)) (node (node (lf 1302559) (lf 12080021544) (lf 1302559) (lf 1302559)) (node (lf 1144019321196298414) (lf 7231970428395444469768) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1990851) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 15906349229) (lf 139650460008506) (lf 15906349229) (lf 15906349229)) (node (lf 44535388921869) (lf 8781695092272004923406) (lf 44535388921869) (lf 44535388921869)) (lf 139104127393965)) (node (node (lf 918813498284261508) (lf 786499) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834773) (lf 1004407180440879124) (lf 33538661834773) (lf 33538661834773)) (node (lf 1745107) (lf 8707664933691781955620) (lf 1745107) (lf 1745107)) (lf 2023543)) (node (node (lf 83417800140907063963435012) (lf 810743593928343580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001528610995) (lf 1153049062116687976) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827019) (lf 9445804915917683802154) (lf 1827019) (lf 1827019)) (lf 141304358953151)) (node (node (lf 6509764625) (lf 138546787581992) (lf 6509764625) (lf 6509764625)) (node (lf 117111747322053) (lf 8781695088973470040072) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 138552290541646) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323533) (lf 8781397857995132813332) (lf 130306155323533) (lf 130306155323533)) (lf 17114718383)) (node (node (lf 96217938927759) (lf 1143993478645252112) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573477) (lf 1062972118746890278) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 9445669804630327558180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13872528070710125199448)) (node (node (lf 3691175943) (lf 16912449564) (lf 3691175943) (lf 3691175943)) (node (lf 1423205656064114740) (lf 8781289765007005958152) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 6241820701) (lf 9445588753031174275132) (lf 6241820701) (lf 6241820701)) (lf 17249059068)) (node (node (lf 1026919682631049378) (lf 17047060606) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503843527) (lf 9002749775282748817420) (lf 15503843527) (lf 15503843527)) (lf 15638257831) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 1144009971320422446) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 9445795892225754628108) (lf 128107132035269) (lf 128107132035269)) (lf 7449960491)) (node (node (lf 900803498022609028) (lf 10939924496) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745468561) (lf 950340894631034892) (lf 11745468561) (lf 11745468561)) (node (lf 8781650092566125297862) (lf 9445615752638705991700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577896691)) (node (node (lf 5435957261) (lf 9664462864) (lf 5435957261) (lf 5435957261)) (node (lf 12819292327) (lf 936852082156765244) (lf 12819292327) (lf 12819292327)) (node (lf 1826967) (lf 9445579733737291612198) (lf 1826967) (lf 1826967)) (lf 114852675792889672658419772)) (node (node (lf 3959660571) (lf 112160789856286) (lf 3959660571) (lf 3959660571)) (node (lf 69823216672799) (lf 7674593206973476683784) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 9445777915210640457808) (lf 1892581) (lf 1892581)) (lf 3178773))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 116560447045686) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5167996939) (lf 6936777490517815869454) (lf 5167996939) (lf 5167996939)) (lf 1639378441399468108)) (node (node (lf 9887580933094851559428) (lf 918841538447507508) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 950352989393338382) (lf 100617462112403) (lf 100617462112403)) (node (lf 12396576851988690042896) (lf 8707610890496253411364) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 112434676543674628493180980)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 1071979319612260414) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 8707709972986590625834) (lf 14564270233) (lf 14564270233)) (lf 9445872513899808129212)) (node (node (lf 999903581552459926) (lf 13825065000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 8781496930589865377800) (lf 565315) (lf 565315)) (lf 7315726437) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 13422559304) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 9445804900524521013262) (lf 59928820162573) (lf 59928820162573)) (lf 69826438291503)) (node (node (lf 918828891648401540) (lf 16912769148) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987412501) (lf 1153044110086504468) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 7674692301558441803812) (lf 1744981) (lf 1744981)) (lf 17114783987)) (node (node (lf 99516071190675) (lf 12080021532) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001260109995) (lf 1099008066416705644) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 9002857882564526833714) (lf 2056403) (lf 2056403)) (lf 9445881521099734106334)) (node (node (lf 417827) (lf 1144009974407479342) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 9445804897225986129928) (lf 117111478853765) (lf 117111478853765)) (lf 15906676901) (lf 3506485))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (node (lf 130306960629901) (lf 8560054943508725055508) (lf 130306960629901) (lf 130306960629901)) (lf 17248936173)) (node (node (lf 96217938911367) (lf 900799095143464976) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148056213) (lf 950362886877184042) (lf 12148056213) (lf 12148056213)) (node (lf 974937) (lf 8781713118765142343716) (lf 974937) (lf 974937)) (lf 8523833403)) (node (node (lf 12282175639) (lf 954875276826345500) (lf 12282175639) (lf 12282175639)) (node (lf 139100906021037) (lf 7674512142180183867400) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353237) (lf 8781532987974186729532) (lf 16980353237) (lf 16980353237)) (lf 3227907)) (node (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 7674593209172499939340) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 58827831894059) (lf 116560312827956) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595131529) (lf 9445399576558056931342) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819)) (node (node (lf 2885787659) (lf 1335324) (lf 2885787659) (lf 2885787659)) (node (lf 11678351504) (lf 950357387305697292) (lf 11678351504) (lf 11678351504)) (node (lf 8781650092016033906830) (lf 8781695095570539806740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880243)) (node (node (lf 9731956873) (lf 7527172381168909221904) (lf 9731956873) (lf 9731956873)) (node (lf 16577388711) (lf 1071979319478042684) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002143725928598) (lf 8707800042780114944038) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 114852675792886373586534460)) (node (node (lf 12550660251) (lf 10604183582) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866551) (lf 7674611221371986198536) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876131) (lf 8781713156148537688168) (lf 1876131) (lf 1876131)) (lf 3293467))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 11611234445) (lf 139650191573046) (lf 11611234445) (lf 11611234445)) (node (lf 13758980235) (lf 7674692289463813898254) (lf 13758980235) (lf 13758980235)) (lf 139104127639725)) (node (node (lf 9887797112474035109892) (lf 13087752250) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133603213631667) (lf 1044957718626762766) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 7231889378995314442276) (lf 14027448521) (lf 14027448521)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 327708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1062965523690389572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007691) (lf 9445588743135569625130) (lf 1007691) (lf 1007691)) (lf 70927023726655)) (node (node (lf 2080612377) (lf 16912449576) (lf 2080612377) (lf 2080612377)) (node (lf 1663171) (lf 8560145008904202862600) (lf 1663171) (lf 1663171)) (lf 7852630117) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 34637770743823) (lf 113263388508236) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947084) (lf 7674584206371291693076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13503516619794991923246)) (node (node (lf 43433863553039) (lf 83572547584016) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 1062972118612672548) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 9002857874867945439268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943)) (node (node (lf 117108257235077) (lf 12482723868) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 6051162634893771505672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 9002947954557074407474) (lf 2056347) (lf 2056347)) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 12483657786) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 6124985642184786214924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9003074085041038983332) (lf 3391803))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745419407) (lf 17046683744) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132620) (lf 7674647256766074994708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248936145)) (node (node (lf 7600842263877932630150) (lf 11543904272) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322458773) (lf 950373881993625642) (lf 134702322458773) (lf 134702322458773)) (node (lf 974871) (lf 6936741474914936373286) (lf 974871) (lf 974871)) (lf 16980599019)) (node (node (lf 12282224791) (lf 11544018974) (lf 12282224791) (lf 12282224791)) (node (lf 138551150198956) (lf 6567779555349635563528) (lf 138551150198956) (lf 138551150198956)) (node (lf 1040479) (lf 8781587031169715273788) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 112161863598126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 9445534683447366664204) (lf 57729259970569) (lf 57729259970569)) (lf 66527500754985) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 139649654702126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99135754527527676485861384) (lf 8781496932788888633356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282128667113555558440)) (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218744414351) (lf 139646433427552) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 7674692292762348781588) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1941713)) (node (node (lf 1140973581) (lf 100065222246416) (lf 1140973581) (lf 1140973581)) (node (lf 11437512784544503578662) (lf 1153037514493132842) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023641) (lf 7010609516003201613862) (lf 2023641) (lf 2023641)) (lf 16846315707)) (node (node (lf 10268893321) (lf 9371729702649489375262) (lf 10268893321) (lf 10268893321)) (node (lf 34638576148511) (lf 8781388844198808289288) (lf 34638576148511) (lf 34638576148511)) (node (lf 106390194929471084095537232) (lf 8781713131959281877052) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 7822338320538517733428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560226109437932765320) (lf 9445471634152094990350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613)) (node (node (lf 13624254603) (lf 1409187) (lf 13624254603) (lf 13624254603)) (node (lf 63225878470707) (lf 1062965519932293132) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412361) (lf 9445831925420820168724) (lf 53331750412361) (lf 53331750412361)) (lf 66528306159701)) (node (node (lf 14026940557) (lf 95667712540696) (lf 14026940557) (lf 14026940557)) (node (lf 1491124) (lf 1153024867290472508) (lf 1491124) (lf 1491124)) (node (lf 5973385241) (lf 9445804913718660546598) (lf 5973385241) (lf 5973385241)) (lf 141304224653501)) (node (node (lf 4093878285) (lf 139649520484392) (lf 4093878285) (lf 4093878285)) (node (lf 140200551833759) (lf 8560090965708674318344) (lf 140200551833759) (lf 140200551833759)) (lf 1990891) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 12483035194) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 9445588727742406836238) (lf 1679437) (lf 1679437)) (lf 15906480301)) (node (node (lf 112711552868493) (lf 14228414548) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061901273685835922) (lf 950352989795991572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027399313) (lf 9445498667844487168036) (lf 14027399313) (lf 14027399313)) (lf 1103514964915290292)) (node (node (lf 46732801155093) (lf 112161729380380) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393267) (lf 1153037517043269712) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810635) (lf 8707908131370195288106) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 1946361873) (lf 8053850152) (lf 1946361873) (lf 1946361873)) (node (lf 97926681079912863791333380) (lf 8781587002582412951560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778560549) (lf 3408175))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 139651667968076) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301381) (lf 6936723450620822208532) (lf 121510062301381) (lf 121510062301381)) (lf 17114718439)) (node (node (lf 113809185431691) (lf 918813493921284112) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443154611) (lf 1004406082137194534) (lf 16443154611) (lf 16443154611)) (node (lf 9003002018649834406084) (lf 8560226089090658467876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872528070710259515480)) (node (node (lf 7822230218758660702340) (lf 14227767324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 9445363544462503018504) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321693) (lf 8560145037491505184828) (lf 6510321693) (lf 6510321693)) (lf 70927023808609)) (node (node (lf 99517413499013) (lf 1409120) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893181639) (lf 6567779557548658819084) (lf 13893181639) (lf 13893181639)) (lf 16040927463) (lf 3211583)))) (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 1135002771931267118) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 8560226075896518934540) (lf 114912455614601) (lf 114912455614601)) (lf 1925227)) (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131404458746023) (lf 1004417075240370184) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 9445579723841686962196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1153052362330144976)) (node (node (lf 5435957263) (lf 112159850332176) (lf 5435957263) (lf 5435957263)) (node (lf 12282388647) (lf 1153044112099770418) (lf 12282388647) (lf 12282388647)) (node (lf 1728663) (lf 8707709970787567370278) (lf 1728663) (lf 1728663)) (lf 70926889558077)) (node (node (lf 14563877001) (lf 102265185058846) (lf 14563877001) (lf 14563877001)) (node (lf 69823216705567) (lf 6567788562548890320904) (lf 69823216705567) (lf 69823216705567)) (node (lf 876647) (lf 9445831947411052724284) (lf 876647) (lf 876647)) (lf 3326221))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 109963377180726) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 9445480641351349747726) (lf 1663051) (lf 1663051)) (lf 1639370194860933196)) (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 1153037512479866892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388905489) (lf 7231871364596804927524) (lf 44535388905489) (lf 44535388905489)) (lf 66528305913909)) (node (node (lf 3422724115) (lf 10201333784) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1004417078864248894) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 7010609518202224869418) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345131228)) (node (node (lf 4228112399) (lf 12482723880) (lf 4228112399) (lf 4228112399)) (node (lf 1144019321196232862) (lf 7674692286165279014920) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1990819) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 112163608428616) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710733) (lf 9445777878926756741134) (lf 59928551710733) (lf 59928551710733)) (lf 9298226494919463764140)) (node (node (lf 7527046280383705464964) (lf 1597536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325524299827) (lf 1062965520469164052) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728707) (lf 9002812838871671652388) (lf 1728707) (lf 1728707)) (lf 8523817079)) (node (node (lf 83418980840614172431630340) (lf 837765192095219740) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 1153049062921994344) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 7674692309255023198258) (lf 2056415) (lf 2056415)) (lf 140204578889919)) (node (node (lf 303139) (lf 1144052852273938472) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 9445777875628221857800) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 139651802185806) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 9445480644649884631060) (lf 130306960629957) (lf 130306960629957)) (lf 16040714415)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685058213) (lf 1071979318001647654) (lf 12685058213) (lf 12685058213)) (node (lf 9003002017000365523092) (lf 8707908128071660404772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 10268893331) (lf 17046683676) (lf 10268893331) (lf 10268893331)) (node (lf 11658900734477227950108) (lf 9445372551661757775880) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6241755165) (lf 7674728343549600366652) (lf 6241755165) (lf 6241755165)) (lf 3162371)) (node (node (lf 1026915284114751620) (lf 918844286689706056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 9445471633052583362572) (lf 13893165191) (lf 13893165191)) (lf 16577847527) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 1333122667058085896) (lf 9372080992216517935150) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 114912455598217) (lf 9445804899425009385484) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235)) (node (node (lf 1138699) (lf 9664225296) (lf 1138699) (lf 1138699)) (node (lf 1433773) (lf 950349690724188172) (lf 1433773) (lf 1433773)) (node (lf 8191291231262545068174) (lf 8781587009179482718228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846332147)) (node (node (lf 5435957257) (lf 9664659472) (lf 5435957257) (lf 5435957257)) (node (lf 12819292311) (lf 1044957721713770556) (lf 12819292311) (lf 12819292311)) (node (lf 2023623) (lf 8560145025396877279270) (lf 2023623) (lf 2023623)) (lf 114852675792889672658288700)) (node (node (lf 85231410240267290920763402) (lf 113260301500446) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216607263) (lf 8781397851398063046664) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925349) (lf 8781713142954398154832) (lf 1925349) (lf 1925349)) (lf 3227925))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 12214599734) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214667) (lf 7674647253467540111374) (lf 5302214667) (lf 5302214667)) (lf 16980484331)) (node (node (lf 81000833945388945089052676) (lf 12215148598) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816485367955) (lf 1004396184921784334) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858317001) (lf 8781397866791225835556) (lf 114912858317001) (lf 114912858317001)) (lf 139104664576213)) (node (node (lf 12013707411) (lf 7822320290746845429784) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487963) (lf 1099000917376532542) (lf 33539064487963) (lf 33539064487963)) (node (lf 761931) (lf 8781496949281563050026) (lf 761931) (lf 761931)) (lf 9335178535360133824700)) (node (node (lf 999903581552459918) (lf 14227767336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 9002857859474782650376) (lf 581699) (lf 581699)) (lf 7852597349) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637770743847) (lf 13422755912) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551661581) (lf 6567779561946705330196) (lf 59928551661581) (lf 59928551661581)) (lf 69826438094895)) (node (node (lf 1171471) (lf 17046986878) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 950352990869733412) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 8560136017098110894116) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 117108257235091) (lf 927840484519739420) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010609527555859234970) (lf 1153051261945249900) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 9445579740334361378866) (lf 1728667) (lf 1728667)) (lf 9445881521099734106302)) (node (node (lf 1351843) (lf 12081004596) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 9445831918823750402056) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845) (lf 3359031))) (node (node (node (lf 22541129293831) (lf 3187075) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452175) (lf 139652204838996) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132676) (lf 8781415872393642328084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958125)) (node (node (lf 113810124955783) (lf 918813493921382416) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443154597) (lf 950363986388828202) (lf 16443154597) (lf 16443154597)) (node (lf 729111) (lf 9003074047650059616292) (lf 729111) (lf 729111)) (lf 8255266875)) (node (node (lf 10671546515) (lf 1135019264605519900) (lf 10671546515) (lf 10671546515)) (node (lf 139100905971885) (lf 8781316786604770230280) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 9445615774628938547260) (lf 16980353229) (lf 16980353229)) (lf 3252619)) (node (node (lf 30239321546759) (lf 9297978763947629002798) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259986953) (lf 9445480640251838119948) (lf 57729259986953) (lf 57729259986953)) (lf 15503777959) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 12080382004) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311039013001) (lf 6125057700878335901710) (lf 119311039013001) (lf 119311039013001)) (lf 16040943787)) (node (node (lf 2885804043) (lf 1597468) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 950362884863918092) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 9003056024455457079316) (lf 1712209) (lf 1712209)) (lf 16846315699)) (node (node (lf 114908697059465) (lf 819738698689249304) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642841255) (lf 1098981670956720188) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 9445669805729839185958) (lf 1777753) (lf 1777753)) (lf 141304224768245)) (node (node (lf 12550627475) (lf 138549069316126) (lf 12550627475) (lf 12550627475)) (node (lf 105015911243935) (lf 8560054936911655288840) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925351) (lf 9445804952201567518828) (lf 1925351) (lf 1925351)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 109963645616186) (lf 15906218155) (lf 15906218155)) (node (lf 15772278987) (lf 8560136005003482988558) (lf 15772278987) (lf 15772278987)) (lf 16980484325)) (node (node (lf 9887797112474236461060) (lf 13423108168) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 6863008549520194945170) (lf 1062972117136277518) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448465) (lf 7674611236765148987428) (lf 14027448465) (lf 14027448465)) (lf 139104664330421)) (node (node (lf 1220629) (lf 109955994943516) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1098994320709419076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 9445615764733333897258) (lf 1007643) (lf 1007643)) (lf 115457138711704186634747998)) (node (node (lf 2080612369) (lf 17046683688) (lf 2080612369) (lf 2080612369)) (node (lf 1613893) (lf 9445588724443871952904) (lf 1613893) (lf 1613893)) (lf 7315693637) (lf 3244331))) (node (node (node (lf 2617368583) (lf 3342703) (lf 2617368583) (lf 2617368583)) (node (lf 61027123585067) (lf 116561923440716) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724082885) (lf 8707601874500905631764) (lf 114912724082885) (lf 114912724082885)) (lf 13503584176538449985582)) (node (node (lf 43433863667727) (lf 79167521783824) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950764785684) (lf 1071979317867429924) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704738771141) (lf 9445579732637779984420) (lf 134704738771141) (lf 134704738771141)) (lf 1144050111280365750)) (node (node (lf 117110136316053) (lf 1144016568389681180) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224218816401005428890) (lf 6567671468958578475016) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 9445669812326908952626) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 13423181896) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 6936642381429482881036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892455) (lf 3440955))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452263) (lf 16912449656) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 8707664924895688933396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105583)) (node (node (lf 7600842271574581174410) (lf 6862972500923845558288) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9002857884217955877012) (lf 1044951123436044330) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038938879508502) (lf 8560054953404329705510) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980598971)) (node (node (lf 12282159239) (lf 6715398556030482104350) (lf 12282159239) (lf 12282159239)) (node (lf 1135011022429913260) (lf 6936714436824497684488) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1827023) (lf 9445669817824467091516) (lf 1827023) (lf 1827023)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 113261375242286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 7231970430594467725324) (lf 57729796874249) (lf 57729796874249)) (lf 66527500738601) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 918829987938271278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 9445579719443640451084) (lf 114912455614661) (lf 114912455614661)) (lf 15638257865)) (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971431) (lf 950352988990685192) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 8560136008302017871892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2105577)) (node (node (lf 44531361898509) (lf 102264245534736) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512780695877238806) (lf 1004406082942500914) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777815) (lf 7231970444888118886438) (lf 1777815) (lf 1777815)) (lf 16846250171)) (node (node (lf 10268876937) (lf 98966650126366) (lf 10268876937) (lf 10268876937)) (node (lf 69823216705591) (lf 9002749773083725561864) (lf 69823216705591) (lf 69823216705591)) (node (lf 843877) (lf 9003074060844199149628) (lf 843877) (lf 843877)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 927840485727911988) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262138234951729288) (lf 6936723447322287325198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68726792478797)) (node (node (lf 11476787339) (lf 1597612) (lf 11476787339) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 1062972117002059788) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523123217) (lf 6272640672762163413028) (lf 44535523123217) (lf 44535523123217)) (lf 68727597867093)) (node (node (lf 14026940553) (lf 100065759117336) (lf 14026940553) (lf 14026940553)) (node (lf 12215287960) (lf 1153037515701092412) (lf 12215287960) (lf 12215287960)) (node (lf 6510288969) (lf 6936777505910978658346) (lf 6510288969) (lf 6510288969)) (lf 139104664527037)) (node (node (lf 33537050976269) (lf 11677319208) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551768223) (lf 9002812823478508863496) (lf 140200551768223) (lf 140200551768223)) (lf 1925315) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 15906218149) (lf 12483231802) (lf 15906218149) (lf 15906218149)) (node (lf 44535388921925) (lf 9445615749340171108366) (lf 44535388921925) (lf 44535388921925)) (lf 139104127590605)) (node (node (lf 112711552835717) (lf 786467) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 950362885400789012) (lf 1482805) (lf 1482805)) (node (lf 941365585509941392) (lf 6936777502612443775012) (lf 941365585509941392) (lf 941365585509941392)) (lf 9298262528114529304756)) (node (node (lf 46731190509573) (lf 113261241024540) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911276715) (lf 1062977070374420584) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 8781713122063677227050) (lf 2056413) (lf 2056413)) (lf 141304358985919)) (node (node (lf 6509797401) (lf 138546787385384) (lf 6509797401) (lf 6509797401)) (node (lf 97926681115941660810297348) (lf 9002947931467330224136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906709733) (lf 3440943))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 13825212494) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323589) (lf 7674593213570546450452) (lf 130306155323589) (lf 130306155323589)) (lf 16040911055)) (node (node (lf 87420906365063) (lf 927820693310242832) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460787) (lf 1004407181648838694) (lf 134702859460787) (lf 134702859460787)) (node (lf 8117540287063797563540) (lf 8781587017975575740452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496543863466164312)) (node (node (lf 954862087049461892) (lf 786460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723570860061) (lf 6936615357632695353352) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241820749) (lf 8707718990081450033212) (lf 6241820749) (lf 6241820749)) (lf 70926889590881)) (node (node (lf 125906229436549) (lf 1409144) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503794375) (lf 6936714439023520940044) (lf 15503794375) (lf 15503794375)) (lf 16577798375) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1144009971320225838) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 9445669791436188024844) (lf 128106595147913) (lf 128106595147913)) (lf 7449976939)) (node (node (lf 900803497552822404) (lf 79169333723152) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 1153037512211431432) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 9445588731040941719572) (lf 113813078204559) (lf 113813078204559)) (lf 1990771)) (node (node (lf 1140957193) (lf 113259361976336) (lf 1140957193) (lf 1140957193)) (node (lf 12282388631) (lf 1004407183125233724) (lf 12282388631) (lf 12282388631)) (node (lf 1827015) (lf 8781496947082539794470) (lf 1827015) (lf 1827015)) (lf 70926889492541)) (node (node (lf 972861642219094152) (lf 9371783745845017919518) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638307647519) (lf 6936723444023752441864) (lf 34638307647519) (lf 34638307647519)) (node (lf 942187) (lf 9445795919713545322558) (lf 942187) (lf 942187)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810658) (lf 112162400469046) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5302231115) (lf 6936741461720796839950) (lf 5302231115) (lf 5302231115)) (lf 1639378441399517260)) (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (node (lf 92487031319406406267060242) (lf 1004392886386851854) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750395921) (lf 7674593222366639472676) (lf 53331750395921) (lf 53331750395921)) (lf 68727329169461)) (node (node (lf 1812127763) (lf 10201530392) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399027) (lf 1044957721847988286) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 7674692304856976687146) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345131196)) (node (node (lf 105014032031887) (lf 13422362664) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019320927797406) (lf 8560136001704948105224) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 8929278100447367282850) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 113263120072776) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 8781713106670514438158) (lf 59928820162629) (lf 59928820162629)) (lf 1957999)) (node (node (lf 918828891648401546) (lf 1335416) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 29140480991253) (lf 1098994317488193556) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 9445534696641506197540) (lf 1990867) (lf 1990867)) (lf 8121147447)) (node (node (lf 83418980840616371454885892) (lf 11677319196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001528610987) (lf 1071986468652433516) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 8707709977384637136946) (lf 1826971) (lf 1826971)) (lf 140204578824383)) (node (node (lf 319523) (lf 810743601981456430) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 9003074032256896827400) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413) (lf 3162419))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 14227865684) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 7231889370199221420052) (lf 121509793800333) (lf 121509793800333)) (lf 140203773255855)) (node (node (lf 96217938911371) (lf 783705503087001616) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058197) (lf 1153044111294464038) (lf 12685058197) (lf 12685058197)) (node (lf 729171) (lf 8781695104366632828964) (lf 729171) (lf 729171)) (lf 8523849851)) (node (node (lf 10671562903) (lf 918844280247222300) (lf 10671562903) (lf 10671562903)) (node (lf 103916399665325) (lf 6272559592575707807752) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369885) (lf 8560172059089269456956) (lf 8389369885) (lf 8389369885)) (lf 3187075)) (node (node (lf 1026919682161262724) (lf 9297969756748374245422) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503777927) (lf 6567788564747913576460) (lf 15503777927) (lf 15503777927)) (lf 16040911047) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 9445831921022773657612) (lf 128107668906181) (lf 128107668906181)) (lf 15906726059)) (node (node (lf 1006739467) (lf 13087408144) (lf 1006739467) (lf 1006739467)) (node (lf 1433745) (lf 747674509527793676) (lf 1433745) (lf 1433745)) (node (lf 8781650092566125297806) (lf 9002947938064399990804) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443662515)) (node (node (lf 79724190736521) (lf 138548129792016) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577454263) (lf 1062965523153518652) (lf 16577454263) (lf 16577454263)) (node (lf 1630359) (lf 8560172046994641551398) (lf 1630359) (lf 1630359)) (lf 114852675792889672121417788)) (node (node (lf 10671579283) (lf 116558836432926) (lf 10671579283) (lf 10671579283)) (node (lf 11732412989545260630046) (lf 9445480638052814864392) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1990885) (lf 9445795929609149972560) (lf 1990885) (lf 1990885)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 11611234469) (lf 12214796342) (lf 11611234469) (lf 11611234469)) (node (lf 13893214411) (lf 9445534684546878291982) (lf 13893214411) (lf 13893214411)) (lf 15906726093)) (node (node (lf 9887797105876965343236) (lf 13087719478) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133602810945683) (lf 1004406080526581774) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027448525) (lf 9445480653445977653284) (lf 14027448525) (lf 14027448525)) (lf 139104664576181)) (node (node (lf 12013723795) (lf 10603446300) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232307) (lf 1153044112905076798) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007709) (lf 9445579735936314867754) (lf 1007709) (lf 1007709)) (lf 9445872510601273245884)) (node (node (lf 999903581552427150) (lf 786472) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 9445579717244617195528) (lf 1614019) (lf 1614019)) (lf 7047258181) (lf 3457321))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 138551887888456) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 6936714443421567451156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13503584176538450182222)) (node (node (lf 25840603766799) (lf 17047249022) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299813) (lf 1004406082002976804) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632900) (lf 8707709969688055742500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783975)) (node (node (lf 117110136283283) (lf 1144013269854748700) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150620029098) (lf 1153055659186454644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 8707718984583891894322) (lf 2056395) (lf 2056395)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 1135006073687605300) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 6936615359831718608908) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813) (lf 3408183))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 983136) (lf 16040452267) (lf 16040452267)) (node (lf 8117504253868195217548) (lf 9445498659048394145812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248936169)) (node (node (lf 113811198828687) (lf 927820693310341136) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443154581) (lf 1004407181917274154) (lf 16443154581) (lf 16443154581)) (node (lf 974919) (lf 9445804912619148918820) (lf 974919) (lf 974919)) (lf 17114833147)) (node (node (lf 12282159251) (lf 1135023662652096540) (lf 12282159251) (lf 12282159251)) (node (lf 103916332548268) (lf 6125057697579801018376) (lf 103916332548268) (lf 103916332548268)) (node (lf 794719) (lf 8560226102284798001212) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 30239724199943) (lf 102266258800686) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 9445498654650347634700) (lf 57729796874309) (lf 57729796874309)) (lf 9076870068535266164902) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 10994736881380318601250) (lf 12080578612) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 128107132035209) (lf 6272631653468280750094) (lf 128107132035209) (lf 128107132035209)) (lf 16846250155)) (node (node (lf 9597722763) (lf 10940039198) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 950363984375562252) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523156041) (lf 9003074038853966594068) (lf 44535523156041) (lf 44535523156041)) (lf 9224480056519836713138)) (node (node (lf 14026940559) (lf 10200776728) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 1098994320172548156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 8781695105466144456742) (lf 6510288981) (lf 6510288981)) (lf 139105067245757)) (node (node (lf 12550627467) (lf 139648580960286) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866543) (lf 9445498652451324379144) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990887) (lf 9445831974898843418734) (lf 1990887) (lf 1990887)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 112162668904506) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 8707709957593427836942) (lf 13893197963) (lf 13893197963)) (lf 15906676941)) (node (node (lf 112709673787531) (lf 13423370312) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061901273753084066) (lf 1071979316391034894) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027432137) (lf 8560054952304818077732) (lf 14027432137) (lf 14027432137)) (lf 1135041812513980628)) (node (node (lf 46731190509587) (lf 112155286634524) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559987) (lf 1153037516237963332) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608356753915930) (lf 8707800044979138199594) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457138711704186634616894)) (node (node (lf 6509813789) (lf 918844280247222312) (lf 6509813789) (lf 6509813789)) (node (lf 46734412161093) (lf 7674728314962298044424) (lf 46734412161093) (lf 46734412161093)) (lf 7315693605) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 13690994764) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871749) (lf 9002749779680795328532) (lf 130305886871749) (lf 130305886871749)) (lf 13503584176538181550126)) (node (node (lf 81604190059559036492267526) (lf 94567663894544) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685058227) (lf 1153037514090479652) (lf 12685058227) (lf 12685058227)) (node (lf 119311307415701) (lf 8560145024297365651492) (lf 119311307415701) (lf 119311307415701)) (lf 70926621122665)) (node (node (lf 117110136283269) (lf 13422362652) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227823600260169882) (lf 6936606350433440595976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 9003074055346641010738) (lf 6510321749) (lf 6510321749)) (lf 2105473)) (node (node (lf 10773132748219717271556) (lf 13691617356) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670170696942895236) (lf 9002677717688710758412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449944167) (lf 3506491))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819226767) (lf 17046683768) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898083468) (lf 9002812830075578630164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1958097)) (node (node (lf 7600842271574581174406) (lf 95667175669776) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1499191) (lf 1062965521945559082) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 9445498668943998795814) (lf 1777875) (lf 1777875)) (lf 17114816755)) (node (node (lf 1253401) (lf 6862972508620426952734) (lf 1253401) (lf 1253401)) (node (lf 138551150149804) (lf 7010501413119470108680) (lf 138551150149804) (lf 138551150149804)) (node (lf 2089183) (lf 8707908141265799938108) (lf 2089183) (lf 2089183)) (lf 3178761)) (node (node (lf 88859811120685952352403462) (lf 11677728814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877828) (lf 7674692288364302270476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 66527500509225) (lf 3391821))))) (node (node (node (node (node (lf 548869) (lf 3440975) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 9371873826633658515502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 9445588726642895208460) (lf 128106595147973) (lf 128106595147973)) (lf 15638241481)) (node (node (lf 110511187435657) (lf 3441023) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971407) (lf 1004406080123928584) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 8707709960891962720276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1908945)) (node (node (lf 1140973577) (lf 9371783738148436525072) (lf 1140973577) (lf 1140973577)) (node (lf 11437512784544503480342) (lf 1004407182454145074) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728711) (lf 7674692302657953431590) (lf 1728711) (lf 1728711)) (lf 2072701)) (node (node (lf 119307280490633) (lf 6863008537417445982238) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576082975) (lf 9445471630853560107016) (lf 34638576082975) (lf 34638576082975)) (node (lf 876645) (lf 9445795918614033694780) (lf 876645) (lf 876645)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 102815948431499) (lf 1144013269855109172) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 7674593210272011567118) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13429788191944845590604)) (node (node (lf 13624270987) (lf 837765192699297838) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 1071979316256817164) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412305) (lf 6936723459416915230756) (lf 53331750412305) (lf 53331750412305)) (lf 68727597867061)) (node (node (lf 936828446616682632) (lf 102264782405656) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1491096) (lf 1153024867290570812) (lf 1491096) (lf 1491096)) (node (lf 8120967257) (lf 8707664936990316838954) (lf 8120967257) (lf 8120967257)) (lf 139104664395965)) (node (node (lf 85837127663780156267462668) (lf 95663954444328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 860289795624386718) (lf 7010609499510527197192) (lf 860289795624386718) (lf 860289795624386718)) (lf 1925283) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 12684992653) (lf 138550948364346) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162635) (lf 9445669792535699652622) (lf 59928820162635) (lf 59928820162635)) (lf 139104127590573)) (node (node (lf 774698310208405636) (lf 1335392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834789) (lf 1004406080929234964) (lf 33538661834789) (lf 33538661834789)) (node (lf 696403) (lf 7674647265562168016932) (lf 696403) (lf 696403)) (lf 1135041811574325428)) (node (node (lf 46732801187861) (lf 116559775957020) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 1071984269629177960) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810587) (lf 9445795908718429044778) (lf 1810587) (lf 1810587)) (lf 141304358953199)) (node (node (lf 6509797393) (lf 139646433230888) (lf 6509797393) (lf 6509797393)) (node (lf 97926681115943859833552900) (lf 9445669789237164769288) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 13825409102) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724033677) (lf 8560036929110215540756) (lf 114912724033677) (lf 114912724033677)) (lf 17114718415)) (node (node (lf 113809185431687) (lf 1134986279256293392) (lf 113809185431687) (lf 113809185431687)) (node (lf 99517816152213) (lf 936839987528859686) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 9002947946860493013028) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872528070710259417176)) (node (node (lf 3691192343) (lf 983068) (lf 3691192343) (lf 3691192343)) (node (lf 68723570810909) (lf 7674485120582419595272) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369941) (lf 8781505966376422457404) (lf 8389369941) (lf 8389369941)) (lf 17249067261)) (node (node (lf 810742502000967812) (lf 16912842876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490512007) (lf 7674584201973245181964) (lf 13490512007) (lf 13490512007)) (lf 15638257863) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 1135002771931463726) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013061) (lf 9445777877827245113356) (lf 119311039013061) (lf 119311039013061)) (lf 7315742763)) (node (node (lf 900803498022609030) (lf 9663963152) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8781505959233624260750) (lf 1153044109281198088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 8781532965983954173972) (lf 131405532684431) (lf 131405532684431)) (lf 7852679219)) (node (node (lf 44531361882121) (lf 116557896908816) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388723) (lf 950367286131720252) (lf 16577388723) (lf 16577388723)) (node (lf 2023647) (lf 9002857875967457067046) (lf 2023647) (lf 2023647)) (lf 68727329366077)) (node (node (lf 1269787) (lf 109961766567966) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 7010510420318724866056) (lf 69823216672815) (lf 69823216672815)) (node (lf 106994141370981130044981282) (lf 9445804930211334963268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326223))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 113261912113206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 9445498655749859262478) (lf 7181279307) (lf 7181279307)) (lf 13429788191944845590604)) (node (node (lf 42333143965709) (lf 13087703092) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619602099) (lf 1004393985898496014) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750363153) (lf 8560036937906308562980) (lf 53331750363153) (lf 53331750363153)) (lf 112434676557187077582389300)) (node (node (lf 10134659219) (lf 138548666662936) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399019) (lf 1062972120357503038) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 8560136020396645777450) (lf 14564368537) (lf 14564368537)) (lf 9445872513900345000124)) (node (node (lf 999886538786652302) (lf 13690830888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9371806279240076607646) (lf 8707709954294892953608) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1876069) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 116561655005256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 9445795893325266255886) (lf 44535388872717) (lf 44535388872717)) (lf 69826438324271)) (node (node (lf 918828891447050372) (lf 1597560) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 1153037513016737812) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 7010609514903689986084) (lf 1728659) (lf 1728659)) (lf 8523800631)) (node (node (lf 83418980840616371656237060) (lf 927837185984806940) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 102816351084699) (lf 1099008065611399276) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 8781496953679609561138) (lf 1728715) (lf 1728715)) (lf 140204310388927)) (node (node (lf 352291) (lf 11678351406) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 9445795890026731372552) (lf 125908377215173) (lf 125908377215173)) (lf 15906676933) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 14228062292) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 7674611227969055965204) (lf 130305886822541) (lf 130305886822541)) (lf 9372022478413690945710)) (node (node (lf 113810124955787) (lf 9664004112) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443220149) (lf 950357389318963242) (lf 16443220149) (lf 16443220149)) (node (lf 729159) (lf 9445777891021384646692) (lf 729159) (lf 729159)) (lf 8389615675)) (node (node (lf 10268893319) (lf 927853678659469340) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021045) (lf 6936642379230459625480) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832804045) (lf 8707746011679214305340) (lf 14832804045) (lf 14832804045)) (lf 3219847)) (node (node (lf 1368103) (lf 6863008546213539004462) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 6936723446222775697420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911015) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 32438747488267) (lf 112162266251316) (lf 32438747488267) (lf 32438747488267)) (node (lf 119310502109321) (lf 6124985643284297842702) (lf 119310502109321) (lf 119310502109321)) (lf 16846282987)) (node (node (lf 1812045835) (lf 13087473688) (lf 1812045835) (lf 1812045835)) (node (lf 1417361) (lf 950352989259120652) (lf 1417361) (lf 1417361)) (node (lf 8781650092566125265038) (lf 9445669795834234535956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846348531)) (node (node (lf 9731956877) (lf 139647641436176) (lf 9731956877) (lf 9731956877)) (node (lf 12282290327) (lf 1062972120223285308) (lf 12282290327) (lf 12282290327)) (node (lf 2023575) (lf 8560226090190170095654) (lf 2023575) (lf 2023575)) (lf 114852565098911132447113276)) (node (node (lf 10671579275) (lf 10603986974) (lf 10671579275) (lf 10671579275)) (node (lf 105015911309471) (lf 6936741458422261956616) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876163) (lf 9445831958406169002064) (lf 1876163) (lf 1876163)) (lf 3293461))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (node (lf 15772262603) (lf 7010609502809062080526) (lf 15772262603) (lf 15772262603)) (lf 15906726061)) (node (node (lf 9887797112474236461066) (lf 12483584058) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 102816619585683) (lf 1004407180038225934) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858316945) (lf 6936741473815424745508) (lf 114912858316945) (lf 114912858316945)) (lf 139104664461525)) (node (node (lf 12013756563) (lf 98959536488476) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 950373883738456132) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 8707718980185845383210) (lf 680011) (lf 680011)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 983080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 7674701293364533772296) (lf 1630403) (lf 1630403)) (lf 7047258149) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 139651399532616) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 7231862348601457147924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13503584176538450182190)) (node (node (lf 43432789811215) (lf 918844280247222307) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299797) (lf 1004407181514620964) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762089264516544363790356) (lf 8781496945983028166692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783927)) (node (node (lf 99516071190661) (lf 12214255644) (lf 99516071190661) (lf 99516071190661)) (node (lf 9224227824150620029082) (lf 1153055659991761012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 9445588747533616136242) (lf 1663131) (lf 1663131)) (lf 9445881521099197104318)) (node (node (lf 1400995) (lf 12215222326) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 9445372553860781031436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369543845) (lf 3424567))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 16912449632) (lf 12819226791) (lf 12819226791)) (node (lf 8707800064226900869260) (lf 6936777493816350752788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958121)) (node (node (lf 6420178585566483398790) (lf 79171279978512) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 950367284923760682) (lf 134702859460757) (lf 134702859460757)) (node (lf 581655) (lf 9445831934216913190948) (lf 581655) (lf 581655)) (lf 16980599027)) (node (node (lf 10671546503) (lf 10603528222) (lf 10671546503) (lf 10671546503)) (node (lf 138551150198964) (lf 6272631650169745866760) (lf 138551150198964) (lf 138551150198964)) (node (lf 778319) (lf 8707800054874742849596) (lf 778319) (lf 778319)) (lf 3318163)) (node (node (lf 88859811120685952419553314) (lf 109962840309806) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 9002812825677532119052) (lf 44535120437257) (lf 44535120437257)) (lf 1908841) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 138550545711156) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262142083443769540) (lf 6936714440123032567822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15772246187)) (node (node (lf 10403029131) (lf 98966985670696) (lf 10403029131) (lf 10403029131)) (node (lf 63225878454323) (lf 1004407179904008204) (lf 63225878454323) (lf 63225878454323)) (node (lf 53331750412365) (lf 9003083046053221351444) (lf 53331750412365) (lf 53331750412365)) (lf 2007157)) (node (node (lf 9731940489) (lf 86871619387416) (lf 9731940489) (lf 9731940489)) (node (lf 12282405017) (lf 1098981670956818492) (lf 12282405017) (lf 12282405017)) (node (lf 5973385289) (lf 9445777892120896274470) (lf 5973385289) (lf 5973385289)) (lf 139105067180221)) (node (node (lf 1946329101) (lf 1134993975838244894) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866527) (lf 6936777487219280986120) (lf 140200551866527) (lf 140200551866527)) (lf 1892547) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 113262180548666) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 8781496933888400261134) (lf 15772246155) (lf 15772246155)) (lf 16980484301)) (node (node (lf 112711552835723) (lf 13825761358) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 1153037512614084622) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 8707628904894762926116) (lf 114912724066449) (lf 114912724066449)) (lf 1135041812513980596)) (node (node (lf 29139004497941) (lf 95669054717980) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 1062965524495695952) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827037) (lf 8781587021274110623786) (lf 1827037) (lf 1827037)) (lf 115457138711704186097745982)) (node (node (lf 6509813785) (lf 109957605818408) (lf 6509813785) (lf 6509813785)) (node (lf 55531042086981) (lf 8560226073697495678984) (lf 55531042086981) (lf 55531042086981)) (lf 7852564549) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 13691191372) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 9445471637450629873684) (lf 112713566560397) (lf 112713566560397)) (lf 17114718443)) (node (node (lf 81605370723237347941498886) (lf 783705503086903312) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170917) (lf 1153044111160246308) (lf 12148170917) (lf 12148170917)) (node (lf 121510330671253) (lf 9445588739837034741796) (lf 121510330671253) (lf 121510330671253)) (lf 113643749955258445950943320)) (node (node (lf 810731505810817156) (lf 13690830876) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548349) (lf 7674476113383164837896) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 9445795913116475555890) (lf 6510321741) (lf 6510321741)) (lf 70927023841401)) (node (node (lf 10773348921001831055364) (lf 13825835086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172895966150788) (lf 9445399575458545303564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535) (lf 3178813))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583343) (lf 139654889193596) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 9445534687845413175316) (lf 1695823) (lf 1695823)) (lf 1941737)) (node (node (lf 1187857) (lf 9371729694952907980816) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 1071972721200316458) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 6936777503711955402790) (lf 1827033) (lf 1827033)) (lf 17114816747)) (node (node (lf 1677893641) (lf 95668115193886) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 7674584199774221926408) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 8781695117560772362300) (lf 1826975) (lf 1826975)) (lf 3293449)) (node (node (lf 127005875298439) (lf 11677925422) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 8560136003903971360780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13282196222757368004680) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p27388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21243f4879f03ca2dfc01a8bb715122a2c16282ff1782183c2de8d9f041a2efc2c28bc5059e0b642dc8ba116e22ef4706c5c906460ca4186830f0312162654f85190bce18222c2cb9103ca2dfc3cf80350b7a367c1068bbf058a21242e38323065205c42c28ba1063a0b343698b711c1a1b0c2708bbc8b0b171c34a86bf0e0e36a217fc2c503ca2dfc0e58589178a173471f8d9f0b0a07dc17e82ff1742076434a8da10d7e0af41b88dd29c7f07945bf8e3d841a38ee33f8bbe9c7314b428c458983ca38f45bf42a78f3e07945bf8035176e38ec5df82a7174216241628e389c7b0b5471ac249175516262f481d503ca2dfc0e581e10b5e16f42e085c317822f145de8695076a18dc2d642a79c762efc2f481d50f3e07945bf803503960cdc71a81e10b1216f42e085c3054e0aac5e08bc5177a0bf4095820716e2003c32186189c6b38ec5df85e910921fa40f28b7f058a0b1c16682cf17562dc45e285c70c120fc471e8bbd1c6a138432186c717821c1c30785bd0c5138f60f28b7f006a0ec42e18e0d078a2f0426887250d8d38ee424879f03ca2dfc01a81cb0b6e078471882491782183c162862b1c1a110c5de8e35174238e618583229c6f01b41034e3583ca2dfc16682cf16e22f14719c04f0c3138c616281d503ca2dfc5d58dd3058e0b545d08bc506161a546d0484390ca210a717c19d033600a23c2c8750f0938b65e0870f0c5d38ae3dd8e051bad1dae3b5800c91632d7c5e083b5177a11dc22988b09c531a545e24e27829205f41924e258c3a156a711c86510991c7e394871f013d388626884d3177a0ed423783de9c3f0ec42df84d3078d1176235845d0ab51f3643987cc9c3b0c241914e1b8aaa11e2431c6b1029a1ddc43147358c1a1774314858f109221cc41c472d8e5a151439a4e1980d2146270bc3b507bd385603685189c1b183c0e7809908a63832709c0670409384610082030032166c1194e0f8baa074c17981e89c1b376c10f47798ef22142705c8730f5538260e980510bae07b22dcc5b9076200dc22983c70d5a18ba703c1f900b62d9a702c7730f5d123e1db8069091e17b41f74e038c1e0872700c3ed005137fe38386be85cf1a5435f41e585ce07926fec8750f7111f60e9826f1bfa07ac2c8859308f937f60078011040a166c11742a582560a926fdc6110c1e2f0c3398bc09bbf094c5cc825104c2097c6ef4df98eda1e0a42fc3b500a2175c1ed4797876a01442eb83dc8eef1ddc3cb476d90e61eda23ec205003208ba23bc47d0a8611da173c1d3048a0904121823517822eac5af8b9910be0b9c5de85d70eda07b26fbc01b07ce058c29884268edb0b9c5de85d7048a2f041208bab04862d7c11a8b9910be183c16282f116e21db416f8ba09bc702e43c8c84f0f1320ac3c4476d806606941da8099039e0cc409582210f6e1db43c187910172053422184d107bd0b9e1218b5f046a2e6404c82451782183c0e78241175616ec22980371bc60b9c5d0833104421edc3b68783109202e431781a50e1e2dc417c8bc485cf00dc1d882e705d22dc45e281a509a602e41e38df58f0e37ce43287ec9bc7090c5af8037048a2f0422985bb076209045d582351732217c04c860f039e074c0f685950baa2f14387862f109221343b687730f6e1fb411083c706560cc42698ba11bc62dc242fc0990c1e073c0e98013005601440f1804d177a2dc41d885bb08a6069405c87830f0e1db43b987b70fda08841e3832b0662134c5d08bc506f71a5416041e583a637c45de885f002200ac024804d16be2dc40f281e9058a0b7c17982eb17422f145d581d102561a3c26981a5029a1e443b687cd05560cac198832d17322edc138822a83cb01345b8804916be00ac00980110762074c2c985950b5e172c2e885d503ca2efc5e08bc508a6134c1e387e90fda1db43b987ab0f6e20e43c3884d1be62e640e7860f0132088405c862f06560694383837b175537ce117825104ea09cc1378bc316ce2e4430685dd00b607342c781fd0d1e0bf415f8ba090bf37c45de81d303ce07ac16282f105be0bcc17585930b5e17445b88ba1178a2eac5e0812b09a60744347870f0d62217c3b687cd05560cac198832d17322edc138822c9be3074c02885d703d537be1218ded8092031a6f5c84d1bd321943d14de78b7a00e40f04de58c3e02a41184de382660b026f0c7731076163a6efcb6717863776052861b045d376e3158dd98f6e21cc4244dd7839e016c12a81f881fb173c39540fb81f6006407e4dd58d2a0ba43614dd396fe2eac1698b709ba301642ef81f89b9f1a542e386bc9b9b029c2ad4dcb8bde184c3374dc990de1fe642e87f89b8f15ec6da4dc5839a072c0e78ca49b87028411c80c6953f10542038518953b2a7454f85189b8318741174dbf8e0a1c0c2d64429832e00a2211c4290a02108a30cc3b509c2174c1ef46178c32185c2ad4dbd905e36ee43d881688af10b422b480b8afa14643a5855a8ef71dec4054db98af60f8c21a84b3092536de37d822506e20d626dac3e3092d36ce38087569b631bec3994daf886a11ca6d6c57d0dae1c043ad828706b136ae30d8232901f06441b0833886ab1fac43a880e86a70d542ac83529b53183c3144da78bba184432c4da5833206c204fc09f0146156a6d1c1cf04b60cbc10e4da182660afa6cfc1cb03bd) (q (ReplayFast.packedGroup 6 0xf4394873903462eac16e82490c7e0df23a9c82b0fdd1ce619581d903ca2dfc0e580b90f0e1e0c43288730f461edc0f082c50b460afc5d5859d067e0cf45cc8bb704360944129820317211ca60498099012a2e645b3823b0c2a11c6139822e800f009c1958471000d1c8e0d1836a8b4707640f28b7f058a0b5471482be88e308ec5cc824b16be02640f28b7f006a09243b74007804e07645458007068a18545db8471045e02945b386810ce62f1c5e18db304ca1ce44e84471804e0d14137827502962e42147ce0b0f3d052e5e18bb703ca2dfc545867f0d022efc5e38db3041a1ce44dd4007800e00ac0078b99004e0cac0ec828f03ca2dfc0e5867f0ce62efc5e188610c221e7c43987b7043a094412b814a851f1ac401381d903ca2dfc16e833d057e2edc2ca859d0b461a64103864b17221c8c33f8673178e1d4c5df8bc30e7208344d1400797321ac401381d915122a2c2388019000e0b7419e82bf176e16542ce85a30d320534103864b0e521c8c339855b178e1d4c5e180a70e720a3c4e8400788e2024c5cc8027065607640f28b7f039619fc3398bbf178616dc30885dd04421eec43287a31076218400380390b1e2dc434682e11b4121860f28b7f0b6e072c4304471973211c40678b5e88e311c4013832b013207945bf80350edf072c33f8673177e2f0c3b7861104421eec43287a310c307840ef8e310b4911c6013832b03ca2dfc0e5833d176e19fc3408673177e2f1c5e187390bba184412d865710b608743f287be88c31184238855a8edf07945bf85b71c751ac601382b3064516961068b9085870924392837c857707945bf81cb03c21e7c43987b71c06087410d8bc10c22026c1248bc316ce0a044e6414d84a2094c0a5c2011721009e0ec81e516fe072c0a685a5057a0aec2ca85a90d1a1a540098133178a2dc42e0803905b207843d187a510ca21644268861004e2eac1ba8377046e09243838b9917821ac430784d109a618bc7038bbc804f07945bf814d03b2169415e8695178a0aec0998b7105b2072c2e0803903c21e9442c8795026e04a41618325034a05f45af8027029516960a681e516fe072c184830b176e2e442d28375048e08dc1248b5f17322f04129860f01320a9c3b6821e8b4b0c2c5c88309176e0c3c18682fd029a07640f28b7f15122a2c5d58e27178a1a541bd802102662dc46e980390b4a1dbc2c48bbe8edf07945bf81cb0b6e177c10681e10ede21cc3cf458986521afc36185710b11389e5d58309176e05340f28b7f05aa25445d581e516fe0b5450a89d3065e2e6411c81a316bd37ee023815e8edf07945bf81cb0f561edc0fb877304a209845cc8dab17851626297858909c91abe33b867f0d0a2f0c5e08bc70bc2183413085af8e72195a2d2c1e516fe072c2c985af0b8e07845df879f0bbe083443987ab1bf607dc1298b98858705340ec81e516fe072c15e82bb0d2a04a40998bc516e2170401c82d903c21e9442c87951c4d05360f28b7f05c62f142e082e116e200e416e8bab058a07640e581e10f3e21cc3d587b70d5e16940a682c305fa0c241858bb717221dcc5cc823901421dbc1158ddf0c3637961398bc316ce178402d81fc8ee7094c197821d0436162c00481fc829b07945bf81cb0b820b1401c81e10f4a21643ca81d9025204dc01381a10299009e013801300422a2454584d109a62ef46f287731731379611c876f1bca164c30e83df08da156a3b9c4d3177a07945bf81cb0b8200e40f087a310ca21343b985cf178238863878da88ee7134c5de84d1004e004c0f28b7f0b820f7c710844317821c3c305c60f0c5d169635781e516fe072c1718bc50b820b141708b71007207843d18865109a1e7c43987b705ba2eac3058b910b4a08343b94e2d8bca16b2703c44307bd182e0ec830b0586006c100827b04ee09bc5e18bb70b722e622d2cb5f05c22dc416e8bab034a1abc0f28b7f03960b8c5e285c1058a00e40f087a310ca1e1c426879f10e61eac2d2860b1bf6177c3b9c773177d37ee0ec81e516fe072c6fd8233004202941618b6705fa016c0fd4dfb83ca2dfc0e5825104e6381a305cb5f0f6e07945bf81cb1732026405880ff0c1637ec10f46138ce62f0a305cb9903ca094412b8bc3053219cc12745a596be0b845b882dd1756069435781e516fe072c1718bc50b820b1401c81e10f4a21643ca87a310ca1e1c426879f10e61edc3d5860b1c5a110c2d280b101fe38fc5cc821f04a2095c5e18613049e0a6271fc60b03ca2dfc2e0861517821c3c31445a58b4a164c0f28b7f007207640e58009001602640a68b9909a2134c30d8bbd17860f7c2f0801303f60bf41614e2d8c1607945bf85c1017202645cc86151c591dbe11c82308d5f0b141708b7105ba2eac1718bc50d5e07945bf81cb0b8200e40f087a310ca21343b98bbf0dba2f1c33d86810edd38d61f380288d5f1a340f28b7f0396170401c81e10f4a216443086af0e161c3c5e386811781368e04c80b88ee707945bf85c10cee19fc3b7cbc317821c3c17f43c58762134c1e245b98c22368a2c2c2dd03ca2dfc2e08bc50d2a07945bf85af0b7a2f0439286be85ff183431442a7813207945bf8bb703960a9c10f821b0c1e0cbc71a8bc0854f1e7c0f28b7f006a072c15381e10b7a16dc71d8bc0854f1eec3b987cf054e2e443dc876f0f5a) (ReplayFast.packedGroup 6 0x384a153c0650a31086e0e3891c829b026c12a821e829701b41024027814a11c2003c14d000e0c2c5c88309176e009c15b82b9061e0c3415782fd03b2052c1538b9903ca374c5b88bab06562dfc0e5821b0f3e1e8c43988650f561f8415d8bc50586377c4e682751bc90b0e11d823917822d7c38781a506d50aee5b8832b03ca2dfc0e58a891516117c5df820d0bbe07dc0fd8ddf00aa08ec11c822716be22c401481a500a60dac2e98dfe843707945bf8b710072374c0e58a891516086a153c1e516fe2dc401c8dd31756072c5448a8b067e21cc3cf821b83c221842e08bbf08be2f120a5c14d1756001c1858b9106122edc17e81e516fe072c15d814b0476092c5cc8b5f04a60cfc43982a682972a2c5448027029a0aec0a58bbd05862e640ec800706162e441848bb71bbe2eac15782fd065607945bf81cb067e21cc3cf821b10c238345df421b83ca2dfc0e58003006a086c5af87b908de21d43f183468587013c2e783b5069e0d4430a845d0c960f7c30c85710d021cba0a5c2bb029a2eac003830b17220c245db82fd03ca2dfc0e5803d02962e64161879f10e60cfe3d587b70ee50b0e4308e3a82970764003830b17220c2415d8027176e377c4e7827502950aee0a68bab000e0c2c5c88309176e009c15b830d055e0bf40f28b7f03962f0415d879f10e61eac3db833f0ee62d7c5cc835105860d0c5de847708a627721a1c395175607945bf8bc109c2137c5e2873305aa1c3c4ea42c383ca2dfc0ec8027000e0c3418482b706162e440a68bc105761e7c43987ab067e2d7c01a81cb05fa2eac3db8bb70ee62e643d3882b0fde16f41878a891516089c1be825f16ce0b0c2688343177a0ed402784dd1c3200a2161c1e516fe072c00382fd029a2eac15d879f10e61edc1858b9106122edc3d587731732009c11381d9055e0c3415b833f16be1e8c4328787109a214c0d182c30886114c5de83b5009e0f7c1ec80290b9237da161c1e516fe00d40e580b900120f1c16181fa878f07945bf85bd0b1618aa1bec1e516fe072c00382fd029a2eac5e082bb0f3e21cc3db830b17220c245db87ab0ee62e64013822506a20abc18682b7067e2d7c3d3882b0fde0df41ca8bbd08ee114c4fc4395809e05921bec1e516fe00d45e085bd175613441a18bbd09c2137c5e2873305aa1c3c4f642bb83ca2dfc003830b17220c245db8027061a0cac0e5839510ca1eec15d803516be0df411c8b9904a6380a15dc39510ca215c0a6800706162e441848bb710c20aea1cac14d175607945bf85bd000e0c2c5c8802705720c2418682af03962a2454587af0fda0cfc5af803503c2218416a8bbf178a171c70686c3177a13441a1c3b108a60f1a19fcbab03ca2dfc5db82fd0656072c1be82391732094c3b9860f0f721efc43a87e50fc621441a18395008e0cfc064439583ca2dfc2de84430c550df65458da512820d264bc81bd13c50d1e023834301960cfe04e833e8687045c19fcb6703560e520a6c00706162e441848bb7004e0adc15c830f061a0abc19581d903ca2dfc0e58a891516161419f834306822e64129814d1782183c70187bb0f7e21943f287a310a20d1c5af824706921184023837d019e05942b8809e88c307945bf81cb15122a2c5b880391bce0b640ef8bc5041a2efc22fc5c70b110d2612384430c5e1c1c1be434783ca2dfc0e58bb71722094c70187b910ea21543dd88650f4600d40ef82c3841a0aee3578bbe829b07945bf81cb15122a2c12482bb029a2d7c01a872904361eec43287a31c7a077a0a6c46102990aee0f28b7f16e20b0c01c8bc505b20aea0a6c047019e1c7c1be4007800e2eac16e8322800f07945bf814d16be00d40038bc10d62184c5e285c1004e0cac0e585a30e1e07843d188650fc21c8a0a6c007178207945bf86b10c262f142e080270656072c0a6824704722eac5cc85a30e1e183c1a381e10f3e1e8c43988650f6e21343f082210c5e0dac049809b08862d9c08b80c9008e06845b8434783ca2dfc01c8b7105c20c8a0a6c00717821ac43098bc5004e07640f28b7f15122a2c0a6802b007a00e45de8b71076a0b846d085950d360d1c5d585a30e1e275439985730ae20f7a1a3c2e106820df40b285710ab6027c1a4414d8d62184c5e281d903ca2dfc5448a8b068e053416285a305b20afc5d58b710d36011c0b2815f06fa06242b8855b013e138c1a4c45f019d05360038bc103ca2dfc3588613178a1704013832b039607843d188650fc205345cc833f17561c3c1b4414d8f462194426879f10e61edc0038bc103ca2dfc3588613178a1704013832b03b2072c701814d176e0cf47108baa868f001c5e081e516fe1ac43098bc50b82009c19581d903960d041a7834717562e645db85a30c1e05340f0821d0eda1e7a003c1e516fe1ac43098bc50b82009c19581d903960d24003819d06820d3c0cc834717562e645db85a3029a1ce40f0879f10e61edc2dc821b1786026404d8b5f16ce092c08b8281018e003c07b473983ca2dfc015803d006a2ef45af846f0496033a309c1d905c61a5415f414d84b2094c0a68b6700ce2e421a4c6b1004e07640f28b7f03961a6c1a1835106920afc5d58b99176e0b1417082e316e22f1401c85c103c21e7c43987b70b72184a003c6b1004e07640f28b7f15122a2c003844308ba11845de8b5f0b86))) (q (q (ReplayFast.packedGroup 6 0x275c1bf80eb01c203944ee81f10e7a277c10084c11102346c44183230946205443b89db173239440aa89e08803128c20049ed83a627b2736c5290bfa1b9a735c6f90dee16b2733c4b708e51fde2a385590e651f9e43687f68f3b1f9c3ce4e5182da021c0c64db58cd636d2718c6f5074a39426d6c6e710ce2e46441857911021cf23e7c8650f9d1f663788579070a1b3c39e45b98b721f62544c6f1070a2e42490c195085109b613683499242278a136c26d069127560de897884db278c54489e90ece09b23f9c6cd0dcd09b654489e904da1fcc6d648038bfa01d41de84028fe71bd41ef816d13aa1fcc2988087031a0c8c17a82ed0e5d1fce37a8e6713be27544f283df13ae1b344d085270aea05b42bf88a3114a276c2fe8e6b07c239b426089dd085a1fcc4418803090a120c069864d036a06bc3a883a5032a065c28185130daa080c703818d00de38c419147f390ce1fcc37283fd0d3e0ef439789e106ea2d9e2978b669cdb1bd473389df13ca0f7c4eb86cd1cde39b21efc57f07460f7a736c6f51cce277c4ed83e113ca26842fe8e6d0c9a120c401888310ce1b9434f86730e5539be452842b085a277431f847908e61dbc39580c106ea1aec35c83dc9cdb27944d089db0bfa1bd42bf88a30ea21d5c36b86d5074a275c4e7820303e2345c19186090c761ae43954e678afe199c07587510a262a2a4eac16d0afe279445188a51342151c2b98571036206bc4ee89e10746034c07280eb01c2277c73389db0a62021c0c6832302ae2752733c42d093e149c2ba85fd077a0f841fe84851cb61fca544c26d13b2268454489e51cce278a6dac57f1b6939ae24d857f1146229425484a313ba277c31f80eb086a06bc2498479032a065c1f580c10051399e365875d0a4e39ac0b68e670ac61b9c37185f70bfa1a7c4ed8e6d1b5936d607a8db49cdb14c4378857902da39a426180870e7a109c0c6842311020f8c09d83bb1106277c40a882d0b06127c4ee881913c2135e26384d695132a244f14e6b8de215e473588669513279413689d9134205b436585270ec6399c3788579151239ae44188810e7a39a46d64a898ec6149c2b186cb0e6e15e4433882d0dc61b9c2c1869f0bee17f40e3849b1512276c47c80870a62109c14a83e507c619bc4ef868b093e18fc4ee4e6982da15fc1bf8389036a03a44e74e678de2151c2b989dd1ccb158c2bc857f038e06c40d788f906fe03ac39e89df1102127c441882d0b0510061f084008eeb0034415877496cf1aec5b34da1899215c46d04e63833a10e42ad445d8afa1172136c9e3037a09b2730c3e31161397e28a818c9cbb20dc40e4b9397922e0c1068b929cb7220c4014e558df60dbc3f747ab83ae1eaa723c38f1c8d09b613689789ca315f472a426d9ca209b272cc4c70a42051c355856909b12066264881888c313242304e578bfa14a403a83e1094a100272ac7670cd21d5a728c64b1ca1394e2b9863f0e5539461b783229b5b071c47c426d84da25e437d839f03320d5c0ec8dad1c9e0c9a271c3cf09c536b636b8dad10a1393e1cf857d0b0939362bf85849b4b15fc6d24e4b9a1611445f74b67899215c45b3426d84da2792724c5730e611f2e3f387ca84db27a413689a09c8f07c41834e458972371a721c26b11121f1e42e87c684db278c4bc826d12430714490426d8df605b413647d78c7e15cc399426d833215fc3b186cb0af2071c3258da5035e23e44eb837f0736034c07589cf13be07c43298741110e2224436885d0fae1f1c181826d053608541ad4e4189922d9a714c6e31bbb38a443c4dad8e020e640cc8e3f06b236b46ee415d9c1a1b8a0aac15d02aa00a271fc57f02f206640db4e3d8ae21cca71dc4350ab538de35985ac9c63055c0144e2990f621a2713c6ef0d4e0d8c3894e21898e1a9426c464b8afe192a22ec39908b9386617683288f73151c29f87b89c1b36ec4344e07810601f40144e038d561b8a6ffc3390faa37de43d87d89bcb131c1de84d48fa7220c3e94ddf8f36219a410c883104213ea6e9c6d10daa16b26d0c52f09cd2f16444880990ba20225dec4c108f12ede2908b998ada131c3528713034213625c8c29d101d2dc62bf839f1b492d9e0ad84e6953f13342ad4a8b8976125a544c6330df21caa4f6c5cb03d127560a8802893a3156439749cd85aa33324d1c86d0fad22c6333849090e31bfc37e85ac90c3133437e869c90a315f4380839f0eb520ee264856f09cd20d626484e690330f2427147f58992138a048c8371069023e047800f01211fbe15783568fc7197c33185ac8f7305e40d847b7832e03840d747af8b72205a3d5c615045d1e8e416879b910622023b9c6fb0edf15cc31f87308e730f8c213472990f621e2391c87d0d36136238fc8190e2621b443e46b188061abe40b887b0fe91a6e43688188c970e5c0bc8da48c3321e42dcc87b110916ce43d879a8b4720d441b88708b131bb4389458582da3692238c1970361077e01e81de88c315bc1e484e488bf17cc2f8851888bb1c041efc6d70ea90f1e2d986dd0c010e560ea85f31c6d052e0ea8323063214642f9814a86fb169c2cd806104090dae02380ce86a31f343cf434f8ba6138436343478b922a7c3044343822e031a068c2710c2a08b2066c0cd0022034219fc5d30d7d0b0e308825d0136087a15dc2790bd2) (ReplayFast.packedGroup 6 0x21ea74cc55d0a3a12a41de8e469d2f0f742e784789d2b06dc078c0ed01e200a2749c5fd0fe53a4637d836f0e6536be25a8dae85730ae434e4e8f8d9e387a746c5d71c2d3a2e1d181b08d630ef42b286b109ad3a260ae84d89d0f012c1ed4e6f9cde2222742cdbb09b1399625c8e649d07155423d4e818dae0e8c3ad4e7d873e39f273fc01b02bd39f638087549cf713e43714e79808a00fc23b473b8a721cea73bc5ad1ceb10ec33084909ce722143948a8a9ce318342d886030c5620ac4204e6f9012121a734c6ed0d961cea357c199036d100e2ce86bc8563100c35784d482eb05d41584e6587c6124a730c43908e9216e02283d882f705ec42d4dbd9b7a1352400c801103537062ae86ab1b8139462448bc50e7d391e26b8dbb105e160a71fc1730051388e3658e1f8dda1cf2709c557093138460d7819907510ac615881389c1b174c1ed4de7886a1242363c3e109111b0636385950d81377e21684849bab16dc6cf4dd18aba1d943528dc18b0636f426c4db582e604e219ac3350f3136ce37a87568eeb1dd44114dab86a20aa25d0c5c907b52a2e2b686ef06ca1c4a4a0c66711071bd43a8488190ee1d4243dc42d090521d602783da90e717241eb486d887200a2435c3e3083d05560aa894090cb010402284e490bb018c28c485b82ea00a242cc4550906396c3fd48538ac22202401c51f1005212e3678e468b5f17742d748478972398241ec57b1515077e2e181de85ff075c70842a58b620bfa068c1d701a105360e6814c83a307441524839841e374241bc1cb1bcd0ab60e882ac8553074415442ab83a20aaa0fcc1cd03f107f60e681fc83ef07340fb421f839e087a110c1cf044108760e7821c8447073c11143c387620f0a0f0c1cb03c112162bb848489b3131c26c44d5898e13522c1c5750b051cf62bc873c8e7f15e439f473b8af21cea3a1c5790e85122e2bb848a891315dc24444838aee120a243c577090d07760e581dc8a7b20dc29e400d90ca00323c9c8650f251fae43a87ea8f4321d43d0482b90ea212a400c85d10011ed642e87b489f721b427d482990da21aa3b8c87b0ee11ff643d87fc8f33220c3cc47c191061f023f2c7e510b5209e3f288468fe31f943f841939056064a409c82b10251e36415878c8eff20ac3bf479590b21e522c7c8730b1d1dae439876a904b21cc429458f9072163a411c83d0b1d14f6414853c8f33209429e4771904e14f227dc82309f5064e3cc8192801b1dc40064b7f8bbe07ee0e681fa826b0b8c34a8135061a0afa40cc52d0ade20624f4c16d03611d062bc874089c715c427149e78a6239424f2c4b91b6911c62bf847093c700ec70f42c3839e0b0a013c1d7004d27860ea8e1293bf17546ea437b83b20dea4eec1d71b81276e2be8db293b3075c6d541ed83a607b21ebc3b507ad0f761da83dc8d3b133434e4139899e04e20f4c1d303d107ae0e981ea83cf074c0f3420783aa081a104c1d5041108ae0eb822a840b0754102420383aa080a100c1d5040113ae26484ea89cb132427244e9899213a2220c3b908810f661da83d887b70ed41ed44938af6124a1f7c3b707dd08ce0eb8232845b075c116423183ae08c2117c1d7045d12562bd8494892315ec24844978af6125a24cc57b09311d6e2be875a8ea315f43a847578afa1d5a4ebc1e516fd001e0038ba08583076416042bf83b20afa15ec1d9057906d62bf81b4835f15fc0d741b18afe06c23aac57d0ea91d662be875893ab0e5c71f48618da2218215dc1d5057511f611a847c93a705ac0c648038956200a4e7c045011106de2bf81b692f30f9428c43218c960c8247cc43508f122c63918028914b03a40cc839b036715fc0d948a39bbe1b8a43cc03f0111138e26486b709c521de35b86b30fc518ce3198dd28fdb179430447b78af60f8c28c47238afe1eda2c2c3bb0c4611da273c6ad09cd146e71187ec89cf131c2b683670e26051c39143499c1a1b920aac155069109b607080e5005105560aa89e504da139c28085050a3614bc29889e313c2276c4f386a5098e1d9443b858513b121de2ba857d0ada06441b286ef0e2621e443b887b110620bc41285830a7a126c251842b1162277a2c2cb7113a9139e4f189a104da279c4f281550b0a27842be856d038e06f447c8979052a05b45b8837913b20d9427387650aea149c0b68b7113b21bbc389887910f620bc2c1849b10d215f445188a511021b344eb83a30dd206c40da84710bee17f40ca80e513b6381c0148e51009e108a273c9cf02da132445189a10d3e1a9c4e9815b063e139c0c68e511076275c2a3807d13b627740f881af040212a408d8d069103149c3b28880903b1b3437145858d4a131c29387650ada071c0de88f912f205b45b889d906ca1bbc389887910fe21ec41b8869103a136409d8e5113b617f43744155869227944f486cb04da279c3af86ed1342055428d852f0a6227844ed86a50bfa161436f415582aa278a5ccc6cb0ebe1bb42b683670d4e22067148712902f21a436f458590d221ec40b887917310556136876913ca279c4f4815506f227a43af89d9037a25e41b286cb0dda15e42b681c711f239a414a873d1ad222041d4888310ee389c18f89d282ab279429386cb04da279c3af86ed0af2228c45289a1038e06f447c89790afe06640b682950c9616140d78e65139e)) (q (ReplayFast.packedGroup 6 0x15f42bf8aa51157262c1c98a48847b08f4383857b0afa15fc14b80fb156a22ac55d870d0ed22b02455c57f0af60a5c07d854d0a9608ec339898315662adc1ac88ab1f0108f611e82970af615fc4bf80d793f6035c47e423d847a2b1c586857b0afa2ba457a825d04aa2cc45728dcb0cf63dbc5974ae9961a0b14286850f0a2213fc11a823b04722b5c5978a9d0b7a1c3401a8b3503c21a2433d87a916562cc43bc845115b318343154ac7847a2b1c568c57f15a20e241c9838f13160d444c44ad18afa15fc4ce857b0afa036c5354ac7847a2a962be857f1f020d445018a0992fe0e444f849c98902369a3f7c7610bc71d7c50443518a9a152c3f7423d930613e42bf857d075a0c443838769047a2c4c2f183ab055e0cac17e82c5047608e457489c915b20bd45688aa5162e2c141a88ac695a32c2c5a98ad106a320dc1a881d0954b1c345a68aa504c6068c4a64b138476272456c820d16962c4c3868b4496a317a47c14ad995b22b7a5a0c06104092b6656a870d15b12c660308200847b08f458c4b218bd20812574cae916422ca43848b1696332c645948b170e120bcc5904b1985e62ba65ab870d0e162d424e4cae315da1c3457449c58a9614fc71f48c19182270e3b0875f138523064e48763138922f60d18b189157096c12c8abc866b15ec2be859f117a230446588d5115619bc251865316810cce1998334949f14945274f85930e02c27c1c205003e16b27c0c57d0afe27d44bf838b140526664cc81bd14e93dfe0cf80b09efb01647b44f7b870e0e244ce4f798bde08127bbc2590136087a0fdc05903f53dd62ee86029ee703fc0644f7180b6098c7b44f6f8e1a2cd27b6c60d1ed9260e2be857f13060eb27b6c70d0c513da62f081f8940f267453c81bd12d5260e7b483aa91ff15ec2be857f1306281c06b88fe92f715f42bf897a8bc715ec2be861b0bc619ba7b5c0a513b13da62a6854b055e0d6a4bbc8270f6513e62bf89b512ee06f449c43038bde2782180c30309f20c027b3c0a5050608ba059c037078637d40594f65805e367a7b1c06d00ce124a013c6150476009a7b0c5bd1eb63d7e6f5862a9ebb17742db8f071eb700d46cf4f598826217a7abc6530e7d3d561f084a309093d4e34a82be9e3300fc08a8f189ea319941f484909e9f15bc21a84b50c7a0f4c2394e238ebe388a7a6c4190b9201141ee4f4b8a4a128c2c14f498a4a15842c147358b621cd27a3c6cd0bfa1b927a2c88911162024048848309de160a7a1c52f010605640c64f41808a172420c83da9e7f15c42b98e169e7b173c2e9872c8fff12a43ff4f3b8baa0bcc3614d01802603225d1cba3042208345c54ba39a02082c5d14f398082023279bc00f003605823efc01d003e374a002c5d103d5000e2db833106d200143f087df1bd21db40f08003044100162c6858706620da43f08de90f9e078400282aa9e6b0a141014ca38baa07a207ec5710d6e03f43fa46e7859e328a2d1c5a30dcd3cce30d822c9e6300840b24f2f813e3c3c0634f2d8d560d22795c5d103d1011e0238164802f005400b8dd29e5315c431d86b70e553c9e3ab87590daa21c2792c59907b53c8e04980289e43157c2c14f1f8abe12a42c14f1d81e603bc0144f1b80963c6604e80c89103013402884e48e5f1cc4440872e9e2f39ac7554f15801e03220bbc51502ee124c789c43d00513c4624b84950a2a155c0db44618a5a1182512c65314493c3e023804b09c909b677d826c91031bd4319888084db09b4214cefb036a06cc0bb84289e1b374c3ac4f0b8dde1c4a784c09d01f13c1e3018f05904e1ea23ffc3bd07c2157440084570ffe1ff43f3882f07fa1b742c14f038ffa067c22b4f018de22e4277fc55508e53bf60cc81b281cf0fac07384929df706540b981b09d7b3af41e14ef9805236d60ca8db48dc71b8c6ee87189def15cc77ac6490e613bce3558e59028e0d8414e82da9de3180c03c8a898efe21122dcca890b721f62777c03f01913bb624f8ee3885a121a71fc6410e6127be0bb8e3e869314841a484d892fb190439647d18eca15844be42db8fa20b6a4c3cde90f0d25f63538ee292f725f44bd83930712261a4bdc97b071627ba4bec98d070a0e444be498d871a0e041c7898c9dd71d043d1c7a30b05179e2b284d88bcb179c2f285189dcb39ac76ac5c71da927367728eeb139a354a775c2cb059e336a772ccf71dca362a5c8cb910b050ebe2bf857d075d2d5e5a9870f16ad3ba61de84d691471bb4451873c9dcf1b8c2d1c5a30b0508fe11f87aa9dcb0b1c6b047d19cba1f42771ce291c4d3b861f184b9084d3b7e3aa87570da218cc3f18edd8d721cb276dc63f1b5d2e465c8882c9db315cc31f84729daf1a943714ed58b8a1cb2769c6ed09cd3b462c787e89d9f186c142822e9d9b1bc41c4873c9d970284117466b8cd63b2625a849490f3018443c4ec78772156a762c66913b53b0e33384909cab066472a4ec18d961b8a411c8230ea60f0a75fc70106ad3af63f887a89d7720d43fa872b02b23ae62e783da9d6f37243724eb5832e03bc0d74eb387de1462400c56508ae200426a4eb18d5a051c1b38c889d5f167435f4ead8ba60f5a755c6930d7d3aa604e80c69d4f1c043ad4ea587c61242319c63b0c653a8e21687989d43012c1ec4e9f8aae11e274ec04b1d37174c1ee487b87c2) (ReplayFast.packedGroup 6 0x3a862338ea09f83130423b47dd816a165e3c8862a8b0b165c014453d8a7a1f7229ac5850a693efe2db81e09daf148476b4fbd8b8607827d3c06701ed3c3e1de8fa710f50f4678780c880a70f444328f0f1102014a43dc49d10f538862b38e2089e317f42784fbb8a0e156a7dbc6c106ee362a755c6c10aaa151475583d30b9a11ca773c5611cf7149c77344f389e639ea19fc4e5067e20d2223c4470e293a9e33d8ea69bbf127c6ef4fa79f4e3eda7dcc3bd1f6f14842b284d492f31b644bc4f1381023c4a371c6cd0dc53ed62fe8a509f67355c64682cd19bd3b1635c86b50b59115e25084569c6b36fc2ad43fd8fce0ff26b5cd6b08a62ff2186c30d0a310e761ce8ec4876f0edc71a4fb18b9e171420f4faf8dae1d42370c42d0dc13eb63bf80789f571a943894ab386b62acc1ac4fa98cd21d6a323c6b70c8e1cca71fc6f50ece38fa7d3c80910353abe2c88eae9f4b153c24c4fa388be081a358c075095617f43584e898a423a2233cc4990cf2124a7d0c09d1f3f017407b4e8d80a23a327cec5fd00ea2f2a7cdcf3d07ad3e661788f97809a07b27cac09d01ed3e4e09982c09f230804101806b08bd3e3e209886507b53e360548232974310445d04e218a4238827c5c5d103d93e2602e8088941317541218a089e6b08e479a4f878ba6012c70b4f838dae1d6227fc4ff0ab52a06290852915013d16216849f0ca63d143a04f818ca603647714f7b8c2a08b27b7c49f1e413cd605080ca9dd3089c1ac4ed98baa07b2745c3eb0931397e37a87309cab15ec1f18b069c73149c2af86ab1b7938a61c48b909c07199c37a87510c661cc26ecc061011536f625483bd1b7a160a6e8c6ab09b1372e432818c9aab37742784d378d9a1b2c51c4a199a6e1a9c3528a189a6f287c3558a709a4f349c69b8d5506623592693cdcb1a620cb46934dcb866e0cbc6a649d38a5e054c4e94dc1856636926d5c5930b3618226d2c16b0271356e2808e5e9a3b109c21085c91c2d2f2602e803f01152e4e6a08d5b066235ea374c5211c051b8626385650ee113c637084f10dd12d5e3a08bc51dc52d4e0b7808103192d461cd8da4969b05e41d081b4968f155c0d74b458aca3ba259ac1d516a12cce2938dc08d63147c3584b3182e606ba435c55d10d51c462e98710965f17bc79a4b2d8086079a595c1791d152c4e1cb8e54908f15f442341df8396077a068c23b01a1138e29684e28e7b1b2c39e4b0d892e12541f58f1296171b5436888710fc61d5a583c4c91c710576352815d09a9120e25183e109052c163658e290b112166216885895eb06640d7471f8a3a159c35287650e3e1362575c8850e52162235fcaeb1726083c1088cb28b530ed42d485970a5e13943fa815b0d7d2bb62ac873095d72f2468e820b19d92b6e2618ada95d30b1c5d1434b8696156a572c79d034d10f636b843c95c712d41da83b91db12b6e1da83b7010e14c421048cf919e1d8c46a4ad78c820dcc396443d82e21462071c0e3087a124a435c51d0b051c6625c886a8e2313841ee45358e2214d438c4ad58a4e3742568c01901952b262558a50958f265c47581c712692af64fe8a030ec627fa4e5ca7d0ca6299a11ec23d02a9230646089ca847f028411f4ab983b2075c1ad4ab78c4216b241cc1cd10712a1e5438ad504162b8a559c2af075921e608f8878955f01840444aad8b3608ba553cf050c0100160248004954b02841154a9d8b96282602481ea93e70c444c6c5e904050aae34782aa8fff14a43ff49838b9625ee02181ea923f1e9c3bf807691ff01e43bf87a6847b0a4c11e48bd838225923e7c96512ce1d8c4b541bf8f9e25940df891c8f9f06e40de892a8d03265c49a81c5123d153652181bd12b114fe16e831c8a1f17a4030820689f3183c10f423d847a0db427c82c505d60bb416e82ef0a1e15fc4a689fd037a25fa287c57f0afa0eac28782fd0a7e2b5c5998ac9160e170401c868f025636ac0f0453f8afe14fc1c98389131514fe2be857f133a0e1c524450f8afe15f41d5850f131a25ec51c450f95ae2ccc5648b070b8200e4347812b03c21e7c3e682a903e22b944c0820105fe2cc40338af504ba2ada1c8c99b037a25a21a8c969038a24ba19ac7cf109908f611e84f90a9615f42bf853f066a19cc33b867b0cfa0a5c3988351075a260c188823507222d2c576820d15bd0e462be8a7f14ee1d8c53d435187220d444f9850e872315fc2bd80fb0a9a152c4c0850f13e60e441ab8ab9155e0b7c1068aac8a1f2cd4595858114ed0e465688390866b15ec2bf829701f60cd455e850f166227cc5688351141223fa287c3350a1e1a145a384f90afa15fc1d68983062208d4575820d15b5143e2bf857b052e03ec19a8abd047a2714287898304722a9c45e89688a1f2cc45688aa4866b08f419a89c50af615f45008a7f0ca629a219ac57f0af60a5c07d823d0a961434287857d0a7e13fc34086890d0a2acc0eb8239153a0eb41d5831104521da42fa87330d721ad42d683b5083e0cd254ec53f0a9a15fc2bd80fb0a9615f454e89f306ae0b8c3998768953b15ec286850f0a2213fc55b8b2b153a1204081890c956715342a5898306b227cc5978af5165a2adc2d88da91bb20b0a4f9c57d0afe2acc7bd8aa4930317bc10143918afa15fc5098981072227ca55dc15102e92ad603382009567)))) (q (q (q (ReplayFast.packedGroup 6 0x428e2b8855aa1430204212509f8a2610823a1c3890ca61bc43a142f98baa0be230fc5b50c3d42760cc8701073e0d6282ec5e10c22095c82e509b9a5e342412a8c3aa1334264656820f19c542660ed821119c5425e2b783c908e542566c48d3504ae3442849c3a501ea1d6c2aa8559093214540db50918d563a22847c01d004603e2846c60f1c55422e0ec81d706b93a167428804a113372472b508782da06ba053c0a701f137d66fa80b8a10b0fe4059443d8afa10f2356c7490a310fbe50c8a7b14de1ab450e40638816018c1f7438393ea25fc1c189f0a10705c40b683a69e6711741168f330ea142060cb81aea0ff02040428ee9805238bc774507d89563b761de82b08c7718ec76e41fd8cc23a92004c009042e07f283dc18520f507ee01781fb051e367a596c241165941ee02081191f11052e7c88317029541e62de8f5aa0ef05b457a50758bfa128c2d150738c6619cc44143398dde0d940c883389b6f06646db507187be41be2ac8b2a9b6f0e6c6db406d80da0812836cdd3110541ae37d83710e6118f631e85ac90cb21947ed5069817e0314014506782f206c27f3c3891fcd409e24f8f21204e20b2411c3b1104538ae715814c956f132c266854f0aa22ada7bbc60f1eed419622683f70785336601c82d319b13b9e24084b08a0b141418b8ee6a0af05c4298897899b316f466c42eb84820bac0f44f6d8c8611da773c395040e01ac28c4e1185b220da66ccf6d199737ac0f04cc58832415a644ca0113fa1d944ff43ad9c220eb2564cac9122131f62528a6498ef1a94563c7651dcd22f656381bb837622f447041bb837606f44884c5d8032004404542d785ae419463b82d5058e31f2629c19f03422f9216bcc5305ae33641688cc485af0b2416b8cca98a7314c62a82cb18b931de8328c77059e3222832c2d905a60b346a84c91807a00e464850638b0224426e1c11f007e370a830c09b0586417e06f878d0f7941760fc8009043d416e78d8f19084141662ac81b6a0af172430450558a620edc01480810841414e02e8f08a0a306540d74e6182de03940d740bd810e14c42b783c908c212fc029842102a60edc05e8e60a09f24040e38a1aa09b04ac0a4504ba096413462f82c91999413616982c718fd412e66d8c8b059a354a824cbb507f235ca823c01b004203e25a9c00f003605945a94ae595ca207a822c4531ec11f4636687d08b47149c2d15043814a08ca429c3650dde214a820ca8b10fa20a476b458583a616140f6503f808640f62e581eca07713dc183422b814a08aa6e5c52f02b2372a7cbc69505793ca637a876707bd38de2b88f291c6e1caa17cc2f91f2d40e602b802d020201e281bc5b10bbe0fec30150358b6a20e4819c3c30fd61eb2372c6a50dc939062978e40a063045404e808900523e7c0ca8da48463187411844879cb61e6c243502f83e209aa816c019040940ae01981a5016140a61798ed89447134c16c8a229d67117c759422d8c3a08b2813c5770abe3a8a812c5710dea1caa362c4c9099a1b12811c6d70eb5121e244848709ea1cea810c45d0dae08cc30e8750a03f14540d7448b8e822f14245501d82da06d280dc7010ea13fee4a88a1b037a2612144c31105113eee01685b108a6187e1fc83c285130a24100422f8c3e08ba3e8c5270fa13d1e2948f46856f066c15b4f8d8a3a3fea540c52715012d1628f8b44979304545e44b538a622d4a598c19516613cbe30f8f8c9d7713247974e358ae23aea001c2c7000505de0b981768563147c1584ab9886e188254fc4350df62ae431f84b51f762a7c39985d31c69406632184bd08f1405e1f2841ea02b29f43b08a7a9d1710d47454fbb8e0a19842bd8435096a3eec6f34dd18a4e3742808c6072021404e0808bba870f0e1c51443938726388a808c6050b593d560698f54a01f10e4055500d8c8611e423b84371f1a38241274ec789963b1a805c6671d91402648484a7149921de37a87670ea2199c331857d099214bc43b8519003a0fba803c4af09462432802c5610b11400e31f84bd08e50ade15b8da4a00324545b3890e9fff10d424a4ffd8c921cca6e8c55d1ba13fee2ae84d4945f129c5174ff9886a12d423c4ec9886a3b226dfc4c90af610d425a8f511b7d38ee2bd8e3a87ab0f542724a9f8af610d425a8f511b5e18f431a8a9e8cd710d43354ff79af61c3c6ca4ff58fd62102259c43509663a927f9c6ab1f7138d62bd8f51153d36fe7a78e34953f16b46df8a9e9fe310d425a8ec29fdf10d44234d17896a379a671cbbf19c6082c68b43e987d214627f6c37102a93fae34f881c9e8b157c7a24fe990c21f8a7f3c6f11b593f9618f895685230a440aa4fe38dea1d9c3b74fe18d3e3b02275c83509d614b442f4b0b96161d527efc5cf1c2d3f7602681648e23013c3884e918ae63a423d9c7e50f653f6e2728e0d106936b63658dac9d2318fc7484dc182a23702029c53102b2014a7ecc1450ee90ae635982b89faf07640eb83529c7b1aec71e4fd58ece1bd472948338ff220ca1ccc6d707313a9e53681bd12c50e661cc8ea708b93f4e0de895e9fa31a9c40e4fcf81860552501c3871405130e26184269f9b25647e5c1c5124d3f260de895c9f8f0a5c0aa4fc58d9a39ea3d7ce230f5e3882153c069054d3f0e02e80289d2714a47494dc18336370274bce9708e9) (ReplayFast.packedGroup 6 0xa043d487790f4e1d4c80a8af90aa2153c26684cb0992141c33f867715fa2bfc24886210b7a419456c908f20222bdc2218872a02b1a1c7504ead863e2d4a750ca8515f63ab480a8ea12181405657d8a85005e08442e087a9104e16dc80a8af90cfa3dd457f50159d5a2a1401782110b821ea441385b702aa043c0848a971562092c57e9037202943060868a969d5b2a1401782110b821ea441387a70efe16dc8608af91d5a19f457f4ead950a00bc2db82110b821e9c3bf87a9104e430457c85dd0d123ab2860c3fb00f2015c02c8ab1202b2b8487085db0c053ab65818551099a13242a08603078e0fc41fc8b0115ee174c75686bd0d86119486045c19b3e07742e085b7058a2c048648afa85030944140827915fe3df45704ea189923a82541ca83202a29d275ec3f91d79443e177910ea193133426490c8a2332d3445e511786560de2750c3f107f20fec57b8ea115f144562698b00a21f1c948874e978a9e13242a08e9707b13f0e01f84cb099e02747e144ff89fa13fa1aac3c306aa12c2408c10910211e3e082878e9023113440851138bc23dc4888c7b30cb13c1e2ee802f04220fec7838d9e966f114c59b510f8b9a1b12886c451167134560f885fd1a293cae2fe8f2a95072a0c3b1875f14ed379628f8de4a2170c4c18a90e68e9f144c3a78490891b15ec283848d0ab503de05280f6a1970e9c7d783aa9c3b0b1470e82d6a193171c3614ee78ef218ba1a6c5e103f50876308825704390d2e1a6834a8f1f016c3c74811a0ca0fdc6f988111dcd1e3e13180950f1d38b63698e2ca0e724ac48881c312c93afe1fa886280c70f94204806308e525060cc8ebe8f47158429387a312813ee63528fb88a0b145c28250618ece41ca81ac25d20c13af601890348dcb14843724a9f8ae62a7a0aec56702b9218e01e8ebc8b7f16fc43145238dfe432a0a0c523028114ce3b185329e671b5c79950658b764192802c5bd0c1536f62af8dbca0070a2c86442ab85a20aaa19ec30906793e8608a8fa09cd30b4c41b41fd887607f201dc5bf007525063af8e688e071d9c4a042b98e060ae27b3c043205109361218a9c800b0934002422f815208ba571c28313c2166c7b34a9f95c62a7a701c7671c050576290815c9c6b14bc71a4e158ae6400a5e2c76120090ae636982b8875f2f148554209875e08240358e1484db05b47a1826c8443183c04c87e90ea61fc43b6884f0f160884317836501713af62e18ebd03bd375e0308dd68607013417881e6851b0a3418151098b7a367a1a0c2e5130e41e2172c03508a2041405a413785ca0d0409b837a99ef0b341688cf687ab15bc1ea50938afe156c28581b09ed716f47b24edf8a6202140c64287850e3daa340c6130c960dea0dfc1bf0d01384e3b38ede8cdb19b40b683a501ea424c0db85131c25441e37a87670ead441634f86a521a6243a410cfc71179059e36681671041440e2b88ec69cfb2dc428b8e7d0cf6214287fd0ff10a1440673e90ff8a2e2dc287ec82d13aa034c2434e298d9638a287dc6f1070a2e42714c5270de21d8c7144d9d8d4a367287cc531087943de07490869edb13040618f6ca1eb17f45dfc075177d43ce297857109c943b625e8643212d41067e390ed1129225e3529040902f225444b81c311351c4e3898729102d43c60bc81b4a1df0e8c1ef817920b136f628e8dbca1db232c0e3889aa1d715643954ec78df63b1a874c52f09c93b1e2bf81991d8d434e29790d2a1cf15442a585188803149420050e58c1a16f4576c6291bd63d9232ec54715d9196e14a88bc8b17196c2c5865ca1c7071c48b4a83a1c640545414ee59dca1cc2871ca7f0eca29e2870c27913c1437e3f287be8f1f18343c74f15846a25ea739c15b08c111662bb842d0f321162509c09d1e2a3c22508c75f1c461a947394a0f941e1d8c3b28a12941f28443b08a0e91471d7c45150dd8c960c8a7a2c38f1e89436e1b78772a1b303d433550d7828e15a43659090a1ab155c23950d382b613a2868c3a5203b03a480e44598ff61162867c16d036206bc07483a896a305b45a846e38a421a9437150cd8d9e1d02147c28f1ec93b6e1d18f829d67385475942db8d560b6a403c5731db51b762a2862085b739641b0814705b50ff640386dd07f9187e018861ea197197c31050c9862226026dfc56f1b7d37fe6ff8300a18f06240c08518a18b080c4c086d511051f6e3ed89a3060141f60a390c49e57159483e4ca39e56328c39650c58ad23cb2861c4511ec1430639882ef0e551cbe2b886f50e5d0cf619e82dd057942fe2338ba0a17b1724743505f81360974240905f0445375e13d8f7892ef177c30189771bad1e3e2f0848101be19643f2878e8ed7073c04d80570ed53aa629787f4878b00fc08f8ea8807700ec1e250bb80be060c04450b984f60812155c12b05550d0e04e8342a16f06141944eb9808a3ae2431c4d3007604ac34782d110c541ae320906aa16b1e2405a50b384f23e9a853c52d011d2d168538b44a1632cac2ac8e80a15f03a45a650ad93de1462855c3e1094a1222728c6531ca11cfe378873e8a731b3c39d45338a4e1b2c29c8533172142a6365873a91471a9436588a2a063017401f90308e773d2c329882d1cb61e6c39d84828283050426b50a7902a396c43d50a587361aba2b5c0190191115e2b580af08ad)) (q (ReplayFast.packedGroup 6 0x1d3437a8559125e227c4f4899a913f1bd40de8a7690e7071437a8a768fb7144c3ac47a58026022a3cac6f5143d082622f82088eef1d146c546c58ab22cac19146818a7a1f6a265c4cb1a11184e703818c867f14bc19f45c182da0c922dfc55913d116be12a825d1a1916363a281b08a7b098c12b8c3120863492265c211194d10761cd8e94816b02d459b8b3e878f16f4665862a85d716f47af883685531bbc0c8853d06750a06209885a83a3165c05d416385fa0c9a0a4cacb169e134c59c40b5889e4432005c00b15a6052412085530aa2133426780b505be0b0415f830906b102d60058ad30292091457e824115e2090c54b80b5150a15442a784c90a822bbc0b182f105e62b0c5808733034a1c3c2df8af71d1a1e5c0868479097e239a0b1c00b15a605241208af115de058c1228afd04862a5c2a785411c122bdc23d8453142d058e0058ad305920b2c56182f9160105260058ad31c1e2c040a4800b06062b4a0a4c00b15a613245618df115ee134c0a48afb0b962a741758a9715e206944a341499586002c5698df115ee134c05a850b09fa063428384fd016a17dc2128a8515ee0fe4264817f126502d60aa800b15a602d4561804320522c042a8854f099215041218241048a2a5c5788afd0e661c3c0d2897509a62bdc7468797082611e205ac0430992133c178818502c5002e0058ac31d420a02005c5530a16002c0d78ab1078e2c0401c841d15f605542a884cf052602d4570820d0bbe016c2e087a10f5a07e45bf825f05fa2bcc3098323074e0bbc1ad40b582aa0a4c140800b1562375c58c8aff06222bcc1328af30502375c57f83c7160200e420e8afb0b6e154c2a882fd06162bbc1ae812b059a07843cf87cd104a0744154832d0b1a2bc42d782ef16061c841bb400b85020f1c580811900ba107457d84cd0992002c05a820d01122b8413c90e11632164418f86c2816b00e42e087a70ea61e943ca800b016a2bdc14083c71602046402e841d15f616dc044808b02fa0fc41e181491f862a5c0cf845315fa443c57882d3126e41341718aee829300e42e087a50f2a0f1c58081d915de04ac166889f02920bbc0d08af08017132c05a8af7050200fc54b800b08a61a0c57e400b80720554140811900221b142e087a70f121e943ca803f152e067c2a080b50a9e1a041f880b90016023c49e817d08f6092457882d302911b1620e8afb0502154c285820d15c209e48598b19062206c2340c0b515ee0a041e38b01023200e420e8afb0b6e133c1e188630ea608343d38ae103c242cc16282cd0d022bba265c0b515ee107457d82810a9e141c2a084fd15f2107c1fa84cb007e2a5c23a819f089e25b2265c2810232017404540b582aa0a041e38b01023200e420e8afb0b6e133426484cf008a3a6c2e984131c2e2be422180b503c20b1416682d30d8a2bbc5788371058102d614080450f4e1ea43c48827016a075455b8ae0816b0a0443980b4878f0a041e38119099516660228fde89972ac41e380ff0072107457d85b705b207843d387890502047c54b80951efd0f1e01c841d15f616dc16c81e10f52209c3cf8e0b0eee2bdc2cc8a23078e2b8205ac2810996133c02e8fc300522a5c04980b4878f107457d85df041a2adc5588f7115fe19ec1e38b02956f0a04022841d15f6017404583f112e1288e140804503aa0184045841315f2288c0858ab69447132c2678281008a075403080290126055420e8afb0b6e07843d38789099202d454b80bf1c2e164451145998502011420e8afb0992110c42d8e171fbe0fc420985910b322bf457c8451152e3f0c558810b12e22b84511c28100c2081c044831f120125c62db820d0bbe180a3bbc039083a2bec2db82d903c21e9c3a987a50f2a0a0426989e300760fc422184c91f5a243a20ec28109923d3457b803d0b8625c420e8ac314463a5c58084d3121e0b640f087a70ea61ddc4f1803b08860fc47d6c08f18ba05f40a780af1dde2a5a74bc2ef219110764b8828109923d3457b85c3007a055426781850082058c04782c507e210740f08af90f4e1d4c1e1844d089e2bf41258a9694472bc44b8828109923d3457b85c3007a0b4c0f087a50f2a288c57c841d011e05f40d0904d029e2bbc2698b0105c64322511c49b02aa0a042648f4d15ee00f42e18af105a607843d487790f4e1e244b881db14463a5c33f824e9d2f153c2a0803f0496027423980c894472bdc5588a23152e092c57e844d15b219dc57f4a23820a02548154971850213247a68af70b8600f407f8e97152e3a84561897115e20b4c08c812503c22ac457c87a7012a113c85a4971850225c40928af892e30a0474b8ea115862a5c2648f4d15ee067c2a785410936113c23a8a2312e20bbc88a4ea18992133c0c2804102c13a5e08f828094470a042648f4d15ee43245118b00956f2ac4439cfc302222a5a2e2c3f1011d0a062a785070a8213f45428ea1202a2be41408ab102123f1c43985c50b922bf42398af7084211341fb891890e73a84542887304162b842f481d50cfe19dc55b48739f8e405457c8a8505022ac408480570a0e153c249802f0b8223d447b87a709463eb2140d01515f23a84542802f05762b8410580590b821e9c3bf828101fe045c03b807902fe0fc41fb8ac315ee013c74b4281950a3a8415d8ae1041600bc2e0879f1c16) (ReplayFast.packedGroup 6 0x114c6c3501f82d20c1a1b7c39f06dd40561bf8e4c8b0b16142394ffd8ad2051c848406387c6018a0fdc20b03f52c368208b0c9fbf16c456c4811806220421a0c09506811e8e3b287a29147148445145058a1614127e4c20f206d0d76380835c8e9b00bc3a6479588a61e520a0c56902813f0e01890648513019c14443d58a5e0f527d6c04b217d07f625c81fc9f27198c32f85ada08216b2371cfd720fd14ae2b386e282cf14ac0b342e5812a0b924e4c25d13913d1603890989ce317747384c85990a067c5ff4f3185de3902788c6d91ced0f4604f83d085ef118417b88189cef144c3698e769e1b120413191129dcf3b9c3d44efd856636d277ac153056d123e858848f03692bc60b883a115e13bc631f84bd1d42425a759cdb50c253a8e297815b1c82184c1718db488771984114843a87d315ec36c83e89d4310e423083c9097a054c82a461382da1c8c3094e97a0824182397c7670e5d2d3644f8b4c87ab05641ea4285850a19ba5a7c653169d3a560cc839b21161072745c67d1af5227e0a9815901e1038e0718082888305b4391857f03321bec7078e610ab6227c2204b3781d205b459b4e7f8aee3a8a733d0510105391625c81fd1ea23b12709cd7519a208346834e0f81d641da6ffc54701e206ba036c51908be01b26f2c0f5160135463038dd292fb0dc44be4d4f8cce3912692d0c51a210dbe820836e9a031b5c1d1906f0eb50dbe380836e99ff01743bb4ccb874a24de77d9041126d1abe357885098630e7c4ed4c0d8a8618825dec7590eae145c82c46af873e145c357435d873e06641ae4b7f807e317406445a98b52093a5a7c0d9205d2cfe6f590049673154c0d74b378a8e06ba511c3fb14452c7e2a389e896373ad407980289617199c25d80eb1e212c0e3b3910086df0dbc70940e581ca01ba580c16d21492bfe1cf8efc8287050c5364afd8c1a0baa21dc43b0c410ce619c88848ad7003c2b54afb86ae124257cc6cf1e890d5e2aa855706ad2bde25a88071e7a263a1d7c7430ca603641d74af388561bf229ec53d16152bc677d80f103692bbe0aa81c7052e243a4e6c3731fc5251e02e8e8a913f169c014474b9cd61dba31ec3a30a7a0f7a31aca730ec629ba2e0c0eb2015161631a863c891b0dc444f438d8ca6121a112c36d044a42720a1c1c51251029e03485070ab61234053413f827e050c48e436b942a287c1b28950869f2ed466d82111b0105de0bc81ae81070ca42e080eb208212ec0b68ae1035e155c4a3808302ee076425d8557128e020c07386670b0a0d3c0c282970ce619ec32e8a830e950d3e0ec8557128e151c33384bb024e356c14b86730cf60dac32e838d15060d3c4e688ac8107020c7a18127008e356a575ca2114361d8c50e49c3938626ea572c66715c11706075829715ca05e42e04ae595ea0dd2570c0eb0976125441e8557203d05de075802902ee2d1c0734ad3936e26d43b189ba95872924521876314892ade2a3835a95631b342d14a9d9fd241b254bc52f030a2192545c6910db52a160078019019d288e02c85df1de1285e37d835a933f150c2a380aa933715946f249998c22417a370c5770dc1263e2aa8f511cd525d626490a2928f12ec2494941828e15a45728e58926f03c42144933886a3d42497c0111e61100e2c8840284d3034c10a826891cf42c414681b49163117c5a048af80423402450c5590a8e3bd239ec6ed15d61cf244fc6fb0ae63ff2439c0d91ca10ce66fb83388183155c2a380c1096e03ac23a8045024d202e3528dbc871b10d473343878ece2b5a1c1c383070e0e041c6898a870f0e1c4c447e3873e25023cac5bb006e0f0a3bbc0a501f11d6e3ad867b0ea91d362db82111b3d1d2e82588a08e8b184412b821e8dff3f244c746fd8ae611e2340c1171e1116fe606810d178d16a63988573019116365d98bb50e122eba19bcd69066e354a29ec6fd0dfe1f8c78644cb801e39fa19bc3371a690cfe1c081f11bfd0c966aa8a8a857b132c5c641b9837216342ac82bd05fa0c9209fc147027e24a215ec1bf165624940e28a32841305c4759831c83730af42a286f50dfa0cfc0ac81530e023e4c29785a90eee0ddc2c681b90b7e20841b286ff0e0215642aa85510a8a15f40b68b2b13d206bc3a2874d0e960e944058209208601a429e81c70d02244c46688b08d031d943e8909513e114f651989fd053a353c29e8cfe857b1ddc37a870106ee16340dc85bf06ca064437e85590aaa1bac2a283ef0d822c7c58d8795165627a415e87451aa2362c340829d0eca28ca3cac8bd13321e544ca8997028e1c7a3cac56d037a29b40a38e59102a207c34d87990f3a21f40d38717015a188c2258bbd14b91dde37a8a1d0f2a0fbc36086f50e020ddc2c681b90b7e0d942ac8ffb143627a43b287768f2b22b4457858d0dfa1bd42ac8545067e054c0ac8ffb209e1b160b68e6111611a0650e829d146916fe380858d14861c040de86c5131516362ac81b90e0225644a8896712ca1f444ab8b2b1041050e0a1896283731bd44b481b9113e05b42ac858d0f2a1bd43808a4706c20ddc44f88730dfa1bfc3758edb057a28dc14e8d4f0b7e0dfc1d2880f0d0228022dfc89f0b7e06e244fc6f514ee1bd40de899a8feb17242e387f48373227c0e288e7113e1bd40dc899e91cf15645958324913f1bd4497487390e6))) (q (q (ReplayFast.packedGroup 6 0x25e6c381d1180a025c6bd845112bd025e0e88c051b0e025c09286871b0204b466d80431eb235cc22988e3029e0fc43c8414f81160174472412d92ca025c3438d8103a230146c3812d07e241fc20987911ae504b63438d81024a126c5928b290cfa3624096820d011e34440c5818300c2117c1038b4121c24462096c5dd0c1a072c2d8807120f23d747b090450f3e1ea42928d730ef2209c79080451c1a0a9430088311b161f9c35083ff0766163a04bc1d1180a361c5da802d012e0fcc07f811d188202543438d81025a35cc2eb8e8d1c123e6426882c5191641bc0bf87870f26053a1f9c09703a230145da802d1b0e0fcc6208101111a238c2298d731be2382411a82f105be41bc69a8c8b1aa61e0c095876a87e7025c5da867d1b121a1c6c08939041e3444144847d04f2019c1008d691a6a0c2c12d833706a6252a04bc1d1180a361c04b81d1180a361c1f8884507e635ca0e8cd8712ca1034091811f1af62ed40e88243049a36041fd8df11ae6108c226896c8e7320446b9440d9b0e25940668239048634d466d87391e3200fc0648b7f01461e2c6bd88db081a36041068d5512e110366bd89651e8210346b98493089a25bc25388e291b7236c256893c8f17378c5684739819a090c66d82391a6a2ed40e88d7b13d63dac3cf876d0e723104161878a8e7303341218cdb1ed61ea441385bd1e361ce46b949719af631046c4848104ba369c42a8dfd058520fe23f9064800316dc2ef8971107e210470587a103f200046cf4df5862235a26f1c11f007e2c9459486871b02083468890bb10f201840c5808b1f46102c593c3190a312b4601f811f1e6a34d42de860f0d0e360456883f1082635cc33e81df1b122c1e3d488271ee92b463438d81007e047c79a8d350cfa36242ee8bc9011631040308e2b1a212a26226886293d71a1c1a747398d0e19f46c08d8907f23dd20e8ccdb176a2c94594849b13d635cc02581d1069e082c85e8415080e344468e85e90a0a2c1c18c8f911f460a541498ad083a3012c24d85bd176a00bc7b587a70f521dfc3bc882703a21ce42c885c91b020fec7e4860300f234442ee80552172362239cc04b176a3a1c70b83f10a5a01e402a805700b2310468882bb04f21ce434041d181fe12b479a81d10c5527ae66d85bd176a0fdc2268fc310c61d4c1a7884f15b219dc6c440b1816212b405c497b8d0635ea48cd0391512180a46bc0990c1e322c31580331bc5211666d83f1108a35ec2088d81069e19f47ae8d88908b336c2de8bb5005a043c2288193017636243c38de91b3e19dc1a748238ba209144bd47918f2a1d4c4278fdf0f1719f46c44627806e37d41e145ff822235ea27dc3bb0cfe108a225c10d017502ce087844f01650fce66d8bb5006e114c3ca88630fe20d3c105878b1a2241bc15d8c408727046c04541d18c1e34d20c9c0bb0f222b6204bcbb503a235ec343867d1b12025c23f8fc7098904b62d884532109025e3068d810bba16c45da896516462c9c2ff8d7310be336c1a78f6b1ec243947ae879f0f4e1ea42af844b1e9214941f98825104e20b441886550cb218043cd86cb0dda38a41c984fb0f3204b404b81928bff18342ee85b1005a114c1fc8fbb11ae1fa43a98823104a213c42286550c4e17fc36585610d4239ea0e8c10f08a2074448c829713d50746228810f005a0fec1fb8d811ae619dc42f8d8919b618342de81d0a0c3026404a90611a69422e1fd83f71b0242f46b9508988a2113c6c38eb91ae523a633f8d8091cb040c62048df91be239432988e8a0ff11442298d7b082635ca837c095020202c2836ca3313fa07c44da506587e21312830c027188107ee2de81faa0bf297453683bd14a119a61d28669177941664ac896b070a255a815c0d912c138964ac894d0702255a30ecd732056301206bc61d2085035671280d701aa036c4864e2591d6264c06c897e9aab375c688487d929a25641c4896a903f259c35289628f3b1a946aa469b9e5e389229dc5691c42207c34d879d10fa069c29d8faa925324a4352892c86731f641c28338a0a3290452286a5148d413e1c78e8e9c87390c3a04fdb9cda265a2c4c5891cdb06a441043d189920f422c4c58902fa0ca22c4c92b0b12055450d899714f229d43658fdb143629e486e8a430b7228cc46588c70f7239b2278d08909e139b653c8a430b7228cc53a86cb13fa0e247668887105215c429784c90d9605b42bf88cb118e372c7368a5109c625e47788a5d1cee29945ab8297122139de25c8e771ca939b63658e6d13693f6e7fe8a6c9f6f2c6c0a98fda96af194c25080d916ad2bc62fe8fe68b1316248278af089cf1bbc2734af1932e24ac50d8a79148616e451988cb118e29dc3b48a750d4e3edc3dcc3a102da1ee46e58af0a09f16244cb8b51125516262c4905114ee27f450d8a7914860e248278a74a0a3192c4cb458994ee27f450d8a3314f215b41c78e8f110a1ca42c486a714e9413e353873ca09b0e3c39ec56d0e7940de05789ae8a7f05e41d186d70a7d407e297818c8987021c26148078ae618fc40384b31ff23a743994ebb90523a4a6ffc0451bfd10760cc841c913f227c230487b8c2201642f082570f6707e43d986568e6b03342b78eba8de70b746da429f853e1cd21fecf0f07fa21ea19dc1f1060108663798219067507d60fa901ea057) (ReplayFast.packedGroup 6 0x23aa0bfc3f107b502ee1418fa6812717848888f7c809b01343398092812f00fc08f90ba8127013404b84431b0e024c6c085b10062301405d817f176a064c23b85d71e2a3e6446b8d3482ff05fc05d8097009a361c0498d8100623014221802d041e3444146847d2006310469a8d691b4637e47bb417f8176025c0268d870126360401885b1088605fc5da8dd7008634442ef867d08ee175c78a8d350c1e38ac3158c41109a046402e884301160fc4301417f812e01346c380931b0200c460285b1005a05fc68881931af6043c51141938cfa01320bfc097009a361c0498d810062301401680bb0b62110c146847d188234d4837860f0b2d02ee0498d81009a336c05d834f041a355205dc097009a361c0498d810062301401a844320f21e9c3c480bb0cfa17fa018c5b1088602cc69a81cf0c1e072c66d8049048600c450481e71be2362c6b983b100f22ed46eb8d110bbe064a03ccdf11ae6083c30f8d110fd2400c18182df0f9a322c6a98337055500c60e58cdb048602cc69a85b100622ed46eb8d111be235cc33e8d7b07ea25dc0bf40318396336c1218049088600c468880791af63f2442087eb0c3e074203cc0b31a6a110c2338d731d7a09541a18c40806301c413d85ef051a08146f88c4100aa35cc824861f00621fc43c0807902123a2a0e5c0b31a6a183c22181cb176a375c688820d1bae34442ef80b31a6a183c2d88e2b188218ac4268de9221200e483d8c8a839716c42218f5f0e9902ce13a861b016d024e33b804d84563604026809310462ed412280051be230146b9904920c216d4059897a82bf170c01e820b00b20fdc8198f6881bf015c08480de8127336c0268097088608ac6c085b7012634d40af8d11041a072c60283ff130e3d6a0e5c44308d211bc0e58d7a82bf01340af8bb51b12184404b8443040e301483083ff0f061db4161821f1882094412d8df51569081e23483f312e1057e04b84430e9a1e9c3c4875307fe187c0af409399b608ac6c085b7040e01346c48097004e31040498d11041a3dc43d687a103be3d6c0afcd7308de3012049ccdb1b0216dc04b8443164a2ca4137823f0f56301400c80110042024c01a80b90f0e37a46cf8fbf069e0b1410282010be20c2c18b806d2096062c0af422b8cfe0132103c04d0c86025a0c9c30305be081c64540b1976a02c46b9404d9b12361c04b8443009a36047ef8849109a1db46f9819304562ed42068d11089634d416187451882026460282430789112e78a82350baa175c6c58d7313c60c0c645440d80862c94594847d00c234d41618c410232438413c8f8901162c640b8853108bd08ae0c98d89012e110c7ef884f0f1221346f988431092382c5928b290c3e35cc2068d11041e3f2441c8f711af6094484a82611882116c23182351ad20d2c115440d812e110c23e8df11a6a090c6028099005a02e20c9cd89012e110c7ef884f0f1221346f488490eda382c66d874d176a064c69a82c318820ffc60283f31a22083482e43ff806a368a1f9c27903d7017434084b31791064e04b84431fbe21346f48cdb0e9a2ed442787891092382c0c98d11041a41e47b88c05188208e41e2419399b61d345da8097088609bc1be8b19016e301401a8fbf01720254620830b20f6412a05bc2391d9501366c38d89012e110c0c9824d0b9630140268bb5130640fc78a8d35013207ac68887450f7a1e2405c80b7006600dc07f8c8b1ae60be47a684190ade390404741eb8bd207361498b40809b09346028d89012e110c01683f30b96183423e82351a2207ac4f68df1039a17840268d7319160ec42dd82f305be362c103cd5313c61a3c76841939b0e362404b844319b6064c5da828f180a00d410383f39a6a026405c87830eda0b0c27c8c4105764252103c0971b12361c0c98bb5051e30141c98d11076631043c782068767046402e82730eee12cc04586871cf10e4e2f4826f16810a3e66d85bd0c1a110c6e18d35051e31046ed82c2851f16f45e483f1083235cc0fccad9007a146c1e1419399b616f46c481f9180a0a3c0c98d10851f00bc04b844304163d943d387890895064e66d802f0b7a025c22182bb188204040c942078d0e35ea0fcc5bd1b12025c1038d350726344484a80590416178414781f8872716f422182bb18820b0c3df877915b1081e11c82071a22082c4d0420784720aec1378c41131a0c446b48265127d072e75f8d7282ff0f14620414f80ba0e4a096c1851e7102c6824861f1fea3dd204bc097029e208c05881cb1af6081c04b814f12ca04b44a183e3095a237408c8673107902c60e58d7b040e0fc466d8097029e05fc602803520c225945928b29047602c469a87870f0637a441283b31ae63d0402284171b0216dc7ad820d1a22375c6c489c91882046487090bb08bd0ece2e1844f0c4d081e04b814f02fe301475c90891ae625b41fa88e882ff092c08f80cc829f025c5da817f048a001460281cb1af6053c27d81d19be235ca0bfc09711d22ed40e58d7b03a23014087809720c205fc66d41d1839635ec5da8cdb005e025c12580cd01fe045c620805703a20fc41038d81069e108c03c804b0efa033c3398825014236244e48d34840f19fc04b41d1812e072c6bd8bb5211619fc1a7893a83971a0c04b417f805e3e143a6414f90be35cc22783f712d904b64a1849f1289)) (q (ReplayFast.packedGroup 6 0x31e05b8a8281470a4c0518c88816f055414980170efa1cb40588f67014502c6050894c814716bc33b867d2136028c6858bef19f21a5c5c68d070b6200b404c860f08a21f72051c20f04bd02864fe81c711f901e63be872d00c70bcc651403184162ed200bc017016608e40188d111b12018c08b8123052a31046bd822f04c6120424a89fa80c702cc6c48d87014208e40668ded018e110c66d804b007e16f46b98bb5041602c46c086871af6057c12882988063005c11c80b30062045c091811f052a1a2c05b822f049a125403c822f154a02842378a8300c62a1c3ab844b00960d2c23680ce80f308bc24a80a113ba1a2c3b780cf0096018e6d58063107208b2031cad3157a252c49d8581009329e43298a648063005c11c80a1019a02cc018829904e20e7454140318ede1dcc1184017802e09341218049141237c40f3834300c6361c6888d351b02362c6b98c4104aa00c4091811f052a1a2c6bd8bb5134a113403c4031848637c46b9824d1b02361c0668ded088600c475e868b176a12f462e4063802e090c0248a090e5a0d0c6f8824d00c6048c08f829508463224237909b0c361eb2031c0170486012450483430e5a0a6454186691179005e00b86770cfa018c6c38d111a6a336c6c08d7b0c1e177c106803103a226847158d73052e3c6c62040639f8e1fc400b867d0cee193414c80630cbe199c33180a3040e32242378e13057a414c431909b0216083461240a3a08238fc3968fe30ae21a7c7c380a3007e03240118ec501ab0c8c79488bc81470af421184fa80c71fc400b867d0cee2a0c5698abd0e5a197415e8097007e028c3b787730ae615442aa869308e603545e490531f123e8403184170cca1edc4f4910b0db50356446825281470af401f809716fe3c6406488632136028c1068e65184a06bc06a428f8e961dbc2b985951e7a15542c240178fe2005c84a8d871a22336c6c489a513fa0554105820d052e2ed46c088fd0d0e0a3c6bd84ad13f120f649c89b5038e23ba00bcfc70fe20a644bb868b12f620f439686f51f5e410400b86b9064520f6237883d191125ee55e883d15a525de14c8687208225dc4bd8607002e081c64485af12da044c3e690531fde3c6200bce3f1fc61bd444185430c42374c00b8023019125ee4bd8207191216bc4b68bc902261f324bdc8831daa1fb24bbcabd0b5e25b42c0891102261f344b8cbc920a612cc78c445d8bde2cbc102801908ba27624b7c11f007e376249dc93b17551a7634e8d0692db341c69682571af1252e6868cd704162ec24a2c0670eed250e103893d927a24fe2578c7c927b29342538a508f9b2e5c3e68bb0927733441058d0691d72eac5ae810516c904ae0958d0691af1f7c6bf8c3b04ca358a3f4c849109a1db46f486810fd232dc697821103bd1fa63f4874d19ae0b0c60f47e99afe0b0c61d46818fd22ec21fbc0670d01094e12988d683cb1eb421183c514960fdc0f28d7487ef0fd41fb8bac8c37186c0f2c1e5041e341a30dc58107ea29421ccc4ab095a26fa1abc5ef0c3609d433e8981040a400c185801913b20e641ab8f630cdd23a64748e4b11ba08342288cd491d335f42288bfe91cb081c67f876b8ed6237408288e39876083460f48dd97ca08345ff48c19386230212fcb6504aa2e5a129c25f184a094c616425f84be096467c48db8b221b0a46bcc371a060954695488d835e0eaa431ccb7194e095460f484584ca096469948439a5e096c6b148418a96154443c8b19168201840458171083625e241ec2bd0f4216ba3c0c103021a2d922ffc78117dd0f163d683c50bfe342a3c3ca5d14be1d9453047538ea635dc3c38c00878b1eb41e2820f1afa114c5ff48398a06427a3efc7df04222ec45b28265174d1f7e66b8c1f04ca333a3d9c2ff0402080c114901b0b221f7a15ec7b305791e0e3c1820d1afe098c61d48118402080c00c8aac845b1d4480d822c8eaf276c11687568fe30a4c0aa47b38f6608341078b7a8fd716dc1088aa70e991fa65cb82c316c91f9e5cb8bb104ba2d923e6c25717191ece6698bad041634223d6cd6d1752083c68247918f5a1e4468682531a651eb66958d6704ae340a3acc44b0afa3e0c3ac85031f211e865e484b920a51e4e55a8edb21651e46130825b19f11e2e3068629054a16f4669439d873a08c43ab4787889e35ba3c1ccd704c6307a3c0cc0304c62f523bec24f02a91dae5f7810518491d4e6b58451089a2fea350c2bb0bd22d0461e8baf00ae120408490348d3b044c5c646979a0e2e340848c248b5f16bc6868cf904ba3092347cd791a5a097412b8c390576341a2d7c68f0b5e095c61f468f9a66098c616412b9af2098c61c400d82560032313c6970db5180616f869c811b0064008808c8bff114c5f745eb85be3fa22f1cd4b19a20b3464145c38afe42b22c7c9ef036d146e2f5866e807737cc01d44fb935e26cc4d689b71e1e26c2142c61b0bde0a1227cc043155d11be4da89b90eca26da234c5e10f65112e28485510ea102ee05280ba87e70be41f9440d990e2f6c2298c8087ff259c4b2876512d10fce1798f3b21e60ca21e2cb5d175e114c5d443b192ca25a43b0896a8607183478642ab941e28342f18a0a847f2c7458784d3158908ae3b6905c840f24544898765122107461fa8a88839716f47af8f6a83570fe443141938356) (ReplayFast.packedGroup 6 0xa4c00f877d16ba0a3c4f085f10e5a220c17c8b6f033e1f3a147c7e7016107a600f80170efa0a6445e827704f215fc33481e90a0a06d20f4c59103d20bcc3968a8283a3005c2f4815505260a3c5a081d0851f005c15d9041003e1df42e585e903aa0a4c3438b2104aa003c103903d0e5a3b947358c0d1d89074600b82bb02aa007c3f382930d0e23ac47e401f803e0554698824319aa005c14981d10cee17bc6eb867d051a35f41028baf1aee30f402a874d005e08441fd810911fd0746149824319aa2c5458b80171b0607446be868b045e2ebc43c896f16822c640b8841b08bd08be1088ad3045e11bc36b90c483a31a1c3508d76835715cc772401f802e06ac13d85ef13c23f1c0d5867d002e09ec2f781d50406081400f856b051e073654190ef117906ae0e6868b0246005c0d58279013a1e8455a87931bde074455e883d0b0a35fc1088cd68b0b0c444218211196e096c66741d1802e09e455a8b9717622af412d8311174d06ae0e6868b0246005c0aa8243052606ac43c896f16822c6401f884102e2106c7d78a83138a06de398854108bd06ae345801703a206dc2c3856b0886119c7f18c890b0a35fc66b8d71042206aa2c3c017040214f676d88bc836f07440db856b0886119c25e853d0b0a35fc6998d710b62183c3f4862a8b0b18342c3825d1876161460f4587996e34bc2c2c211039514f647e89a500ea27da0dbc1d1040208142ed8abd036e35fc66b84fb84222b4a0dbc4fb1876307c3f58211036e439227dc84504ba0c4469541d1972e2eb43408bb10fce183c3df85dd0ef21f943c587ef0cad073600b85e902aa07340aa84fb002e0aec33b853d185a0a5c00b82bb187e17a40ea8293164227cc2b58759186e074412d82aa8a7b0a5c00b85e903aa1a1c1498b210ad6074410381090d1e322227dc677049a2dec2de8b970c1e055400b82bb0d021efc3bc862b08860a5c2b582931641132e31685870c611256131860d08d1108e7b5805911fd10360e38a74878b071446c43b38ea22ae46e9439d8dea3bda1a1cf6b1e0a3f2213ac10911f9086e10d907284bf00bc48f8f6a84ab09545fe810118710956087810917a9094e02f885c8463010c76c41b78eca06da117c46f11062b4a0f2c6b51f25074676a90410e9506de3af89c68193071c48a40638a8e435200bc063002e03240264017802e018c6028d871a2207440db8bb503ca07420f3c185099602220f2c04d033e322c17890b6836f01341078d810b963e640db41d19a22013466d820b041a2ed46c086870cee35ec6c4878f188241ec0dbc19f1915057e3c08bd5020e2d72095c8dd17dd04760898b5c819f151470d40798a8a3a0a031c01700f2018c08e80cf046a37c40af82951f823ccc237812b1a162fbc68284530f0d057e14c827104e609d45de88bc819f018c2378fc7019d04ae64481f120da28dc3b28a34819f018c00b80cf02561a1c25e82bd011e061410383ff038e32147da8a74825704740318079002e04ac33b82750cce0af44728e128257018c03c811d019e081c00b84772082075c34585c90a7a09c4644815f07661064095900b1285057e45e81e712763b6c83681f103a212bc7f78a2a819f04740318017019e19f43f888bd1db6081c1ff8787038e057a067c20707fe1e1c05780cf0ea62fbc7a088dc823b018c54140b78a8e3a7a031c0790e5a02dc11a8062816f02dc06ac939019326d40e38fc711dd02de7e3872d00f2005c05b81b71fc61bd444191070e623ebc1388543023a032434380d505ea0792064c74f0192296451689f9121629740f884a71a0d047637a87310ae202dc88382711106145c3968fe30d3e19744af88e101921a1c15e8071117a30c40d7805d20861ddc0fe896312ce3cac4ae40c9823a1a2a05bc6770cfa384c06488e9016d0796642822f18c6083462a41b7802e01e432e815505262af43e781b70d0e0af445e81e500ba41ec3bb8c850972022c022822f096a1034063422f98a6067c1068bee83cb0af42ff8783035e067c85d804118c506de34580c9018e04763a98f41019f24ec72580cf041633542288be4819f2ebc2288b5c81931dbc2aa86fc814705b40db4079802e028c3be82971be201e47e082951912032433e80ce819316bc08e896d0ea602de2c08a5c80f3028c14b801700f1028e41e81550526005c3be80b7014608bc06483ff040e22f40e390b120da29dc68587091ece343a0e8c1f1145e41b20afc0af02bd028e05b80a302aa0a4c00b877d03a608bc0e886770cfa199c82080fb03ca175c31e820707fe079c0e3906c83a308bc05b81550526005c11887cd0f2222f41d1820703a20ffa118c293191108be05b8a8283cb11dc0f241e797de2e340878d0683a304340e3815fa0da2fba05bc0170efa1cb47b380b6818f298c52e876314bd02de00b877d0e5a0be42ea815503a602dc7f18e3f0a8615c42918e8d02be19dc33e83c512be031c34e890a82bf220c28185171ba6063440b40b7802e1df439682f9016e19dc33e87cf018e2fbc5c68d07021e045e48989170ec62442063cc85041e2d740cf8b6e816f005c3be872d05f2055414980b10f9a1f3c05b896d0d0e32141078bef033e318a05bc11320c5028e0aa8293002e1df405b80a3018e32242d780c98cfa3d9c0648477019f1d4c3c340c9a082074c2eb85eb1c11))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ce3668765036503a632d83a501d2231c53b849902da19b480e8a65122227a466585470ab2055c76f8f311f5226d45288a8114da1b242fe8e570d4a3ada074c3a5044a25a4074901d019108960aa8225074a0d7c074901d13d2151c2ac8f311f521b2427d850392b2071c48244fb8eca06cc0e384f98726258a0d9c393121d03a60d980e9078b07341e288e083670e940d944998cb60e9483980e9036706cc0da85590a2e3ea2237c957038e240a0f9c6cd03e60c1a22fc4c70ace1dc222ec0cf0c0e0eca22bc5210d4a14d426a441b8cce1f6c7f8440b8d9a3ff21fecc19186a0b3461143f3877a147c1f083fc87630ef42b283b0879f08345ca43b187c221621d7ce7f0ff6115a1d6c29706f10e5636683938d4a159c76b8ddd1e150e2e3af873c86af1b2c1d743199c463a3c51a431782a2369217fc79d04b10be61c5838912fd0aae3948258851f0c7c48142858a7e05e41d188e684f70f3c73b426f88be438212fc915121e1bb4711861904b1050e0a1896284b3159c7d54255939627fa122c5670d4a148458240cb80ae2662013c5b7160e1d3200fc3fb11fe1d3200bc3f10c11003e00b801f04f2003c013867301962ad20f4c4ad11e1007e00b87f1003e009c6eb8b1901972a0c1888758803f1fc47e3800f0d06032c00f824b0531032e7e382071f8e032c7e3801703aa003c3418e9703d108be18b8b26825704ac254849f1499013682f804d045b295c3b18a5281a312842568a64802f034400b411d845a044408e4115822a414a10dc1c512cd07360e6821a845b2ff40868baa825b010c0f640d18ce6003a026c0c7077a18d482f403f8ec2234200bc03f001e013406885d1002d0346820861503ae374c793901b01a1005e00b800f009a075c30a803f0476410433f86831d2e0a543d58f7b045a1d5c7998019068a11bc28185131ba60af42e68fb1064604b417d4017801e013411d803f03ae0a6433f8e97002e11ba0f4c01f022d00fe541802783a2003a00bc04d001e009c00b803e83a319040aa41cd839241ca026c00f009a06de12281548257294424e8a64819b18cc44140cb801e18fc32080cc809b003c341867f0fe201344b68e13134901360078155052e190c125804d136a23bc25689ae809b003c33f812b0b020444488403f91c6309200bc00f0d0619fc709803f0902005a01fcd0d1afe083466b4017801e19fc3418e13052a005c3b59062802f003c33f86831c260af414a8293007e042c448890d161a19ac01080ca801f005c0db847d002e06dc1ab800f036e336c0e68d871b121834026815504720a5c60288ef015e3d820e6c00f002e06dc1378d891b0e2ca459281cd069e2d0458c85f1062e01b40c581550d160a5c20d808e839b09bc5948b250bd20aec1c9898d0a0a31045da83190d0e0d1c39c8d7a836f003c69a8017036e17bc13d828d04063104801830b1ad20cdc1a9825913e906de0078d35002e36243f881b71882003c6c4825d009a02860aa8297014106de69a8ab505120c2c6b4833706a6096c4fa41ab838e244a038c17d04bd01ae1c48a78803f0954475400f802e007c137800f0bde1174142828d0cfa07341028f63052e01ac5a388bc801f005c00f847d00e23354137800f052e204479981ab1afa1a2c09284fb175d06ae00b801f04de003c14b88111e662b8c82081d50bd20e4c34381b71641003e0388017003e11f466a826f053208e40078d7d0d1608bc5d781ab00c22d041be85f30be222f476d828f00220bfa038c017003e0d5c0aa8297003e005c13781d100e20aac0f482f885ff192c11942f980e20aac00f8297002e09bc17c90210032161a17cc0710556007c11c8297001e005c23e826f157a20f418888d68557007c11c8297001e005c23e826f05fe2ad410082030f6601ac17c82ab11820eb446b42f9802e0e5434589c520d61dcc2a0854308be12642628531064d074600f8155052e005c13781ab03a207a605d89e10b36192c82141d182aa0a5c00f8239001e06ac00b847d04de07a45a0820516ba2dec5d88bad003240840e887a90ef21e2c3838a8283d3055414b801f0472003c0d5868b002e09bc2cd85f30be207fc0f482f901160224147844b21f10be6008823313aa22f2147c08b0112106c0b890e715061cc44e2854112f107a60aa8297003e08e400781ab002e11f41378b5d16f62ec45d6858703a21ea43bc878b0e0e0aac46083110fbd074600f801708fa09bc83c83110fbe2af20d5c017003e09bc55a8b1904021ecc5d88b6500d62af413283ad174d003e00b801f04de07542f482bb07261a1c5909041001e006c58681d104aa081c76a8ee503563cfc3a9890a83a32eac5d88b6511d6120448641cd8bde40b476741b7824e2a140d58a8282bf010c03084f920ae022a00fc155002e007c3be815f04f617bc102800f13020a3414b81cd20521cb20afcfc7036e07a400f829302be074414980170a7a2ad20e8c01703d20a4c00f877d036e057c4f0859d03a21cb20afc77d051e01c40af8206851f005c3969029001e08142ce81d1a05201441f941b783d2074400b801f0efa0a4c345828f00c213e4021808b16822c642988171081616442f890e703da3ebc11e81b715050a3e0f48293002e007c3be8b5d051e278455a859105f23e645b7819f117a3b6c1d8453d8a7a2a0a17cc01703d2) (ReplayFast.packedGroup 6 0xee6366907481cb09b414a80e506220e421dbc08713ce14c40b6872302ae054418f839101c90ed6480840b12050ec62ac80c0875f071c0d9c91512060d940d943ad863e0dda1cac32b06c20daa1c9c9170fb2240a072c029076e03921c8c57f156a2ce47c8438b8552003c1b5836706f30d8452341738a4e2e62071c4bb06f214540b980e286f303ac3918e66807f00fc46943779f8e0f121bac8fd1c52245a1b9c54713a10db62b28edc850312741f9412182421e82066c76701990006106800084d70ee41354245a08209120e2c1c50edd07ce7c7828082d305a40f9435d893a0ec2065c1090195073607f81cc86a300b4837434d8b623dd219fc70508750ce629884c285070a0c4a242fb84f20fda176c0b11c790b76058863a856302c417d42ab81620dd2154c0b106ed0a8e0588b2c85433b1c220428f8ece2a72142c0b1156509ae1ea8ea0848b0f5477841c5a0822bda0a1c38f169d029e28680a681e3082c1a640e7a08203c2007c75d001d030621a84b701ce38ec0cb8195018200a2074c4a912110326535876314cd030e3b386f52196441a058c0b106e60552058c0b114ee030c06480b114fd0326058839101d202c44b48295019103a60588969019202c40a18a7b0d9625a42b180c31506280407482dd1c1e295439d8a68828702c44b482ed06f103a61a880b181d2030c0588a7881d303a40588fda81d302c415080b112ca02c446388cb01862a0c1af8a7501d205b4158831f14660e1419c82a307160a6c297815b0d3e36d4798818d1bfe434a074c0b1067e41ca058c14301d202c44c581bd04d60552074c1c5048a03a4061896b21c6235446982dd1c1e192c1478a5714d629f453984a31a6e31da0e2c0e90389091607480c301620eb448381c712b503a6074814386da0552074c1430162030c07482a90a0503a60588927016203a20a1c35f028609141e2825f8dda1d84726864b06fe097c18c81c7110a259c1558962848b050c058850282871bb43b080b10ac20d7c1ae814305ba192c7268e0f04320dfc18c888511161ca40488bc50b06207c57782590437294c2518a668287050c3b0835f050a22941c9824504350e4e48e8929125a248c826892486bb02c41af8a41048a2912058c0c3016205544b581c7052e245a17bce6d126902c6058835d01860cfc470831f12ce149c36587610dde0cac2b0835f12ae41643ec8b91110a12bc256872912ba257c5e282f7103d02c6058882085530aa459b8f3081630d740b681910ec21bbc1af81c707260cfc44a88911206244c1c283390a4e06cc1c5829b016214bc0ad8f31220a36d46ff818c87270c7c1aec3c5067f0a5c88b42ef894e296212fc25f12250ac64fe832b07120a8c154c31f1e620ea458f42a392ca29b45088a74854305541b68a42850b06fc3258fcc848b1d8412241c5818625ac0e2893084d70db44ac40c3818629d40618967018608960aa82970355086628e8a4e842f07640eb835d116d07d60e3889081d307144ac40c381860c7c0618285037d030e061815512ca0db4521819114ee1bbc07489fd0afa0d7c519832720da26d419f829b07261d747e388bd122205b41778a6d042e190c0fa8a65086a106c33384b50e9e1d4412380ce83eb1a941c088c51192232c463835f01b207d41358a511cae37247a341f58aee148435281910dde0cfc15182a107021b342b687c30f8a37dc6dd872908be20a44d1821909aa388438b84330dca07d42dd81450449085e53b8a6d0d4a1d742b688c51192232c463835f0f0e085c532866708960aa429884b903fa1edc1248d510d150aa65368a5120be17f403a84ab0561085e05784c703221bbc19f82a305420e04366856d0aee39fc1d784a1085a1b8443383c1077e116415487d50dca189410b81f504490bbe0b6906d14ee25942b688cb118e1324297815b1e6206347c88db505de151c2b790d3035e0ed43c3439386be28cc4da896503221bbc4fe833f053641b4366856d1196231c2be8e6d0726265c536816d072a1324297815b1e6224440c68f911b6a0bbc2a3856f21a606bc52e83b58776011458d8f19015e299454a83ae84d712f4321826b04ce193410a868b048e1172109ce930bfa01d443787b504250e5646588c706be0c7c1478a33072a29b2061c0c312d20e960aa82ed838e0a5c48a419f833e3a6216ec2ed13cd08962fc8774818720840aa836d01d2030c4ac82251fca1d941af86cd05ba13e447082fd02da25342be84c90a5e056c798818d0a8e15bc1778b19036206bc4af893921a6017425681f1008a022c20984090d5a346a16ec6cd113622643b2835f051e13e2112c0c302aa24740e4829711c1030e0aa836d044a3f2c0aa836d117222dc1af81c7120a0c7c1478a2920a2290436687650ac2149c40e852b02ba2b1c434849b089a36ec3948a3d0186115a147c52f02b61bcc309422582aa03a40e2822502c60a144924225838e1bbc3b2856106be089416e828f063e28c4352871f1f5604ec43f89e71cba28ac7c68fb907763db451642dd8a5e056c18f82dd08de22d44598eb2844b071c0c886ef0eca149c1af86cd01620e4c57740b182da14bc0ad8f31031a151c2b782dd05de06bc6da90d3076a0114058872313ce3c9470340b1808a0ed402e82fd156a02c4448890b11de022c58d81f10826243424f8ae7204d)) (q (ReplayFast.packedGroup 6 0x1a7c09d83731ab619e212fca3f148a28ec0fa8f4b215e20c45148ebb135502460e3808381fa0ddc04880831492235410dc1b3122d020e1bb809101062d4407e83771172291c4828a4521ee151c75181731429020e048876915060ddc8208083043606cc48989150a4e097c5cc890084bf23f41bb852f099215fc058815b11de0c7c4818f9103e234440d08c6a834f39cc0d3421b81fa0ddc103c0e51209020e820837701222a0c2b18083033206cc489891511fa242429386cb0dda1cec4868dbf121612a480a8b90836706640b687230c963d0c73080291b820c8a041d04101222a0c07e837702da158c48281f50e4603ac13681af0752065418f8082812302441bb8b5101fa0a544824091950603f41bb8563208202445248a7d122e29cc0d1864b14d628e469b840b14420edc0b4ca5709460fda048c09102d20ddc57781b314f624541db864b143e102c51b41b386ee081c4428dbb0e521bb41bb851d1da606ca0b4c0fd06ee24145228a41076e149c0b4409186ee024410d8e0f122a0ddc7078913121e0ddc12f8e4d03420dfc3d7421b81fa0ddc0b69051120a290451d80eb1b7a06bc51e85470aa60ec2048c563012229ec5008a55215229a2048c56301fa07d41bb86ed040e024457742079c9a192c1bf8318812322144458dbb0e5202444358bb7043507d64fa8a45147642a451f41b3976e28741db891283472924707891682d3291c7698a1481fb055407e829703e904f632082970b5103f60d980fd027a1d740d1413d827a03f40aa837716ce05a20d9c0fd1f8e071c08b413d838e03f4195813d071606cc7948fc71226243c4808ef3120506ce07e820702a9068e0dc83df064504f60e381b3044a149c07e80b1001e05541b2875d06ee158c32082dd15ae197434f86b504d60dd409e8e311c7e3e4c14b85431106400444a890b108e144c3648dd3121a148c24f853102da06840d181af069220043bb85f70776428209ec117119e04f21bac37701fa02c40078155044a06cc135875d15ae1ad4320865d05ba0d941eb83751e5238c47c98883052e4004484890b120623f41de88ef218a1fb468a43758656045c18f90ce84d72734103c297022d06ce07e815502d30a5c0e38206827b43dc1db40fd9f8e07d40e3857f06ee3f1c07e8225027a05a40d385310656158c44a8901121606cc48187d10d9a16e414e8915122e15c40dc872f0ece0f441558641204a1a7c7cb8e7b17f211446af41b39f8e15fc1bb80fd044a04f40b481a71216225426485270a6205b42b18979036624542718f291cee245c486849f1ede0dd44188b4d10523f846d041b39f8e05a4480813d0992089429380fd06ee158c713887f01223dbc4868b9907c643e448b41a78a62091425e856f0792206413584751d5643b439a4169838e04f407e837702b611845b380b109a208942938fc70322158c48a890b06ca1bbc1d6841b12061a7c3668e410a8605a4423890d204e127c5918689162105a648189150dde15d43b4891707262c8c1c288851e021ca42238770827b3f1c0fa82251f8e04f40b481c7076a243a0b4c13d044a3f1c0b481a71e52071c0c885630aea243c48089171216131c1b081471cb225043788b33102a11243cc41a7877e0e520b4c22501fa3f1c25e8aef02d23ca431f81c7098e06442b185751202245c1b08e5912821bc440a80ad15e61e620b4caef0a4e071c48a84e7120104f60e383ad034e089407e8fc703220ddc2b1890f0366242c1128fc712061b34058856311de04f4718876711fa07c4692815503420e1c34f8e88827b240c36684c7111e224c29381910ac615d448b83930de20e1444288870ee23c046d68dbb1052268c2178431088a17ec2fc881d02d2135c351813d1fb106ce2638903112a02c4293853102da15d425e85730c7e3f8c48b83930de2221444387711b7620a421584791c2a0eec1e5881d09ae1a7c09d87f70e6606340d789e9131e09f408a41ab90da1bf20d3c1c7044a0ddc7e3831f036503f67e381f5038e069c11281ab1f8e0cac1bb816d0ac622544808903075e16e43e886cd0a5e245c48a81b90ece1cbc07e82ab0c82409434f88771cf6144c6e9849b1cea0fca0d3c1c706ee10cc29784c902da069c1d1848f0879069e7e3843306ee22543dc88fd035624041b089090a5e1324112819102da15fc2b1891706ea1bc43658389093612a41f98ecd02aa242c21a8eb51e9e22141ea856f0c8611e478885b31bee02b428c880f034e0fac14d813b1df110ce11281ab1f8e071c1d7c52703222404484890f06c2250471c84e7028e02b44858915166615cc31f8ff907e506ae0e383af06ee0c7c7e381ab0a4e158c4848903121612a42c1883110523a4c47743af86ee0ebc18f8fc70a5e056c0d584d110761a7c0e3841b86ee240c80086cd10a50ebe7e383af044a106c0e38909121e242c2198dbd0d3e10ee1c3815488672424487890b1016245220dc225075e08647e383ad1a6e071c2b18909122e240c48584a921f50ebe0588fc7044a0eb420d8fe3075d106e11282191f8e106c86c81c71212245c47e8af111dd106e1d6856304323f1c1f98583105a1e6c0e3839287ef168c2fe89ba87e7401c80440e593ce054c0438adb02da3d0c297872301c90f0614a83b6877f06e41d186d70eb50e5619582a9072a286436087691b15) (ReplayFast.packedGroup 6 0xc4436c85a10b3e086c0b8852f0ae2132471f82a50a320fb40268e2f12420eaa026c21b02e2132429786d906223f1c152851907da022c2f685e50c8215c471f8b6704060fa42d0859f0e0e04e4014819d07560a84398872d0d16131483480790e220134007834f176a336c6c490e51b0d01361828aeb040e26a435f82dd009a2524329895285bb0b744fe4305a0961f3c1b08ac285bb289410342a18b42167c10d8171099214bc36c851907da00a43208b670ae2080c2c882dd049e027c834871b05410b762cd8171208606ba152c50d138a19ec34285f485430f6c754426384c6329412e8c1a84c7098c12b8c1c852f2b7c5a58211151d0a566088c0f054a304a136cf4519c616944eb426b97ca33542288cd084bf00fc2c4425596c62fac1088c0e843715c40b88dca84331e14172419d833a089c50b42178b2608ca103c955007e289a101c52f1c12220476c8ea884030e3c5ab41f58d3608ca0d9cb55167a134c567413982a604e2056c6cd0159068e2a88e6b0bda170a0cfc5fd00ea0db20cac00f1b0105ce6ab83311a7105a63868bcc825715c454b40fd85e213aa075c05313a5039610182010b3a006c15f40e3a176217404440c9801e1622060c3670b1102b60f8830481230f8c57d40839fae3ba2029c01b0f4900fe0e38053007e0dda029c0fd02aa0a5c482403f9c9e00fc7e38916809b071c820805306ee013401f816d16e2234c10d4053807e03f45248053147e199c570850280a7014c07e803f149206e450a8a4506ee01342b181c70a4e22e445b8083120a28ec1368f4b074620c451488291fa22074523869f0ece3f5471a405386ee01340b68b6700a62dc407e804d06ee2d9c0298563148a071c041890514760c7c5728a29147e0ee44d5404d81fa0ddc0268091015a3ca47278a45148228a42058a14815b024401f80fd149229f45398a210816192c51c4091838e03f401f804d01220ddc2b180ad042e0dbc058804d0ac60ddc07e803f012202b47f18e31042e22e45208905147a2b941db8a3f1476067c3ff40ad91aa234c524891703462c4c5a883b714d634dc0b4409194fa2914466836e809b0ddc0b6804d16e2014e01f88d30121013607e850301fa41441548a47148200fc5248a4506ee158c5728a3f009a2854360814708160d9c56a8a290a76362c24d849f21622cac0568a3d0ce202da026d0d1117222dc1db831f147628a42518fc4807f0ddc07e873700a61d8c01f81c70099020e45b8206809b291408b88cf119a06ca01fc1c700a61cdc07e8ac3007e014c3b1873706ee045c46788cd0c962d441db8322807f0ddc07e873700a62b0c3b18563007e110c08b822d14de013483b8b511c1e12a4069825501923b8c5a28f03100900fe10c803f06ee03f439b805315861bec3b1875d0ac62bbc08b822d14be41dc5a88e0f1ca6436c069825501921a7c57584a307c2051c7428488807f014c39b803f0105014e0e380c106ee03ac071816d0ac605cc8818b6709c6014c072844304be224448985270256243472a84b91e220c8a095caf91ede127c32990fd12050396072825f121503961228fc71121014e2b88053220614c409581f5032a03940a988fd122620d44f286cb0d3e243424f8e7a82e70304075873706ee020c468889113ce056c45681731199097e2b880530992021c4e982a083eb04ac0cc816d0d8a107447e4195a20604ac0d988fd1216227c580412b96a222a2060c1c701d6038c0cc873706ee03040ec85a1002a00940eb85a71122230c5a88e0f13ce22a445f866f02ca0bd432980b1142e1da44668d9d11a103ae0e380e30e6e0ddc0b680eb1c1e4104448809101822bd41bb8e0f033222446df85710a5e05b46e58fb681d7038c1bb816d0ac6410407586fb0256005401288bf11763a542518f4b20ee22a441680d3071904ae07180eb0df641040cc873706ee15fc2b180c112ea06cc489842b121224343658f4b0e7620b447e8e5b1eaa2c02075c0e30e6e0ddc04188bf1176234425183e11c9a41dc5a886ed06fe034c72888a881c7071c07e88b70e6e02441bb8563120a03040728b6701c60a540fa40c18182437407e8a451482435c50a40c181221c1c1bb816d016203045898dc101d6383c82089132002240c0958909032a055c78e8af4832b0f8c2988dc1033202c40b684b9153e3b7c78e8d1d1e263992095c6cb0a4e0ddc7078de511fa0e3c447889303321c1c2b18a9f121636f425483bd0d461aa44358eeb0a6620bc328864f0ffa378422a884d0c5103ae1bb80c101221bec58981990162410407583c11226240c486812b11fa2c041cd827306b104ae3658527071e194c57c87411216221c74888291fd503ae82083771b822c4c0cc8563032a03ac09586cb02ae1b1448689090e7623f20cacb5106ed04ae1bb8b130ac603ac365819504be04ac39d8f4b13f220b483b842d1cb63d52095ca59025626c42fe85a284bf27dc5268a4b15f228aa0cac563162603ac36586fb06ee15cc0ca825f0e763d2c4f8883110523a4c4d2425f9f8e24320cac6cb208237040cc890913ee293451590770c260e3c32980d309fe1d044d6842b110e07c424589a3207503ae51a8a6714a614e44ff40c18162024407e837702da158c45c890514821c8c1e08a3b04be03ac0d785470aa6155c2ac81950182381c51e8dbd1d32))) (q (q (ReplayFast.packedGroup 6 0x10ce02486c281a3031c068811683d326fc0f489bc884b034452e4367863e0a920cbcc0f17d608345f940ed832e03b40d74363814622f2181c93d08bd0bc61078ca4845b08b452842a1854233ec1058b9a854308441068b88847f08fc689820b177108fe10884b684633374654820f16f908860078cd10d12336a0d9cbef18060c0c60041a58a861b720a4cce702222fa2092ccef196a083c5c340b5891e26d201bccb119d6083c5c0400b86c60d9c4ac4005800a1324746854f0a820a84217400584620bc411882f3048610944118231016200142a884c90a821ccc0058433029200dc5388a6108e615442a080b10e6602bc05a8125122900de26480370e1e08fc52d414995462c540d28aca801713240058962806f00dc2298b3b0e1e2c3a01bca9b0e1e2aa2005c23107e2052400584730aa2150411880b10e66001411f814907e2002c38789730a1202d433e86890ea22a0c0d9400b816208fc59d8aa9006e1e542dd8453044208d400544739522134c5504433959a2aa40d28b1c846313242678fdd0462109627e850708421a1c21242318a0e13f481f841f0546208c11881250aa2150439985530a9e132445e909308e62544344843306460ffc1848acf05922c22002c4bd000911ce01f8a7714363ac453640058a9e1504239800508e913e615882d7040d13d622f88bc89d709f47ca44e7807e286a103c20712a1135e1088adc86bb188c1ae427b83fa13242968e5507d21b4c13d836f0e3112361e488191c2a138c35984370b590f5e0ea848c81d719140754339833a0ce201ec03d1f790cfe1eb833e89a3076434a85ac856b0ad42d644c38a8a2ada25dd02b12990e563328daf0f6e38ec1e583950c4d12de1068b8e81830b14060448da08e12320b4c58d096e05a45e944b78e161c3c5e7449f9b8e014c58642af86520abc193449987a211da247c03f1271123604e80670051122e1a4835a844b259c1128a748913421c45e446f8c6a29b20b1c1630c96246a230ca33007e255a22fc911007e238222eca75007e259a1aac3f5006e16d41aa444f829606241944355889e0d521e2c57f07890aae1678b5a83ef0aac0fb4135826a1a5409b833d0361039618580e487bf06e41ef445781620c8a127c24f199a115c6b0445996a22294152445588aa339c66382d118b1115622a8d59059a325222bc2d918fd115616782d918f103a656484ad01d1112e52e803f12bd06a60588a1b089606a422b444b889600fc22a445781623fea22ac0b112a1112e0588984889316c42ef820f0c05111e7cc818c888b2594521836514ed11062dd860a86b3285c1ac83971ea510f617882df1b6910ce0078b2488632fe45ef82d118290e967e9899082ab0e9453b404d809a0552217d01902a90ece1d981548107020c0aa439d873a055219fc33f02a910a68358154884725f40aa441da1da05521bbc37702a9106e6db815487ef40340aa43f395ae05521f6c9c502a90fae31c815483c7078c0aa424984920552120c24102a9090e1218154848f091c0aa424b84960552062c0c502a908d611a8154847708ec0aa423984720552114c22902a908de11b8154817f02fc0aa43d78c6e05521e9c64302a9089e113815487a319240aa43c582f225e21e0c00f1a690efe21c8028877312845ab84f510e50ede84080288457382c11543b5801e361a0d1d04103450ece82090688763410478e43afa0820eda041d041010509ee820827a819b410406643ada0820eca1cdd0410b1d0e568208f1087274104722438da08238b21c5d0410e5d0e268208ec4870f41044f74377a0821b8a1bad04120610dce820905486e3410471b436fa08240421b6d0411c0505ee820817a869341047174339a0823c5a18dd04108510c168208e6a85f341046e942dda08221c2014d0410051019682085110a1601947178dcd00510aae17c8a0313390a961e290728543090c6f84299805e082c211419d918e067414ac03f113104f609e8154852722840aa428f8d061df2127ccf70dce317a10dc48d02a9080636782008413151477f4207943600fc7fd41ff81f22cc20fdc5251e3d07de45589f48357102420b8518833b226444e81bd118d03ae2b886b70fea0f4c2ec404d8ae2191a024c59d00921324297817112f20f942cf859b0b42404402640b99bd639a2026c339009901262ce8b671f8e012407580b882732f2c1058d1e81d70554075804916ce15c410186d90b42167c10d81710a5e132437d8ef502720c6c1a28641054a093c28c809f1c0104e637d86d90b3e020c0ff83ed054a1462075cfc70b3e03ac14c88bd043605c415586fb1dea3a52075c04916ce3f1c2ce8371017303ac16040499f8e05c436c8049099214bc1f48209009b15fc45e40499f8e012409c8298809314bc26481710db216842cf859b0b22086c2b8804d06e2091c1248237052606741d5857f0a320fb402487210d1236847548153035621d2024c52f099205c41f48b670ae2080c188857f0bca1b6428c85ed1f8e086c1f6808b00920d7c2ed85a10b3e0bf4383868b098a110c4e98f230171012656987cf157a1afc01f80488173097c05c8cf51a46366c0fd8bd08173237c05c8295099604345e740b99092213c705878901722fcc5fa825504ae07da05cc10d017200d45c3419d90ee0a3a026cfc7009a04e61d088bc809b) (ReplayFast.packedGroup 6 0x8e4698809b04ba0b0c3dd87bd1bd21e343a68d7d007a077c6b78fad1aee120406f403d814e08e469882c30f7637a43a68d7d04ba3f1c065803d1ade3eb43f882751aed032e053820b1a1634c4162832306220c2c69380cb0d0e35da0a4c0a719aa1df40ac814883230fc43884149814e075c61e8c010c9a35dc082848102922ebc0a58d7d06aa35bc05380451f8e2c5458b90bb093e23d410687f11a1622c420b8dd88293029c61e8d77180205242db85dd04220fec48c4189814e003a072c2df01c905660538158829305246be41819aee056634483b48297029c0a4c6850769051e05384b70bc504d61cc81e911e612bc4e0400b80160daa08bc0a707f6126c11c823b17ca09ac66a810f1fbe12c4409884e820f00fc0de898b06c22612058c4890549029e120882101620ca410f810708ba1f3c01f80a7026a05b40c6814715a5029e1248fc7117a3f1c083821f022e1f3c5418fed1586064422e80a7020e2a0c0d4835f0ae615c4063846f015e2502053c107043e2b4c1238a831fda2b0c3e7803f14f21bc422e86cb0af23f1c08b8191027606a41af80a708de131c2b48e591e5a250440a85fd015e1e6452880c7085610ba053c21f020e38640c48ad308ae1f3c01f8a831fda1fc403582471f8e045c0a48135016206740d484c902b2054c024814b035a08c418480a70ab21c741828137055603ac27183b1098a09b2053c21f020e3864264814908ae02c43f8818902961f3c01f8a831fda01ac09a8ad3009206b41188315218e06041238fc7046e0674122872b06e2029c27085570c4211ec33e866101a209b20d6c15302b208dc0ce82450cee1a1c3fa83050c121cac1b8848d1c66188421f8372829315fc4104135816242dc09a4137863606bc18983a8826b087c08380b1033a04dc1238a8306521c9c39287f103062af47e381171fda1f3c56181491ff222f40e3845d026a36d453c8a6506ae29440408edf077e10ba0a4cfc7117a087c0838a831f8e1f3c08b80c7015e3fb4561819101620ca40c581830fe204dc3938ad308ae091c0ce81a906be15fc22e81351282159c23788b10ad61adc874853504f607cc7a080d10a7d04de09b821f020e06a40588fc71506045c1948da10f9e11bc355840c826f208411b81a908ae192c0bc82491f8e093c0d8830906220b3c6e28247043e041c0d484f50f9e0aa40f381cd0292071c3838da10cfa1a1c46481ad026e327c14f8c9a849f091429982a8829311540a4811117ee0b345ee421f88ae091405883df104106b608387cf15860b6c237414794f21b2c08381a90a5e14c4528846f0bfa41f209bc1a9007e051a083cfc7020d04361c38af4820f13d41208137048e091429c8237049206b41548707020e044408685bf173a2f3c04c860f049e21243b6821f0cfa2f443a2825b08ae2e541888bba849f04dc1248245179e16f411b8da91739041e1248137048a14e411b8b6317ea3044083860f0b7a2f5c5768b6304aa082c15d8bf283cf140c52141ad917a192c22b4137848e079c0d68245016204dc0218f671f16382460a83290316093c274853307dd093e0d681e7048a2f7c05881371c1230247b38c1509a606a4218812d0b2a0cf40c589e909d20b4209bc1ad03ce158c1228bdf03522fac16c8c150d2a0cf409b84fd13d220820f3c0b1216d06b64108fc7016206b402081e6835b093c7e381350afe0a8c058824503520d7c1bc82a5031605b419190710c96097c27a82a902061c9c38e83fd04de06b418a8fb30fe221f20d6c57f063a14641d081ad014d0ff612283fd0351093e12282490a5614cc1518fc7035202c485b8323049e15dc45e452b85463f1c12281a9016242dc1918329049e0c24295458380c22c822c0c25d0586120486f858a8aef0c24833456b8ae221922b3ca9115260b3454c43ef81620fba2b2c95f12ce3fcc4b14563848a06a45fc8beb059a2f7a1bcc24503522c2456e82cd159d002e005837912d1007e017801e8a7f302c1068be68a7b183469f453b8ece1cb2145c75511060a2c7bc42cf86120b3a29ccbeb021a2e1a29acbd917c20b345f6452b8a5622f2299c54721d5149601f896885670acc01443218d661adc2d64245848a2082155c5330222044c1558b58848b0914154852501620c82299c11102262d82292c24501620d7c3ae8525055220840b68b7104bd14ae72682a88a4b091415485251c9e0bda292c769048b13f422b882102da11747f6819d03521d74292896512b2149c49c876712d61b2c7e387f108be253443e8fe71d9a17f4443895d10521ba44b1824504f6257c5ab89608a4b2084058835f0eba1d9c12f451f8ece1fc41d5406b93fa01ac52142d19d4e2652167c2d1059e35741668c9c859f0b641678c7a85a333cc62d82d119911446086811113ad143686e88bc891b12f4296848d0792181480b450b923a00fc4954509816a41b401f84fe85b706a416d845c8a0b3f3c45e40a7814e06ba0a3c14714d913fe4ab81f1129913f6058832889f740dc47744b7896e31e41698cc6896f0b241638c58891f2a2c34888da88eb1adc35980490b5911ce5bc810d17c501e63b783d100f10b561bf902307050b2e0ce8028847f08fc5bd8b8505962de211fc23f174a0b545cf423f858e0b3c5d94231847e08c2229c29104650e661cc81e9095223da19cc6930672)) (q (ReplayFast.packedGroup 6 0x195411c885504322d7200fc0a704221d343d48827003e30fc61c83fb0699007e053821100ae010400f8d7880831d343cf8825042218342ee86570caa0364477403d814e16f461d8d7f1aea18342c08d2f04722ffc17284510b2d00ee0538001004e1fc4007800d19b631045da803b1b1200f41a7805b1a2227cc3ac403d814e18342de8f6503961e7c3d384430eda1e241618d350472301427d83508077029c5da805719b619dc33e834f1b0235ec00fc109003d000605387f1001e000401d80a70dea1d9c6928d110dae0184145403b8fe200ec0538001004e1cdc0068ca7184a029c0078d110d0a19ec3448d091a1a341c2ee860d0b02120467c86550472215410c8bee807715f458c8b410dae17cc188875b0aa208bc0538061005a00ec2018058807714bc853402d8082061c044400180ce029c0f78027001e1cdc006802d0002336c620803d1b0219f42ef8d7b06823014059908d07810006053802d03de009c3f88737001a19ec34480550bbe01c40008c3f1af20d040d98239211a34ca000c0a70c1a00ec61c90c317aa08e46168257134e23b4257800080e3029c60f803b19ad019e053800f005a00c433d805b814e003c0168031004e1cdc006868900aa08341108c1f19ae16043c78cb704722f9202ac0a7187635fc6ba878f0b022ffc11c8d2e8063029c033402d814e009c0078737001a1a1434386771b1231046bd878f0b02035a013c0a70fe2009c02a8071001e1cdc006803100ba01dc23f80730d1200b43be805b01ee3a042844073814e336c6c485bd041a1834039907b1b02215c42a8c8b1bd220ac70888370c52362c162904b0e0e171c1734031814e07bc15e86850062336a03bc0a700ed01c6053800f0cf619dc033ccdb041a065202ac0a7001e0154146867b1a21015605380270fe2003c00680550d121a14016877d014a016c03880a7194e34346838bef057a183401a84511f3e0f1c74082c5064500b6053868512e2024c15e4027814e1fc4007807b005a0154344868500ce25c40498ca71a1a341c6848b8d07f6009a049c09d156a438485982fb1ea215547404067814e00343be805b00ce01c655a8e810175019e0538ca71a1a341c04c8bee80ab029c6888ab500ce1d6476d84eb01ee1df2016c0a700f6003c39b800d005a015424d86890d0e08846c48bb5032a18347b581cb0f3e1ea42218825104e01cc41f844880ab029c016807b001e1cdc00680dd0d0a032c04a860d00aa11a412b807104422dec6698cb707f608e40494071814e1834234825700e22e5c11c809a80e3029c2de860d08d2095c7b580f103961e7c17e882500e6037c6968239064e047403840df8942127414c40dd814e336c6c48d7b176a183443d90c301af34d411c8c04812b029c016807b0fe21cdc00680951e1208e423f80cb00e6215c42a8e051bfa41746968cb71a5e0d0c5cb40cb814e335c6bc8d7f06862ec204ac0a7005a01ec3f88737001a1df43bb847f012202543cf8825013601cc6bc83431afd01ce30680728137029c5d88bab16ba026630690c2812b029c2de90791eca2d72048c0a704422dec66b811719a500b6053807b0fe2003c006805d005a088466d8cd70936024434283f112e2334c049c26b1ce100b6053805d00f61fc4007800d005a1a240908d890efa301430687771ec212e430e8045029d00b6053805d00f61fc439b800d005a35e430685e112e21df45fe877720f211fc3cf88250ca900b6053805d00f61fc44b8877d014a1ddc07b809103fa00b2048c08b1cf204d203dc0a70fe2003c00686670cf619dc33e828d19b606546bd8d1106862ed403bc11500ba1ddc3be40738bc2195202dc70101ad016618584f8807b029c6c48c411a2200ee02d849480670e7c1cd402f814e14ea016d0ff04650036053800d1b0619ec1da400d81aa029c7e3800d187a00bc11a8d3104ba090c600810311fa00b402d8d0b04ee117c0c98d64805b029c7e3800d187a00bc1218c01020608d4698825d05861ef43c6809503760372006c0a7005e00cc12181db001a0aec68582351a62095c3f880a718023f1c343851111f900360538033175e00bc1218c01005a3f1c6be820f1a1609e423e90e10512039469885911aca35341a98d27039e184404c8f9904b623ec11188a7190e01cc00687ba806700bc12180a7005e3f1c58a8b17007a029c600802f007608d469880991aee342c3a287bd0f12029c83d8c87006604447bf403b814e3004053802f1f8e2c5458b82351a62026401d803d84f243840af8ab48077029c0178fc7046a34c402e80430116104c6b783f11a161d147b3907b0f76361401d8c86805f0564053803d19aa19347e38d77005e2ebc02e805920f6052c6438d7d007216dc2ee8dd50f52209c30183f107ea022c0228d6e80b3029c66a8fc7162a2c5c83d814b1afa083468581d504f2438455a837d0be60c44185822f06ea062c3be808f05060244821402f814e335401780a71aee35f42db8f06805f029c6bb803d19aa0aec685820b005e01dc698402f841600bc11580590f3e05f40ee82c5065101de0538d771f8e08e4600810f11dd016612b8f7d0f621dfc308805900f601dc2528092807b029c0c080a7187a052411c8d3105861efc3f2825d0c2200f45d78481139235f43f886590b061784685403d814e052461e8cd5014e) (ReplayFast.packedGroup 6 0x259c87f864d09061b1c29b80d302ce27542304169873e2c2c01f896082cb00fc4ac416195fe09a4072402594a2009437f415fa1a20eba0acc425095a0bba0a8c1d303ae000a053c0a7051d053e05382bc80f3029c03c414d814e13e20a5c0a71cbd05260538168827b029c2614137814e122a09ac0a71c9104ce053813c8263029c1fb404d814e0132097c0a70fad0486053896c8107029c04140c9814e032208ec0a70fed045e05381c4822b029c1a740f7814e0cda07ac0a70fc503c6053865c81d7029c1c540e5814e427206fc0a706ed037605382d681af029c6d840cb814e1dca05fc0a71fed02ee0538f9a8173029c1b640b3814e2e4a058c0a707d9028e053876e813b029c5f7409b814e1cca04cc0a70e59025605387308127029c61c4091814e30fa03dc0a70ef901ce0538bfc80e3029c5ae4069814e2eaa033c0a7184901860538bd480b7029c1ad4059814e0d4a02bc0a716c9014e0538c048073029c6884027814e3102012ca51007e257200dc03f14c900360538fe28007029c00683d10fee000c012877d018a02fc7e784f903b2006a006c0a7001a000c01283d10efa03143f886890cf6009c01c8052807b2d9c23a8322807305b44f481b500c600e45e4901f1d3500e629884b3022a0632013c0a707a21df47e782a4801f16442ce8432801b029c00683d105260e74001877d018a02fc7e7800f003722f41c381b0801f231c45e803f0f9d003605383d105260e74001801b004a1df47e784430e0e003c006802700720cbc19b81d9038900e6152800f148622f4051803f01ea21f2013c0a7004d0036053857307a21cc4001801b004a1df47e784430e0e0034013c3c1198631d402c8d46801b029c38382a5001e1cb43be80271916003466d85bd200a00e4424884d0eda37a47bb910903c23104162904b05f63e5c68880311daa0ce2013c00f065e079a007c0a7191a337c69c8d69004e3632001c03d0006029c0ce81c48007029c2b983d1007a1cc437c872d073a006c3be80c5017e3f3c001827f0a3619bc1d585910b4219f40d1820909b63a7429882a48007029c1e8803d05261df47e7800304fa02c2001c0a7007a0e7400d83ab000600264fe803f1299000e053803d073a006c1d483ab07a21df40048467004a03147e784430e0e015c030825d04ae016c00784bd0622019c0018c1719b230a2001c0a70d0e003c09087cf15a60c240348003174501a60d08c6680cf1a1c1318caf195604845ba83f90459016e053877d00d2019c02d83d71845019e648806680d334841eb8c4e80cf029c2de9005109a37a40f08309209501860538467073a0f44221870700c2363c67a8d9b1b12328405c844080c3119c06283d108861c1c25e868700c233846768cf10882183c424884d0eda37cc30f8b83029e25bc610814d19650186053800f0e0e019c0308d9880cf40144268de91cd23264647874d03be2dcc106896f18d1015e053802507a2110c38383c100ae31cc6608d4500b339a43d487790995015e05383c107a21df4233839d004a0314221870700ae12f43438059197a32e465f85b10c1a18bc4268df30c3e2ddc0a7896f04c5016638380591a8601863e78ad3007e3ed422e40598b7a18343178cd9109a31c46368de903be1d341068b6d12de318202bccc318ea34ec6a38e690b7618347734009814e15cc1e8803d0e621bdc37c839d003600943be8fcf0886082479e80090fe21a2c1d58b3500ae016402d909500c231d46a48d4705a62bf2030c0671b363284307806080cf184412b8c6b1a42018616982ea80b733d465a8257198501664fe88fd007e129c4a740578f9e00fc18188c706dd00260538f3d0e0e01643f8868b07522cd417e800919ca32ec02b8cac8013029c0078707001234f46c98d1900af095c55e40098b7a015c424884d1c161db46f48e6918de3194649821d0e8a17840044059814e35046bd8ce91b2a009c64b4057a00a14f4317404193160d8449a403d814e006c01283d10efa1a2433d851f007a081c70e871b1572029c1038e1d033a3f8c3f883a91f9e0c241948db508ea0ecc403814716a60c0a01ec0a71fc6006c1e887f107521df47e783668037029c1e8801b04360b8c50b81990079009e59f8e6880371bec1e88573004e133c0cd8e3b014e1df47e7801b1179009e053821b0082029c37d819906b10096053805707a21df401280c502ca37ec29780eb033a009c191833908ea1dbc33d8ab8804f029c29780eb033a0f4439687d7064601240134057814e014c01283d10efa0bd402a80a70fae0f44396868904121fdc10d87f11fc6031405f8387076604dc0d8806907520c7c88584dd02c1015614a88c680a7029c020c3d1007b14143be401b803600f2012c0a71fc6009201ecb3100763c22016c4e712a10096053801b07a21df405f8fcf007a22f40ff80a70ae60f443be8fcf007a006c0998131117a0094267802d086a38ec0e284b51ea21c6c3428205054a054410380a7047e13d4089826d016900b60978131099e009400d8053005a2cc425e8f09072a12ca01ec0a707a21df47e788bd00772cc413e8efa804f0c1416e8768803f389401f846113fa0e0452140018e6e003401380010076029c342867b0d12007c1108c1f19ae16042408091196d007e053803d003e2ec45b28bab0c1a17742c08481172e)))) (q (q (q (ReplayFast.packedGroup 6 0x3cfc5b382028043007402280210ba6383470b84130812067402083eb00790106043819d010200f473a87f100ee0402010c01d00422d9c2cc80410a82154404d4041803a060c00e804500422d9c1ec8e170b2a164411e81ab08760c7c36d4021803a00842cc81851b4100860ce801d008a04740108041010e0204777802900f6133c023809b1e7e021c0468323030a0ada046c593046609c41398362808f04742a2854b0df61fc40fa404180820072010c01d00420106095885a804300740c28045004200746d08e170b2a081c06e82c1057e0c2437d80de803b0ca40e88041008a00741ed885b009a1bec02283db0b2602340478453023d007611e8041008a105c204801d0a8215c479f86b9064e011c1588f371f8e022200ec327008a01040e884170812007470b86b90136154411e804705623f1c79b89ce808f0c3c186401d83a20bb427184c9082e08f47e38045003a038c19386d90609007600e89ce808301142eb8f3f1d1a03f4096402fa10e142a015c95f095a2592011ce290449005616a81f68013002400a8fc70a1900567e3810f0e0e00241958189058a0da43f08de9002a1d740b4846f0196031c11285210f9e0684211869f0bce205472d84290a8603c4017802314f207bc27a88bd054a1fc48438dc1157a3e0453283930762009405d905f0056078c0ab86b103ba315a017c0150eba043c00480cb005e043c004875d0852150c2a080b10846126c00a822503de06240b480cb018e0cfc7a880931f8e22f407482a5037605b41f18531091e1462011c015044a04d43e7401580123f1c0878b031179002600a80091586126c087875d03a2025404c8189044a1f3c0f78361040e008c063802f07263f1c074402f9f8e0342011c1d1012a15cc0d48478802b00243ae810f001a00bc0ac819e8013043c3ae81170dea00543f8802f03a202d40068225012a0264383818900121754011852305f2220c3268193040e030c1b0896112c625944af894d0502009402384bb01b613d402081b302bd011e37a801503a202642ea80950a460be44418193040e193405a89df0fe200bc0a58541044a3bb4404881b1ba204fc02381750a6203ec0c3832281870624521810712b1011e10382c90cfa30ca011c2350013043c3ae811701e2008c10a810f0eba1bd43f8802f001a3f1c27a80471b66220c7d780c306fe1b24230850900120604225842d01b2099c3e487c50ef6268c81d8484808f1bd400a87f1016a074404c865f0cc619f44ec80930042081c1bd892f028d008e37a80150fe200bc05a800d03a2025404c852300f63f1c50988af0046198c33e8093040e0dec023814680471fc444180c30a2e06ba00ac023002a074c0eb8132805f074404a87030cce211c36b8db3005e1fc41d34117822e067e7e384f4826b1d8c01f8a06822f1d7408781d103121f3c5618361040e05a4237822503de02540e38a790fe227f409a854515a6067c063811714ca0d5c012842f097a06a612181a8833f1b2c3ae810f01321a7c04a81f314ca0e4c0cf8024826b06243e78ac306c2081c087875d044a07bc0e387f113fa29e4365816908de074404c869f012a04d406381f314ca0e4c012899b10361fe44018ad2838f071c3e741f3885a194c3a180d91cdd07be4698763118d07b607f88bc83d314c4012410f9f8e2a0c0c482a507fe22f4084ce4f007e1112080c1db1179016e16f805a81270e241f940618212043c030407380d2024c084810100e5079e13e83a683cb0c142b9809a83c312f401240fd85e603f20efc2f90ed1076e0b681d483b317f411241d596620eda0e7c1b708ed07161f180248377192c45e41b382aa3ca4410417582ea06cc01f88208367340417b415582aa25a20bac82102bf0004191805502be0c9a021c043168222c42c8823d03d9047e08f807a80273e6400981ed05be05d46d28326835b0c2c4c040bf817e365a0d4c0a3000608e4067417b83aa3e440bd806c800b13240028796834f25ac01f8a788347297422583a48337021c01241958a3a391a0b4ca830f9e05a45618361040e1aec1f9419383ca10ea0c3cf29078a19ba078c75d03a203c204ac5430aaa02520becd4f000102f605e81a682d32a0c3ae85710851058e21a8ea50049000606a8d01005e00940be8461000200fc2b0845d07fe17f455884af094612a422f81810b82112a000c45d1a020c9c0b1832b005e11140c4817d12ca15b437780250a52340423080d50bfa1fcc43487290e2a188c17f8a6d0d9a1c4c34f81691c82434c2b7885f1f8e00020b4cd0108c200bc0be80d502c60cac012802d0016062422e85fd0fa21a9c192896481d7199c85840cd90661002017c45d005e02d60ce80ea805f05a401f8163004a02d40178962816b0034225402f807e38c4794832b003e0034230802f005a0a742b288150fa61424180402f807e22643b3802f0c9a198c32f8667071206041ae8098805f00fc44c8f2908c20ef4066802f0d3e3e346dd88691e8e02d20b4c0251e52058c0068767118e28cc52e80eb12ca29b47798a1b07e61a7c4cd8dbb10d23d1c4da416382c605a4581817c8303006c4b0417d8a4a29da0b4c959007e290a0b3c0d50a12084a0b1ce7d148600fc4ac816303320e7c4f482a482c7158401f8707004a059472783ff02d23d2c0b1882d1cb60f84251803f0aea) (ReplayFast.packedGroup 6 0x4640288147127e067a01bc19d006e02041828685014500de3f88573040e024c1e887070886000c0cf8499019204c470480af010a153c2a4843708720cac268803f0d1a1a440ce80d5039a07a40bd8125005204a40b5811d029e0c8c57482fd08e600dc15683350995024e06a80930d3e00040f080e3096a002411284f112c103b60f4852f018d039e0c2810880f31a2403c40a180022582049c3d10d12026202ac0550125000e11c82430005026e08d841b02a901be727811a807700ec0b680ed126e00a4073827700ce0124037409380ce00a203fc64b023500063f8800080e3150c2aa809a800300040504057989230841088b6880371a1411c801b0012313a00dc057049a1a1424d807f00e215ec24b8ec90036045c00485010a2a144c25584af185e01b45028257185501fe30684a5094201fc0048b6b157e308c56081050396082c0478093185608bc4c6407f80fe0024082cc23024e3112038c68513f60024617825704b630ac4f98c4280af1a140048c50808301c40828056802b00548658040808f011c012412b88ca05fa093c5bd089a07e2092c04904a60092091c2870921010e58c81710085016602c811a823f071405d8ec281830f4c067401d8182007401240ff886a03fa08ec2530a32022c048411b948615340b2898a81bb03740ea41198ba6031a08bc1c5092d043e02680b109c90086023802081ff0714249408b81fe022a044c0ff011103e607f80f8821303fc2e240fb81fe03ea083c12709e9027604e84f480d701ac27a4101833613d2078cfcf09e903a614884f481c7130427a40e1824613d206fc11b09e9037607084f480fb01f427a40db823213d2019c199006503461e881e4819715740ca401f803e0e0a007c00f1d5d03261e886fc81170fc404540c787e20f72061c3f107b1009621380248183107c01240bd8842009205dc4b9004902e62088024816b104c01240b187920092057c3cd0049027625f802481271054012409188120092047c407004902362028024810f1814012408587960092040c607004901fe20c802480ef103c012406b80fe0092033c081004901560428024809b14b4012404987ce0092023c3e5004900fe0ce85ac805b049409c8211079d00060008820804f012437d82b9009a0cfc2d6401b8a0e3e92000c03f0002009c53280eb00023f1c1b3803f003600fc01683610191009e000825108fe00247e384f501b2011c033806b06fe009c07d908f0afe00fc0d383970ca6290c378873f07722214443888908961ca4414880921560f4c012805502aa111411282a5017a09645364055801215cc04d848d044a1a7c53685211d81009e035837f00ce011c7e384f501b200240008821007e01540d383970ca6290c378873f077222144438889089636ec414880921560f4c01280270cf60244626844506ca15cc04d848d0996089434f8a6d109a1b2c29086df0ad237cc26c84d50b6205141e140278012028c222802680d73f1c45e806b21e20002035c04704a23f1c23f80fb034e194c01f800102f213d406c800920ce192c2388557148601ac07c86f10e7e0ee44428889089636ec40490ab07a6009425e841d010e018a033c5590aaa1bac2a280471f8e13d406c800908fe0004128806706fe01dc07d803f034e194c7ab83b9110a22242258dbb101242ac1e98025097a10bc20e82091e12021e53683bb02823ab44954077800205dc41040679f8e000483388bc808f3f1c45e8d010001006e3258a42801b069c50340019f8e000401f88bc800339b40498009003601dc12888c7132e000453c838f010e221c44488290f8e03540a184f5044a3a4c01283af0645000603b88c7044a39b44cb80010afe023405e8a6d0a4200340aa804700ce024c366800904a241b440e889710ce290c3e08160811b019c00d8e6d132e057c27a80d9012611fc03b825108960564771880d0f9603548178e4f003d019e3268e6d132e057c27a80770126023422580af00360364004847f04a241b40338767218a2fcc5098c2a80cf39b44cb815f09ea094483680770126023422580af003611fc0ac80d9000214c4112857f02aa023c53684c91f2202c4222806714260272058c25115fe30c4509868917e1023e3668009112e393c521408d918e089436680010afe002400680bd097a011c0aa8a6d0ada102c103815d1d12225c1dd813b14863bf4380839f10a2037c41c40878ca6433200dc08f004a006c0468e6d0126208406a81f1034e3f1c367838f09ea021c0588224810f002425980870c9a390a058c07700aa3f1c27a81a702da00fc0fe857b0a62112c05881d1016a18141b784cd0f6e2a2c3428098816b1c6400e8ee0816302bc06a838f03e2002403b825102aa1da418c80c11146221c1038a6d1052268c264815b0602212c7c8829b09e62fcc34f82430561006e03b808f004a14c4128857d003612e41f18fef1a9e211c2a1854f01aa3e44736809303e220840af8055089613d482d80b9015e042404e409388c2262200dca65003605d445e408f904211847e384f5001209440b38224811b299400d81bd132501de0cf8077037d011e34f8047103229b2043c0d301b236e40c04077807e070c49540478d3e1a947ea81548083301c8098c42807b3a3402885d71e7e03f470440218afa1b5428c401d808a007401085d71d1a)) (q (ReplayFast.packedGroup 6 0x240cf81e10d0e00841124079839a067a01fc32b007d009e013811a80ef116408d406b8656111200fc32b003d019e357811a80170cac00540658656410a02fc0e50235016e1958f2e80a7370408d40519626046a027c8510235013619582328097073484381ec8023035400881e0807314240f64011896a067c03a801102aa126c11285fd007100460088078807b045c62540398012028408480cd1e9100c60188038800b00140e7403b8452046a019cce91a3608346c8402b80be05b4044401180220352014c6910d7900661508b7705e232f2008c011017202d4002801900121a2401640198012004405c808d016a01dc00287f10d120a5c00c8b4909ae2a3200cc22f1f210046004822500320044232846708c6038c7fc86870fe21a2401080d5002617f46258103181d00460cf80110d0e0114112800900431a247ce80d480230064008802b000a05fc2e9814d033e00a415783451c9a07b200cc011000a006402580a68033008403d80e108ce3dca008c0110042006400480050076119c071807b0d0e1a2405280d50116095403a810316d500ae004849b000a0eec09d804f03220084019802b003200f4233807b044e038c343868901aa022c04c81150012111400580cb0192072472080a2807b00cc015804f007700640cf817f0b222e8400480050fe21a2406a808b040a00b2019c04f08c6137c061402b809e00840c8803301ae0554015819e8067013c0108005033e00a4233807b03ae00cc1388273063607b2019c005009e067c010802908ce01ec119859303ae06442cd80d102aa00ae34480d500ea039c0a4402982fe3dcc05387f1042d00862e7812a802b174c08c817f0d76003a009c0a500ba03e2002ce0900a2175c00281d3047a0054746817f009a004c12181b7046a0024010831f00523d047ac810100ce20840b6803b03b60474029843d076203e401983a908e100a618f81d313a6111c0b7816d05be03f402980290236267c0f3802a80671b447c9868a804308d40db801500263a342eb805102fe013401e800503a61da433d87f120520b7c07e805310c2150c2a281a500661d6c2d690830041014e16f813d01f9010e07a811a80270734009403385f21d1c3104013802a3a342eb805102fe013411e800501fa0c9c2a3801303a606fc0bc81b1006606bc18a82a70051005600a819e8067006406e4015839a090c00a8033016a010c0e983d308f202dc21c805505be0c5a019c5d700a203b402d40158bae0144076805b002a01442eb80ed03c200cc33a807c80670784019801500a20f4c2eb80ed046a1a1455c8052806701441e985d701da00ca00ac05107a6175c0768015006701ac06381e10486033a00ac05107a6002402185d701da00cc0cf82430fe23fe4032801502da111a032c04300a20f4c12185d701da08f4002867d0cee02dc30b805b00a7074c01280470a26014a021c5d700a203b401985430a8a118c236846b0ade15cc063819f046a010c032867700fb009428a844680cb1fc400485d700a203b408d823d000a074c55c80650d160eb40478087092216b400a816d0a320e3434c83a90055005607d801480cb074c34281df008e014e2d690290c01010e3f8823500661514231846d08d615bc2b9819f02aa175c02880c70a8e150c076811b047a00140e98f4d0122010c0298ab90d1601f40ef80ab0a3205ac02a4053801219ec032811100a501f655c868b03be124428c816d01f5010e2eb805101da1fc400280430ade031c048823500661514231846d08d615cc0cf815501aa00242a38543023608f40e984450192024c03e8083013a03ec050816d094e047443580650d9220b433d879b15723b3417c800c813b03bc0e080588107019c02a80f9062e3d4468b8661056901f605580ff00aa028408b8abb094e048c6134065817e0ba411a80b2806708d401982df027900ce0198dc1018208f40028e630bae014407681d3005205bc223805500b701ac0634033839a016c060823d00a2175c0028033013a118c22d80c70ab6066403281be80d740a47cc883a80cb0bcc720403381e200cc083405b80660304035806501e206dc11a80b700b501966e085d700a203b40e9809d08c6031c032815b031901ae060823d000a01ac231845b0ab606640df406b81e203dc060823500b500ce06d80c1047a037c093803301e2030411e80510bae00140e981011b8201f40638083005203a42b780a9069500ce11e80c100d603c406f812700a2175c0e980331e2a03a609b900f056500ce02881d3003200cc0df40df80a200140e9846308b6037c731810c80d7030411e8051000a074c035856f1cc603a422d80df021b156c086834900fa06fa074c12700a20304074412781e203de0db80b680d7030402885d703a6031c035834901d303c40e980e901b608d4142900f0219030607b8243018103de0f0854500a2175c06380f705e639040e640f781e2038c060402b806e03da000c0010055049600085648247000427f4117800212ea084c00112c904160008956819300044b140a380022472049c001129901660008934806f00dc02c403f9e5e048a01bc173065e0cb4694400f833e024c001803707a2032403881cd001e0c8a01bc09307a200dc0978003019d00de10380930ae60f440ce80370006126406488f90ba6064421b84d10642) (ReplayFast.packedGroup 5 0x2f0c5e08007006a183416383c6802705b41e9800b0022001403d80b70026067a007c011033e000c0f683d3002a07340b6857f00160354002807b016e058c0f4800f004a004e00981ae801f0044005800507a611dc00a85130a0e0244036826c8007067c0f683d30016004405b8477033e003c7ff893f015e00644fe8003005606ba001c19f00223ffc53280d900160354002801500060084035806714f2194c02b400f8022002c06a800307a6001403d8015033e003c032805b0b26166c23c89e10ade005c0b18013029e01ac00cc4a70141005e008800b01aa00141e98477002a000c0cf84af018e01ac00b400f8022000c1e980150d16003c6f38513009e1da200bc045029d003e1e9800b0022001403d803b002a1a2c0eb84770006067c49f8085001d002e0cf81cd001619ec001819f0ed2006400b81ec80330354005867b044a006c01480030ed21fc411c82430646208400c805e80530054008819f0a0207a46f3893f21e900660b680d5002a00440cf8391031a053c136801905c2044c01c83311715006e00580030ed219ec3f8824b018a067c0f5818b012e07b42be8011033e06d40d787490aa60474031400b8472092c121801500221a2c06a87f10012002c0168115035a400c01b400b90420054008868b01aa1fc400180091bae0614018801b00fe0c7c005401b8012067c221832300720b1465a8d2119fa31ac30782ea802b01e434286770052067c00a801102160444410857f0306062c004867f0fe2006c55584770bca331200dc19f03d6006a014c0150306062c00180090022067c0f6857f00521da45a185e5198a19dc33f87f108ee018c0f5804a8053067c0f6802920e219d48584029802a0044004819f0a1e1fc434280391a3500563428014802f0c7c1d181b92045005600480170cfe00a40cf80d500ea07a4410816d0afe00443f88015022606345a18ce905ea113c1058d1a8053067c00181550012004408980be802f000c0aa80170cfe052200bc01703d202040438009151a20840b6857f002200a405e80490cfe020400884770412018c01e856f07aa043c04f8153059500f60018dcf0d821af418b85ab076500a600180b100520d1a00bc003001200445e38155033e24fc499867f002e171c0a4402180e60184020401580220934002400f8ed2077c0274003802215cc1e8800308f202543428011001e05441e88573000611e421c8071086e0e24002807b0fe2013400a807903d2014c02a8046802b0f440088573000611e403888f90932067c00a804501aa24fc0ec8bbe8023004400480d5018a067c01081e10116017425a86890fe21a1c0ec803c8043))) (q (q (ReplayFast.packedGroup 4 0xc084800b0346157c0cf81ed0fe2024c03c8007001a00241128e29001e0554008801382ce0412008c003001204240d181fb105e36ec0ce802700a20494103400f8006003411286cb0212068c0fd882f1b7620b43cd816d01261c1c7dc904f1c3e1e8c3b480c9020a09941308b43188e14bc68d83e901e60812005c003034604242af87f10126001c0068009038a0044790882d0f360894714800b001e0554827810480230014084400f833e01fc0f6400b800601e40f481a30212157c003800d0012007411285f70d96168a003c19f039a000c0078007020a002441082250212149c0d1819f0fe20004790882d0fa6157c2ba80930afa01bc0f4800b003e02ec0e2866702fa047c01f854f085603547c8850902420cec5738332801f001c0828009104208940cf87f102cd002e0018007020a002441082250212149c0d1819f0fe2000479086cd105a396c3e98093022e02846ef84f701aa142405683070536007c0214007800600240d1819f0fe2000441082250212149c790882d1cb603ac08b80a11dc6193485840058a4e0892001c7f1104201e4008800b01aa000c33d800507a602dc0048015033e421c14680330222065a001c00307a600440cf80d503da07340078075000e39e404589470025001e1e9800b0022110c4eb8b5f00d2) (ReplayFast.packedGroup 2 0x14050800b020a08040498e6d00ee0162007c6f10dda026a002c0090002001405d8109033e1fc40e08059044a004c005c19f0212070402c807f00061fc40498001034604242af800700460032000c0030002067a002c003000e00340d18009033e1fc4049800b0142045c3298487105a04240028f6e8017)) (q (ReplayFast.packedGroup 1 0x24c367842d000215e40848e6d0abe016400780110fb20e14442888903923c0440484ed09de1dc46ef818f01a600ba008c003000e00340d18009033e) (ReplayFast.packedGroup 0 0x181a3000e0034004819f000a028400581050402))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27388 : (runProg 6 (evenMask 217) (s27388,get4 s27388 0) p27388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 18] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h84 h88 h92 h96 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s27388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R (R Z5549 u32 32) u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1862,Z7005,Z1862,Z1862⟩,(R Z2650 u56 56)⟩,⟨⟨Z176,Z3880,Z176,Z176⟩,⟨(R u88 Z1184 88),(R Z5802 u112 112),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2006,Z7258,Z2006,Z2006⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z354,(R (R Z4828 u32 32) u96 96),Z354,Z354⟩,⟨(R Z1381 u28 28),Z6442,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2228 107),Z7517,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u92 Z594 92),Z5233,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1583,Z6789,Z1583,Z1583⟩,⟨(R u16 Z2455 16),Z7790,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1067 u22 22),(R (R Z5616 u32 32) u96 96),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1885,Z7079,Z1885,Z1885⟩,Z2731⟩,⟨⟨(R u65 Z226 65),(R Z4318 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1266,Z6074,Z1266,Z1266⟩,⟨Z2053,Z7291,Z2053,Z2053⟩,Z2947⟩,⟨⟨Z392,(R (R (R Z4956 u22 22) u32 32) u96 96),Z392,Z392⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6596,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u43 Z2245 43),Z7563,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3197⟩,⟨⟨(R u16 Z683 16),(R (R (R (R Z5317 u22 22) u32 32) u84 84) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1615,Z6833,Z1615,Z1615⟩,(R u113 Z2514 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1132 88),(R (R Z5711 u32 32) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1939,Z7144,Z1939,Z1939⟩,(R u120 Z2775 120)⟩,⟨⟨Z286,(R (R Z4564 u32 32) u96 96),Z286,Z286⟩,⟨Z1305,Z6168,Z1305,Z1305⟩,⟨(R u120 Z2091 120),Z7420,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R Z2995 u124 124)⟩,⟨⟨Z472,(R (R (R (R Z5092 u22 22) u32 32) u78 78) u96 96),Z472,Z472⟩,⟨Z1498,Z6664,Z1498,Z1498⟩,⟨(R u109 Z2314 109),Z7622,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3236⟩,⟨⟨(R u16 Z786 16),(R (R Z5392 u84 84) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1749,Z6870,Z1749,Z1749⟩,(R u49 Z2531 49),Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1166,(R (R Z5766 u32 32) u96 96),Z1166,Z1166⟩,⟨Z1979,Z7202,Z1979,Z1979⟩,(R u120 Z2816 120)⟩,⟨⟨Z328,(R (R (R Z4758 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨(R u92 Z1336 92),Z6350,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2201,Z7471,Z2201,Z2201⟩,(R Z3074 u28 28)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5150 u32 32) u78 78) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1525,Z6729,Z1525,Z1525⟩,⟨(R u45 Z2332 45),Z7732,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3267⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5467 u22 22) u32 32) u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u43 Z1789 43),Z6932,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2588 49),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,(R (R Z5578 u112 112) u124 124),Z988,Z988⟩,⟨Z1867,Z7021,Z1867,Z1867⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R Z188 u84 84),Z3884,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1191,Z6006,Z1191,Z1191⟩,⟨Z2021,Z7263,Z2021,Z2021⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨Z360,(R (R Z4859 u32 32) u96 96),Z360,Z360⟩,⟨(R u92 Z1387 92),Z6530,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2233 107),Z7534,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3169⟩,⟨⟨(R u92 Z607 92),(R (R Z5248 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1587,Z6793,Z1587,Z1587⟩,⟨(R u49 Z2492 49),Z7795,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z5653 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1889,Z7091,Z1889,Z1889⟩,(R (R Z2756 u22 22) u56 56)⟩,⟨⟨(R u65 Z239 65),(R (R Z4382 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1278,Z6094,Z1278,Z1278⟩,⟨Z2060,Z7403,Z2060,Z2060⟩,Z2960⟩,⟨⟨Z406,(R (R Z5015 u32 32) u96 96),Z406,Z406⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),Z6600,(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2250 43),Z7587,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3204⟩,⟨⟨Z724,(R (R (R Z5342 u32 32) u84 84) u96 96),Z724,Z724⟩,⟨(R Z1620 u96 96),Z6849,(R Z1620 u96 96),(R Z1620 u96 96)⟩,(R u113 Z2518 113),Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1136 88),(R (R Z5716 u32 32) u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1947,Z7164,Z1947,Z1947⟩,Z2780⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4571 u32 32) u96 96) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1313,Z6204,Z1313,Z1313⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7440,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999⟩,⟨⟨Z480,(R Z5102 u78 78),Z480,Z480⟩,⟨Z1505,Z6686,Z1505,Z1505⟩,⟨(R u109 Z2319 109),Z7631,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3244⟩,⟨⟨(R u16 Z795 16),(R (R Z5415 u84 84) u124 124),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1768,Z6875,Z1768,Z1768⟩,(R u113 Z2551 113),Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),(R (R Z5772 u32 32) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1985,Z7212,Z1985,Z1985⟩,(R u120 Z2822 120)⟩,⟨⟨Z334,(R Z4767 u78 78),Z334,Z334⟩,⟨Z1342,Z6388,Z1342,Z1342⟩,⟨Z2205,Z7478,Z2205,Z2205⟩,(R Z3078 u28 28)⟩,⟨⟨(R u43 Z532 43),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1541 u22 22) u32 32),Z6745,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u45 Z2336 45),Z7775,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5472 u22 22) u32 32) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1827 107),Z6944,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2605 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z5585 u124 124),Z1005,Z1005⟩,⟨Z1875,Z7033,Z1875,Z1875⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z193 u84 84),(R (R Z4010 u32 32) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1230 88),Z6034,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2043,Z7277,Z2043,Z2043⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1391 92),Z6577,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2237 107),Z7538,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3180⟩,⟨⟨(R u45 Z628 45),(R (R Z5269 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1591,Z6800,Z1591,Z1591⟩,⟨(R u113 Z2506 113),Z7836,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R (R Z5666 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u45 Z1899 45),Z7119,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R (R Z2760 u22 22) u56 56)⟩,⟨⟨(R Z268 u22 22),Z4440,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1283,Z6118,Z1283,Z1283⟩,⟨(R Z2072 u56 56),Z7407,(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2971⟩,⟨⟨(R u65 Z437 65),(R (R Z5020 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z6620,Z1471,Z1471⟩,⟨(R u107 Z2277 107),Z7601,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3208⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5375 u32 32) u84 84) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6853,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2523 49),Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1148,Z1148⟩,⟨Z1959,Z7171,Z1959,Z1959⟩,Z2805⟩,⟨⟨(R Z299 u78 78),(R (R Z4582 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1317,Z6232,Z1317,Z1317⟩,⟨Z2155,Z7455,Z2155,Z2155⟩,(R u107 Z3037 107)⟩,⟨⟨Z488,(R (R (R Z5117 u32 32) u78 78) u96 96),Z488,Z488⟩,⟨Z1510,Z6696,Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z7703,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5430 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z6882,Z1772,Z1772⟩,(R u113 Z2555 113),Z3569⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R u88 Z1176 88),(R (R Z5777 u32 32) u96 96),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1989,Z7222,Z1989,Z1989⟩,(R u120 Z2868 120)⟩,⟨⟨Z343,(R Z4790 u84 84),Z343,Z343⟩,⟨(R u92 Z1347 92),Z6414,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2213 43),Z7483,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z548 107),(R Z5166 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1554,Z6758,Z1554,Z1554⟩,⟨(R u109 Z2361 109),Z7779,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3321⟩,⟨⟨Z941,(R (R Z5522 u32 32) u96 96),Z941,Z941⟩,⟨Z1837,Z6953,Z1837,Z1837⟩,(R u113 Z2616 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1057,(R (R Z5611 u32 32) u96 96),Z1057,Z1057⟩,⟨Z1879,Z7052,Z1879,Z1879⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),Z6058,(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z2048,Z7284,Z2048,Z2048⟩,(R u113 Z2934 113)⟩,⟨⟨(R u88 Z385 88),Z4868,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u92 Z1395 92),Z6592,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2241 107),Z7553,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3184⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5274 u32 32) u96 96) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1611,Z6812,Z1611,Z1611⟩,⟨(R u113 Z2510 113),Z7843,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1124 88),(R (R Z5671 u32 32) u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1925 109),Z7139,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2769⟩,⟨⟨(R Z272 u22 22),(R (R Z4516 u32 32) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1293,Z6152,Z1293,Z1293⟩,⟨(R u120 Z2081 120),Z7416,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2990⟩,⟨⟨Z455,(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),Z455,Z455⟩,⟨Z1489,Z6638,Z1489,Z1489⟩,⟨(R u45 Z2309 45),Z7611,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3220⟩,⟨⟨(R u16 Z778 16),(R (R (R Z5380 u32 32) u84 84) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6858,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2527 49),Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1162,(R (R Z5761 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1967,Z7196,Z1967,Z1967⟩,(R Z2810 u56 56)⟩,⟨⟨Z310,(R (R Z4741 u32 32) u96 96),Z310,Z310⟩,⟨Z1327,Z6336,Z1327,Z1327⟩,⟨Z2178,Z7459,Z2178,Z2178⟩,(R u107 Z3045 107)⟩,⟨⟨Z500,(R (R (R Z5138 u32 32) u78 78) u96 96),Z500,Z500⟩,⟨Z1516,Z6716,Z1516,Z1516⟩,⟨(R u109 Z2327 109),Z7721,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5454 u22 22) u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,Z6903,Z1779,Z1779⟩,Z2574,Z3591⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨(R u88 Z1180 88),(R (R (R Z5782 u32 32) u96 96) u112 112),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1993,Z7242,Z1993,Z1993⟩,(R u120 Z2874 120)⟩,⟨⟨Z349,(R (R (R Z4803 u22 22) u32 32) u96 96),Z349,Z349⟩,⟨Z1353,Z6426,Z1353,Z1353⟩,⟨(R u43 Z2224 43),Z7492,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5212 u22 22) u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6782,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7784,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3328⟩,⟨⟨Z959,(R (R Z5543 u32 32) u96 96),Z959,Z959⟩,⟨Z1853,Z6991,Z1853,Z1853⟩,Z2637,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z984 u84 84),(R (R Z5550 u32 32) u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1863,Z7006,Z1863,Z1863⟩,(R Z2651 u56 56)⟩,⟨⟨Z178,Z3881,Z178,Z178⟩,⟨Z1186,(R (R Z5867 u112 112) u124 124),Z1186,Z1186⟩,⟨Z2017,Z7259,Z2017,Z2017⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨(R u16 Z355 16),(R (R Z4839 u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1382 u28 28),Z6446,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2229 107),Z7531,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u92 Z599 92),Z5234,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1584,Z6790,Z1584,Z1584⟩,⟨Z2456,Z7791,Z2456,Z2456⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1068,Z5626,Z1068,Z1068⟩,⟨Z1886,Z7081,Z1886,Z1886⟩,Z2734⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4330 u22 22) u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1267,Z6086,Z1267,Z1267⟩,⟨Z2054,Z7292,Z2054,Z2054⟩,Z2949⟩,⟨⟨(R u88 Z395 88),(R (R Z4969 u32 32) u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),Z6597,(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2246 43),Z7565,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3199⟩,⟨⟨(R u16 Z685 16),(R (R Z5326 u22 22) u84 84),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1617,Z6834,Z1617,Z1617⟩,(R u113 Z2515 113),Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1133 88),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1943,Z7151,Z1943,Z1943⟩,(R u120 Z2776 120)⟩,⟨⟨Z289,(R (R Z4566 u32 32) u96 96),Z289,Z289⟩,⟨Z1306,Z6182,Z1306,Z1306⟩,⟨(R u120 Z2094 120),Z7422,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R Z2996 u124 124)⟩,⟨⟨Z475,(R (R Z5094 u22 22) u78 78),Z475,Z475⟩,⟨Z1499,Z6670,Z1499,Z1499⟩,⟨(R u109 Z2315 109),Z7623,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5409 u84 84) u112 112) u124 124),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1754,Z6871,Z1754,Z1754⟩,(R u49 Z2532 49),Z3538⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R (R Z5767 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1980,Z7206,Z1980,Z1980⟩,(R u120 Z2818 120)⟩,⟨⟨Z330,(R Z4760 u78 78),Z330,Z330⟩,⟨(R u92 Z1337 92),Z6368,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2202,Z7474,Z2202,Z2202⟩,(R Z3075 u28 28)⟩,⟨⟨Z509,(R (R (R Z5151 u32 32) u78 78) u96 96),Z509,Z509⟩,⟨Z1526,Z6730,Z1526,Z1526⟩,⟨(R u45 Z2333 45),Z7771,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3270⟩,⟨⟨Z926,(R (R (R (R Z5468 u22 22) u32 32) u96 96) u112 112),Z926,Z926⟩,⟨(R u107 Z1815 107),Z6935,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2602 113),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z992,(R Z5579 u112 112),Z992,Z992⟩,⟨Z1870,Z7022,Z1870,Z1870⟩,Z2681⟩,⟨⟨(R Z190 u84 84),Z3885,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1192,Z6008,Z1192,Z1192⟩,⟨Z2022,Z7264,Z2022,Z2022⟩,(R u120 Z2887 120)⟩,⟨⟨(R u16 Z362 16),(R (R Z4860 u32 32) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1388 92),Z6532,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2234 107),Z7535,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3171⟩,⟨⟨(R u92 Z611 92),(R (R Z5258 u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1588,Z6795,Z1588,Z1588⟩,⟨(R u49 Z2495 49),Z7796,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3380⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1089,(R (R Z5663 u32 32) u96 96),Z1089,Z1089⟩,⟨Z1890,Z7094,Z1890,Z1890⟩,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨Z244,(R (R Z4384 u32 32) u96 96),Z244,Z244⟩,⟨Z1279,Z6098,Z1279,Z1279⟩,⟨Z2062,Z7404,Z2062,Z2062⟩,Z2962⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1466,Z6608,Z1466,Z1466⟩,⟨(R u43 Z2252 43),Z7597,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3205⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5363 u32 32) u84 84) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1622 u96 96),Z6850,(R Z1622 u96 96),(R Z1622 u96 96)⟩,(R u113 Z2519 113),Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1137 88),(R (R Z5753 u32 32) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1953,Z7166,Z1953,Z1953⟩,Z2785⟩,⟨⟨Z296,(R (R (R Z4572 u32 32) u96 96) u112 112),Z296,Z296⟩,⟨Z1314,Z6218,Z1314,Z1314⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z483,(R Z5104 u78 78),Z483,Z483⟩,⟨Z1506,Z6688,Z1506,Z1506⟩,⟨(R u109 Z2320 109),Z7699,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3250⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5417 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,Z6877,Z1769,Z1769⟩,(R u113 Z2552 113),Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1173 u24 24),(R (R Z5773 u32 32) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1986,Z7214,Z1986,Z1986⟩,(R u120 Z2823 120)⟩,⟨⟨Z335,(R (R Z4774 u32 32) u96 96),Z335,Z335⟩,⟨(R u92 Z1344 92),Z6392,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2206,Z7479,Z2206,Z2206⟩,Z3105⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1544 u22 22),Z6747,(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨(R u45 Z2338 45),Z7776,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3317⟩,⟨⟨(R Z932 u84 84),(R Z5473 u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1828 107),Z6945,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2612 113),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z5586,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1876,Z7035,Z1876,Z1876⟩,(R u113 Z2708 113)⟩,⟨⟨Z194,(R (R Z4011 u32 32) u96 96),Z194,Z194⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6042,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2044,Z7280,Z2044,Z2044⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4865 u32 32) u96 96) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1392 92),Z6584,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2238 107),Z7541,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3181⟩,⟨⟨Z639,(R (R Z5270 u32 32) u96 96),Z639,Z639⟩,⟨Z1592,Z6803,Z1592,Z1592⟩,⟨(R u113 Z2507 113),Z7837,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1094,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1094,Z1094⟩,⟨(R u45 Z1905 45),Z7122,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u120 Z2762 120)⟩,⟨⟨Z269,(R (R Z4474 u32 32) u96 96),Z269,Z269⟩,⟨Z1286,Z6120,Z1286,Z1286⟩,⟨Z2076,Z7408,Z2076,Z2076⟩,Z2978⟩,⟨⟨(R u65 Z440 65),Z5023,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1472,Z6624,Z1472,Z1472⟩,⟨(R u45 Z2299 45),Z7602,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3209⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5376 u32 32) u84 84) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6854,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2524 49),Z3506⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨Z1159,(R (R (R Z5758 u32 32) u96 96) u124 124),Z1159,Z1159⟩,⟨Z1962,Z7191,Z1962,Z1962⟩,Z2807⟩,⟨⟨Z300,(R (R Z4586 u32 32) u96 96),Z300,Z300⟩,⟨Z1324,Z6298,Z1324,Z1324⟩,⟨Z2175,Z7456,Z2175,Z2175⟩,(R u107 Z3041 107)⟩,⟨⟨Z489,(R Z5120 u78 78),Z489,Z489⟩,⟨Z1513,Z6700,Z1513,Z1513⟩,⟨(R u109 Z2324 109),Z7704,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3259⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5433 u22 22) u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,Z6883,Z1774,Z1774⟩,(R u113 Z2556 113),Z3572⟩⟩,⟨⟨⟨Z147,Z3866,Z147,Z147⟩,⟨(R u88 Z1177 88),(R (R Z5778 u32 32) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1990,Z7224,Z1990,Z1990⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z344,(R Z4791 u84 84),Z344,Z344⟩,⟨(R u92 Z1348 92),Z6418,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2214 43),Z7484,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u107 Z551 107),(R Z5170 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1563,Z6761,Z1563,Z1563⟩,⟨(R u109 Z2363 109),Z7781,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3322⟩,⟨⟨Z944,Z5530,Z944,Z944⟩,⟨Z1847,Z6958,Z1847,Z1847⟩,(R u113 Z2617 113),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1063 u22 22),(R (R (R Z5612 u32 32) u96 96) u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1881,Z7068,Z1881,Z1881⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,Z6066,Z1254,Z1254⟩,⟨Z2049,Z7285,Z2049,Z2049⟩,(R u113 Z2937 113)⟩,⟨⟨Z386,(R Z4909 u78 78),Z386,Z386⟩,⟨Z1397,Z6593,Z1397,Z1397⟩,⟨Z2242,Z7556,Z2242,Z2242⟩,Z3185⟩,⟨⟨(R u109 Z663 109),(R (R Z5275 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1612,Z6813,Z1612,Z1612⟩,⟨(R u113 Z2511 113),Z7850,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1125 88),(R (R Z5708 u32 32) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1930 109),Z7140,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2771 120)⟩,⟨⟨(R Z273 u22 22),(R (R Z4554 u32 32) u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1301,Z6156,Z1301,Z1301⟩,⟨(R u120 Z2085 120),Z7417,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2991⟩,⟨⟨Z459,(R (R Z5079 u78 78) u84 84),Z459,Z459⟩,⟨Z1490,Z6646,Z1490,Z1490⟩,⟨(R u45 Z2311 45),Z7617,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3232⟩,⟨⟨(R u16 Z779 16),(R (R (R Z5381 u32 32) u84 84) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1731,Z6862,Z1731,Z1731⟩,(R u49 Z2528 49),Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1163,(R (R Z5762 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1970,Z7198,Z1970,Z1970⟩,(R Z2811 u56 56)⟩,⟨⟨Z320,(R (R Z4752 u78 78) u84 84),Z320,Z320⟩,⟨(R Z1330 u28 28),Z6340,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2195,Z7460,Z2195,Z2195⟩,(R Z3047 u124 124)⟩,⟨⟨Z501,(R Z5147 u78 78),Z501,Z501⟩,⟨Z1517,Z6720,Z1517,Z1517⟩,⟨(R u109 Z2328 109),Z7722,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨Z883,(R (R (R Z5464 u22 22) u32 32) u96 96),Z883,Z883⟩,⟨Z1780,Z6908,Z1780,Z1780⟩,Z2575,Z3593⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨(R u88 Z1181 88),(R (R (R Z5786 u32 32) u96 96) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1994,Z7244,Z1994,Z1994⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨Z350,Z4815,Z350,Z350⟩,⟨Z1358,Z6430,Z1358,Z1358⟩,⟨(R u43 Z2225 43),Z7496,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z558 107),Z5223,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1570 u78 78),Z6784,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7786,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3337⟩,⟨⟨Z960,(R (R Z5544 u32 32) u96 96),Z960,Z960⟩,⟨Z1856,Z7002,Z1856,Z1856⟩,Z2643,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z985 u84 84),(R Z5561 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1864,Z7008,Z1864,Z1864⟩,(R u120 Z2660 120)⟩,⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z1187,Z5978,Z1187,Z1187⟩,⟨Z2018,Z7260,Z2018,Z2018⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨Z357,(R (R Z4849 u32 32) u96 96),Z357,Z357⟩,⟨(R Z1384 u28 28),Z6500,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2230 107),Z7532,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u92 Z605 92),(R (R Z5237 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1585,Z6791,Z1585,Z1585⟩,⟨(R u49 Z2490 49),Z7792,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R Z5633 u112 112),Z1070,Z1070⟩,⟨Z1887,Z7086,Z1887,Z1887⟩,Z2742⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4332 u22 22) u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1275,Z6088,Z1275,Z1275⟩,⟨Z2056,Z7398,Z2056,Z2056⟩,Z2958⟩,⟨⟨(R u88 Z398 88),(R (R Z4992 u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z6598,(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨(R u43 Z2247 43),Z7579,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3202⟩,⟨⟨Z688,(R (R (R Z5330 u32 32) u84 84) u96 96),Z688,Z688⟩,⟨Z1618,Z6837,Z1618,Z1618⟩,(R u113 Z2516 113),Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z5714 u32 32) u96 96) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1944,Z7157,Z1944,Z1944⟩,Z2777⟩,⟨⟨Z292,(R (R (R Z4569 u32 32) u96 96) u112 112),Z292,Z292⟩,⟨Z1307,Z6198,Z1307,Z1307⟩,⟨(R Z2097 u112 112),Z7435,(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2997⟩,⟨⟨Z477,(R (R Z5095 u22 22) u78 78),Z477,Z477⟩,⟨Z1503,Z6676,Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z7627,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3241⟩,⟨⟨(R u16 Z790 16),(R (R Z5410 u84 84) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1755,Z6872,Z1755,Z1755⟩,(R u113 Z2549 113),Z3539⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1168,Z1168⟩,⟨Z1981,Z7209,Z1981,Z1981⟩,(R u120 Z2819 120)⟩,⟨⟨Z331,(R Z4761 u78 78),Z331,Z331⟩,⟨Z1340,Z6372,Z1340,Z1340⟩,⟨Z2203,Z7476,Z2203,Z2203⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z510 u78 78),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1529,Z6739,Z1529,Z1529⟩,⟨(R u45 Z2334 45),Z7772,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3276⟩,⟨⟨Z929,(R (R (R (R Z5470 u22 22) u32 32) u96 96) u124 124),Z929,Z929⟩,⟨(R u107 Z1818 107),Z6937,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2603 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R Z5580 u112 112),Z993,Z993⟩,⟨Z1873,Z7026,Z1873,Z1873⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z191 u84 84),(R Z3979 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1193,Z6026,Z1193,Z1193⟩,⟨Z2035,Z7271,Z2035,Z2035⟩,Z2893⟩,⟨⟨(R u16 Z364 16),(R (R Z4861 u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1389 92),Z6572,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2235 107),Z7536,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3173⟩,⟨⟨(R Z613 u80 80),Z5267,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1589,Z6797,Z1589,Z1589⟩,⟨(R u49 Z2499 49),Z7814,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1090,(R (R Z5664 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u45 Z1892 45),Z7098,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2758 u22 22) u56 56)⟩,⟨⟨Z247,(R (R Z4430 u32 32) u96 96),Z247,Z247⟩,⟨Z1280,Z6112,Z1280,Z1280⟩,⟨Z2064,Z7405,Z2064,Z2064⟩,Z2965⟩,⟨⟨(R u1 Z417 1),(R (R (R Z5018 u32 32) u96 96) u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1467,Z6612,Z1467,Z1467⟩,⟨(R u107 Z2270 107),Z7599,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3206⟩,⟨⟨Z764,(R (R (R Z5373 u32 32) u84 84) u96 96),Z764,Z764⟩,⟨(R Z1623 u96 96),Z6851,(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u113 Z2521 113),Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5754 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1955,Z7167,Z1955,Z1955⟩,Z2787⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4578 u32 32) u96 96) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,Z6226,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7443,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z484,(R (R (R Z5105 u32 32) u78 78) u96 96),Z484,Z484⟩,⟨Z1507,Z6692,Z1507,Z1507⟩,⟨(R u109 Z2321 109),Z7701,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5418 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z6879,Z1770,Z1770⟩,(R u113 Z2553 113),Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1174,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1174,Z1174⟩,⟨Z1987,Z7220,Z1987,Z1987⟩,Z2833⟩,⟨⟨Z340,(R Z4785 u84 84),Z340,Z340⟩,⟨(R u92 Z1345 92),Z6400,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2210 43),Z7480,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z545 107),(R Z5157 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1550,Z6751,Z1550,Z1550⟩,⟨(R u45 Z2339 45),Z7777,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3318⟩,⟨⟨(R Z933 u84 84),Z5519,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1830 107),Z6948,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2613 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R (R Z5598 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1877,Z7036,Z1877,Z1877⟩,(R u113 Z2714 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4012 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z6045,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2046,Z7281,Z2046,Z2046⟩,(R u113 Z2928 113)⟩,⟨⟨Z380,(R (R Z4866 u32 32) u96 96),Z380,Z380⟩,⟨(R u92 Z1393 92),Z6586,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2239 107),Z7547,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3182⟩,⟨⟨(R u109 Z657 109),(R (R Z5271 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1593 u32 32),Z6805,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u113 Z2508 113),Z7839,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),(R (R (R Z5669 u32 32) u96 96) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1918 109),Z7127,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z270 u22 22),(R (R Z4476 u32 32) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1290,Z6136,Z1290,Z1290⟩,⟨(R u120 Z2078 120),Z7410,(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2979⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1473,Z6628,Z1473,Z1473⟩,⟨(R u45 Z2300 45),Z7604,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3210⟩,⟨⟨(R Z775 u80 80),(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6855,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2525 49),Z3512⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z1160,(R (R Z5759 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1964,Z7193,Z1964,Z1964⟩,(R Z2808 u56 56)⟩,⟨⟨Z308,(R (R Z4588 u32 32) u96 96),Z308,Z308⟩,⟨Z1325,Z6316,Z1325,Z1325⟩,⟨Z2176,Z7457,Z2176,Z2176⟩,(R u107 Z3042 107)⟩,⟨⟨Z495,(R Z5126 u78 78),Z495,Z495⟩,⟨Z1514,Z6710,Z1514,Z1514⟩,⟨(R u109 Z2325 109),Z7708,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5441 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,Z6892,Z1775,Z1775⟩,(R u113 Z2557 113),Z3574⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨(R u88 Z1178 88),(R (R (R (R Z5780 u32 32) u96 96) u112 112) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1991,Z7226,Z1991,Z1991⟩,(R u120 Z2871 120)⟩,⟨⟨Z346,(R Z4792 u84 84),Z346,Z346⟩,⟨(R u92 Z1349 92),Z6420,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2222 43),Z7487,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z554 107),(R Z5181 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6779,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7782,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3325⟩,⟨⟨Z953,(R (R Z5532 u32 32) u96 96),Z953,Z953⟩,⟨Z1849,Z6970,Z1849,Z1849⟩,Z2626,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1064 u22 22),(R (R (R Z5614 u32 32) u96 96) u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1882,Z7069,Z1882,Z1882⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4214 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1255,Z6070,Z1255,Z1255⟩,⟨Z2050,Z7288,Z2050,Z2050⟩,Z2942⟩,⟨⟨(R u88 Z389 88),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1412,Z6594,Z1412,Z1412⟩,⟨(R u43 Z2243 43),Z7558,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3191⟩,⟨⟨(R u109 Z664 109),(R (R Z5276 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1613,Z6817,Z1613,Z1613⟩,⟨(R u113 Z2512 113),Z7852,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z5709 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u109 Z1931 109),Z7141,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2772 120)⟩,⟨⟨Z277,(R (R Z4556 u32 32) u96 96),Z277,Z277⟩,⟨Z1302,Z6160,Z1302,Z1302⟩,⟨(R u120 Z2087 120),Z7418,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R Z2993 u124 124)⟩,⟨⟨Z466,(R (R Z5080 u78 78) u84 84),Z466,Z466⟩,⟨Z1493,Z6650,Z1493,Z1493⟩,⟨(R u45 Z2312 45),Z7619,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3234⟩,⟨⟨(R u16 Z781 16),(R Z5382 u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1742,Z6863,Z1742,Z1742⟩,(R u49 Z2529 49),Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1164,Z1164⟩,⟨Z1975,Z7200,Z1975,Z1975⟩,(R Z2812 u56 56)⟩,⟨⟨Z321,(R (R Z4753 u22 22) u78 78),Z321,Z321⟩,⟨(R u92 Z1334 92),Z6346,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2196,Z7463,Z2196,Z2196⟩,Z3063⟩,⟨⟨Z505,(R (R (R Z5148 u32 32) u78 78) u96 96),Z505,Z505⟩,⟨Z1518,Z6722,Z1518,Z1518⟩,⟨(R u45 Z2330 45),Z7728,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3264⟩,⟨⟨(R Z904 u22 22),(R (R (R Z5465 u22 22) u32 32) u96 96),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1781,Z6915,Z1781,Z1781⟩,(R u49 Z2576 49),Z3595⟩⟩,⟨⟨⟨Z172,Z3876,Z172,Z172⟩,⟨(R u88 Z1182 88),(R (R (R Z5787 u32 32) u96 96) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1995,Z7246,Z1995,Z1995⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z351,(R (R Z4816 u32 32) u96 96),Z351,Z351⟩,⟨Z1360,Z6434,Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z7500,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z565,Z5224,Z565,Z565⟩,⟨(R (R Z1571 u78 78) u96 96),Z6785,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7787,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3351⟩,⟨⟨Z962,(R (R (R Z5546 u32 32) u96 96) u112 112),Z962,Z962⟩,⟨Z1858,Z7003,Z1858,Z1858⟩,Z2648,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z986 u84 84),Z5571,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1866,Z7015,Z1866,Z1866⟩,(R u120 Z2666 120)⟩,⟨⟨Z185,Z3883,Z185,Z185⟩,⟨Z1190,Z5996,Z1190,Z1190⟩,⟨Z2020,Z7261,Z2020,Z2020⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨(R u16 Z358 16),Z4858,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1385 u28 28),Z6504,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2232 107),Z7533,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3158⟩,⟨⟨Z606,Z5247,Z606,Z606⟩,⟨Z1586,Z6792,Z1586,Z1586⟩,⟨(R u49 Z2491 49),Z7793,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5646 u112 112),Z1076,Z1076⟩,⟨Z1888,Z7089,Z1888,Z1888⟩,(R Z2755 u56 56)⟩,⟨⟨(R u65 Z233 65),Z4379,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1276,Z6092,Z1276,Z1276⟩,⟨Z2058,Z7402,Z2058,Z2058⟩,Z2959⟩,⟨⟨(R Z401 u80 80),(R (R Z5002 u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),Z6599,(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2248 43),Z7584,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3203⟩,⟨⟨Z696,(R (R Z5335 u84 84) u112 112),Z696,Z696⟩,⟨(R Z1619 u96 96),Z6848,(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u113 Z2517 113),Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1135 88),(R (R Z5715 u32 32) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1946,Z7162,Z1946,Z1946⟩,Z2778⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4570 u32 32) u96 96) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1312,Z6200,Z1312,Z1312⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7438,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2998 u124 124)⟩,⟨⟨Z478,(R (R Z5096 u22 22) u78 78),Z478,Z478⟩,⟨Z1504,Z6680,Z1504,Z1504⟩,⟨(R u109 Z2317 109),Z7629,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3242⟩,⟨⟨(R u16 Z792 16),(R (R Z5411 u84 84) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1756,Z6873,Z1756,Z1756⟩,(R u113 Z2550 113),Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z5771 u32 32) u96 96) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1982,Z7210,Z1982,Z1982⟩,(R u120 Z2821 120)⟩,⟨⟨Z333,(R Z4766 u78 78),Z333,Z333⟩,⟨Z1341,Z6377,Z1341,Z1341⟩,⟨Z2204,Z7477,Z2204,Z2204⟩,(R Z3077 u28 28)⟩,⟨⟨(R u43 Z522 43),(R (R (R (R Z5154 u32 32) u78 78) u96 96) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1538,Z6742,Z1538,Z1538⟩,⟨(R u45 Z2335 45),Z7773,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3292 120)⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5471 u22 22) u32 32) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1819 107),Z6940,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2604 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R Z5584 u124 124),Z999,Z999⟩,⟨Z1874,Z7030,Z1874,Z1874⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z192 u84 84),(R (R Z4009 u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1200,Z6028,Z1200,Z1200⟩,⟨Z2041,Z7275,Z2041,Z2041⟩,(R u49 Z2902 49)⟩,⟨⟨Z366,(R (R Z4862 u32 32) u96 96),Z366,Z366⟩,⟨(R u92 Z1390 92),Z6574,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2236 107),Z7537,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3176⟩,⟨⟨Z618,(R (R Z5268 u32 32) u96 96),Z618,Z618⟩,⟨Z1590,Z6798,Z1590,Z1590⟩,⟨(R u49 Z2505 49),Z7831,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1091,(R (R Z5665 u32 32) u96 96),Z1091,Z1091⟩,⟨(R u45 Z1898 45),Z7106,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2759 u22 22)⟩,⟨⟨Z262,(R (R Z4432 u32 32) u96 96),Z262,Z262⟩,⟨Z1281,Z6116,Z1281,Z1281⟩,⟨Z2067,Z7406,Z2067,Z2067⟩,Z2968⟩,⟨⟨(R u65 Z434 65),(R (R Z5019 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,Z6616,Z1468,Z1468⟩,⟨(R u107 Z2272 107),Z7600,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3207⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5374 u32 32) u84 84) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1624,Z6852,Z1624,Z1624⟩,Z2522,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R (R Z5755 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1956,Z7169,Z1956,Z1956⟩,Z2802⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4580 u32 32) u96 96) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,Z6230,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7453,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z485,(R Z5108 u78 78),Z485,Z485⟩,⟨Z1509,Z6694,Z1509,Z1509⟩,⟨(R u109 Z2322 109),Z7702,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3255⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5421 u22 22) u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,Z6880,Z1771,Z1771⟩,(R u113 Z2554 113),Z3557⟩⟩,⟨⟨⟨Z139,Z3862,Z139,Z139⟩,⟨(R u88 Z1175 88),(R (R (R Z5776 u32 32) u96 96) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1988,Z7221,Z1988,Z1988⟩,Z2839⟩,⟨⟨Z341,(R (R (R Z4789 u32 32) u84 84) u96 96),Z341,Z341⟩,⟨(R u92 Z1346 92),Z6406,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2212 43),Z7482,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z547 107),(R Z5165 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1552,Z6755,Z1552,Z1552⟩,⟨(R u109 Z2360 109),Z7778,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3320⟩,⟨⟨Z936,Z5521,Z936,Z936⟩,⟨Z1833,Z6950,Z1833,Z1833⟩,(R u113 Z2614 113),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,(R (R Z5609 u32 32) u96 96),Z1056,Z1056⟩,⟨Z1878,Z7039,Z1878,Z1878⟩,(R u113 Z2718 113)⟩,⟨⟨(R u1 Z199 1),(R (R Z4084 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z6050,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2047,Z7282,Z2047,Z2047⟩,(R u113 Z2930 113)⟩,⟨⟨(R u88 Z382 88),(R (R Z4867 u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u92 Z1394 92),Z6588,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2240 107),Z7552,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3183⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5272 u32 32) u96 96) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1610,Z6809,Z1610,Z1610⟩,⟨(R u113 Z2509 113),Z7842,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1123 88),(R (R Z5670 u32 32) u96 96),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1924 109),Z7137,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z271 u22 22),(R (R Z4514 u32 32) u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1292,Z6140,Z1292,Z1292⟩,⟨Z2079,Z7414,Z2079,Z2079⟩,Z2989⟩,⟨⟨(R u65 Z449 65),(R (R Z5075 u78 78) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,Z6630,Z1477,Z1477⟩,⟨(R u45 Z2306 45),Z7608,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3211⟩,⟨⟨Z776,(R (R (R (R Z5379 u32 32) u84 84) u96 96) u124 124),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6857,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2526 49),Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R (R Z5760 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1965,Z7195,Z1965,Z1965⟩,(R Z2809 u56 56)⟩,⟨⟨Z309,Z4589,Z309,Z309⟩,⟨Z1326,Z6320,Z1326,Z1326⟩,⟨Z2177,Z7458,Z2177,Z2177⟩,(R u107 Z3044 107)⟩,⟨⟨Z499,(R (R (R Z5128 u32 32) u78 78) u96 96),Z499,Z499⟩,⟨Z1515,Z6712,Z1515,Z1515⟩,⟨(R u109 Z2326 109),Z7711,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5444 u22 22) u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z6900,Z1778,Z1778⟩,(R u113 Z2558 113),Z3575⟩⟩,⟨⟨⟨Z162,Z3873,Z162,Z162⟩,⟨(R u88 Z1179 88),(R (R (R Z5781 u32 32) u96 96) u112 112),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1992,Z7239,Z1992,Z1992⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z347,(R (R Z4794 u84 84) u112 112),Z347,Z347⟩,⟨Z1352,Z6422,Z1352,Z1352⟩,⟨(R u43 Z2223 43),Z7488,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6780,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7783,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3326⟩,⟨⟨Z958,(R (R Z5542 u32 32) u96 96),Z958,Z958⟩,⟨Z1850,Z6990,Z1850,Z1850⟩,Z2628,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1065 u22 22),(R (R Z5615 u32 32) u96 96),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1884,Z7073,Z1884,Z1884⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z225 65),(R Z4262 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1261,Z6072,Z1261,Z1261⟩,⟨Z2051,Z7290,Z2051,Z2051⟩,Z2946⟩,⟨⟨(R u88 Z391 88),(R (R Z4927 u32 32) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u92 Z1442 92),Z6595,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2244 43),Z7560,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3193⟩,⟨⟨(R u16 Z682 16),(R Z5305 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1614,Z6830,Z1614,Z1614⟩,(R u113 Z2513 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,(R (R Z5710 u32 32) u96 96),Z1131,Z1131⟩,⟨(R u109 Z1936 109),Z7142,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u120 Z2774 120)⟩,⟨⟨Z283,(R (R Z4562 u32 32) u96 96),Z283,Z283⟩,⟨Z1304,Z6166,Z1304,Z1304⟩,⟨Z2088,Z7419,Z2088,Z2088⟩,(R Z2994 u124 124)⟩,⟨⟨Z471,(R (R Z5088 u22 22) u78 78),Z471,Z471⟩,⟨Z1497,Z6658,Z1497,Z1497⟩,⟨(R u109 Z2313 109),Z7620,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3235⟩,⟨⟨(R u16 Z784 16),(R (R Z5385 u84 84) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1748,Z6869,Z1748,Z1748⟩,(R u49 Z2530 49),Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,(R (R (R Z5765 u32 32) u96 96) u124 124),Z1165,Z1165⟩,⟨Z1976,Z7201,Z1976,Z1976⟩,(R u120 Z2815 120)⟩,⟨⟨Z323,(R Z4754 u78 78),Z323,Z323⟩,⟨(R u92 Z1335 92),Z6348,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2199,Z7467,Z2199,Z2199⟩,Z3073⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5149 u32 32) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1519,Z6725,Z1519,Z1519⟩,⟨(R u45 Z2331 45),Z7729,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3265⟩,⟨⟨(R Z906 u22 22),(R (R (R Z5466 u22 22) u32 32) u96 96),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1782,Z6916,Z1782,Z1782⟩,(R u49 Z2579 49),Z3598⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,⟨(R u88 Z1183 88),(R (R Z5788 u32 32) u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1996,Z7247,Z1996,Z1996⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z353,Z4825,Z353,Z353⟩,⟨Z1371,Z6438,Z1371,Z1371⟩,⟨(R u107 Z2227 107),Z7513,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z576 16),(R (R Z5225 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1572,Z6787,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7788,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3357⟩,⟨⟨Z982,(R (R (R Z5548 u32 32) u96 96) u124 124),Z982,Z982⟩,⟨Z1859,Z7004,Z1859,Z1859⟩,(R Z2649 u56 56),Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27388 ok27388)

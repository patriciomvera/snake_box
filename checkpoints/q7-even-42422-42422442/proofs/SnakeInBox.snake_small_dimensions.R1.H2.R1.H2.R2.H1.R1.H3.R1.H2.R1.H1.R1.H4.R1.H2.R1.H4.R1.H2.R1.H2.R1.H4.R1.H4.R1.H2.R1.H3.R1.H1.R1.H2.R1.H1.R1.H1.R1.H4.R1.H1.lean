import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s16878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855301930079440338968) (lf 57349) (lf 57349)) (node (lf 102815948431499) (lf 1153025969217847332) (lf 102815948431499) (lf 102815948431499)) (lf 114912858317001) (lf 8523800691)) (node (node (lf 7379454317793767399558) (lf 139650191573046) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 93694038668630720082395158) (lf 15101272277) (lf 1157564758318907584)) (node (node (lf 10268876947) (lf 9127583752) (lf 10268876947) (lf 10268876947)) (lf 106115691405471) (lf 133056612319460) (lf 3408201)) (node (node (lf 8191210140077751713934) (lf 8560054943508725055508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 99135754527527676485861384) (lf 7584194637) (lf 86871082516496))) (node (node (node (lf 1122437) (lf 112160789856286) (lf 1122437) (lf 1122437)) (node (lf 59927477755949) (lf 1153025970023153712) (lf 59927477755949) (lf 59927477755949)) (lf 8855446076609772716176) (lf 17248985273)) (node (node (lf 1679505) (lf 113261912113206) (lf 1679505) (lf 1679505)) (lf 106115288719529) (lf 614427) (lf 3457297)) (node (node (lf 12282159251) (lf 1004417077119418404) (lf 12282159251) (lf 12282159251)) (lf 1441187619047702584) (lf 16443613413) (lf 3375457)) (node (node (lf 100066833784966) (lf 96768163708966) (lf 100066833784966) (lf 100066833784966)) (lf 13893197963) (lf 110621361578709332567834702) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 1376296) (lf 10134560903) (lf 10134560903)) (lf 35737416605713) (lf 9002984002601856041108) (lf 17114816755)) (node (node (lf 7600770206283894702214) (lf 131954281152576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 138001528627387) (lf 761933) (lf 3260709)) (node (node (lf 972878684850667668) (lf 81372987424776) (lf 972878684850667668) (lf 972878684850667668)) (lf 1153027620231151792) (lf 1908841) (lf 3211631)) (node (node (lf 31339370061861) (lf 103365904662576) (lf 31339370061861) (lf 31339370061861)) (lf 8707854109071898132676) (lf 62129856716849) (lf 9371783738148436525072))) (node (node (node (lf 79791760605869320014209030) (lf 113261241024556) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 1080961228892078224) (lf 1777815) (lf 14093884494345342271550)) (node (node (lf 114908697059465) (lf 139653010145376) (lf 114908697059465) (lf 114908697059465)) (lf 12953559227) (lf 12986944728738600517712) (lf 3178809)) (node (node (lf 12550627467) (lf 6494001586253917896712) (lf 12550627467) (lf 12550627467)) (lf 5302198343) (lf 132506789159081) (lf 3391869)) (node (node (lf 128104447402121) (lf 17181425726) (lf 128104447402121) (lf 128104447402121)) (lf 53331750412365) (lf 132506789224625) (lf 112160387203096)))) (node (node (node (node (lf 1138821) (lf 94568603549726) (lf 1138821) (lf 1138821)) (node (lf 128654404575370) (lf 8560081975002093977638) (lf 128654404575370) (lf 128654404575370)) (lf 132505178595529) (lf 7986798647)) (node (node (lf 1171595) (lf 113262583201856) (lf 1171595) (lf 1171595)) (lf 105015642742935) (lf 15101272265) (lf 3293443)) (node (node (lf 117108257235077) (lf 11006631972) (lf 117108257235077) (lf 117108257235077)) (lf 140200686117023) (lf 7047258181) (lf 3457357)) (node (node (lf 125905692598437) (lf 97867541135396) (lf 125905692598437) (lf 125905692598437)) (lf 128107132035209) (lf 7315497005) (lf 7084306408210998558736))) (node (node (node (lf 1220741) (lf 139648580960286) (lf 1220741) (lf 1220741)) (node (lf 15906218155) (lf 1153051259730493502) (lf 15906218155) (lf 15906218155)) (lf 1728659) (lf 17248755897)) (node (node (lf 918828891648376964) (lf 139650191573046) (lf 918828891648376964) (lf 918828891648376964)) (lf 12416639145) (lf 2056413) (lf 3326229)) (node (node (lf 1253401) (lf 1062965522348212272) (lf 1253401) (lf 1253401)) (lf 106115691421881) (lf 16443547813) (lf 3490145)) (node (node (lf 126456052375686) (lf 96768432144426) (lf 126456052375686) (lf 126456052375686)) (lf 12249052440094493458500) (lf 132507192058063) (lf 112159850332176))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 729111) (lf 16846250171)) (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 7010609527555859234970) (lf 14832804045) (lf 3211559)) (node (node (lf 1269787) (lf 96766150443016) (lf 1269787) (lf 1269787)) (lf 11953940561512800755716) (lf 108807456308923179341512744) (lf 3408241)) (node (node (lf 57728185999397) (lf 129754184122416) (lf 57728185999397) (lf 57728185999397)) (lf 100948774286038799349235726) (lf 62129454063665) (lf 86871619387416))) (node (node (node (lf 92919001325703) (lf 1523770) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 2023647) (lf 9445881521099734106334)) (node (node (lf 14027202705) (lf 9371783759039157452854) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 1013431976714764496) (lf 3350935)) (node (node (lf 1810621) (lf 91268994875406) (lf 1810621) (lf 1810621)) (lf 15503843527) (lf 7315742763) (lf 3359103)) (node (node (lf 101716168319113) (lf 129756331606096) (lf 101716168319113) (lf 101716168319113)) (lf 44535523123217) (lf 16443662515) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 105563719991326) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 7674692304856976687146) (lf 26941055131685) (lf 26941055131685)) (lf 123709085556881) (lf 2023607)) (node (node (lf 11476787339) (lf 139652204838996) (lf 11476787339) (lf 11476787339)) (lf 9076626847213796245654) (lf 14564270233) (lf 3293449)) (node (node (lf 3691192343) (lf 14161412144) (lf 3691192343) (lf 3691192343)) (lf 140200551833759) (lf 7315693605) (lf 3539279)) (node (node (lf 125355601207428) (lf 107763145932836) (lf 125355601207428) (lf 125355601207428)) (lf 8560226109437932765320) (lf 1080994218402152620) (lf 8855211853688846254096))) (node (node (node (lf 13221666949) (lf 7084387480700872769566) (lf 13221666949) (lf 13221666949)) (lf 130304812916909) (lf 102762974726248130400632900) (lf 1153056760913395896)) (node (node (lf 43432789811215) (lf 116560715481146) (lf 43432789811215) (lf 43432789811215)) (lf 12416524441) (lf 1663131) (lf 3522841)) (node (node (lf 10330573028832560988180) (lf 1098994320306765886) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 141300197744817) (lf 7047274535) (lf 3195235)) (node (node (lf 22542605918217) (lf 104465013653546) (lf 22542605918217) (lf 22542605918217)) (lf 14027432139) (lf 1144046262788374758) (lf 131951059927056))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 974919) (lf 1711434936395595836)) (node (node (lf 44533509398537) (lf 131955086458956) (lf 44533509398537) (lf 44533509398537)) (lf 9224218816401005428890) (lf 778319) (lf 3309867)) (node (node (lf 1302683) (lf 114358336749576) (lf 1302683) (lf 1302683)) (lf 125907840344261) (lf 16175145191) (lf 3178869)) (node (node (lf 97318121824421) (lf 107764488110136) (lf 97318121824421) (lf 97318121824421)) (lf 131405666967695) (lf 13577312604388730732592) (lf 7084261376612771282968))) (node (node (node (lf 110511187370117) (lf 1687630) (lf 110511187370117) (lf 110511187370117)) (lf 102816619585683) (lf 2023575) (lf 9408965512754617893054)) (node (node (lf 12013707411) (lf 8855301948771138011194) (lf 12013707411) (lf 12013707411)) (lf 35738356211743) (lf 942183) (lf 3473729)) (node (node (lf 10551960982613777399830) (lf 8781505941087655018510) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 57729796874309) (lf 15906726091) (lf 3473791)) (node (node (lf 128105521225897) (lf 17181802604) (lf 128105521225897) (lf 128105521225897)) (lf 62127843418185) (lf 2007157) (lf 9371765728147973521432)))) (node (node (node (node (lf 4630585349) (lf 100066161770526) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 1153035865225297962) (lf 59926403964965) (lf 59926403964965)) (lf 132506252353681) (lf 17249001717)) (node (node (lf 1417355) (lf 102266795671606) (lf 1417355) (lf 1417355)) (lf 31339772715033) (lf 761883) (lf 3326223)) (node (node (lf 10671562903) (lf 15973638254) (lf 10671562903) (lf 10671562903)) (lf 1144019871287689374) (lf 15906709733) (lf 3424599)) (node (node (lf 1324114368224616454) (lf 130852890460196) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 13893214411) (lf 1957999) (lf 102264245534736))) (node (node (node (lf 2617319431) (lf 7822284265248361283614) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 134705007206549) (lf 2056315)) (node (node (lf 113810124972175) (lf 109964048269376) (lf 113810124972175) (lf 113810124972175)) (lf 94905178124558541550665754) (lf 6510321741) (lf 3473695)) (node (node (lf 101715094446217) (lf 1062972121565462608) (lf 101715094446217) (lf 101715094446217)) (lf 141300197695665) (lf 15638257831) (lf 3211625)) (node (node (lf 57727649128487) (lf 129753781469226) (lf 57727649128487) (lf 57727649128487)) (lf 15906513101) (lf 1974385) (lf 8264961079325340647440))) (node (node (node (lf 79790579942186610048679940) (lf 8855355982071061905448) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030800529) (lf 1777875) (lf 2089087)) (node (node (lf 1225023082331250696) (lf 123159530176596) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 4362575931) (lf 1827023) (lf 3227955)) (node (node (lf 10671579283) (lf 17180983304) (lf 10671579283) (lf 10671579283)) (lf 1026932878649892996) (lf 15638241481) (lf 3449251)) (node (node (lf 101716705222823) (lf 107764756545596) (lf 101716705222823) (lf 101716705222823)) (lf 8781650092566125297806) (lf 141303419363505) (lf 100065759117336))) (node (node (node (lf 110512261243017) (lf 2080894) (lf 110512261243017) (lf 110512261243017)) (lf 133053390676114) (lf 5973385241) (lf 141304358904001)) (node (node (lf 46730922074117) (lf 7822347334334842257472) (lf 46730922074117) (lf 46730922074117)) (lf 69823216705591) (lf 1990885) (lf 3195205)) (node (node (lf 999886538786652302) (lf 96766955749396) (lf 999886538786652302) (lf 999886538786652302)) (lf 57729796874249) (lf 16040943787) (lf 83572547584016)) (node (node (lf 8560118009301034123400) (lf 7674638258362913259556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 62127843418129) (lf 16443662549) (lf 7379562404179991855128))))) (node (node (node (node (node (lf 155655) (lf 9371810764144247308312) (lf 155655) (lf 155655)) (node (lf 129205167038635) (lf 7674728330355460833316) (lf 129205167038635) (lf 129205167038635)) (lf 123709085573325) (lf 7986896951)) (node (node (lf 7379454317793767399556) (lf 112162668904506) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 93696104730989123407855654) (lf 14564368585) (lf 3162371)) (node (node (lf 14295408787) (lf 950363984912433172) (lf 14295408787) (lf 14295408787)) (lf 140200686117051) (lf 1876069) (lf 3424585)) (node (node (lf 1351717) (lf 91270471270436) (lf 1351717) (lf 1351717)) (lf 114912455614601) (lf 7584194605) (lf 6715326490739862650896))) (node (node (node (lf 10000343173) (lf 113260301500446) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 1153035865762168882) (lf 59927477723173) (lf 59927477723173)) (lf 696403) (lf 16443580633)) (node (node (lf 1417349) (lf 116560447045686) (lf 1417349) (lf 1417349)) (lf 106115288719513) (lf 1007643) (lf 3522833)) (node (node (lf 10671546503) (lf 1071972720797663268) (lf 10671546503) (lf 10671546503)) (lf 1441187619047702576) (lf 15906676933) (lf 3408225)) (node (node (lf 126456052383911) (lf 101166210285606) (lf 126456052383911) (lf 126456052383911)) (lf 1679437) (lf 13503521126143666995278) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 100066832859176) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 9003002017000365523092) (lf 17114816747)) (node (node (lf 927820697673220230) (lf 139650862661696) (lf 927820697673220230) (lf 927820697673220230)) (lf 103916399648939) (lf 15101305045) (lf 3309861)) (node (node (lf 7969822186296669536392) (lf 90169080578056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1153027620096901296) (lf 62129453998121) (lf 3285391)) (node (node (lf 26940786647049) (lf 107763951239216) (lf 26940786647049) (lf 26940786647049)) (lf 1695823) (lf 62129722695761) (lf 8855301925681393827856))) (node (node (node (lf 79791760605869320014209028) (lf 131952938975276) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 1080969475564863632) (lf 1728711) (lf 115457101795695841518534718)) (node (node (lf 114910844559503) (lf 139654083887216) (lf 114910844559503) (lf 114910844559503)) (lf 12685107373) (lf 1585320401457348696) (lf 3277113)) (node (node (lf 12684845205) (lf 8560036922513145774088) (lf 12684845205) (lf 12684845205)) (lf 6912860231) (lf 15638012073) (lf 3416479)) (node (node (lf 101716705222821) (lf 114362363281476) (lf 101716705222821) (lf 101716705222821)) (lf 62127843434573) (lf 141303419117745) (lf 113259898847256)))) (node (node (node (node (lf 1204357) (lf 1294366) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204810) (lf 7674674288259443916838) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 114912858284177) (lf 2023667)) (node (node (lf 1269899) (lf 131954281152576) (lf 1269899) (lf 1269899)) (lf 7010591510958326464662) (lf 1843417) (lf 3350935)) (node (node (lf 14295408773) (lf 14966620196) (lf 14295408773) (lf 14295408773)) (lf 105015911309471) (lf 7047258149) (lf 3490125)) (node (node (lf 94569275629700) (lf 101166076067876) (lf 94569275629700) (lf 94569275629700)) (lf 128107668906121) (lf 132507057873101) (lf 7527028265980833103888))) (node (node (node (lf 1351813) (lf 6863008537417445982238) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 1153049061915164752) (lf 103915728511141) (lf 103915728511141)) (lf 1744981) (lf 15638143161)) (node (node (lf 1171471) (lf 105565599039546) (lf 1171471) (lf 1171471)) (lf 12416639129) (lf 1810587) (lf 3375385)) (node (node (lf 31337759301653) (lf 1098994319367241776) (lf 31337759301653) (lf 31337759301653)) (lf 106115691421873) (lf 15369543845) (lf 3514795)) (node (node (lf 1384489) (lf 97867943788586) (lf 1384489) (lf 1384489)) (lf 12249124497688531386436) (lf 140203907735759) (lf 113259361976336))) (node (node (node (lf 13355835527) (lf 102265856147496) (lf 13355835527) (lf 13355835527)) (lf 62125695639569) (lf 680007) (lf 1144052310303654074)) (node (node (lf 26939175854089) (lf 139651399532616) (lf 26939175854089) (lf 26939175854089)) (lf 9224227824150620029098) (lf 1810645) (lf 3309863)) (node (node (lf 2080595987) (lf 101164197019656) (lf 2080595987) (lf 2080595987)) (lf 11953940565910847266820) (lf 13282128667113555558440) (lf 3457393)) (node (node (lf 57727112224777) (lf 134152230699056) (lf 57727112224777) (lf 57727112224777)) (lf 100949364644900102929465358) (lf 13577312605488510992432) (lf 86871619387416))) (node (node (node (lf 110511187370119) (lf 1572928) (lf 110511187370119) (lf 110511187370119)) (lf 1378133375436873746) (lf 1826967) (lf 9445881521099733975230)) (node (node (lf 1204243) (lf 9371810780636921724982) (lf 1204243) (lf 1204243)) (lf 35738356244535) (lf 1153045214564942040) (lf 3375425)) (node (node (lf 120958896783508) (lf 93468018163726) (lf 120958896783508) (lf 120958896783508)) (lf 1035941177416278150) (lf 7449960491) (lf 3383707)) (node (node (lf 128105521160357) (lf 129757942218856) (lf 128105521160357) (lf 128105521160357)) (lf 62128917192783) (lf 16577880243) (lf 139648178307096)))) (node (node (node (node (lf 80273610948740) (lf 112160789856286) (lf 80273610948740) (lf 80273610948740)) (node (lf 33538393350187) (lf 1153025969620500522) (lf 33538393350187) (lf 33538393350187)) (lf 132506252353737) (lf 16577880247)) (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 9076653869361651826838) (lf 1777817) (lf 3326217)) (node (node (lf 2080563219) (lf 14966718512) (lf 2080563219) (lf 2080563219)) (lf 864796144299327646) (lf 7852564549) (lf 3391829)) (node (node (lf 125355869642884) (lf 114360215797796) (lf 125355869642884) (lf 125355869642884)) (lf 8560262138234951729288) (lf 1080994218401956012) (lf 9371720687753653223440))) (node (node (node (lf 13221798021) (lf 8855274911780210950174) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 102762089264516544363790356) (lf 1108019664322756792)) (node (node (lf 9961593089371192508422) (lf 123157785346106) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1531963) (lf 2056347) (lf 3359007)) (node (node (lf 10330573028832560988168) (lf 140751649882174) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115557171377) (lf 16040927463) (lf 3260771)) (node (node (lf 57727112241189) (lf 107763548586026) (lf 57727112241189) (lf 57727112241189)) (lf 13758980293) (lf 1080995317913796814) (lf 139647641436176))) (node (node (node (lf 40133852209157) (lf 139649252048936) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607917) (lf 581655) (lf 1711434936395464764)) (node (node (lf 1225005488064806920) (lf 139651667968076) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 9224227823600260169882) (lf 1040479) (lf 3457325)) (node (node (lf 1269907) (lf 127552476479496) (lf 1269907) (lf 1269907)) (lf 117111478853765) (lf 15638257865) (lf 3277173)) (node (node (lf 101716168335525) (lf 127555697705016) (lf 101716168335525) (lf 101716168335525)) (lf 113813078204559) (lf 132507192074449) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 1736788) (lf 92919001391241) (lf 92919001391241)) (lf 133603213631667) (lf 9076798002143725928598) (lf 17249067249)) (node (node (lf 7748434236364146507923) (lf 9371810782835944980538) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823350956087) (lf 1594336947366314084) (lf 3506497)) (node (node (lf 10551960982613777399822) (lf 90169885884436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535120437257) (lf 15906726059) (lf 3506559)) (node (node (lf 128104984289417) (lf 6494001601647080685604) (lf 128104984289417) (lf 128104984289417)) (lf 44535388905489) (lf 7852679253) (lf 7084387477402337886232)))) (node (node (node (node (lf 2483200005) (lf 102265185058846) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723179) (lf 9003056036550084984874) (lf 59927477723179) (lf 59927477723179)) (lf 8265082710607389065360) (lf 16577896633)) (node (node (lf 1679499) (lf 105565330604086) (lf 1679499) (lf 1679499)) (lf 35737953443865) (lf 680011) (lf 3375377)) (node (node (lf 10268893319) (lf 2097363) (lf 10268893319) (lf 10268893319)) (lf 1144019321196298398) (lf 16443580645) (lf 3359067)) (node (node (lf 10847144912192706764806) (lf 134151425392676) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 15772262603) (lf 69826572574827) (lf 105562780467216))) (node (node (node (lf 4764803079) (lf 8855301933377975222302) (lf 4764803079) (lf 4764803079)) (lf 35737416605737) (lf 9003002018649834406084) (lf 1040507)) (node (node (lf 113810124955787) (lf 112163071557696) (lf 113810124955787) (lf 113810124955787)) (lf 94905178124558541550600218) (lf 794717) (lf 3490079)) (node (node (lf 119309428007061) (lf 1062977069569114216) (lf 119309428007061) (lf 119309428007061)) (lf 869299194305118384) (lf 16040911047) (lf 3309929)) (node (node (lf 31338833174537) (lf 134151828045866) (lf 31338833174537) (lf 31338833174537)) (lf 14832738501) (lf 62129856946281) (lf 9371765723749927010320))) (node (node (node (lf 79791760533807327459983364) (lf 1409068) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607889) (lf 1827033) (lf 14093884496544902529118)) (node (node (lf 9731956873) (lf 131955623329876) (lf 9731956873) (lf 9731956873)) (lf 4094124077) (lf 2089183) (lf 3309875)) (node (node (lf 10671579275) (lf 6125057697579801018376) (lf 10671579275) (lf 10671579275)) (lf 1026937276696404100) (lf 15638241449) (lf 3187075)) (node (node (lf 97318121824393) (lf 127555966140476) (lf 97318121824393) (lf 97318121824393)) (lf 8781650092016033906830) (lf 132507191877809) (lf 102264782405656))) (node (node (node (lf 6198790635083801870468) (lf 102266795671606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1499191) (lf 6510288969) (lf 17248952545)) (node (node (lf 1243006692703223812) (lf 9371873836529263165504) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 69823216705567) (lf 1925351) (lf 3260741)) (node (node (lf 999903581552459926) (lf 107762072190996) (lf 999903581552459926) (lf 999903581552459926)) (lf 99135754527527676485877828) (lf 16846250155) (lf 6715299469142098378768)) (node (node (lf 8560118009301034107016) (lf 8560081973902582349860) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 62128917192777) (lf 16443547861) (lf 7527136356769936703512))))) (node (node (node (node (node (lf 1161938600137375748) (lf 92369580261406) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 102266125508746) (lf 8560172045895129923620) (lf 102266125508746) (lf 102266125508746)) (lf 132505178595533) (lf 8523800679)) (node (node (lf 2885804043) (lf 123157785346106) (lf 2885804043) (lf 2885804043)) (lf 93696104730989123407757334) (lf 1777877) (lf 3195139)) (node (node (lf 10268876933) (lf 11006533668) (lf 10268876933) (lf 10268876933)) (lf 106115691372703) (lf 7315726437) (lf 3375437)) (node (node (lf 1315106069458231300) (lf 93469494558756) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 114912455598217) (lf 62129722466349) (lf 6862900443329807499280))) (node (node (node (lf 11074084997) (lf 123155906297886) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865974057410596) (lf 8707800054874742849596) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 1745107) (lf 16443580601)) (node (node (lf 1679493) (lf 123157516910646) (lf 1679493) (lf 1679493)) (lf 12953526455) (lf 104576584825608356753915930) (lf 3178773)) (node (node (lf 12282224791) (lf 950362887279837232) (lf 12282224791) (lf 12282224791)) (lf 1441187619047669808) (lf 15906676901) (lf 3440993)) (node (node (lf 126455112851590) (lf 103365233573926) (lf 126455112851590) (lf 126455112851590)) (lf 59928820162629) (lf 140203907735787) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 102265856147496) (lf 13355786375) (lf 13355786375)) (lf 62125695672337) (lf 729159) (lf 17114816699)) (node (node (lf 927828394321764490) (lf 112163608428616) (lf 927828394321764490) (lf 927828394321764490)) (lf 138001394393267) (lf 15101305037) (lf 3326245)) (node (node (lf 972878684850667656) (lf 91268592222216) (lf 972878684850667656) (lf 972878684850667656)) (lf 1613893) (lf 13282160193960349040712) (lf 3342703)) (node (node (lf 57727649128485) (lf 114361021104176) (lf 57727649128485) (lf 57727649128485)) (lf 61028331806735) (lf 62129722695729) (lf 9371810759746200797200))) (node (node (node (lf 84122371432583) (lf 139649520484396) (lf 84122371432583) (lf 84122371432583)) (lf 1080969475564830864) (lf 2023635) (lf 141304358887615)) (node (node (lf 11879456905) (lf 7084387493895012302902) (lf 11879456905) (lf 11879456905)) (lf 12953559213) (lf 1585320401457348688) (lf 3359035)) (node (node (lf 1548443) (lf 8560081958509419560968) (lf 1548443) (lf 1548443)) (lf 13893181639) (lf 8855486620552901755048) (lf 3473789)) (node (node (lf 97318121808009) (lf 127556503011396) (lf 97318121808009) (lf 97318121808009)) (lf 44535523155985) (lf 7852679219) (lf 116558433779736)))) (node (node (node (node (lf 1138823) (lf 100066161770526) (lf 1138823) (lf 1138823)) (node (lf 128655344099466) (lf 1153025969352065062) (lf 128655344099466) (lf 128655344099466)) (lf 123709085573265) (lf 2089207)) (node (node (lf 1400971) (lf 139650862661696) (lf 1400971) (lf 1400971)) (lf 9076653869361651925158) (lf 15101272217) (lf 3547567)) (node (node (lf 954846693886673028) (lf 14161362986) (lf 954846693886673028) (lf 954846693886673028)) (lf 140200551866551) (lf 7852630117) (lf 3359055)) (node (node (lf 125355869667493) (lf 103365099356196) (lf 125355869667493) (lf 125355869667493)) (lf 8560262142083443769540) (lf 132507057823949) (lf 8855193839290336739344))) (node (node (node (lf 1613957) (lf 7084369466302363254814) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 48933972254741) (lf 1153056760913527000)) (node (node (lf 17043571204107) (lf 112162668904506) (lf 17043571204107) (lf 17043571204107)) (lf 12953526441) (lf 1826971) (lf 3424537)) (node (node (lf 31337759285257) (lf 950363986925699122) (lf 31337759285257) (lf 31337759285257)) (lf 106115691389105) (lf 1892455) (lf 3539297)) (node (node (lf 26940786663461) (lf 101166478721066) (lf 26940786663461) (lf 26940786663461)) (lf 12249124504285802504266) (lf 140203773485263) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 112161460944936) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 679959) (lf 7852630077)) (node (node (lf 44531361898505) (lf 116561923440716) (lf 44531361898505) (lf 44531361898505)) (lf 9224227824150620029082) (lf 1810637) (lf 3326247)) (node (node (lf 2080595979) (lf 103363220307976) (lf 2080595979) (lf 2080595979)) (lf 11953940565911115702276) (lf 13282160193960348811304) (lf 3482023)) (node (node (lf 57727649128457) (lf 17181311024) (lf 57727649128457) (lf 57727649128457)) (lf 100949364644900102929432590) (lf 13577312605488510795824) (lf 6715326495137909162008))) (node (node (node (lf 84122371432581) (lf 1638472) (lf 84122371432581) (lf 84122371432581)) (lf 1378164161762451474) (lf 2023623) (lf 9445881521099197104318)) (node (node (lf 3422724115) (lf 7527136375461634375738) (lf 3422724115) (lf 3422724115)) (lf 35738356244511) (lf 1153045214564909264) (lf 3408193)) (node (node (lf 1302559) (lf 104463134605326) (lf 1302559) (lf 1302559)) (lf 1646665) (lf 16040960235) (lf 3408255)) (node (node (lf 128104447385737) (lf 134155988795496) (lf 128104447385737) (lf 128104447385737)) (lf 53331750412305) (lf 16846315699) (lf 6863008534118911098904)))) (node (node (node (node (lf 1409359877) (lf 123155906297886) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 7674728333653995716650) (lf 59926672416811) (lf 59926672416811)) (lf 123709085524113) (lf 17114783927)) (node (node (lf 13624500363) (lf 139653010145376) (lf 13624500363) (lf 13624500363)) (lf 1515577) (lf 761931) (lf 3211535)) (node (node (lf 3691241495) (lf 15839420524) (lf 3691241495) (lf 3691241495)) (lf 1144019871287689398) (lf 7852564517) (lf 3473749)) (node (node (lf 1368103) (lf 127554355527716) (lf 1368103) (lf 1368103)) (lf 8560262142083443753096) (lf 1067481769849749676) (lf 1179664))) (node (node (node (lf 1006706695) (lf 9371783745845017919518) (lf 1006706695) (lf 1006706695)) (lf 15906218149) (lf 102762974726248130400632852) (lf 1153056760108089528)) (node (node (lf 87420906365067) (lf 131953878499386) (lf 87420906365067) (lf 87420906365067)) (lf 33539064487979) (lf 9224371956932425629850) (lf 3408159)) (node (node (lf 84122774184073) (lf 140752455188542) (lf 84122774184073) (lf 84122774184073)) (lf 141300197728441) (lf 16577798375) (lf 3309923)) (node (node (lf 31339370061863) (lf 114360618450986) (lf 31339370061863) (lf 31339370061863)) (lf 15906480331) (lf 1144046262788374734) (lf 6863008529720864587792))) (node (node (node (lf 22541666230281) (lf 6863008542915004121128) (lf 22541666230281) (lf 22541666230281)) (lf 106114751733905) (lf 974871) (lf 1711434935858593852)) (node (node (lf 1225023082331250702) (lf 131955220676686) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 1548349) (lf 778271) (lf 3178801)) (node (node (lf 1269899) (lf 129751499767816) (lf 1269899) (lf 1269899)) (lf 125908377247941) (lf 15638257833) (lf 3342709)) (node (node (lf 92919941079177) (lf 129754720993336) (lf 92919941079177) (lf 92919941079177)) (lf 8781650092566125297862) (lf 132507192074417) (lf 1245208))) (node (node (node (lf 110511187435657) (lf 1835104) (lf 110511187435657) (lf 110511187435657)) (lf 133053390700723) (lf 6510288981) (lf 17249067233)) (node (node (lf 1220629) (lf 8855355995265201438784) (lf 1220629) (lf 1220629)) (lf 69823350956063) (lf 1892581) (lf 3522881)) (node (node (lf 10551960982613777367054) (lf 91269397528596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 57730333745221) (lf 16846282987) (lf 3539327)) (node (node (lf 6789194545579406164104) (lf 7674593222366639472676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 62128917192781) (lf 7852564565) (lf 7822257240352062128152)))) (node (node (node (node (lf 4630683653) (lf 105563719991326) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 7674674293757002055728) (lf 33538393350181) (lf 33538393350181)) (lf 8855378520966094717072) (lf 17249001657)) (node (node (lf 1187973) (lf 109963377180726) (lf 1187973) (lf 1187973)) (lf 11511056563710617518104) (lf 679963) (lf 3408145)) (node (node (lf 12282175639) (lf 2097375) (lf 12282175639) (lf 12282175639)) (lf 1581121) (lf 15638241477) (lf 3391835)) (node (node (lf 127005875314855) (lf 17181212708) (lf 127005875314855) (lf 127005875314855)) (lf 13758980235) (lf 69826572574823) (lf 123154966773776))) (node (node (node (lf 2617368583) (lf 9371810767442782191646) (lf 2617368583) (lf 2617368583)) (lf 26941055115281) (lf 8117540287063797563540) (lf 1007675)) (node (node (lf 113810124955783) (lf 113262583201856) (lf 113810124955783) (lf 113810124955783)) (lf 105016045559987) (lf 6241820749) (lf 3522847)) (node (node (lf 828746454143238280) (lf 1071984268823871592) (lf 828746454143238280) (lf 828746454143238280)) (lf 9445602264933595545776) (lf 16040911015) (lf 3342697)) (node (node (lf 57728185999399) (lf 17181261866) (lf 57728185999399) (lf 57728185999399)) (lf 15906480325) (lf 62129856946225) (lf 8264979093723850162192))) (node (node (node (lf 79791760605864921497911300) (lf 105564659515436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 864788446778294416) (lf 1777863) (lf 14093884496544902398014)) (node (node (lf 11879456911) (lf 139652204838996) (lf 11879456911) (lf 11879456911)) (lf 4362575917) (lf 1826975) (lf 3326259)) (node (node (lf 12550660251) (lf 6493992579054663139336) (lf 12550660251) (lf 12550660251)) (lf 1026937276964839556) (lf 16175145161) (lf 3219847)) (node (node (lf 128104984289447) (lf 129754989428796) (lf 128104984289447) (lf 128104984289447)) (lf 1712209) (lf 141303419347153) (lf 105563317338136))) (node (node (node (lf 7379382255801213173892) (lf 105565330604086) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 34638441930803) (lf 6510288921) (lf 17248952513)) (node (node (lf 1243039678052057092) (lf 9372026965513663807564) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 69823216672799) (lf 1990887) (lf 3293509)) (node (node (lf 999903581552459918) (lf 127553281785876) (lf 999903581552459918) (lf 999903581552459918)) (lf 99135164195684672269221896) (lf 15772246187) (lf 7084234350616960499728)) (node (node (lf 1342130966025822218) (lf 7674674287159932289060) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 53331750363153) (lf 134706416615636) (lf 7600923333064909127704))))) (node (node (node (node (node (lf 1106053) (lf 92369580261406) (lf 1106053) (lf 1106053)) (node (lf 128655344107691) (lf 7674638259462424887334) (lf 128655344107691) (lf 128655344107691)) (lf 123709085573321) (lf 8523800631)) (node (node (lf 5033517067) (lf 139650460008506) (lf 5033517067) (lf 5033517067)) (lf 101717107859607) (lf 14564368537) (lf 3285391)) (node (node (lf 14295441557) (lf 14161313828) (lf 14295441557) (lf 14295441557)) (lf 140200686117047) (lf 7852597349) (lf 3391821)) (node (node (lf 95119098552453) (lf 96768029491236) (lf 95119098552453) (lf 95119098552453)) (lf 128106595131529) (lf 7315693645) (lf 7084261372214724771856))) (node (node (node (lf 13221568645) (lf 131951999451166) (lf 13221568645) (lf 13221568645)) (node (lf 11879686315) (lf 1153035866433257532) (lf 11879686315) (lf 11879686315)) (lf 1990867) (lf 17248886969)) (node (node (lf 1679533) (lf 131953610063926) (lf 1679533) (lf 1679533)) (lf 101717107875993) (lf 1810635) (lf 3277077)) (node (node (lf 12282159239) (lf 950363986791481392) (lf 12282159239) (lf 12282159239)) (lf 1441187618913452080) (lf 16443547845) (lf 3473761)) (node (node (lf 1035927981128999046) (lf 17181229094) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 100344827939109294114947140) (lf 132507192090831) (lf 109960827043856))) (node (node (node (lf 10134610055) (lf 139649252048936) (lf 10134610055) (lf 10134610055)) (lf 35737416572945) (lf 974937) (lf 16846315707)) (node (node (lf 927828394321764486) (lf 116561655005256) (lf 927828394321764486) (lf 927828394321764486)) (lf 138001394393259) (lf 1843421) (lf 3162407)) (node (node (lf 972878684850651272) (lf 93467615510536) (lf 972878684850651272) (lf 972878684850651272)) (lf 46734412161093) (lf 13282160193960349040680) (lf 3375473)) (node (node (lf 31338833158153) (lf 127555160834096) (lf 31338833158153) (lf 31338833158153)) (lf 100949364644900102929465414) (lf 62129722499121) (lf 9372026932528314974224))) (node (node (node (lf 92918464454791) (lf 1490998) (lf 92918464454791) (lf 92918464454791)) (lf 8855301943827363070096) (lf 1728663) (lf 140204578824383)) (node (node (lf 14026940553) (lf 7822257256844736544822) (lf 14026940553) (lf 14026940553)) (lf 105565801365676) (lf 1585320401457315920) (lf 3391803)) (node (node (lf 1548437) (lf 90169483231246) (lf 1548437) (lf 1548437)) (lf 13490512007) (lf 7449976939) (lf 3506557)) (node (node (lf 128104984289445) (lf 129755526299716) (lf 128104984289445) (lf 128104984289445)) (lf 53331750412361) (lf 16846332147) (lf 123155503644696)))) (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8560118005998136262698) (lf 1417261) (lf 1417261)) (lf 123709085556937) (lf 2023655)) (node (node (lf 1663115) (lf 112163608428616) (lf 1663115) (lf 1663115)) (lf 9076653869361651925142) (lf 1777865) (lf 3227913)) (node (node (lf 2080579607) (lf 14966669354) (lf 2080579607) (lf 2080579607)) (lf 140200551866527) (lf 7315693637) (lf 3457359)) (node (node (lf 1026915284316102788) (lf 104464611000356) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 7969930299079227113608) (lf 1080994218402152652) (lf 94567664025616))) (node (node (node (lf 11074183301) (lf 9371765731446508404766) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 64327135043605) (lf 1153056760913526968)) (node (node (lf 17043571204103) (lf 113262180548666) (lf 17043571204103) (lf 17043571204103)) (lf 12953526425) (lf 2056403) (lf 3490073)) (node (node (lf 10330573011789929414664) (lf 950367286265937982) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 141300197744825) (lf 7449944167) (lf 3162467)) (node (node (lf 31338833174565) (lf 103365502009386) (lf 31338833174565) (lf 31338833174565)) (lf 12249124504285802504260) (lf 140203773452495) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (lf 11216124826914660876304) (lf 778263) (lf 1711434936395595868)) (node (node (lf 44533509398543) (lf 123158993305676) (lf 44533509398543) (lf 44533509398543)) (lf 9224227824150619963546) (lf 794719) (lf 3244331)) (node (node (lf 3959676955) (lf 107761266884616) (lf 3959676955) (lf 3959676955)) (lf 117111747322053) (lf 13282160193960214593576) (lf 3506545)) (node (node (lf 57728185999369) (lf 129754318340146) (lf 57728185999369) (lf 57728185999369)) (lf 100949364644899552838074382) (lf 13577312605488242360368) (lf 6862900447727854010392))) (node (node (node (lf 92918464454789) (lf 1671244) (lf 92918464454789) (lf 92918464454789)) (lf 1378164162030886930) (lf 1630359) (lf 9445881518900173848766)) (node (node (lf 10134659219) (lf 7600923351756606799930) (lf 10134659219) (lf 10134659219)) (lf 69823350956091) (lf 843877) (lf 3440961)) (node (node (lf 10551960965571011592206) (lf 8707655914397899292686) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 57729259987013) (lf 16846266603) (lf 3441023)) (node (node (lf 101716705222793) (lf 134156257230956) (lf 101716705222793) (lf 101716705222793)) (lf 62127843434513) (lf 9224480056519836713138) (lf 8264961083723387158552)))) (node (node (node (node (lf 2483101701) (lf 139648580960286) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 8560172049193664806954) (lf 33538124898341) (lf 33538124898341)) (lf 132505178546321) (lf 16577781943)) (node (node (lf 1187979) (lf 139654083887216) (lf 1187979) (lf 1187979)) (lf 35737953558553) (lf 1007709) (lf 3293455)) (node (node (lf 10268893331) (lf 15839518828) (lf 10268893331) (lf 10268893331)) (lf 9371810785588751548574) (lf 6778560549) (lf 3359063)) (node (node (lf 1324114369164148775) (lf 129753378816036) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 5302231115) (lf 1080994217999302828) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 7600923336363444011038) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 134704738771141) (lf 1153055660596461752)) (node (node (lf 87420906365063) (lf 139650460008506) (lf 87420906365063) (lf 87420906365063)) (lf 34638576115755) (lf 6510321749) (lf 3440927)) (node (node (lf 101715094462601) (lf 1062965524495695952) (lf 101715094462601) (lf 101715094462601)) (lf 141300197728433) (lf 15638257863) (lf 3178857)) (node (node (lf 26940786663433) (lf 127554758180906) (lf 26940786663433) (lf 26940786663433)) (lf 14027432133) (lf 1144046262788341966) (lf 7084369458605781860368))) (node (node (node (lf 40133852274697) (lf 8855301938875533361192) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607913) (lf 103367511432038938879508502) (lf 1711431637323710524)) (node (node (lf 10035389090457605750792) (lf 139651802185806) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 35738222026797) (lf 1843423) (lf 3162419)) (node (node (lf 1532059) (lf 134149546344456) (lf 1532059) (lf 1532059)) (lf 954875284611965060) (lf 16175145189) (lf 3252619)) (node (node (lf 128104447402149) (lf 17181376568) (lf 128104447402149) (lf 128104447402149)) (lf 8191291231262545068174) (lf 141303419363537) (lf 131951596797976))) (node (node (node (lf 110512261177481) (lf 1966192) (lf 110512261177481) (lf 110512261177481)) (lf 133053122240658) (lf 5973385289) (lf 17249067201)) (node (node (lf 46730922074131) (lf 9371864829330008408128) (lf 46730922074131) (lf 46730922074131)) (lf 34638576148511) (lf 1925349) (lf 3547567)) (node (node (lf 86441664369572064459407374) (lf 93468420816916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 57729259970569) (lf 16040943819) (lf 83572547584016)) (node (node (lf 8560118009301034123428) (lf 8560036937906308562980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 53331750395921) (lf 1675403390463279188) (lf 9371783742546483036184)))) (node (node (node (node (lf 4630814725) (lf 109961766567966) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 8707718983484380266544) (lf 59926672416805) (lf 59926672416805)) (lf 8855446076609906966672) (lf 16577798329)) (node (node (lf 1417361) (lf 112162400469046) (lf 1417361) (lf 1417361)) (lf 1405154423445192728) (lf 1007691) (lf 3440913)) (node (node (lf 10671546515) (lf 950373881590972452) (lf 10671546515) (lf 10671546515)) (lf 11806208975238779568176) (lf 15638241445) (lf 3318163)) (node (node (lf 127005875298439) (lf 93469628776486) (lf 127005875298439) (lf 127005875298439)) (lf 15772278987) (lf 69826572574799) (lf 139647641436176))) (node (node (node (lf 9597689991) (lf 94569274638376) (lf 9597689991) (lf 9597689991)) (lf 62125695672361) (lf 9003002018649834406036) (lf 8523833403)) (node (node (lf 711647915559436422) (lf 116561118134336) (lf 711647915559436422) (lf 711647915559436422)) (lf 105016045559979) (lf 761941) (lf 3178789)) (node (node (lf 972861642219094152) (lf 1071986467847127148) (lf 972861642219094152) (lf 972861642219094152)) (lf 1153027620231151800) (lf 15503777959) (lf 3162479)) (node (node (lf 57727112241161) (lf 101166881374256) (lf 57727112241161) (lf 57727112241161)) (lf 15906611405) (lf 62129856913457) (lf 8855274904083629555728))) (node (node (node (lf 79791760605869319544422404) (lf 112161729380396) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1080969475564863656) (lf 2023641) (lf 14093884496544365527102)) (node (node (lf 14026940559) (lf 131956428636256) (lf 14026940559) (lf 14026940559)) (lf 106115557187757) (lf 12986944728738600517712) (lf 3359031)) (node (node (lf 12550627475) (lf 8560027915313891016712) (lf 12550627475) (lf 12550627475)) (lf 1630279) (lf 16175145129) (lf 3375485)) (node (node (lf 128105521160359) (lf 17181409340) (lf 128105521160359) (lf 128105521160359)) (lf 44535523156041) (lf 141303419314353) (lf 109961363914776))) (node (node (node (lf 7379454313395251101828) (lf 112162400469046) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339772796967) (lf 5973286937) (lf 17248821441)) (node (node (lf 1243039678253408260) (lf 9127485448) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 106115691405495) (lf 1990891) (lf 3342661)) (node (node (lf 999903581552427150) (lf 129752305074196) (lf 999903581552427150) (lf 999903581552427150)) (lf 99135754527527676485877768) (lf 1941613) (lf 86871082516496)) (node (node (lf 1342130966965346314) (lf 7674692301558441803812) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 62128917192721) (lf 2023543) (lf 7822284261949826400280))))))
set_option maxRecDepth 524288 in
private def p16878 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a7626b8a9c966f13540878170966b1bac19147038eb21c0a599c11900ea04fa3b4c76b09a61da432e4b318c7e134c17c86070cb92abe5578449088e0b2a597c611055618d2546c4dd06222a32219c42308651a263068630800b001438f8688958f13545634a97821e04c251cc4d505fa28e237bc4db152d1a8e37b86a28d3f1ab434f470d8ed61c323c8c249048e1e422f7c62d0bde155a596c6ad0ddd0d3e212834e9533109454c4b2b8e5a1bd4193474b8e9a1d2a594c46108e218c258ac615162a10fa551c4d515452c9e55d86ec962b1914186815d162a2c5a592c2fb0597134c1654b1789ba04940ae8180851b133c25d863b162d0a2e145847105190b2e16581709647041c590c11d090e0502564c4dd15912c7e16c8320952f0c3454b4aa195420c8a070c06d00ca004a05ac4dd02a205e405b80b501c22b0409f4a6d884a29b258ec49102811b9e3b186e68dbf1dac36f4acd89962b3238bc76b0e2e115a535c42514d52b762518aca8deb1bdc37a47298e520b6456e4b1b8ee21c3e3a6870e9633015c0994b178cba2b5c2714b1594be0b3a520c4dd061e2902589c2ff05c20cea573c15115cd137e23d83fb09bd2c4621384b4961f022c0094b0d812e2b02399c63b15951b8e37184f30e861cca585c453025d2c2602b812e95df13745774b0788f60ff42704aef86022902359c6eb0de61dac39586b30e522bbc0b84ac7958e043c39681710d7b1bdc35e4411898a10442744b058e4a1ab63ac86ac8c17183c30585009607131c21d4aa3954605c256ecadd06411d863b187610ca92c0637586f30ed61cac359872902e212642714ac585e62b145694aa195421da257fc4db061205ec259866a95fb136c1848a3a95d32ba43594afb8c86190428045ef884e19042f74441884a110235dc6bb15ba0c8a21fc4db0c8a0c3c338443b884a10fa1a7c34f08752be608a8ab88b8f12ec26786eb0e421d7c19184e50b8e195257bc5190b212bd60928a3a95e7109421d4af18e561ca2041c10f15710206040800701052aa632282e68aaf155c5544aef8892138a1bec05706f92bb631e82d90ca52bae2498140955f134c5574ae98ed61c82573c4dd060a04940bd4aaf89c61c843b586b30ed22aba553c493154d2ace2698ab2816f048c05b4ae582b602d40bc4ae3898e05aa570ca3d06422b7e3948add8e561bca56dc48f0aba18d255bc4d709162ada56cc63b147a2b2c56bc72115ab1dac3b44ad389a6181c179865c95a302d404e8012959f0d04310833a959b041c0b54acb89a6181c17e865c95930c2c0928a40958f11f42714ac58ed21dac375832095870bd426a8ab389762a7c5598761088e1d8c39184e2958304140808012957f135c26384ea957b293c3294abb8ec61d8255cc4d505da053c0b84ab7898e19fc27547018ec61c0255aca4f14792ace269863b153e1974558c7610ec61db2557c17108aa1972556c6450c1a136c33b83030cd52aae08c8140949f293c3b04aa98c1a136c2a885010c8616943344aa7823a05020aac4250bf605542804aa58e561aea551c3210d662a863b586ea953f18ec3294a9d823229022cbc4d70b2d2a6e24184cb08792a66264834f08792a5e3228a8d8c2a19aa29fc4730a7e2a3231bc60f0c6d1abe39586ae952b123c2394a938bbe097a53cc53903ba29e2548c611151f123c2b18632951b013c0d24a8b8bda09da37ec71f0df92a261d984b4950f22ac17d881c84cb0cb41324a8586ce004a541c42f06951d5624184728d17146c2b246378a7e11ca317c68b0ea90586317845f0c6d057e0b0815f00252a0628f81928d071a0c00246858d0a001236bc513085e0d32358c75b0dad1a36099868d0d611b6636c87570d9d29fe28f819094fb013c23947538bca1a1e37d86870ea617da53dc02b0466062a53cc049034929de294818c94eb03c453446c78eb61b1a019c0330a5606422c7c58f0ae315bc2b884b48dab1b1c3ad86d4833f1404009819f0a02004c30b8127052515ce2b9820884d703b41354a738012064a538c0330a560d62220c485088129be28f818c94db120c535c4cb087d29a62f4827894cf078c0c54a65806614ac0c74a638afa02541054a618a5217a413c800b0325297e04885790411165e261848109d108de11b85938b2613dc2cb42318462164252ec03d0331031e3b586b2818b031400680c694b700e4298819894b3025425a441589ae122420a84e8816f02dc52847d7849a1f5a52bc4d7084a1204239495f837206b44af4a5589ae122c33d84ea94a7135c201839907ad29460a881788e2715ec10445778c92191c280439582b6004a1c8c39508ba0e422bac52b032505562bb85750969054e0a981550025153e24881448a9b1d8c38944ef8a9e13bc2a64a4f8ec61c8a526c99103c6270a227c455089e1972525c4d906ca0e6420083d68cdb19143364a4987320f02523c6450b6f17b413c420d8af208322dac5b709f616d2522c2ab09260512165c65d0d761cac3b94147840a08240ab857b0afa12d209ec14708c204f2164c2cb09660b222b5c52f0ad6168a521c11f02b20602520c15d02f528fe1788a38947b133c23a84b709c528ee0a8817a947304540b84a3789720fdc1d44a35899e0ffc23e84e6946712e426783f7146311f426f408b8116023c25a4a2f805e064a516c0f104ed) (q (ReplayFast.packedGroup 6 0x6cc0e281b9039a256a0d9c95d039606cc4b0495d93e62572514c6a30e592886015818a94270bdc4054a01942628841088215140208d451445798af2081a5f6c21912fd27ce0df89f297d707940c54bbd897213825d6c4b907ea138235bcbbd09c5126e2c18bac88af1ae438786b709aa02c41b0845709360f222f5c49f078d09d613a85ed0bd619aa5f4c4a909560b3a54cc48315312f9e2658bcc97cb00a4016843c945b0b3c51682c88207054c081439597ae05fc0be8123072901be2658a3b17ae0544230812302fa10f4044802d0025019e0378067002508d6015823497c718f43294be18112030a568c151016e2f5c568817c97bf11f42714bdd8c7e14925edc15d02f92d26230846f07252ba65748b4897b3181c1464bab97560d225ebc11f14752f560a8816a883f0f4420f4bd387c20e5c1e54b4f82462d3a57fc45f08c22bfa5e8c3090cd52f3e2c0863d0ca90e3e028838e977f2efc0bb4bcd82ae0b840b54bcb8b121952086c00702192f262948192978f2f1c40682fb10f52f1e17c82fd101d14de24b84e28a6b14dc29a84728ed3181c292c76909c108d62928235032504c6088813088670d1c219471395e213822b9c2cd0e260b22114c2290ae52f161ff84e495370bc408a873f06410d4e03c82a7023a153a085c35302162a6a3b4c7690e412f0e55d86b49783002403e471588ee1c525dfcb6707992ef651c8720967f010c59f4bbb896e1382574cae914792ee60638b78976f14cc57d4bb58a66146c280457d85ee053c39080c7169102562be809504112ece0a782fb0c7e2aba5d8c02b03251a2633b868896ef02c45bb83ca975f02c40b74b71829e2dc25d6c58110bd2d0e02a8b428eb301543ac4bab8dfe1b122d7c55f02c116b62d785ad0a012ea60ad80bb02f12e9e2cf863b15aa2dd432f80ab05d205fa5d2c36b08e51e4608a87908edf0454399860708ae1dba5d1caf109c52e8608d807e973f24742394b9d8c8a19c25cdc49f07592e663b38af109c92e5e2d58668972b00b41ab4b9388e205025c8c3610eb52e3e249855f056218d2524c40514912e36339860d0c692e2e39b854697130ac45c3c07302792b9608c8ae5016e2b025c2c60d0cd12e0e03981449703181c5a64b7f8ab614025bec52b06b92dee387872696f30bdc0a78b48968f046c5a34b77894205ba5bacad50e1a2dce31d859f0cb611441e640b5823202d25b8c2fb166d2dbe0168358945b17b45164b0b8e0e0eba05ec0bd14a1104e04480a88703104c263848909d10dfe1c0837f085e2c2a5b6c1250c2a0c441474791829e1e425b5c03f00f92da6322866a96cf1c3c35c4b65893e196a5b1c4a30cb92b7604580a89473031c56a8add14710e7e1cf85a707a92d4617e8b5115952d8601080a9001a01f25afc09b00252d762a3871b0e712d6e24f83c896b3009c1ab4b578a4216425aac39b09692d4e245867b09d92d463b98aa502e92b5e56b84e28e2b0d1c21983a70e131c2438a40df816e037c04b809d16a11c06219854d0e4613821bdc37b0e020e9a5a8ca51169f047c0094b4d8c7619725a5c5810b99158e247856308db11b41c94b45868e279a583c5410c652c06293835894b70e641ea495f898e13a23c8c63f05ee0b2a3b5c39707911d8e25083c88e3b001438e475d8c2a19aa3adc397078d11b62368632871b0d941c6475985322d123abc023004e10f23a6c04508e51d161aa8af28e870f8c2c083a7078e1c3438241558bf2055239fc4cf16011ace26786b28aaf19cc2ab4575805615d239ec23b0f211cd62678b06846315bc1184731836e257a273c1bf14b505ce26a817289a3133c27343c989a20f2221ac423086910c6211843089cb133c272465d89a619720bbc4d502ed05be26a816e82eb13540ba465f89a6197a32dc4d30cb5198e2698662879f13441e743cd89a20f321e3c4d1078d0f2e26883ca8d1f1d5c347471b8eba1c6a342c75d0d091be63ae86f88e131d3438446d38e9a1b4a350c74d0d41115e3ac84568e331d8c38c47078ec61c1a252c76b09491b963b586e48dd31ba43a2471f8dd21cf237fc6e90dfd1a5e38f86968d231c7c34846a78e861a9a279c75b09e51a0e3ad86828e5f1d6c39f44f38e5e13ca38ec73509e51c6e39884f2894b1c6c25247198e3a129222bc71908ad2c9631f814f1649137e26784de969304540b8c4d502e1138626784e0869f120c264834e82f7054408c817a8cc3134c3304a3f89aa28fa208c4d708212cbe2498b2e966712445994aa785562a9a54dc42515351b5e00e86d695230aa454840b789ba02da528c4dd14a119b626d866c81e710a407944eb89ae13aa274c4d709d1110e2128442887b109421e43d789b20f5a276c4d709d90f6626c83d887ab13641ea43db89b20f6a338c4db0ce119a626d8668948b0474522417f89ba05fa0bcc4dd02f105ee26e817a82fb13740be466b89b619aa337c4db0cdd2cee2448b3a962f0c2c58b4a4389ba290a5a3c0131582045c09f418189ba060251dc4dd14750436007810c968b0444518c47d099e04cc5828a30968711f451e868d8d1a1cb25a0c55d0c592bd626d831115e92cfe010807a8207132c0b5810b0206025c0094b3d89b20d942394ae589ba2b9259dc4d7098a103c274472b8ece1c2e395870a8e031c043834b3982322902271c4cf09c5) (ReplayFast.packedGroup 6 0x1952596c6a70df510c625b8430949318f42c18c608b170b5c596450185ba0c9a1b4c4d9073210141b48a490b1a162c28042f785ee219a5bbcc7716ed31ee37c873896ef0fb45bb4c7981622ddc63bc453079931d612285d09623015c06b439f89b20da42804351880a0e641b484d906ca0e7c280858d06a22922280c5010aee2c42639c615060e19ba587c46702362c3a638c219135d31be00b8511030931b624a83c698d7090c1914c698d660c8a633c52b06b510f621e8b0108752e8e5d186f292b325644ce81b1134d2bce08a82f102e920d617a88348e23148c2908af282df1c4435e816e98cb0bdc5634c6389f61642630c2db0ca9317e3b38af109bd2b1e25d8ac6907f12ec41f4c5d802e06123a8c4f30ea124fe1fe80d886ab0d542214741849a0c8a352c6a501f51cf639e8741127e1e325c8c2dd165b090419146bb965a0c9a261c243064d02fe02480be874f0e9c261864e82e31aec0b847d787be2e423bbc7d70eed316e0ab8acc98b3118c25a482f898a100c4178a5a8eab0934058875495bf2b7c62a4c57880613a262ac4bb09c5314e1218c0c98a3162449d8bca989f1d2c3b24c4d85ea21e23b5c3e10ed5312e17682f11131239617e88e4989318541868b9c854f04741538142988f0c4c3354bcb89820b745e54be584862f925cdc24d064d2c0e0578682926f0b8c0b54719926e12d2240c48116050fce1f980d889ab098c4e4444b8d42035a1f2c4d5072e02c41f28b9b02de112c38c86b489870d142f884c294b318ec31e88f2828f29640a34aa389820b742c4832115461d8637684a30ec1311637e834a98870e845604c41807e02fa309c2930516184c13c471d81ee1c7261fc4f709f2192a078c0f104f106860d081a3009a18da61ec48116062c045574c3b870a1d5c1ac436786ce12920cfc271033d0ebe172859287570eac24a83ae879302c41e447bb8f760bec17e87b4987300fc03d4c3793aa2c4e4bf812d12a904861458293024209e20fbc1f7162607ea5d7c10f175d30d630a866e9867116c25a4c318a42148c2214bbd87c22ef2181c2e10cf20c0c0e6489584020b3a442c89505f6221254bc4cb14da2a5a617c4cb096930b626c8365094919b6181866c972f19e45cb4c2b8b120eb2599cae5166503be0a880ef1475308e05c8a5081df05f404480ee97f318ec2924b13808606a254bca71088523a62438c22854312e45ef425585420954589483f952e2c145ef483585e20bb447441b997f206e441a47418e7a090441f471b8e361d025cdc397016205bc5b383c8927f0924121883e9277125c5cd45bf925224ec2df893e9853082c27b819297cb16142e64b9392b6121c5808c22968f11845a340f3822e03ca513c45908ce050222fc45f1725288e232842704f20a4250cc2f505de206a0dcc2ed03710ad6265848717c9018e01f802100fd018650c8a23056a289a000c0610002018a613c11b00d604fa5f2c95b1846149c5f28358984b123426380e709d1308e0838a6a8913122420384e8905f117427444b1881a13a422e846107ae12c40bc4433897a10ca077c12301de004a0dcc2eb05de20ba01ec1b900792f3e2608bce96a304545a841f9855a07e2418c2f310612b4e31d8ad2967f076c59f4289809a0a225f5c02517d5308604882048e0311d425b8700981f04645774415898e1052557c481181d17ae2cf85eb0cbd27de31d82f5155d1d5635d817287f7137c1fd87270e961742252c4250ea9113606384d50c7a2ae40a7844d09491d0e1cb84c10e85259616c8bce92c719f41a147138e261d9a4adc4cb12b5130e24084c315e51cc6157860d0cee0a020e1c2af09261a220d9c1b312ca1cc44fb81c312c52d265a4854e983f0bec60ac65d146311540b841f984ae157c0fc4a0980aa28c24fdc6151829256e243895a92cb06cc4b289fb0362282260ec1e714dd306e2428c19899610f260bc4850879305608e847298270abc5754191832609440c84c118ce62e125a5c3f916951026204838c981f130c21e4b7f8aaa2dfa32bc2451819194632884970cad30362c185cc8507131c1414c0b892e128c56347bb8f820bdc3dd418f840a081c004818e845302341144b3f81ca2cfa0c7c4f7031d301e603890a981302341024c07922608444874b2b965628f2602c90b122e087c4894c038a72068a5ffc14f166d1fde2af86808feb147c0f68025031d07860f08bfe8f9f1fd43e78ad90fed300636c826a97e72fcc41e48e585f623925ffc5390086069a0fec56903f92f1e29e81a2910f01240d04881911202c43cd487d85ea0bf443e481789b613745e38817110e22025fec04303492fee29c81a480bb00d402e47918c0e1e425fcc2f505e60bbc4154bf78c762aba418c2fd05f220c25fac319051d2fce17b88f2833700e40cd488785ee221a5e3c4dd178d0836048820c977711d45dd4bf18a921b5638f86cc850712342754281892618d2127c28308aa0a0201ec03d0a62093c36a81988b53123420843d586c20f9c1e4428988e219a4335853d051206a21b4c5a906d20f52013c3870a3a009c1ad446d891e11b25f7c5190a4218b24f9c47b07ce13824b0c47b09a101d608384cb090e10f421d8527013a028404b835900ea2d1c09f455b8ab618ca4aec0270a3a0e1c1ac495b820e10f212dc74b0e4d073612d83408367))) (q (q (ReplayFast.packedGroup 6 0xa5415782b1057a0d963038866857b21ac3ca82bd064a0b461238840857b1bac56a8b4c8177046452880bb017a2b02141c4cb020e121c5bb42658232294405d80bd15822a9a0d9c1b306ca124408c8a51017602f426e8ac1027e01c4009842908e6183443c41b38232294405d80bd158202d20a2c24d10ed03ce16c8adf064502d608c8a5109262bac09f82b100c5011e2638a55023229440238aa7148a00fc05a4047808e0464528848d028a00fc55580b581122b02023cab716c6325c141848d023229440bd815109ba188430e8627056202d429982651912221c0798105027206cc0448ac1008e12bc64082d1045221dc2df82bd0b7a171449e42bd924a193449541b385c6062c0d9884081e705ec246811914a20544571813f057a00fc01080f28e571cac32a493f80ae24fa5a3c8e90c422e92299c4c709d63252077c14f158d038627a85330bfa18b204ec15105c20c0407740978926025c04e8b4700ca0384560811715d52d1e5a3814499130f442da4c6382ba191418782ce989726a44e08217130d0e7630882ab09262cbc318851b191102f608d80bc81870e740614857827e07bc0a047c3884e09e23c4c2d91161115e08c8a5082ef115c0bb423d847a215c1228788847b08f411f87c2926f055c49b40938126030a615c4c11855203e625880d05d6203a02dc6ff0d26016a4fdc4db13f51d3608d874c98bb13d463145158a2a317211bc3b9046d2c3e08b8b0e9963178c13140cb864a032c0994a95898e29522b2c5650c222a52657c5d5193122560af8894977f0d841f480b1177d3236646851b038529261f78a48995b174c64c4cab802a141c1bb842f06960b1e63d854a828f055c1638146995308ac5f54ca78e1a2b543ad84510cb532961528611051d03be263816b005300a40774ca388fa0a32650c11d051d315e2628c56993f0c0419f4c9d87ea139263ec4f50a7217f43194a0d98fa1d9a499c9330342283264dcba306451d463a885f687b3100c1ec4abf89162afa64cc5570c82304258fc4bb08fa2e8c58f4c978cea0a0a5b1c48d12bd14de37585370d662b542238b62992b0c540bd4c93824a28ea562c29715892e7e55d8c82952714640b0466f8c1a19ba332c6650b691a1e28e835a8c3f0e941b9834889db12342764287885e1a1c54141df83be187c1438c928c572a4c4de42878c56189c29c81a3034a0a1c027891b173d324e31389a699230cd44e64c458d8610bc62241df83e2077c4d04c8f801a002403f4c41801a002403d426d8bca09b2368c5150036061234bc0b30d2e1b42285c50b0309066e13f819a987706bc0c2432b93be278419589cc97cf12cc0c04b1f852e2c7a098c29702612c6623f8b18879f10341e74ba182822e8409e4ba591d2256c29381070996121c09e8c3b0b2d2e1e0838be6807700ec02f4b6f8a4e2dba591c00f0022030a517c3f7095628a406a419b8d8e1ac40cd84f104d915ee08c8afc83eb2e1c0398a2f03e9142628484e706921be43644159931a08444d740f381b6022403d801318820564079420b8af6082a1ebc70d15aa0f5a151c2a316452dde0bd8bd506522aaa5b2c4930c612c4660b85fc94ff009453f4a4b82a205f24cdc42f11991d3e4cd8973085e264231bc6371749198e2bd82068803179c61f85fc871b10041c644b1949602ac12680d4895712e41fb84e4888b1d1c3a7870d15e213942688495088a0f1a253c425084e17f2229c3fd16210f5e1e683cb08a22d921e7c0b90962129c25583d708de05e20b7c3ed14921c845bb816e82e705d40b9845308aa128425183cf1636198a09dc6450cd1011e023804b08e604ec242810c991b0abc1404c8b85e62a845694b1f85d62c7a5a9c41916a513ae245867509d52e3e3068673171d31e60a2833b184f010c0ed81a49617055c04d80a70ae5156617a8b0a8aa715642a98afa96172b540638c8a91e323cc2cf88f094931c340638c7882df1394268849502dd20d625d84e48ec70bd41e4c3ed0ec61c841e44745897629222fdc5fb090a1d120dcc835037110c623a8430886711dc219406381b6018a4fbc491184d12f625e8b0a86ff11fc1bf476f897627da22bc3e908ad040e04e810289a7134c3b7496589822592644c5e90bf92c0e0568b02983f053c56a80c70c7e307a5b3c2f50b3e19821e4c0b107da32242688499092a11140b98b67079105be224816e96ef1264272416f816205bc1e54b0581620fb464484e505d21c8433880c70e1a16645bb4a3994722c12645c17302ea128c227496187fa2582644c3ed09ca1d8c3904c8785e20c8c3b186ea8cc3031c56a865f0cc2128c518453785ea1bac379873f15aa2bc429b844e87f7150c1fd4b058e4213920fdcb7f03f504be582812e990b14842fe435597920d540c9419f84e6067a641c63b0ca93206214842704ed31ae16e8c6a8bd7198422885ea98ff19cc37b4c7d95e2315254dc47d052e2a6a41fc6ab0d5a031c392883e8533015414c4c7787fe1d625a8caf1154a20fe5ef8499166d0b2e23e810f05fa181c35b8c0b09320b2a07cc47d107d014e02980f9025d0a6614c813294b702c45a845a78c92169c52d47638e1a031c058817502e6114c3b14c5988fa315252dc4d90732101462c8a5a92770fd449d4c6187fe134254fc4bb153d0f661cc83d8949f18f425d8c55149e) (ReplayFast.packedGroup 6 0x88c21a81690a22087c4d48017128e071c06889b5079a006c0c18533088610bc1d2834d0df61bf44de86a70d860cdc07f86d1053622fa07dc02703e60e1c474808081a30f3407280fb086a006c01083e90446060c10781cb0152034400683d5070a0e4c03e41cb82ca05a448783a3076e0ec429984b5085e1b5c37d87530d4e26ac07e82c50bda03ac13c40fb879a0394010890f07d2088c107816902ca022c05483b7076212d42f38b110a3603ec1ae408b82d2243c04d808b0bce03ec4db895d0a362c4207dc01b0392061435f86b101f6077c17389ab05660b04135827d1361071e2bf8167044503ee19b89bc802f08642bf8223002e03ec10e41b184fe0a7418e8262802f087c10c89a90afe088c199820f002e07c431540178afe060c0d8853306ba071c21a858906ee072c00b851106921bf43618514838f086412c41b18432087c2bf82230362071c0b383cd025a26b410989bb04b318844de4213843e08644d4857f04460fa40d881c702ce0f3409689ad066605940b4890f042626ac016820f0b12160c17382c5011612d41d980a9109a096446842138afe088c10f82190362059c1e686d10d8a1c7c36086a7038e04b44d6801701da03f42158583137a084c31389b6842700b4277836d06f20d5c1db89b4838f08642bf8223043a0864288857f038d077e16282e6838f00b400b8213030906c60e581c7036226dc0ef89ac84271b0436186a70d22000c1b680ff08561a1c1ab835d076e084a07dc1830a4a071c63786c30d221b0435380f500a204f4096801b01f6000c10c857f043e26a400d812d038e31bc36086a70d8610d41ad83d5005a1f4c34880f506da153c1db89b506f226dc0ee8687133e120401c87e707fa01622a7c5890fc10d6e21780fe81f7149409681c701ea014409e87d318de1b0c34886fd0d821a9c00d8219043e26a4288857f01f626dc28d81dd133e00e402f805906b614cc30f89b50bc210de2c187e886b70db45b7802d06b60eec1db843709d226d41fe87e681f7006c001836d06ee0de41ea89b5076e2dba001c05f000603ea299c3d5132114964c582191359148e10785198a522ec224fc6ff0d26017a243c6f90e3e0d242c28548889f26144cb821b131910d64dd821913dd0fa6486821912290f564f3821913650f365f6897686bb26dc10c89ea86b300b41ac8a6d06b9088e1e6822318e10f364dc821713b908760b3897684270de44da41c5866609720accc7b09dd033e008820f079a301c0e2821d02b205a40b280cf0ae216520accc4b04260562067c169019d08764888211120d033e0b3821d0a46033c4c88211138508764bc821112e5033e29085190a06083c00e80cf1396261c4e380d11292072c28a837718890346217801d004202a400680d10da206ac6478c4106da04a45418b2d01fd0346217801d0d821b0c35386fd01fe2a0c094836d00f9033e107859302ce30c4291852104221d3c3d680d11286008406740d181a20872067c20f02ce30c4291852104221d3c3d68593015202244b380cf043b264c2ee899c838b0f34603820f002224344d48985043a26bc0b3816902ca25dc00d85710b2a140c28c85210a4626dc4dd89b3038a10bc0c286c10d861a9c37e80ff150604a41b6837716c2251a1e6c2350023083c1e683e9122e24544dc8213042227744cb816702d200ac4bf8add01522f2400889ef152e0f545be89cf13ce03b42f28513085e007407e86a90c5e17da1f4c20f0442087c10a8985135e00ac0b3897717922a5c4dd858917622334295842f13650f5616285b6879b26a44e482190436261c4e08167041e16244bc802b17622f2429589cb152e266c4e1439397260d5a1b2c6bd0eea1ae438780b116e50d7e3b686b50c7e113c55c4353804201f215ec61109262cbc345863084cb0bd460f82d9166905de08a860705fa05da023c047017621d209fc36107d20f32082cab10cbd02ee082886d057a0d4c05d813f020e046452880ab02f60ba4439886b15ca1e541f68bbb0e5a09941238145171e210215ec2bd10f10d4e15e811915fa21e215ec2bd10d605ec6078ae701760d4c09f810705d20d9425d835e86cb18fc434435f86ca0fb4292847510e50af605d82bd07da0d4e09f8ae50f290af608282bd0f2a2ccc43642bd827e041c43980bb020a04fc07a811914a202ac0bd82e908ea12dc5dd87010e421cb41a2870d07ae167c43682bd048e099215ec49110ee21041a9856100f2219c1c9876906be2d6a132c6a30dea0c9413280d6817702ec4384265852a01442a741058176041443841b38c1a17ba082c4bb023205ec17489f30e422b540828afd15ce0af2082c47b027e041c25d89f30e46153455d872d0dea046452880ab0e421c341b083e7079a0f5424f81b306da03d421a81050be2099221ac11914a211ec1f384bb015627cc390870d07aa127c391854d15761cb437a8361079a06cc56a8ac902f60ba415ec8791702219a082c13f020a011c08c8a5102f60c5457284930556184452286310c6600fc3fb807e836704fc08384bb01ea2ce413285f1167204fc0bd82e915ca06ca132c4350ca61e2445f41b38b3221ac3ca886905b206cc0a283228367124c3068673193218b209fc0bb02322944249813f007e2f8408c8a510926036c09f40bb84ca06cc08c8a51017205ec17480bb15d6)) (q (ReplayFast.packedGroup 6 0x261c008c5df133900060e38003042a005c107800106ee0dc40b380110037006c53d81e303d2252200dc98712860ccc00d80d0802300041bb81c70006085400b801112e62504654897880771b1c0d581db0a6209fc0cb4011802e000c0088001038e0dc41bb8993041e08544c3801b04262672008c00106de0dd41b88377038e143c1a28003042a15fc1078523007610bc0248949138a29ec07381ab03aa00444d083a30a621b5c37e873b0b06151a024c541195204f44a5890111fe254453d801b1762012409580630f5a017406c855b0d3617fc38b406382d2110a02ec161090a122c2f187ad11b2236c06c8a2918c1012622087e48077272c65489568037039407489508003071c0018215002e000400d8a7b130d006e00081c714f6006a013c0e500862cfc0d3807f023a2c7200dc001038e005c1078027130600ec2a08049034a14f400d4049868a001c0068043015203a44c98391074a223a00dc01b133201241d2899301d20174130405f8666099c02ec5e31339012628783490a5e16ec37e80fe8077005c10781c70002028412e8037866e2672017c08901ba02fc12e8ae7110d009e00b8027128606fc0e54027804e005c00081c7041e039401781c5131500be01085310a820d141078295037a07ac52e89670112018c01f8c39015212440b38aab071a0302013c017038e006e00e821e8003071c00180170002006400e821f003607940f0401b842a062c4a440018006085400b80010a62009c4c389a103a607544df801b1291009e0008531002e076c01b8017000608540e38001004e14c40ed80350356143c4c181d90a4a00bc37f869300be04b410f40278a5e14c40d5850f004e076c01d89671306266406e804917c20f444c985c302b2187a01dc531006f078c0e8801b1345009e2988987031626840f081d3003626fa000c1ab038e000c10a8017041e00044c3818b005607845e489cb1956059c4bc400180ba079c0d5850f041e00040e889690a9600ac04480dd0e7202a437c80268003005c02e81e703b606ac0e3850f000615a410a820f12ce260c06e804903b214945f0800106921bf439d85490b72267419b826280030f0c4b389051212143c1d2858502ce264c2a4897307a21cdc39c873b025a266439784f30df21a44000803b0b420d2c02f80d50c0210b401b87170d3501760d581eb038e143c0018017010a29740ef87370e721cec37c869106960d241d1805d03b600d402f868301ee08740e8821f82ce25ca10ec16712e901760d58003042a005c4c389a1019e0754064805d1291077e0d581de84270cdc65841db83b625140e8894283b7076c0f2898283d7143c36484870d99079e0d581cb038e143c0018215002e083c0f0818b03ce0e8c16383488317083c4c380251792059c4e5818b12f1079e0f289670042039420941e1841e250c0158bc902ce255c0c5894083bf143c2a541c78006085410d80170afe113c4e081c7035607940f381d1129a276c4d281cb8a620ddc00c850f0a12139c2c28bf0838f15fc00b81c7089d062e00e850f03960a1c37e858309e203fe39d85448037143c00c81cf003600be2c4834880371bf439d858309dd000e00b820f130a006c4d68003135e00ac1108a671351000e00d89ad01fe26cc00b898514f607a40f189470006087200dc0ff0036005c4c2820f052a077c0c5818d005e009428f8977128e2d244db81cf025a1f4a0efc017130a148c00b898503be26bc11089a901fe079400d82950ac5077e0d580ff1366005c4c2820f03be148c60e8ca903a226ec4db8947133e14c4655821c83bf005c4c280ff1366143c00d836d0356083c4d4802b179226ec5d8851f136e171427787390df208740e5c01d150503fe00b898501b7083c2ba401b802e2614107801b0aea26ca00dc017130a006c06d81cb03c6079c4db80ff135e148c32689ba81ff251c1bb816701fd072e00b8985038f083c51040ff92ee251c4d6813d01f704b43ef40db802e2614107802b031626a411089af02ce083c00b89850056006c4a38977000626cc5388c6707760d52001c0150356083c00b8985005626a45e489bb0a1a036c37d86fd0dfe1a9c39d869301f626b4096800306ee26dc07ec51f176103ee0d581d303d6267c4db853106ee17142a440db802a083c00b898500562f244dd850d15060ddc54089b68037005c4c2857f041e00943fa89b70a0a006c4d485c5044226bc5e489bb01f606ac0ea899f0a62151c39b87390d8e1be452e896b01b600fc008807d11d2059c1d18c6712ee1b5c4d940fb841e00940c5401b802e26141078bea802f15fc1078223043e08644d48017128e039400d80eb866603460f7825c8117010409b807a804f0e8c1a4401b8306149410f82191352005c4a380e5004214442bf83e90446083c0e383cd003603444da80fb004e14cc1d2808b0d861bf41a4836d06e226dc31181f317420202045c0e50042061461d81ab0392267c4db81e100862cfc08e807f07160502013c01b0116061461d81c9133e26dc0f08b3f1642009a045c6c10d4e149c00d80e50042243c0b48165011602a41d984b50bce17f421580fd01d603b44d582c514d103ee10c857f0a22087c4d48017128e060c29281c701a226d41e6801b01ca03fc07d835d0392170c0c286c50e3e151c2968531184e267a07fc2190afe) (ReplayFast.packedGroup 6 0xbd429b40038972000a008c309002106ee1708c9e83631834646413f885204fa0c6c4c90bf505ce264835480a711e4029413f88ce288a024c2f511c900ee32d8b1b027d00b630687310cee0abc249802d060e219c0c68c9710ea06c443b855f00922b6c6568c99195e16ac0d1884110da21c41f3803b140e28740b981bb12a106c6016830710ce15ec4058aad10d20abc33b860d036219a4017886d097615f426f41b18e6200b4306830710ce063455688690af6202c0a782e909260abc34485410cee32340d885ad0bf22ba443941b18b3221c41f581b0805b19dc3068c8d005a1cc20c6c2390cee0abc1a18aad10d2124c15786890be21cc433b82d5031a19a464c84a9005e21dc275886d10ea12ec62f8be2831b08e433b8c8d0e620abc13d866703b621dc2af8adb0ba62e5c5e3884110da13b4438887507ce00ec119818c83b7199c0ed8841047e07720edc493055e19dc0ed81dd85ca216a0edc239041e09143ca8b83051207d2018c4f509fa183c2aa80310bf907660a784bb05b231a20eac8dd08ee0d1c38a837b01ea150c5c4885282fb144c1434091801202441ca415b984205f40ad820483a72904238843e83a3313c64140bf87de02fa0e7c3e10972111c22884e116f61d6a0e5c63b1795069e23d87d70e1a069a09dc60d0ce604ea0e3c59f0c0e196a0e2c4c9182d05de1758176837f167c03141bd9562320a0dac311151a04945f341b1888a173a0d6c14f175d069e3908bbc833719dc33741978b3e03fa0c5c10f07c905fe177863f0b3e197a0bbc14f15d105ce0f68a7e82b30c2419f412d9452114a095c22b14ed03fe1b083470e8503ee182830905d203ec43c804710ce181c65187d481db0ba443380ed10f103f662a8447169903ee55b887481ef0ba45ec40ed88fa2f62075c573041213fc13b40dd868e0df2068c3ef01a1036656a870d0b3e0fbc2f540d185ea02fa066c3e30b0218ec641859f0183329c3af40bf8b3e0d940588172810b122c20840639542197a02fc0b102ed017623f8b0880b70c4461a405994fa18da024c60f0aa218d201dc03b143a282c0d689fc807700ec4fc81b513e900ee0d781c1140d00e613c828e806f0bfc19f4031890a18d2017c60d091e154c31a402d8c1a19bc5db866a8037183464c8280803300c41ab401788fa044414c401182fe05f423884b317a1000e1fb87588003083c2bf80170006085400080110032241c485844f130e14944c8816902ca059c4b9803705ce006c160804901ca02844a1813d025a153a00dc57f002e0064227820f006e0b9c1598003002208544c38525000226440b3897302ca05a448589070ad2006c16280490192039406e80e91286259c4c98035025a0054042803b03fe266436780390d1e016200dc0170032263c2bf844f041e00dc17382b30006004410a89870a4a00044c8816712e605940b4802d0ad22624169827d005e2aa4135808901ba1b74054871f076e264c4ce80270d0216e42ef801b0a0a2652013c48b09d1006e06e820f0d02177c2ec89951332009c02e801a806f005c00c857f089e000c10a8037130d00be4c782b7005d00ee04283c50d2e07fa01cc1ab039e097c2ea8994805f259c042898f04fa30040ff401b841e14bc12e81ab0035009e277854706f214b4298894303b6009c4c140198022000400182150032036c4e1802f13c62744107802b1792059c4bd8c1d1952253c09e812d02c2178c21b402f82ce29ec4e8820f12f60f7410a89c3183a27940f2894f027a0e441bc80fa803700ec5c540198002000c10d820f0aea2762008c0010006085410d80170afe083c008844f13b227040f18a64802300445d88a7b0a562932008c0110a0a261c4c8802d007200644c983b7015205a40b3808f0112006c02f81ab03b2260c29884e70d9a1c7c017836d0a9500be1ab8b01090210f4210841b08ba176c1ed40198072006407589428033170c01c83330a0a0de400c896700ba00bc4c180631332016c13140638a5e152439b86c709cd00be0ec802e80bb06ac0df802f1305006602880ab010a00d406680188073141406480e501ba03a44a189671326021401a85c3003300644cc83c50ad600e405940199286259c1bc801913060764199825f00b717644ce40198a6206fc2a486d514b9004600c89950022264201cc6e90d3100464c3833303e200e40088266809300b45448adc80731474312816701420d6200cc0490aea270a000c003042a005c10781c70002006401c804901fa271a024c1e314f500e64c38995066607c4008825e803301240288001038e000c10a8017041e02fc4c38525132a03444b9813d025a00e44c181dd14f2259c00c89930bc203a402e4019806a006428783730c3e033402d403992e604b410a89870032143c1a280390376018c4c98373093e187a031c973025a178407480c1131203643a7806281b3146c2f48169162103060dd812d01da0304370820f03610306060896714f2260c0dd819a81a3059c0e340c1810a00d434140bf809200040e380bf02ce083c0158bc913da274c028834512fa04f4096842f00c7018c3f240bf841e03f2024c001038e000c10a820f009202fc4a48c1d12a502fe10787f51952271a024c0171286005c0008995041e000c0e38215130e07cc072804900bb00dc13340498002005c4ca8003042a)))) (q (q (q (ReplayFast.packedGroup 6 0xbd4120832300c61bac3768599018e2b5455d8b4d179611544688175015602c41ec88d4817f024c171867b0916131c16a80bf01b2009c2448c5707ba164c24d8127027a2e540df824d1916227444f8b45114506fe3d387a10f521eb45698347097a1db2093c42d12aa1e843ec8057113903663d888a710c6090464540bf8c76049c05f813d0846202440c87811046090c2c182f301b102fe216881905ea02fa093c7b1114e209c52d88d48127122c26382d508520d74013812701261044206817f90de033443841278cb20c740bd8a450629024e33d835d08520b54093404b8096024c1b584fb09fa192a093c48b024e315c0bf84350f2a10e4437417f85d2324c1b24127898e009c1ee8151091618ec43482ef085a06fc308812502f20514055887105de167c0bf8ba70ee21bac3a3875f0e1e0c7c2e783cb052a150424a81270c6506fe3d081bf11410d7618e82e7013e0d7221fc89f019a22821aec43f148a122c09e842905aa110c62b831310362064222882086270c4c1ae444595a62ac44b2435d8f460d7444c444388461e041ae88188847110c06680d108462cec3d444438f560d74450442381a21e9c3d087ad06c2108c23b84d288831ddc132443f88520c74173848b05aa027c217443d90460334410442f943210bc62b843506261e0441084398e8210de593896486270c4c1328abb049a2f3c3d444358f4622b43a085810dda2aec1f1442f943218ec21a8437104610bc3d544378b3e05fc0318773049a2a943bc8b710f0110d63d1881b01a222ba217c24d04c910b631d8ac5191609343bc40bf9142206405f87a0827b23a40838621027910ae4138791116910a633d8876884f0fbc5ba441f841e0b9a20dc05712a9104e1268409821e057a1f8c4c1119903960068bc0809f1484549402380460392026cc030a722fec027804c8413083c10443eb81f61dfa026c04d0ac9086610c8a2485ef04ec17b4219942208644ff40e189fa0382018c03102c104365a78a5081cb043403d407f80fe0204249874c81170084072808a87d3096c5d641a589ea06921cec39d05210f9e440881082bf053c0af43e592ca2f0c04143e38982320a1ebc5830b1223f21eac4f909fe1642131c20f04c50f4e2c1858911e90f4616f82ff06750f3644583c58b3e22221e1c8f111dd0eee19c89de876721dc2cf887083bf0f8c0ef43ab84a619f419e43a784a6258a0cec61703390e96626880a858b167c16243958482090c3e3415582aa225a0ecc2ed03b1033626080cc82fb00740be41dd86663242071c0e303b90b4e32282d2836319dc0d8439389fa31f21afc9351265006e339801a836719cc0d9414785c6051a19fc46b161d0c4e17d835e80b3135c59d8c5700b10a9e121806283eb1c8c41a415f85da05c20aac24d0f3d0426189866e80e70aac242842513f6047430684db0dee0c34624828f05260cfc139804f0a7e01cc153810902be07d421c815483eb12143068293084a136c29f855b0b5a07d21c8c621090106fe12681be871b2c8c52142fd82ba137417e438b8b56304217ec61105f90e1e307860b0aee2d521bdc3e106f62f4a0fac611090a10941548a9103e90df621287110b1d0dee5bd84e48623160418843798ae21642161c2bf05860a3a1b2c2f306c90dde2ae848f08110bf617e8b1686eb0c74179887d10190dce3088ca0852314fc14842bd8f421e443c0427b852e0af206cc3ef0b3e036413d436f960e17421b2c2ef11310d761268c8a86b7112c3784359852e1aec09842d3861e05741694357957a31521a4c4fd069100be0178b8486ab2bec5c2434d85e204540b8434b8d3e01721a4c4ff0b650cfe29d853d08e618a4149431187ea1732182c91908e50bf604984728077167c01d42f78cc62e12167cc1f0e423184224844716490b2617782d905190b1e155861116c90b161f583d6857b0bcc23e8321158a125c5d1428d8c7612ec23e8ab318aa0a3439087230c02181456a8abb0cbe320c28685670ea10ade5788c5883bf167c31d84c10b020e5c65387050ebe0e9a049c04b08c612d40ef80928187131441780c309690a764428814805b00b43ea428b87e20d1c1d5420780020a2c10389c8851700044dc42078422265a012c0250fea2f240b04205840e081427b8a7283af0adc0eb828b14c20a7215bc61102c218d4530846119490a763088b2905250a6617d88788417082c25a41d783ae29ba144c9f1066e2722143c25d067509fe0ab82ce84fb089c5f4427b8e8e173213cc2c915160b3a135c26b0f1a0fd43c5426b87fe0fdc42c426187fe1c4a01cc0390eb9097e306866a84bb094442041f183e2210a12cc4bb12ca0fd45cc423386461bac37980fd95aa2bc407e422b829e0bb435983208447123c3068673168108861568b7f02c1087e253862c843b1284251872b0759049e2f88be28243284c17b8818807319043228615024231cc29e81a5001e049c01c419d833a0a4a10dc14f18c908565918a468017002c03f421385d621a20a2c1450f2900be3208643095e136c08e82ab09262cbc017801b16fe14d415e41ff88521f0a0fac059052507ce5188b4c83e3211c17e880483db0e145ac41eb884e2ed20f4c3d10bae19920f3c6c30dfa1b5a0f2c4591865078e27a84f70b6107862128c2e83bf136423183d3096907762ed841e83b7) (ReplayFast.packedGroup 6 0x2c46268174818719fc33d82e302ae01fc5b183dd0042024c02882d502f6115c17482bf058200fc0f48155196202ac26b817512221e4c06180ce80ff19ec01082d500fe039c47187eb10521ecc20988b681cf008433d807f05c6238c16a87eb105221940878c4d017d01fe06c807f0126039459d802105aa1ecc45b88d3086e044206cc67b0042238a03fc0210cf6024c0728b3b05c6216c2c9839507ae0b8c33f84d480430084034c09300c7131c07380268043059c03181270cf6036426b80930cfe131c32c848d00d21224021831705ce19640dc8021045e026403f8a270282117c3a68117002501fe010861d056201fc0a289268087184408e8aa70556010c621816317ea07fc07840d98126018c33d806905c6059c2468c5716c6131c24482b503da196426b802101520e8464780890562289c0a0845f15ba11bc324864707b62dfc31981e3162101a633d812700c62d8c246809309ae0b54034841d00f201ac1c4838301b204dc09c8135027e08dc189843c827f18443198473094e069409f413781b2018c5b180930cf601a420e838512b60e0c1c4807106da19fc32c8127091a135c55381b9062e04dc0a0845f0c661004263833e826f04dc30e862108e624c40ff8903125e24b42f2817c81b3059c33d806301262d8c034841d00f20b8c39e867f04ce216c2c98071024e131c26b82d5154e03641ba8583037e24a41608adc846f10ac4534059891a18441b9861303fe0162034c069014e19fc1734043808604fc3a640f1896a17b4078406982ce049c171823710b619ec0318aa705c60b5403480d8846f19641d240698b06090c171815716c61234263867f09ae0ec411b8069058212d4233892910ae099a034c09300420b8c246867f037e099c034885706a7045c5af41bf8486160c50f417f876e256a0bac35b0645049e02380638cf6049c03181750fb611043e541758cf6049c03182d502ea202c0a2840882eb122c16a842f1169049e04984c701ca0e042448b3b05aa05fc43b40638cf6122c0ba82e300c6049c17a867b02ea0b8c16a8364824f19ec263802702ea0b8c04982d506a60a9c2038b6080c7202417a82e305aa1e3c093824d00c606fa1b2c3650ef2043c05f87b086cb0bd431d8b910dd62b5432e8455017e049a1a9c1bf104d05d604982d501ca0e040ba40418082011452b40e586a60394003803f02190d8633d8800832f200c3fd87fd03be065a1aec8f311da0f0c65388ee832f200c3fd87f90ffe065c3fe41d5918607541f788bc8127024c10ecab710d5062e52c88f7107a23cc47d84c1029e062a0d6ca59078a2a1c32f8773154a06b441b8b7111dd06b645581ad1039075631d8583078a195c3a387490e1a2b5455d865b1906114424a84bf078e23e20e3c77d10061f443fe82f30b3e0d7209ec8bd0c760bcc3a38ad5084e071c058882c8077200c09e877d10061fcc31f803a837b2d3c51d415f8f0e1f143db87ad0e6612fc0de40cd879a223202fc8bf1156226c45c88bd08ee053c02f403b8fa21fe43fe80cd0162115401d40cd8fe61f440a787d10ff21ff42cf8bbe809301245f988ea80930124066413d8fe60bec3e840e994be2f6a066c831105902fe2c1824318d605c424c8760812702fc20a8093098e19ec33a848b11c6009c465841107ba103446988d7098216041cb836101d21fac06680df105103a609e81d4819b238c469858107ca22dc17188650b26090c07489c8817f024c263831d0cf60b5433a88e30f66093405f802707ba033417388b702221bb455d8965014e234a088c0470fd62e6c3a0829705d2324c45440cd808e1fac16a82e3159221944548111052e0c9c37686ef0e0e2aec3568c511632234c59d88ca817f024c33d867511c61ecc12682d51052033405f88b6819b053c0af834d021e22a452287ea817f19d404987b306ca237425f867b098e009c1ee88e3049a0b5417188650b0602fc59d80cd1196235c10e87eb148a321c454421d80ae08dc4aa40bf91c621942c1831d098e009c1ee87b3049a0b544698593043a059c1a688a9148a02fc58987ea86cb024c33d867511c6093426384d705aa109409e87eb021e057c45b815705c621942c1836516760634465837908350d9633a813d0fd6122c263867b09ae0df40b38391186d0d765248746817f272405f89d4863f049418a42a7898e03362018026817f0aa413340938cf60b54245809305c602fc4af8411081a0c7c0668243054e2914645843e819b2184066885e854f0a9c564843f15a61db455d81f310dd0a9e121843d05ea0a9a18fc48b12be0f7420684110c76218c46888d517960e5c3b3870b185502fe049867b05aa02fc0bac877008e2b242168866817f02fc522817485e7167c1f7865683e716041f1417585aa19ec04982e3024e122c26381bf05e6093403182f510121f2c2c18c570912164c20d881e80c70b8c31d82d50646018c37586ed0b32031c56a8abb02ea20245e58c57104105d65a6845503e605d424c80ab19060f6424d42f38f021e3c3bc82f50486160c087832302e21bb424c8b9e837f18ec0df824d054e0bd440488230b06167c1f786570e8e1d243868ad51576196c641845118d90a9e31d832300c61bac376859f018e2aec41188610fc62cdc2c18499190506fe3c087ab0f1e0bd42cf82a6824f18ec3d8882710c6)) (q (ReplayFast.packedGroup 6 0xcc43a84bb18ee1e6410d83ea806703a44e64023956e0ab415782a505ca033414a80a7022e0ce401180d909961214040812f01ea306c0b58a6b006612b4051861b16de2564045807a81030654073881706bd008e19c82ad055e0a9417284db0c1a19bc12f8bc7095212cc0b580a3045a2564040808b004601ee1b3807a822f2adc15682af054a0a5456783410cee18a406c8a6b01ea046409381171149049e3f787cd024e1dea08cc119026a04f209cc8250f22238209ac4bb18ee03e43c041198fb604d43f340d981b204dc3ec88a508fa04642718721018e206408fc10f029e2cdc08f87ba826f036409b8139027b23844598791104904e663b87ad0272086c3c041398f0a2b643e041378fce1f3c09ac7cb0fd60b3c3bc412f825e0a744f0412f852a12ec3ea80f9103231dc3bf41278fe20b3c3f6411f88fa01543468a3482331fb43da885511ce20ac0878b42820b27dc0a94101939a1e741258892819b2adc06640e78346300c0d084f50c1e087a066c875019a2bbc573830105be028c07340cd854a033207ec4b90201033608280fd013e033208bc0f9103103361568295103212ec066884300aa1e5a07ec09f020a2ab4156829508fa029c07e81f117b2211a07ec0fd022312ec16580cd00aa1eca082c2af0fa904061fb8a0881fb1dfc078c0031025003616f827d179900260068009112903ae02a80cc81d3092c3cb40cd88fa043c3468bde801f11f4087812f17bd002e53a8a690286003c005402583ba0332003c5af0abe095c0fb85290326009400381a903f1039e0ae811f169e080413c40e581d609e2067ca29127d03361dd89c0818b074c0748c6280631554018408b83de022a061c02115c5030609282fc817b0a940eb4039860e00e205ac60f0725024e25c837a80ff00844e0406b85ea01aa03ecad7166101e62b38b5c80e31d7c07e876680d71bac0ed80c715aa126424b8c1480d32d44379832280c7294418f8a4a80bf0a5c5954059956a1d12028c4bb06ad011625d8044809719cc2bc82f680932eec12d8c0c808b28345f140438482326a020c4bb04c21d1201fc00113e100ee1a383df13c5009e02b83f280432afc049867f0042010401d803f184a1054263867506c2009c2068196807f19d401d8069168e01a45b1848d00760084263867f0126135c16a80450cf600fc20e80490086230c45d881d118207cc3af8ad500b1012620e80bd019d00fe33d804500d22d8c246803b0042131c33f809309ae0b5403c806b09120e241c1803f00a2230c45d804914b223040f983c5020901160348b630076008433f867b008a101c171885d07a60f74025881d1176030445c88bf068e12f43b688c300b31ccc44d404b82ce02d2022c0210cfe0b8c42e803b0cf60f4c2c9806916c6131c04984d705aa107403c8071047a099c494816715ba02a455382c101122a744b7815f117a02c440e403b8082008433f803b0b521f7201dc0410cfe008401d8c970fb900ee02c803b02fe2d8a01dc0591676131c24580930eae012c0b68041004219fc1b0806300fa2dac01d804514a50166025816d004219fc049806916c6103c201807f0186040402c88c300be1e9202cc13502720c6402c40c38cfe01fc010867b009601a45b1840302da2a9c024831707ce16d406280cd12e101fe16a867f004219ec025806911820b8c42e80c111862d8c201807e8183059c553407f8b0605b409e815e80d30104010867f0fb9018e33f804100420d84025816d05c60a9c0e3885c80970104010867f0126018c5b1817f012619fc010804100c601a440e867f02f60c545b1840f098e05ec22b81e90232054433f8403091619ec01084d70c220334025830480d30b5433f80210cf6024c020806316c6100c171885d008e01fa031c0630fa101060348675004219fc3cd80e7098e19fc33d848b0126030c3ab80c1021e010401082d501e213042c083f901ca296432a875f0ece1abc0888489187a03d402e88b8822329640b6818b183e0d72072c0c30916010409484c701260b8c013816701ca2d82078c041004219fc45d40c38182010433d81290042131c33f809305aa03643d288bb1182160407882e310ba030c0ea40f194b2230c32a875f183e22aa060c0210cfe1e9433a80c081cb0e1460c40c18182008433f80e7102219fc2638093008204a401080e50912230c45d81df1179039e33f867b00422302060c6750082036433d81290042131c33f809305aa207445d80e5004e12241ee88c10b02075442e82e314b2230c45e8655078a030206cc4bf07e1030e2448b60808304a401084c70cfe024c26b80630cea122c06184250eae063459d807d16d601140208a530c3218442408163070e012418b83e712d9030e2458675012604a4031867b004219fc3d2867f0042230446180c318ae06b2061c2d50cfe008417182a703aa217203fc83b107a1e1c41c88370b0612fc0e882f280c72cec07240218126018c33a802080a30474073402181b2030c028807f091a0084263867f0126135c16a88290f6622dc126814f05da0d343aa88a90086235a01fc457007e04640bd831501cf0aac09f40cf8232107405a8ba91581030e023807e80a319fc33d82e30042238c3d98865049a160c028859309a90146010867b11c61ecc12680c3105201fc5b183dd0126014416a82a711ae) (ReplayFast.packedGroup 6 0x216a006c00d10b5001e10780068097083c02540e5841e039205ec20f017904661078204822f083c60e4111841e29da085c93710b502561078094820f083c6144105841e29ba081c20f031d04061078a5e81fb083c24d40f7841e3082075c20f1629028e051885a816f080c42d40a9841e164a027c349009d015612082d7064d004e01088e912b6041c009805516dd023e2498632809f2f5c564827705a5007e1148235002e0ef41dc804f001a023c5ab8af70b22140c0b3801e80ef026c05281bc803f005c1d1801f1386261c4e289bf00ee271a00fc0170746003442d80b701d608444da801f0152283a00fc2110382007c03b8980803f007c03b818503ce286a075c99310ee17244ca40b7816e28140548a02816f084450b8a150153172443b408f802e0ef41dc83bf009e023c0b28913122202da047c56f0ada08d400b83bd076a0ee41df804f001a216c0b28c07002e003442d80b7121a084443b80eb0b82248a03bc517003e07241b88bab0a15013e00b83b5077e02a400683d5190a0cdc027823102ca01dc027808f06f102a600b83bd02ce0712047c1e508ca18c203bc45b08d218c2011c00d181219f4174800d0046216a015cc5d0b2215b41aa40238046267410b89bc802f03dc53d800d0a322ec427b84f9044203f433b800d10b612ec07b8a7b0a322ec4156851f10ee126c2ba818305aa005c4698c830ece1d9457886d309be0894462824508da01dc3d4401790ee0fd400684bb01ee29ec28c8bb1055a147c015849b0aea0ebc01082d505c205940b48c3f0202023c01980a9127619543b38af109be005c3ef40a987ea1c1c0fa408f8152108404789390e3104062368a8f00ee11942348adc81fb03dc53d800d0a322ec427b84f910ee126c2ba802105aa233c110867711c207cc170816718361d7c3b388b311b22b54385828b1662232454888a481f30b84006815a81ef0ebc006885b10ee126c07b820701e3003442d8c05122a03c207bc00d10ee126c1d78239051103c600682e1011903ae48f892109690236531808d02ca05a410540a7814e216a05fc4bb017e090c2248c9a8133026442d40e9898e00845ea40e785c6216a071c41916c5027e04f885a81bb11f408782f1052e20fc09940cb821e0bc414b80cb15e5036616d8044819b0fa418840c588a2037205dc2dd191502de1cd8571078102d63948c5481671b2c01a86df016602dc38b828506c602d205bc6db0d96180c304826f049e02d60db8198812f00ac28c8173152d022e25d82d9045502262f8864d06dd020625d8bf880f7042c54284a480c302dc08140558b2e0edc557403980420c3c0624033855e025a011c99d065608444de401788fa1342006c09f0019004601987a2801f06240c3819e801b2adc006801715ce202a006c8750f2a008c25d80390102005c25d82ff05ca00441e8800d00c203d402a800e8073008c25d8039010101365d988688073005c30882e500220bfc3ea8493023a00e4149819d18f100e63088493023a0a8c5228293016a2ff2011c01705ca00441838677067a094401c4017956e219c43a84bb009a0b9404480bb08fa005c303807b014e008c651807d05d2220c00180608047181c23e879905f2008a03dc0110115005e05d847d00f6013417288290f66315439286ad002e03ec03040bb819a02ec3ea40cd80f6202a009c0131599022e07b83aa81130224045879505ca181c65182e908fa315439286ad002e0182045c07b1016303c3ea4089809a01ec0088089037620a2044c15705ca00440448331001a089c516408986760c04414407b80f60134165887880f7013403d84bb010321a45d9887880f71e5402687d50976029c5c3807b08ea23341fb8a39112101ee25d86b710f101860088286809b21d4026801105ca19dc0ac8aad00c21f6423e8c550e42031c43d812117fe2062030c06108fa0044172867702b22ab462a8721018e21a45bc880a80c31f54026c0110cee0b941a1825d074e136c12881b10e62070c253804d014606444d3899d035e275a019c2bd0f65008e3d887a90f660fd425c8bdc80230b940088253004619f407d834080470ab4420809f00222adc15782a504a60b9406680a700461e043e4881501e22062011c67d06822adc1528023063621d41528295005a0154087847d026603f4355887f1772220a011c67d06820ba455b87af055e1e8c0a78ac70ef1004e083810b0209004617280cd054a0abc15680130046029c04f884b0fa6212455b8851097611f413584e100221c8456a8b3110a5008e00980cd055a2adc42882a5055e0ab43e988451092086c4034013804603ec51d812314962f5c04480a3002500461848677002209d40cd8341041a038c0304023813e2adc15782a5019a0a540118033065e0cb408088a70fd212ec03d883301d61efa019c2a5114e2adc15782950fd200cc46f8111104d01ee10d882680670abc55b87e905ca0a5433b825f095212cc0b580f5104e03e44494023956e0abc15280cd00460cbc19680330102022c06c807b0f71036614a84bb08fa138c4e687210496031c3c1811f0f69022e06682e5055e2adc174832f065a020414a808b01b204e4196832f00f61ef206cc4cb097604d463b80f502d60524563878081170334053813681031de403dc24b139900ce011832d065e2adc15280cd005a))) (q (q (ReplayFast.packedGroup 6 0x5b4008887700561c9c3a58025049a21a46248599023e2d2c053886e80570ffc41a4025849a0762008c80b004a0044438880b004a0044015831d0ce616ac084402b8c8a0e2c4384011897616e40158645005e1e5405080110c1a19cc09d859910ce21bc0e78093034e04541f0886d106a157456d84170e421cb451582950dbe1bd45518325007a0a12008c2e9002100be3068b0480570c7440783c90c1a19cc62386410aae00ac3d1807b01160a54140402b8ce600044ef82dd013d009601282d918fe21a2005c00b0fa90096339800113bd008e1fa8be4804312e464e400b98fe002a00fc06d00ca054c586816a80370e642c6839e802f184404740118ce6097a005c673171e183426d8493005e04741558b2f058e002c2d2807503d60e72000c001004221d2000c00105c2000400b8011001a012c43482d5005a11f403e40178022006c4348017053219f401189e0802f004433e800d002e095c1998048802f0034434801b002219f40b6801f05d20ca400b85230b5d007e0068119017a04845004017801a040c088810514020ca40b04011802e21dc006886905aa004433b803f003e00ac1568025031a08fc02c884e807f19dc26d803f0019004603c8877001a006c0b6804f0022007c48e803f9236023401f4011801a0b541528025048a0042027c017009e059c0528c1302360d4a027c00d066a007c19b801710ee21a4052809b009e081c2c180f0809f059c00682d5012e041c02f807c809304ac08b81608037006c0068001800221aa018c67300b606d45468b6d0b56085200dc01b083d001e1568031000d011609687348037202c024801a800301bc027880b05aa01cc00080690fa90006039806f009e202c16a800110ee02fc07387d501de21a2000c0450abe0002022c07300de013c40580f901de1f52000c001010e011407c4001897601cc037804f10160b543ea847d01de2d4454d8c0b00a221a43b388670be2039c32a8611055218cc23082c30001011625d807300de013c40582d5011603bc5d98045052a1fac3f28485171901ce027880b063a0b5425d80730e462aec07b82b317c6107c2f88045020103de037804f10160b54039872d0dea0c84191872315761c8456a84bb025203e407b81ab10f218ec5618b4d0cbe2b2c64186050c02159c14f850d0dc501ce027880b05aa28f40398ac30be20406474887280e721e4039804f1016315422484bb092601bc16a80f7029e18f455c86b5018e1b9c55d85c705722f8c43b82690be206ca07bc06f009e202c16a80f9171e21dc05f80f681f3021c07bc0e710d1021e11d884080e7013c4058c5508f6112451e84bb00de0b540ec8233064605c437684a31576194c2f888e91162237446380e7044602fc43b406f809e202c16a82f105da0e9443488670c1a31fc62484bb01ce21dc2cc82430b0601bc04387d501ee28f45e2887300e61e5207bc7230e4e2aec3a586510b9617c42a0808e810f31fc43b82431892166423e8c59019a1c9c437874b0142047c3ca406f809e202c176886901ce0bc443383a518fe21dc12182d5052a0aac19387d5056e1bca022c63d029e0bb425d8475147a05dc52780450e42031c372844d15720ae415d8087022609b436c81fc809f05b400d804f063a01ba03dc779163e1e82037c1670c1a01bc187841f013e01ea027c16d0036011c07c87eb009e1f6c17782d501ee2aca07ccc590e462aec43c82d5153e03de2f8848502ce29aa027c87902da18ec00d804f0996109425d80e709ba0b5462c8723157619540a3800081c3324c433407b8996121426e8c170876029c0518099160204345a78c2d164601ea024c2830faa21a423e80f68037202c00d804880f3028400b4049809221ac023805f00f2003407b88b7061219dc306819b01f22f4457f803f01c22fbc57d40f781f6003416a80f900fb00045274079809201e445888bf15ce12ec03e88a280f30124023805f01ee01e4573886a81ef12dc024804700be0b5403e88ab001a28f43918bd915760ba464180f9000101f6023805f00f901e60a882d5113622640068a4f008a016400085f110ee03e407b867d06522ca40bc4049809e012403c88a3163e22c203cc2d510ce0a5c1098ae0809f011c3ea4049808e1f54023804910d2017c0a882d510e628f4390872515aa1c0c356804f0f2a0934123887710820aa431e8a4f008a17c42f985f50b5e2a44339886d10f2015c1fe82ef169a197c1bf860500f1013e51e872d0d4612dc09282d519362cac174829b030202ac02784530f29013e0928611052a0a3c0ff8841009e21b202fc47508fa1f92027ca91091e2cf41c68a68809321a40928a3b05d22bd402382d500921f9414688dc8093049452880ab14760ba46118af510f218fc51e87210e1a2b5432e8451014221c43b5886e8037202c00d80e702460124170886a80930b54023804910f2219c13d87d48093011c187860d173a2da4339859910ee090c02483ff00be2f6c08080b9009d017e16a87a100be1de2091c2d511460b8402380e7117e1f9414b827b18b22374396830f0c1a2da433986f5098621da00dcac91015002e30a84db023a2e3c24982ab003619cc5c685a5058e2b6c0f5800b0521047e63f8c4910ee16641ff8c52811b083c046402b841e00aa04bc20f012d003e007885a8073083c01c40098012) (ReplayFast.packedGroup 6 0x10344384005800e1e540018875098e2d4c2758877074a31ac04f4003800600344374003801e21e4001886b08fa001c3ca800509720acc177863f09c62ecc390880b0e1a2b54031865d015602e4228876b10e1003e001886b000e1e5462c8721018e0034437800501062c7c4058af510cd003600380a10f290026001886b000e1e5412c8004800f002443a8007001a029c437801d14661c840638099014621ac064800f10d2020c40581bd05d22c7c0188866801f002443a8007014e21bc00e80990146003c4058b4f037a2b2452080ec801f002401188748013001c006886b0192131c004886f157e003c40586750cf621e443b814501a209942c0887110d2055c00887d50026030c244887301ea21b4219870905150046003800d157e003c405886b0cea21e4064867b028a099443484c70216003c405810f000e00344358abf001221bc33d88770cea21e406888710192051426380f5091221b41a58026801f00244378007001a21ac0648a95008e03a4051809910ee05143ea8029021a0fe417480ab01aa1a743508abb0de20c9414b8867159225944344009814e001e004886b156e001a004c2dd04820c7400380c9152a098c03f400790ea000c4358241000e202c00481d910d1001e43a800310d6090400380470faa003c437803f002e21cc2f8834f10da033c4b0400f8006011c3ea847d10d6001c43482d70972010c17482eb01c100260018020800f001c43a8ac900722a5404e886710f221dc43582450175001e02387d502ba1374000800310d6090400388790c8a03ac6318867012a0a5c0f0887305ba2caa003c00310d6090402387d5001221bc2558a2f0e5a02ac37a8b17000e219a004c0470faa000c435824108fa05740048877001e21c41f684d10e5a1bd4351800710ce2c5c05580d4801f1334001886b00020da41a884050b4e036c436801b05ba0ff404d820904310026001886b04820ffc51a87210e5a1bd4351800710ce2c5c0558453058a21b42588870800b12e40018869004a11f4002887909c61c8456a8009005e202a004c86b15922b4c433400590d20014405830f15a10016434802508fa12e4001886b09c61c9c3a5872d0dea1c9435687210c8a03240ab800102da00840088877000a219c624830d0b3209fc1668009062202dc13882730472092442082a900ce003c0fd4005821e031c23e84cf052e04c406e82f115e628fc1928035002a12740a5814d000a1a1434a80b2804b000c3ea8047101600dc010886f005a007600187d5008e21ac40584ab003a1c842ac80c710f22bcc0128866802f005c015886c802f0324001886b07fa258402b87210e5a031c37a86a3014e090400b80d7000e202c0558867007a2c5c434402b814e0324001886b08fa09040208873153200ac07a886705ba0d62020c00310d6090451e87230e5a153437a809b0862001c1a28867000602944358241000228f4390872d018e1a8c00b880b007e2c5c1858b0b015609c406a80d3091e2a141ee838e805711f40538003099a1e54435842509060d3c2f882dd01b201444348639018200aa018c79514661c94381872315760fdc25c847d04b22bb407980b510ee17c4168829500622a4443c886d17ba0314164403f947a1cb437a88690142029c01ec795000621ac02387d508fa09042c58055000e0bbc14a886710f200c40208876803f000c266886b0002011c4058a3d0e42031c01b8869183e2be443c8867004a1e5400f8a44806f000c01080a6803b1f5400e803d094212ac391870707ee12e401b8345075100de25084ab0e46153438383f7097202c4438895b10e610cc43683ad0b020ddc43b401d89561c8c383803d0942052c01b801d146d00f6001886b09561c840638a3f10ce00943b78878804b000c012886a806f2c0c352402f800621ac1508721018e020c434801702da00ac016c09f0f2900ae4058023800621ac01080a710de0a8439686f50e4a1ab439187070e42031c25c847d07ee032c433802510f231345fb80810ec6198425086010c0a0eb42c085670b0e1c6c2d14017800621ac010808310d1001e43582970a01000e000800d002e202c07d8ae7008e054403b8bd70faa21bc23e800310ee2eb43918abb0e8a21a4072809104f1000e00b880b01f6000403b886f008e1f545738867001a19f400381cd1082000c3ca4017804621e400b84bb00560132011c02f002f003443b801710d2008c3ca82cf10f200b423e8040804700cc3ea801710d20034000802310f219dc16d89de8047005c43482fb01dd005e43b800d155a21e400b879500661f54165847d10ce0954050884110de12ec05480fd047e0fec1fa80cd13d221b420583b2802f21dc5568879001a008c43382a50c2209141ff84bb0b0618ec41a87230e4a1c9c55d86ad0e96193c641865718ea17c4044859d0b3615042838017090a123c3ea887310da043c2f9804500ba014c05680af0e3900be33c800d0002277c16d88690cda0c0c2cc85ab0f2a05bc438402b80022ab433e88790046219c152803680470b2c56c87d5170e21ca010c16d10d600ac3ca80a110de008443c8c4d00e2072a010c60d0022191443b80210e5a1c9c37a874b0046166433882e918d500ae435802b10ce0bc45c8811510d60bc400086f30e7e2d4423a87d518b621ca015c02510f231340358b90804b)) (q (ReplayFast.packedGroup 2 0x5dc43c88670016002443b400380021f54003879500ea21cc07185a916c6325c20a887710de103443c886d10e20ecc07f4001800621d410e800310ea001c3ca8001082a0214436886f000a018407483cf01be21cc00c803b10e100160018875098e001c3ca880b16a6122c275800510ee257c43c86eb16ce) (ReplayFast.packedGroup 1 0x70f2a00043ea803310d6011c03a880b10e6000c43a8025003e12dc434886f1766)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16878 : (runProg 6 (evenMask 217) (s16878,get4 s16878 0) p16878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h64 h70 h78 h80 h87 h90 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have u62 := (R (R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90) u126 126)
  have good : Claims4 f s16878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5017,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,(R Z7467 u64 64),Z1076,Z1076⟩,Z2076,(R u43 Z3011 43)⟩,⟨⟨Z192,(R (R Z5531 u23 23) u87 87),Z192,Z192⟩,Z1381,(R u107 Z2269 107),(R Z3314 u126 126)⟩,⟨⟨(R u78 Z486 78),(R (R Z5967 u16 16) u80 80),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1601,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3653⟩,⟨⟨Z776,Z7222,Z776,Z776⟩,Z1863,(R u62 Z2748 62),(R (R Z4771 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5239 u26 26) u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1110,(R Z7666 u64 64),Z1110,Z1110⟩,Z2101,(R u124 Z3091 124)⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z5591 u26 26) u90 90),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,Z1444,(R u45 Z2310 45),Z3395⟩,⟨⟨(R u107 Z554 107),Z6328,(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1648 u16 16) u64 64),(R u113 Z2553 113),Z3758⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z7308 u16 16) u80 80),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u109 Z1931 109),Z2808,(R (R Z4826 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5327 u23 23) u26 26) u87 87) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1215,Z2205,(R u109 Z3143 109)⟩,⟨⟨Z348,(R (R Z5613 u26 26) u90 90),Z348,Z348⟩,Z1496,(R u62 (R u45 Z2337 45) 62),Z3493⟩,⟨⟨(R Z614 u80 80),(R (R Z6748 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1675 u80 80),Z2628,Z3820⟩,⟨⟨Z1000,(R (R Z7334 u16 16) u80 80),Z1000,Z1000⟩,Z1990,Z2850,Z4858⟩⟩,⟨⟨⟨Z166,(R (R Z5436 u26 26) u90 90),Z166,Z166⟩,(R Z1250 u87 87),(R u107 Z2230 107),(R Z3236 u64 64)⟩,⟨⟨Z386,(R (R Z5646 u26 26) u90 90),Z386,Z386⟩,(R u78 Z1548 78),(R Z2457 u16 16),Z3581⟩,⟨⟨(R u109 Z664 109),Z6794,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u43 Z1789 43),Z2673,Z3874⟩,⟨⟨Z1025,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1025,Z1025⟩,Z2051,Z2885,(R (R Z4983 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5209 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z7507,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2081,(R u43 Z3019 43)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5544 u23 23) u87 87),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1403,(R u107 Z2273 107),Z3325⟩,⟨⟨Z500,(R (R Z6235 u16 16) u80 80),Z500,Z500⟩,Z1608,(R u49 Z2525 49),Z3675⟩,⟨⟨Z922,(R (R Z7296 u16 16) u80 80),Z922,Z922⟩,Z1882,(R u62 Z2754 62),Z4789⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5246 u26 26) u90 90),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1131 70),(R Z7814 u64 64),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u109 (R u107 Z2141 107) 109),(R u124 Z3097 124)⟩,⟨⟨(R u70 Z296 70),(R (R Z5597 u26 26) u90 90),(R u70 Z296 70),(R u70 Z296 70)⟩,(R u124 Z1448 124),(R u109 Z2316 109),Z3420⟩,⟨⟨Z565,Z6478,Z565,Z565⟩,Z1652,(R u113 Z2557 113),Z3762⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z7320 u16 16) u80 80),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R Z1965 u6 6),Z2819,(R (R Z4830 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5340 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1219,(R u43 Z2214 43),(R u109 Z3151 109)⟩,⟨⟨Z353,(R (R Z5620 u26 26) u90 90),Z353,Z353⟩,Z1513,(R u109 Z2360 109),Z3500⟩,⟨⟨Z618,(R (R Z6767 u16 16) u80 80),Z618,Z618⟩,(R Z1754 u33 33),Z2651,Z3827⟩,⟨⟨Z1004,(R (R Z7339 u16 16) u80 80),Z1004,Z1004⟩,Z2018,Z2859,(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z5510 u23 23) u26 26) u87 87) u90 90),Z175,Z175⟩,Z1254,(R u107 Z2236 107),Z3258⟩,⟨⟨(R u70 Z395 70),Z5662,(R u70 Z395 70),(R u70 Z395 70)⟩,Z1572,(R Z2483 u80 80),Z3613⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z7054 u16 16) u80 80),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,(R u107 Z1827 107),(R u49 Z2688 49),Z3880⟩,⟨⟨Z1029,(R (R Z7384 u16 16) u80 80),Z1029,Z1029⟩,Z2056,(R u113 Z2928 113),(R (R Z4987 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5225 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z7599,Z1096,Z1096⟩,Z2090,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z5576 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1410,(R u107 Z2277 107),Z3357⟩,⟨⟨(R u43 Z522 43),(R (R Z6246 u16 16) u80 80),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1617,(R u49 Z2529 49),Z3688⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z7300 u16 16) u80 80),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,Z1886,(R Z2782 u126 126),Z4809⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5258,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1136,Z2176,(R u124 Z3101 124)⟩,⟨⟨Z309,(R (R Z5602 u26 26) u90 90),Z309,Z309⟩,(R u124 Z1459 124),(R u109 Z2326 109),Z3439⟩,⟨⟨(R Z588 u16 16),Z6622,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1660,(R u49 Z2579 49),Z3767⟩,⟨⟨Z992,(R (R Z7324 u16 16) u80 80),Z992,Z992⟩,(R u70 Z1973 70),(R Z2835 u87 87),(R (R Z4834 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5347 u26 26) u90 90),Z141,Z141⟩,Z1238,(R u43 Z2222 43),(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z372,(R (R Z5628 u26 26) u90 90),Z372,Z372⟩,Z1517,(R u45 (R u43 Z2393 43) 45),Z3524⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z6773 u16 16) u80 80),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1769,(R u124 Z2659 124),Z3842⟩,⟨⟨Z1016,(R (R Z7355 u16 16) u80 80),Z1016,Z1016⟩,Z2032,(R Z2866 u64 64),Z4927⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90),Z182,Z182⟩,Z1292,(R u107 Z2240 107),Z3263⟩,⟨⟨(R u65 Z440 65),Z5713,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1578,(R u49 Z2496 49),Z3617⟩,⟨⟨(R Z747 u16 16),Z7149,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1849,(R u113 Z2713 113),Z3884⟩,⟨⟨Z1033,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1033,Z1033⟩,Z2061,Z2946,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5235 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R Z7622 u64 64),Z1102,Z1102⟩,Z2095,(R u124 Z3079 124)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z5587 u26 26) u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,Z1421,(R u45 Z2301 45),Z3390⟩,⟨⟨(R u107 Z545 107),(R (R Z6282 u16 16) u80 80),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1622 u87 87),(R u113 Z2549 113),Z3719⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z7304 u16 16) u80 80),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u109 Z1918 109),Z2787,(R (R Z4815 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5271,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1201,Z2200,Z3105⟩,⟨⟨Z335,(R (R Z5608 u26 26) u90 90),Z335,Z335⟩,Z1489,(R u45 Z2331 45),Z3464⟩,⟨⟨Z605,Z6660,Z605,Z605⟩,Z1669,(R u113 Z2605 113),Z3794⟩,⟨⟨Z996,(R (R Z7328 u16 16) u80 80),Z996,Z996⟩,(R u70 Z1985 70),Z2840,Z4844⟩⟩,⟨⟨⟨Z162,Z5393,Z162,Z162⟩,Z1246,(R u107 Z2226 107),Z3211⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z5638 u26 26) u90 90),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,(R u62 Z1523 62),(R u109 (R u107 Z2419 107) 109),Z3557⟩,⟨⟨(R u109 Z657 109),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1780 u97 97),(R u124 Z2668 124),Z3861⟩,⟨⟨Z1020,(R (R Z7363 u16 16) u80 80),Z1020,Z1020⟩,Z2046,Z2875,(R (R Z4979 u26 26) u90 90)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90),Z187,Z187⟩,(R (R Z1305 u81 81) u90 90),(R u43 Z2246 43),Z3299⟩,⟨⟨Z474,Z5768,Z474,Z474⟩,Z1585,(R u113 Z2508 113),Z3633⟩,⟨⟨(R Z772 u80 80),(R (R Z7176 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1856,(R u113 Z2720 113),(R (R Z4738 u26 26) u90 90)⟩,⟨⟨Z1040,Z7428,Z1040,Z1040⟩,Z2065,(R u124 Z2975 124),Z5012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5020,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1077,Z7468,Z1077,Z1077⟩,Z2077,(R u43 Z3015 43)⟩,⟨⟨Z193,(R (R Z5534 u23 23) u87 87),Z193,Z193⟩,Z1382,(R u107 Z2270 107),Z3317⟩,⟨⟨(R u78 Z492 78),Z6202,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1602,Z2522,Z3654⟩,⟨⟨Z883,(R (R Z7293 u16 16) u80 80),Z883,Z883⟩,Z1870,(R u62 Z2749 62),Z4772⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5240 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,(R Z7722 u64 64),Z1113,Z1113⟩,(R u45 (R u43 Z2103 43) 45),(R u124 Z3092 124)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z5592 u26 26) u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,Z1445,(R u45 Z2311 45),Z3399⟩,⟨⟨(R u107 Z556 107),Z6338,(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1649 u16 16) u64 64),(R u113 Z2554 113),Z3759⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z7310 u16 16) u80 80),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,Z1943,(R Z2810 u23 23),(R (R Z4827 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5328 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,Z2206,(R u109 Z3145 109)⟩,⟨⟨(R Z349 u87 87),(R (R Z5616 u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1497,(R u109 Z2356 109),Z3495⟩,⟨⟨Z615,(R (R Z6764 u16 16) u80 80),Z615,Z615⟩,(R Z1677 u80 80),Z2647,Z3823⟩,⟨⟨Z1001,(R (R Z7336 u16 16) u80 80),Z1001,Z1001⟩,Z1996,Z2852,Z4864⟩⟩,⟨⟨⟨Z167,(R (R Z5439 u26 26) u90 90),Z167,Z167⟩,(R Z1251 u87 87),(R u107 Z2232 107),Z3237⟩,⟨⟨Z389,(R (R Z5649 u26 26) u90 90),Z389,Z389⟩,(R u78 Z1553 78),(R (R Z2458 u16 16) u64 64),Z3585⟩,⟨⟨(R u78 Z703 78),Z6801,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u43 Z1801 43),(R u124 Z2674 124),Z3875⟩,⟨⟨Z1026,(R (R Z7377 u16 16) u80 80),Z1026,Z1026⟩,Z2052,Z2886,(R (R Z4984 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5222 u23 23) u26 26) u87 87) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1093 u81 81),Z7525,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2082,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5547 u23 23) u87 87),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,Z1407,(R u124 (R u107 Z2274 107) 124),Z3328⟩,⟨⟨(R u78 Z503 78),(R (R Z6236 u16 16) u80 80),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1610,(R u49 Z2526 49),Z3677⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z7297 u16 16) u80 80),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,Z1883,Z2763,Z4791⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5247,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1132,(R Z7836 u64 64),Z1132,Z1132⟩,Z2155,(R u124 Z3098 124)⟩,⟨⟨Z300,(R (R Z5598 u26 26) u90 90),Z300,Z300⟩,(R u124 Z1449 124),(R u109 Z2317 109),Z3432⟩,⟨⟨Z568,Z6486,Z568,Z568⟩,Z1653,(R u113 Z2558 113),Z3763⟩,⟨⟨Z989,(R (R Z7321 u16 16) u80 80),Z989,Z989⟩,(R Z1966 u6 6),Z2821,(R (R Z4831 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5341 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,(R u43 Z2216 43),(R Z3153 u126 126)⟩,⟨⟨Z359,(R (R Z5624 u26 26) u90 90),Z359,Z359⟩,Z1514,(R u109 (R u78 Z2362 78) 109),Z3505⟩,⟨⟨(R u45 Z631 45),(R (R Z6769 u16 16) u80 80),(R u45 Z631 45),(R u45 Z631 45)⟩,(R Z1755 u33 33),(R Z2652 u60 60),Z3829⟩,⟨⟨Z1005,(R (R Z7341 u16 16) u80 80),Z1005,Z1005⟩,Z2020,(R Z2862 u64 64),(R (R Z4924 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90),Z176,Z176⟩,(R (R Z1275 u17 17) u26 26),(R u107 Z2237 107),Z3260⟩,⟨⟨Z406,Z5671,Z406,Z406⟩,Z1573,(R Z2484 u80 80),Z3614⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z7055 u16 16) u80 80),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(R Z1833 u97 97),(R u49 Z2694 49),Z3881⟩,⟨⟨Z1030,(R (R Z7388 u16 16) u80 80),Z1030,Z1030⟩,Z2057,(R u113 Z2934 113),(R (R Z4990 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5227 u23 23) u87 87),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1097,(R Z7611 u64 64),Z1097,Z1097⟩,Z2092,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z233 65),(R (R Z5577 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1411,(R u124 (R u107 Z2278 107) 124),Z3359⟩,⟨⟨(R u43 Z525 43),(R (R Z6248 u16 16) u80 80),(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z1619 u87 87),(R u49 Z2530 49),Z3708⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z7301 u16 16) u80 80),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z1887,(R Z2784 u126 126),Z4812⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5264,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u70 Z1138 70),Z2177,(R u124 Z3102 124)⟩,⟨⟨(R Z323 u23 23),(R (R Z5603 u26 26) u90 90),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1466,(R u109 Z2327 109),Z3460⟩,⟨⟨(R Z590 u16 16),(R Z6626 u64 64),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1662,(R u113 Z2602 113),Z3771⟩,⟨⟨Z993,(R (R Z7325 u16 16) u80 80),Z993,Z993⟩,(R u70 Z1976 70),(R Z2836 u87 87),(R (R Z4837 u26 26) u90 90)⟩⟩,⟨⟨⟨Z156,(R (R Z5351 u26 26) u90 90),Z156,Z156⟩,Z1242,(R u43 Z2223 43),(R (R u62 Z3181 62) u64 64)⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (R Z5631 u26 26) u90 90),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,Z1518,(R u45 (R u43 Z2394 43) 45),Z3531⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z6774 u16 16) u80 80),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1772,(R u124 Z2662 124),Z3847⟩,⟨⟨Z1017,(R (R Z7357 u16 16) u80 80),Z1017,Z1017⟩,Z2035,Z2872,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨Z184,(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90),Z184,Z184⟩,Z1293,(R u107 Z2241 107),(R u124 Z3295 124)⟩,⟨⟨Z455,Z5716,Z455,Z455⟩,Z1579,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3618⟩,⟨⟨(R Z748 u16 16),(R (R Z7173 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1850,(R u113 Z2714 113),Z3885⟩,⟨⟨Z1034,Z7399,Z1034,Z1034⟩,Z2062,(R u62 Z2952 62),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5236 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1104,Z7625,Z1104,Z1104⟩,Z2097,(R u124 Z3082 124)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5588 u26 26) u90 90),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,Z1430,(R u45 Z2306 45),Z3392⟩,⟨⟨(R u107 Z547 107),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1624 u87 87),(R u113 Z2550 113),Z3733⟩,⟨⟨(R Z960 u17 17),(R (R Z7305 u16 16) u80 80),(R Z960 u17 17),(R Z960 u17 17)⟩,(R u109 Z1924 109),Z2789,(R (R Z4816 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5273,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1212,Z2202,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z341,(R (R Z5609 u26 26) u90 90),Z341,Z341⟩,Z1490,(R u62 (R u45 Z2332 45) 62),Z3465⟩,⟨⟨Z607,Z6674,Z607,Z607⟩,(R Z1672 u80 80),(R u113 Z2613 113),Z3799⟩,⟨⟨Z997,(R (R Z7330 u16 16) u80 80),Z997,Z997⟩,(R u70 Z1987 70),Z2841,Z4848⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90),Z163,Z163⟩,Z1247,(R u107 Z2227 107),(R Z3232 u64 64)⟩,⟨⟨(R u70 Z380 70),(R (R Z5639 u26 26) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,(R u62 Z1528 62),(R u109 (R u107 Z2420 107) 109),Z3560⟩,⟨⟨(R u109 Z659 109),Z6779,(R u109 Z659 109),(R u109 Z659 109)⟩,(R Z1781 u97 97),(R u124 Z2669 124),Z3866⟩,⟨⟨Z1021,(R (R Z7365 u16 16) u80 80),Z1021,Z1021⟩,Z2048,Z2876,(R (R Z4980 u26 26) u90 90)⟩⟩,⟨⟨⟨Z188,(R (R Z5521 u23 23) u87 87),Z188,Z188⟩,Z1360,(R u43 Z2247 43),(R u124 Z3307 124)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5773,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1588,(R u113 Z2511 113),Z3637⟩,⟨⟨(R Z773 u80 80),(R (R Z7181 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1858,(R u113 Z2725 113),Z4739⟩,⟨⟨Z1041,Z7429,Z1041,Z1041⟩,Z2066,(R u124 Z2986 124),Z5013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5194 u23 23) u87 87),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1089 u81 81) u87 87),Z7469,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,Z2078,(R u43 Z3016 43)⟩,⟨⟨(R u1 Z206 1),(R (R Z5537 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1385,(R u124 (R u107 Z2271 107) 124),Z3319⟩,⟨⟨(R u78 Z496 78),(R (R Z6233 u16 16) u80 80),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1604,(R u49 Z2523 49),Z3671⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z7294 u16 16) u80 80),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z1876,Z2750,Z4773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5242 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1121 u6 6),Z7783,(R Z1121 u6 6),(R Z1121 u6 6)⟩,(R u109 (R u107 Z2129 107) 109),(R u124 Z3093 124)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z5593 u26 26) u90 90),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,(R u124 Z1446 124),(R u45 Z2312 45),Z3412⟩,⟨⟨(R u107 Z557 107),Z6458,(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2555 113),Z3760⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z7311 u16 16) u80 80),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z1955,Z2815,(R (R Z4828 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5329 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1217,(R u43 Z2212 43),(R u109 Z3147 109)⟩,⟨⟨(R Z350 u87 87),(R (R Z5617 u26 26) u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1499,(R u109 Z2357 109),Z3496⟩,⟨⟨(R Z616 u80 80),(R (R Z6765 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1731,(R Z2649 u60 60),Z3825⟩,⟨⟨Z1002,(R (R Z7337 u16 16) u80 80),Z1002,Z1002⟩,Z2006,Z2853,Z4867⟩⟩,⟨⟨⟨Z172,(R (R Z5442 u26 26) u90 90),Z172,Z172⟩,(R Z1252 u87 87),(R u107 Z2233 107),Z3246⟩,⟨⟨(R u70 Z391 70),Z5653,(R u70 Z391 70),(R u70 Z391 70)⟩,(R u78 Z1559 78),(R (R Z2459 u16 16) u64 64),Z3589⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z6824,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,(R u107 Z1815 107),Z2677,Z3877⟩,⟨⟨Z1027,(R (R Z7378 u16 16) u80 80),Z1027,Z1027⟩,Z2053,(R u49 Z2902 49),(R (R Z4985 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5223 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R Z7545 u64 64),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,Z2084,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5550 u23 23) u87 87),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1408,(R u107 Z2275 107),Z3339⟩,⟨⟨(R Z509 u90 90),(R (R Z6242 u16 16) u80 80),(R Z509 u90 90),(R Z509 u90 90)⟩,Z1611,(R u49 Z2527 49),Z3680⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z7298 u16 16) u80 80),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1884,Z2772,Z4795⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5248,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1133 70),Z2170,(R u124 Z3099 124)⟩,⟨⟨Z302,(R (R Z5600 u26 26) u90 90),Z302,Z302⟩,(R u124 Z1457 124),(R u109 Z2321 109),Z3434⟩,⟨⟨Z579,Z6502,Z579,Z579⟩,Z1656,Z2575,Z3764⟩,⟨⟨Z990,(R (R Z7322 u16 16) u80 80),Z990,Z990⟩,(R Z1967 u6 6),Z2827,(R (R Z4832 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5344 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,(R u43 Z2218 43),(R u62 Z3176 62)⟩,⟨⟨Z360,(R (R Z5626 u26 26) u90 90),Z360,Z360⟩,Z1515,(R u109 (R u78 Z2364 78) 109),Z3506⟩,⟨⟨(R u45 Z633 45),(R (R Z6770 u16 16) u80 80),(R u45 Z633 45),(R u45 Z633 45)⟩,(R Z1756 u33 33),(R Z2653 u60 60),Z3830⟩,⟨⟨Z1008,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1008,Z1008⟩,Z2021,(R Z2864 u64 64),Z4925⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90),Z178,Z178⟩,(R (R Z1278 u17 17) u26 26),(R u107 Z2238 107),Z3261⟩,⟨⟨(R u1 Z414 1),Z5709,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1575,(R Z2486 u80 80),Z3615⟩,⟨⟨Z724,(R (R Z7060 u16 16) u80 80),Z724,Z724⟩,Z1837,(R u113 Z2708 113),Z3882⟩,⟨⟨Z1031,(R (R Z7390 u16 16) u80 80),Z1031,Z1031⟩,Z2058,(R u113 Z2937 113),Z4991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5230 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,Z7612,Z1099,Z1099⟩,Z2093,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z239 65),(R (R Z5580 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1413,(R u45 Z2299 45),Z3384⟩,⟨⟨(R u43 Z531 43),(R (R Z6278 u16 16) u80 80),(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1620 u87 87),(R u49 Z2531 49),Z3712⟩,⟨⟨Z936,(R (R Z7302 u16 16) u80 80),Z936,Z936⟩,Z1889,(R Z2785 u126 126),(R (R (R (R Z4813 u23 23) u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5267,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u70 Z1140 70),Z2178,(R u124 Z3103 124)⟩,⟨⟨Z328,(R (R Z5604 u26 26) u90 90),Z328,Z328⟩,Z1471,(R u109 Z2328 109),Z3462⟩,⟨⟨Z593,(R Z6628 u64 64),Z593,Z593⟩,Z1664,(R u113 Z2603 113),Z3773⟩,⟨⟨Z994,(R (R Z7326 u16 16) u80 80),Z994,Z994⟩,(R u70 Z1979 70),(R Z2837 u87 87),Z4838⟩⟩,⟨⟨⟨Z158,Z5352,Z158,Z158⟩,Z1244,(R u43 Z2224 43),(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z5634 u26 26) u90 90),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,Z1519,(R u45 (R u43 Z2395 43) 45),Z3545⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z6775 u16 16) u80 80),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1774,(R u124 Z2663 124),Z3849⟩,⟨⟨Z1018,(R (R Z7358 u16 16) u80 80),Z1018,Z1018⟩,Z2043,Z2873,(R (R (R (R Z4966 u23 23) u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90),Z185,Z185⟩,(R (R Z1302 u81 81) u90 90),(R u43 Z2243 43),(R u124 Z3296 124)⟩,⟨⟨Z459,Z5764,Z459,Z459⟩,Z1582,(R u113 Z2506 113),Z3619⟩,⟨⟨(R Z749 u16 16),(R (R Z7174 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1851,(R u113 Z2718 113),Z3886⟩,⟨⟨Z1036,Z7405,Z1036,Z1036⟩,Z2063,(R u62 Z2963 62),Z5006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5237 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,Z7646,Z1106,Z1106⟩,Z2098,(R u124 Z3085 124)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z5589 u26 26) u90 90),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,(R Z1434 u26 26),(R u45 Z2308 45),Z3393⟩,⟨⟨(R u107 Z548 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1625,(R u113 Z2551 113),Z3735⟩,⟨⟨Z971,(R (R (R Z7306 u16 16) u64 64) u80 80),Z971,Z971⟩,(R u109 Z1925 109),Z2792,(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5276,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1213,Z2203,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z344,(R (R Z5610 u26 26) u90 90),Z344,Z344⟩,Z1493,(R u45 Z2334 45),Z3467⟩,⟨⟨(R Z612 u80 80),Z6678,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1673,(R u113 Z2614 113),Z3800⟩,⟨⟨Z998,(R (R (R Z7331 u16 16) u64 64) u80 80),Z998,Z998⟩,(R u70 Z1988 70),Z2844,Z4854⟩⟩,⟨⟨⟨Z164,(R (R Z5433 u26 26) u90 90),Z164,Z164⟩,(R Z1248 u87 87),(R u107 Z2228 107),(R Z3234 u64 64)⟩,⟨⟨(R u70 Z382 70),(R (R Z5642 u26 26) u90 90),(R u70 Z382 70),(R u70 Z382 70)⟩,(R u62 Z1534 62),(R u109 (R u107 Z2421 107) 109),Z3561⟩,⟨⟨(R u109 Z660 109),Z6781,(R u109 Z660 109),(R u109 Z660 109)⟩,(R Z1782 u97 97),(R u124 Z2671 124),Z3868⟩,⟨⟨Z1022,(R (R Z7366 u16 16) u80 80),Z1022,Z1022⟩,Z2049,Z2880,(R (R Z4981 u26 26) u90 90)⟩⟩,⟨⟨⟨Z189,(R (R Z5522 u23 23) u87 87),Z189,Z189⟩,Z1361,(R u43 Z2249 43),(R u124 Z3308 124)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5834,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1591,(R u113 Z2512 113),Z3639⟩,⟨⟨(R Z774 u80 80),(R (R Z7183 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1859,(R u113 Z2726 113),Z4741⟩,⟨⟨(R (R Z1065 u17 17) u23 23),Z7447,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,Z2067,(R (R Z2997 u90 90) u126 126),Z5014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5195 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1090 u81 81) u87 87),Z7506,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,Z2080,(R u43 Z3018 43)⟩,⟨⟨(R u1 Z213 1),(R (R Z5541 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1394,(R u107 Z2272 107),Z3324⟩,⟨⟨(R u78 Z498 78),(R (R Z6234 u16 16) u80 80),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1605,(R u49 Z2524 49),Z3672⟩,⟨⟨Z921,(R (R Z7295 u16 16) u80 80),Z921,Z921⟩,Z1879,(R u62 Z2751 62),Z4774⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5243 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1124 70),(R Z7786 u64 64),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u109 (R u107 Z2140 107) 109),(R u124 Z3096 124)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z5594 u26 26) u90 90),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,Z1447,(R u109 Z2315 109),Z3417⟩,⟨⟨(R u107 Z558 107),Z6462,(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1651 u16 16) u64 64),(R u113 Z2556 113),Z3761⟩,⟨⟨(R Z986 u81 81),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1964,Z2816,(R (R Z4829 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5339 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1218,(R u43 Z2213 43),(R u109 Z3150 109)⟩,⟨⟨(R Z351 u87 87),(R (R Z5619 u26 26) u90 90),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1501,(R u109 (R u78 Z2359 78) 109),Z3498⟩,⟨⟨(R Z617 u80 80),(R (R Z6766 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1742,(R Z2650 u60 60),Z3826⟩,⟨⟨Z1003,(R (R Z7338 u16 16) u80 80),Z1003,Z1003⟩,Z2017,Z2856,Z4900⟩⟩,⟨⟨⟨Z173,(R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90),Z173,Z173⟩,Z1253,(R u107 Z2234 107),Z3252⟩,⟨⟨(R u70 Z392 70),Z5657,(R u70 Z392 70),(R u70 Z392 70)⟩,(R (R Z1567 u90 90) u126 126),(R (R Z2460 u16 16) u64 64),Z3591⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z7053 u16 16) u80 80),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,(R u107 Z1819 107),(R u49 Z2682 49),Z3878⟩,⟨⟨Z1028,(R (R Z7379 u16 16) u80 80),Z1028,Z1028⟩,Z2054,(R u113 Z2924 113),(R (R Z4986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5224 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z7592,Z1095,Z1095⟩,Z2086,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5551 u23 23) u87 87),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1409,(R u124 (R u107 Z2276 107) 124),Z3353⟩,⟨⟨(R u43 Z519 43),(R (R Z6244 u16 16) u80 80),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1614,(R u49 Z2528 49),Z3684⟩,⟨⟨(R Z932 u81 81),(R (R Z7299 u16 16) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1885,(R Z2781 u126 126),(R (R Z4800 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5257,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u70 Z1135 70),Z2175,(R u124 Z3100 124)⟩,⟨⟨Z305,(R (R Z5601 u26 26) u90 90),Z305,Z305⟩,(R u124 Z1458 124),(R u109 Z2323 109),Z3437⟩,⟨⟨(R Z587 u16 16),Z6602,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1658,(R u49 Z2576 49),Z3765⟩,⟨⟨Z991,(R (R Z7323 u16 16) u80 80),Z991,Z991⟩,(R Z1969 u6 6),Z2830,(R (R Z4833 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5346 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1224 u23 23),(R u43 Z2221 43),(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z363,(R (R Z5627 u26 26) u90 90),Z363,Z363⟩,Z1516,(R u45 (R u43 Z2383 43) 45),Z3521⟩,⟨⟨(R u45 Z634 45),(R (R Z6772 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1768,(R Z2654 u60 60),Z3831⟩,⟨⟨Z1009,(R (R Z7349 u16 16) u80 80),Z1009,Z1009⟩,Z2022,(R Z2865 u64 64),Z4926⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z5513 u23 23) u26 26) u87 87) u90 90),Z179,Z179⟩,(R (R Z1279 u17 17) u26 26),(R u107 Z2239 107),Z3262⟩,⟨⟨(R u65 Z434 65),Z5710,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1576,(R u49 Z2490 49),Z3616⟩,⟨⟨(R Z746 u16 16),Z7114,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1840,(R u113 Z2712 113),Z3883⟩,⟨⟨Z1032,(R (R Z7393 u16 16) u80 80),Z1032,Z1032⟩,Z2059,Z2942,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5234 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z7613,Z1100,Z1100⟩,Z2094,(R u107 Z3045 107)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z5583 u23 23) u87 87),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,Z1419,(R u45 Z2300 45),Z3388⟩,⟨⟨(R u107 Z542 107),(R (R Z6280 u16 16) u80 80),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1621,(R u49 Z2532 49),Z3716⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z7303 u16 16) u80 80),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,(R u45 Z1892 45),(R Z2786 u126 126),(R (R Z4814 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5270,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u70 Z1141 70),Z2195,(R u124 Z3104 124)⟩,⟨⟨Z331,(R (R Z5607 u26 26) u90 90),Z331,Z331⟩,Z1477,(R u45 Z2330 45),Z3463⟩,⟨⟨Z599,Z6658,Z599,Z599⟩,Z1666,(R u113 Z2604 113),Z3793⟩,⟨⟨Z995,(R (R Z7327 u16 16) u80 80),Z995,Z995⟩,(R u70 Z1982 70),(R Z2838 u87 87),Z4839⟩⟩,⟨⟨⟨Z159,Z5378,Z159,Z159⟩,Z1245,(R u43 Z2225 43),(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R Z378 u16 16),(R (R Z5637 u26 26) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1521,(R u109 (R u107 Z2409 107) 109),Z3553⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z6777 u16 16) u80 80),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R Z1779 u97 97),(R u124 Z2665 124),Z3854⟩,⟨⟨Z1019,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1019,Z1019⟩,Z2044,Z2874,(R (R Z4975 u23 23) u87 87)⟩⟩,⟨⟨⟨Z186,(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90),Z186,Z186⟩,(R (R Z1304 u81 81) u90 90),(R u43 Z2244 43),(R u124 Z3297 124)⟩,⟨⟨Z463,Z5767,Z463,Z463⟩,Z1584,(R u113 Z2507 113),Z3620⟩,⟨⟨Z750,(R (R Z7175 u16 16) u80 80),Z750,Z750⟩,Z1853,(R u113 Z2719 113),(R (R Z4737 u23 23) u87 87)⟩,⟨⟨Z1037,Z7406,Z1037,Z1037⟩,Z2064,(R (R Z2970 u26 26) u60 60),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5238 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z7663,Z1108,Z1108⟩,Z2099,(R u124 Z3087 124)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z5590 u26 26) u90 90),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,(R (R Z1437 u26 26) u60 60),(R u45 Z2309 45),Z3394⟩,⟨⟨(R u107 Z551 107),Z6326,(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1647 u64 64),(R u113 Z2552 113),Z3756⟩,⟨⟨Z982,(R (R Z7307 u16 16) u80 80),Z982,Z982⟩,(R u109 Z1930 109),Z2795,(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5314 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,Z2204,(R u45 Z3121 45)⟩,⟨⟨(R Z347 u87 87),(R (R Z5611 u26 26) u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1494,(R u62 (R u45 Z2335 45) 62),Z3488⟩,⟨⟨(R Z613 u80 80),Z6690,(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1674 u80 80),(R u113 Z2617 113),Z3818⟩,⟨⟨Z999,(R (R Z7333 u16 16) u80 80),Z999,Z999⟩,(R u70 Z1989 70),Z2847,Z4855⟩⟩,⟨⟨⟨Z165,(R (R Z5435 u26 26) u90 90),Z165,Z165⟩,(R Z1249 u87 87),(R u107 Z2229 107),(R Z3235 u64 64)⟩,⟨⟨(R u70 Z383 70),(R (R Z5643 u26 26) u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,Z1547,(R Z2456 u64 64),Z3572⟩,⟨⟨(R u109 Z663 109),Z6788,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1784,(R u124 Z2672 124),Z3873⟩,⟨⟨Z1024,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1024,Z1024⟩,Z2050,Z2884,(R (R Z4982 u26 26) u90 90)⟩⟩,⟨⟨⟨Z190,(R (R Z5524 u23 23) u87 87),Z190,Z190⟩,Z1362,(R u43 Z2251 43),(R u124 Z3309 124)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5965 u16 16) u80 80),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,Z1599,(R u113 Z2515 113),Z3641⟩,⟨⟨(R Z775 u80 80),(R (R Z7184 u16 16) u80 80),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1862,Z2734,(R (R Z4770 u23 23) u87 87)⟩,⟨⟨(R (R Z1068 u17 17) u23 23),Z7455,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,Z2069,Z2999,Z5015⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16878 ok16878)

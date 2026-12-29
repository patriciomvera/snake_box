import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31286 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217431) (lf 3589) (lf 3589)) (node (lf 22051) (lf 14588952209432) (lf 22051) (lf 22051)) (node (lf 17068248624280) (lf 30115151936) (lf 17068248624280) (lf 17068248624280)) (node (lf 25475665) (lf 12668316446770) (lf 25475665) (lf 25475665))) (node (node (lf 20573393543) (lf 26213905438) (lf 20573393543) (lf 20573393543)) (node (lf 23130358922) (lf 7190827272011806) (lf 23130358922) (lf 23130358922)) (node (lf 5840189336935760900) (lf 5992631513925640) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 33483510473) (lf 16377276061732) (lf 33483510473) (lf 33483510473))) (node (node (lf 10884489743) (lf 50415168) (lf 10884489743) (lf 10884489743)) (node (lf 23533014671) (lf 58769448) (lf 23533014671) (lf 23533014671)) (node (lf 28105345677) (lf 21511591948) (lf 28105345677) (lf 28105345677)) (node (lf 65400551) (lf 8177091625394224) (lf 65400551) (lf 65400551))) (node (node (lf 9857674860046344) (lf 14038120556560) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 7664330261) (lf 53516340) (lf 7664330261) (lf 7664330261)) (node (lf 8459670569719952) (lf 8175850111400974) (lf 8459670569719952) (lf 8459670569719952)) (lf 200999))) (node (node (node (lf 83595) (lf 199021) (lf 83595) (lf 83595)) (node (lf 15691169481860) (lf 8738938850148376) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740697655) (lf 7895482965728332) (lf 8740697655) (lf 8740697655)) (node (lf 118501) (lf 16380778830910) (lf 118501) (lf 118501))) (node (node (lf 72205) (lf 13770112929836) (lf 72205) (lf 72205)) (node (lf 8200149517) (lf 8742238190362654) (lf 8200149517) (lf 8200149517)) (node (lf 52792967) (lf 8174200038640648) (lf 52792967) (lf 52792967)) (node (lf 15195741743) (lf 13078997006374) (lf 15195741743) (lf 15195741743))) (node (node (lf 28089589385) (lf 54085198) (lf 28089589385) (lf 28089589385)) (node (lf 6589010449) (lf 33331146796) (lf 6589010449) (lf 6589010449)) (node (lf 27971652750) (lf 8174475453420556) (lf 27971652750) (lf 27971652750)) (node (lf 17144228196536) (lf 8175854943239218) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 29167530633) (lf 8458012553416720) (lf 29167530633) (lf 29167530633)) (node (lf 5588619561984085014) (lf 28501911606) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45591) (lf 7329639273875476) (lf 45591) (lf 45591)) (lf 208177))) (node (node (node (lf 43324037) (lf 215971) (lf 43324037) (lf 43324037)) (node (lf 6587436581) (lf 28494047256) (lf 6587436581) (lf 6587436581)) (node (lf 25819966638) (lf 8741145926484052) (lf 25819966638) (lf 25819966638)) (node (lf 61196965) (lf 11704351085604) (lf 61196965) (lf 61196965))) (node (node (lf 53828237) (lf 27423184948) (lf 53828237) (lf 53828237)) (node (lf 89647) (lf 30089963560) (lf 89647) (lf 89647)) (node (lf 28104298181) (lf 7330599735944200) (lf 28104298181) (lf 28104298181)) (node (lf 29679213) (lf 12254912209962) (lf 29679213) (lf 29679213))) (node (node (lf 39660179) (lf 6765864145661968) (lf 39660179) (lf 39660179)) (node (lf 5480321169996402704) (lf 8739491558756398) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 15187876425) (lf 15961737449484) (lf 15187876425) (lf 15187876425)) (node (lf 206089) (lf 13494536666172) (lf 206089) (lf 206089))) (node (node (lf 10069198377858070) (lf 8742236311314448) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8668436978558118) (lf 52465722) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 31765077) (lf 15962810120212) (lf 31765077) (lf 31765077)) (lf 215361))) (node (node (node (lf 39657095) (lf 16514589712400) (lf 39657095) (lf 39657095)) (node (lf 7663276553) (lf 6415534129699870) (lf 7663276553) (lf 7663276553)) (node (lf 25954185905) (lf 9776435043336) (lf 25954185905) (lf 25954185905)) (node (lf 60657319) (lf 8386546981433380) (lf 60657319) (lf 60657319))) (node (node (lf 27824823947) (lf 26222821434) (lf 27824823947) (lf 27824823947)) (node (lf 8468057615) (lf 17068231524392) (lf 8468057615) (lf 8468057615)) (node (lf 8177645701663940) (lf 7331836686534664) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32409244369) (lf 8389846321647658) (lf 32409244369) (lf 32409244369))) (node (node (lf 8139287) (lf 13763241594896) (lf 8139287) (lf 8139287)) (node (lf 8457467243092112) (lf 17066889342004) (lf 8457467243092112) (lf 8457467243092112)) (node (lf 32405562063) (lf 11701398295566) (lf 32405562063) (lf 32405562063)) (node (lf 214297) (lf 8176268870715454) (lf 214297) (lf 214297))) (node (node (lf 21650813585) (lf 13214557425688) (lf 21650813585) (lf 21650813585)) (node (lf 16257413685) (lf 8458018995867712) (lf 16257413685) (lf 16257413685)) (node (lf 56988313) (lf 12666705834022) (lf 56988313) (lf 56988313)) (lf 216397)))) (node (node (node (node (lf 9735) (lf 211297) (lf 9735) (lf 9735)) (node (lf 87715) (lf 6767926803721240) (lf 87715) (lf 87715)) (node (lf 8471737907) (lf 7895344989902920) (lf 8471737907) (lf 8471737907)) (node (lf 30255718560) (lf 23932753970) (lf 30255718560) (lf 30255718560))) (node (node (lf 7047339141565572) (lf 17068644167710) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8200149547) (lf 8457464676646942) (lf 8200149547) (lf 8200149547)) (node (lf 28641168005) (lf 6696318960945160) (lf 28641168005) (lf 28641168005)) (node (lf 17073763371208) (lf 6274935152992294) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 10884489737) (lf 14595415386184) (lf 10884489737) (lf 10884489737)) (node (lf 32123999887) (lf 23398997036) (lf 32123999887) (lf 32123999887)) (node (lf 53840012) (lf 6485213263710220) (lf 53840012) (lf 53840012)) (node (lf 127609) (lf 16378886674480) (lf 127609) (lf 127609))) (node (node (lf 9857679021582344) (lf 13763241604112) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8202250789) (lf 16522768597044) (lf 8202250789) (lf 8202250789)) (node (lf 109141) (lf 11428946791444) (lf 109141) (lf 109141)) (lf 208167))) (node (node (node (lf 6836920372497540) (lf 209261) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5298136284355380230) (lf 8458013627158552) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740695583) (lf 8459669873934412) (lf 8740695583) (lf 8740695583)) (node (lf 118435) (lf 11429460593700) (lf 118435) (lf 118435))) (node (node (lf 4830535838627795972) (lf 23371478062) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14645746213) (lf 23100676136) (lf 14645746213) (lf 14645746213)) (node (lf 102985) (lf 6696731277808648) (lf 102985) (lf 102985)) (node (lf 12885191690853422) (lf 22308485158) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 28089588361) (lf 17070935568468) (lf 28089588361) (lf 28089588361)) (node (lf 8737020457) (lf 45639726) (lf 8737020457) (lf 8737020457)) (node (lf 107089) (lf 12663189958668) (lf 107089) (lf 107089)) (node (lf 29672001) (lf 14317570269234) (lf 29672001) (lf 29672001))) (node (node (lf 7612490269928596) (lf 7895337473710096) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 33200369331) (lf 33333768246) (lf 33200369331) (lf 33200369331)) (node (lf 60951) (lf 6486038971179028) (lf 60951) (lf 60951)) (lf 214327))) (node (node (node (lf 51714693) (lf 213919) (lf 51714693) (lf 51714693)) (node (lf 7663276583) (lf 32252157976) (lf 7663276583) (lf 7663276583)) (node (lf 25683385502) (lf 33341632596) (lf 25683385502) (lf 25683385502)) (node (lf 118375) (lf 8174890991509540) (lf 118375) (lf 118375))) (node (node (lf 10611335695) (lf 32263430196) (lf 10611335695) (lf 10611335695)) (node (lf 8468586023) (lf 13218583964712) (lf 8468586023) (lf 8468586023)) (node (lf 28104298121) (lf 8175436989231112) (lf 28104298121) (lf 28104298121)) (node (lf 15195755089) (lf 13079533877290) (lf 15195755089) (lf 15195755089))) (node (node (lf 76309) (lf 8454714018508816) (lf 76309) (lf 76309)) (node (lf 23802501777) (lf 8458291457857582) (lf 23802501777) (lf 23802501777)) (node (lf 15187876369) (lf 13078212672526) (lf 15187876369) (lf 15187876369)) (node (lf 203021) (lf 16380765699132) (lf 203021) (lf 203021))) (node (node (lf 21650812559) (lf 6132958833949720) (lf 21650812559) (lf 21650812559)) (node (lf 8668436843023510) (lf 54041658) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473561) (lf 11704364717092) (lf 25473561) (lf 25473561)) (lf 198981))) (node (node (node (lf 52252295) (lf 37783056) (lf 52252295) (lf 52252295)) (node (lf 5335924988247820296) (lf 23395327006) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 13288408703136) (lf 7328538151626760) (lf 13288408703136) (lf 13288408703136)) (node (lf 16270021161) (lf 15964957603876) (lf 16270021161) (lf 16270021161))) (node (node (lf 27829026447) (lf 32255041594) (lf 27829026447) (lf 27829026447)) (node (lf 5444222897855681550) (lf 14595394670632) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8177645701663880) (lf 14311933124616) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32408981712) (lf 7330605104653360) (lf 32408981712) (lf 32408981712))) (node (node (lf 41759383) (lf 16512031150096) (lf 41759383) (lf 41759383)) (node (lf 5514450355327091730) (lf 29748) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32401365705) (lf 12251141530638) (lf 32401365705) (lf 32401365705)) (node (lf 210207) (lf 8389849006002238) (lf 210207) (lf 210207))) (node (node (lf 30249665183) (lf 16513104891928) (lf 30249665183) (lf 30249665183)) (node (lf 8739115545) (lf 8458293873776704) (lf 8739115545) (lf 8739115545)) (node (lf 47691) (lf 12254925841450) (lf 47691) (lf 47691)) (lf 215375)))) (node (node (node (node (lf 75397) (lf 218465) (lf 75397) (lf 75397)) (node (lf 13569905189) (lf 13764315345944) (lf 13569905189) (lf 13569905189)) (node (lf 8740173365) (lf 8458432386473032) (lf 8740173365) (lf 8740173365)) (node (lf 52837) (lf 26348652604) (lf 52837) (lf 52837))) (node (node (lf 13764334260868) (lf 25812566056) (lf 13764334260868) (lf 13764334260868)) (node (lf 6051088909) (lf 8739489411272734) (lf 6051088909) (lf 6051088909)) (node (lf 7473132551373956) (lf 11288276125704) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28628523) (lf 8174891259944998) (lf 28628523) (lf 28628523))) (node (node (lf 9575653213215752) (lf 52512328) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32128196239) (lf 25814925356) (lf 32128196239) (lf 32128196239)) (node (lf 14919441935) (lf 7329638200133644) (lf 14919441935) (lf 14919441935)) (node (lf 13237654827085880) (lf 12668302815282) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 21649239689) (lf 7261194137665552) (lf 21649239689) (lf 21649239689)) (node (lf 93751) (lf 62971956) (lf 93751) (lf 93751)) (node (lf 11969020535546900) (lf 21513664532) (lf 11969020535546900) (lf 11969020535546900)) (lf 203051))) (node (node (node (lf 18092549) (lf 205711) (lf 18092549) (lf 18092549)) (node (lf 5299825684776764422) (lf 8458288505067544) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471207455) (lf 32265789516) (lf 8471207455) (lf 8471207455)) (node (lf 28627557) (lf 11429473176612) (lf 28627557) (lf 28627557))) (node (node (lf 38083211) (lf 14179608861742) (lf 38083211) (lf 38083211)) (node (lf 23801976461) (lf 13767268129832) (lf 23801976461) (lf 23801976461)) (node (lf 14114132549) (lf 11700592989192) (lf 14114132549) (lf 14114132549)) (node (lf 32138698415) (lf 8177090283216934) (lf 32138698415) (lf 32138698415))) (node (node (lf 23798817417) (lf 17072546181216) (lf 23798817417) (lf 23798817417)) (node (lf 15183667757) (lf 13217510224942) (lf 15183667757) (lf 15183667757)) (node (lf 10892384785) (lf 14312462645260) (lf 10892384785) (lf 10892384785)) (node (lf 201987) (lf 14318368225336) (lf 201987) (lf 201987))) (node (node (lf 42281613) (lf 7895474912664592) (lf 42281613) (lf 42281613)) (node (lf 24878337687) (lf 14594320924730) (lf 24878337687) (lf 24878337687)) (node (lf 111255) (lf 6697282644239380) (lf 111255) (lf 111255)) (lf 198973))) (node (node (node (lf 69127) (lf 21915265040) (lf 69127) (lf 69127)) (node (lf 14107824679) (lf 12528165343262) (lf 14107824679) (lf 14107824679)) (node (lf 17071677) (lf 33348972656) (lf 17071677) (lf 17071677)) (node (lf 62771943) (lf 6697284791723044) (lf 62771943) (lf 62771943))) (node (node (lf 21378702987) (lf 13426115510326) (lf 21378702987) (lf 21378702987)) (node (lf 14914708015) (lf 25786610728) (lf 14914708015) (lf 14914708015)) (node (lf 28104297097) (lf 14311925774344) (lf 28104297097) (lf 28104297097)) (node (lf 15195742769) (lf 22845356074) (lf 15195742769) (lf 15195742769))) (node (node (lf 11422413333) (lf 7047751441333264) (lf 11422413333) (lf 11422413333)) (node (lf 32392961681) (lf 28499814446) (lf 32392961681) (lf 32392961681)) (node (lf 15192072721) (lf 7329638468569102) (lf 15192072721) (lf 15192072721)) (node (lf 206095) (lf 16381571008572) (lf 206095) (lf 206095))) (node (node (lf 25543392918) (lf 7258858749180952) (lf 25543392918) (lf 25543392918)) (node (lf 7664855577) (lf 16522768597050) (lf 7664855577) (lf 7664855577)) (node (lf 59093717) (lf 22053681188) (lf 59093717) (lf 59093717)) (lf 209221))) (node (node (node (lf 5509489161) (lf 16518886776856) (lf 5509489161) (lf 5509489161)) (node (lf 5372024291182269986) (lf 15414394382366) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25952346272) (lf 12253577372680) (lf 25952346272) (lf 25952346272)) (node (lf 6489131342348980264) (lf 8175853064191012) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 7259959083474570) (lf 13770118172736) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32124526251) (lf 16520084232232) (lf 32124526251) (lf 32124526251)) (node (lf 14651005509) (lf 16373517965320) (lf 14651005509) (lf 14651005509)) (node (lf 16593398636720) (lf 8175442357940272) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 48049811) (lf 23123220496) (lf 48049811) (lf 48049811)) (node (lf 5516420955310408722) (lf 50364468) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 32401365649) (lf 7331012858114062) (lf 32401365649) (lf 32401365649)) (node (lf 218399) (lf 16386402867304) (lf 218399) (lf 218399))) (node (node (lf 50676369) (lf 7893139524179992) (lf 50676369) (lf 50676369)) (node (lf 5624718865320142888) (lf 7895481355115584) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 12180264743113754) (lf 12255731147824) (lf 12180264743113754) (lf 12180264743113754)) (lf 203089)))) (node (node (node (node (lf 75399) (lf 201065) (lf 75399) (lf 75399)) (node (lf 5263726380768838660) (lf 7190826466705432) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 11122667829094444) (lf 8459669337063496) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 58983) (lf 31985818684) (lf 58983) (lf 58983))) (node (node (lf 11279883) (lf 32263430184) (lf 11279883) (lf 11279883)) (node (lf 14641550861) (lf 27421874206) (lf 14641550861) (lf 14641550861)) (node (lf 101959) (lf 6485350165793800) (lf 101959) (lf 101959)) (node (lf 12814822679300172) (lf 12666679619622) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 23794622093) (lf 16520097620044) (lf 23794622093) (lf 23794622093)) (node (lf 8386960790473870) (lf 7895890987624492) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6020685853485730830) (lf 6204150601765900) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65393369) (lf 23919097906) (lf 65393369) (lf 65393369))) (node (node (lf 24872563349) (lf 7191375148781584) (lf 24872563349) (lf 24872563349)) (node (lf 8470160935) (lf 8738942876680246) (lf 8470160935) (lf 8470160935)) (node (lf 29046966420) (lf 6274108103346196) (lf 29046966420) (lf 29046966420)) (lf 216367))) (node (node (node (lf 18098693) (lf 203659) (lf 18098693) (lf 18098693)) (node (lf 15829952974498) (lf 8739900922829848) (lf 15829952974498) (lf 15829952974498)) (node (lf 25954184879) (lf 8459670142369870) (lf 25954184879) (lf 25954184879)) (node (lf 28625445) (lf 11704338502692) (lf 28625445) (lf 28625445))) (node (node (lf 45425293) (lf 45696558) (lf 45425293) (lf 45425293)) (node (lf 23667758244) (lf 16516057685032) (lf 23667758244) (lf 23667758244)) (node (lf 5912387943877872708) (lf 8174887233413128) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32275012782) (lf 12117460672554) (lf 32275012782) (lf 32275012782))) (node (node (lf 6203464102779016) (lf 65095288) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 15179469329) (lf 7261198164197422) (lf 15179469329) (lf 15179469329)) (node (lf 15192072783) (lf 8175849842965516) (lf 15192072783) (lf 15192072783)) (node (lf 222127) (lf 7331430812122168) (lf 222127) (lf 222127))) (node (node (lf 75916) (lf 28491950096) (lf 75916) (lf 75916)) (node (lf 33201942195) (lf 50364474) (lf 33201942195) (lf 33201942195)) (node (lf 33074285718) (lf 7331013663420436) (lf 33074285718) (lf 33074285718)) (lf 205119))) (node (node (node (lf 37556871) (lf 26210235408) (lf 37556871) (lf 37556871)) (node (lf 14105727525) (lf 17063668109342) (lf 14105727525) (lf 14105727525)) (node (lf 17070649) (lf 6905775927597064) (lf 17070649) (lf 17070649)) (node (lf 64872167) (lf 6697697108586532) (lf 64872167) (lf 64872167))) (node (node (lf 23529857679) (lf 16517144830006) (lf 23529857679) (lf 23529857679)) (node (lf 14910510631) (lf 14044563013672) (lf 14910510631) (lf 14910510631)) (node (lf 31329723081) (lf 6909211901459464) (lf 31329723081) (lf 31329723081)) (node (lf 29678129) (lf 13079545936938) (lf 29678129) (lf 29678129))) (node (node (lf 55915157) (lf 19341004816) (lf 55915157) (lf 55915157)) (node (lf 32397157009) (lf 32257925166) (lf 32397157009) (lf 32397157009)) (node (lf 32401366733) (lf 11701385712654) (lf 32401366733) (lf 32401366733)) (node (lf 216337) (lf 31166877756) (lf 216337) (lf 216337))) (node (node (lf 42286745) (lf 11977602125848) (lf 42286745) (lf 42286745)) (node (lf 16255315497) (lf 7191381591232576) (lf 16255315497) (lf 16255315497)) (node (lf 59093705) (lf 15964972306468) (lf 59093705) (lf 59093705)) (lf 216393))) (node (node (node (lf 4757210232804084740) (lf 21918935070) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 23533541003) (lf 6767927609027614) (lf 23533541003) (lf 23533541003)) (node (lf 100933) (lf 13490527963144) (lf 100933) (lf 100933)) (node (lf 32407670473) (lf 14315691221028) (lf 32407670473) (lf 32407670473))) (node (node (lf 6581132813) (lf 15419385626688) (lf 6581132813) (lf 6581132813)) (node (lf 25682075279) (lf 16521157978152) (lf 25682075279) (lf 25682075279)) (node (lf 5984586550283113540) (lf 9776984497164) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 117461) (lf 15966568216624) (lf 117461) (lf 117461))) (node (node (lf 6414433838244998) (lf 7189588442373136) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 47006866) (lf 17069305270324) (lf 47006866) (lf 47006866)) (node (lf 32405562001) (lf 14312731080718) (lf 32405562001) (lf 32405562001)) (lf 202021)) (node (node (lf 30249665169) (lf 7259958260816920) (lf 30249665169) (lf 30249665169)) (node (lf 33468804761) (lf 7895893671979072) (lf 33468804761) (lf 33468804761)) (node (lf 49759) (lf 13492681738288) (lf 49759) (lf 49759)) (lf 221525))))) (node (node (node (node (node (lf 5637) (lf 210267) (lf 5637) (lf 5637)) (node (lf 26147) (lf 15413589075992) (lf 26147) (lf 26147)) (node (lf 33334586520) (lf 32262643776) (lf 33334586520) (lf 33334586520)) (node (lf 12391577405141072) (lf 23932729394) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27017941639) (lf 13426109218846) (lf 27017941639) (lf 27017941639)) (node (lf 23398794378) (lf 7261196016713758) (lf 23398794378) (lf 23398794378)) (node (lf 28642218693) (lf 6203737748031496) (lf 28642218693) (lf 28642218693)) (node (lf 8742248285587656) (lf 11704606938150) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 6581131785) (lf 51216448) (lf 6581131785) (lf 6581131785)) (node (lf 32123999911) (lf 17074673999912) (lf 32123999911) (lf 32123999911)) (node (lf 54631108) (lf 5851894561392652) (lf 54631108) (lf 54631108)) (node (lf 65400503) (lf 8388197859500080) (lf 65400503) (lf 65400503))) (node (node (lf 9857679021583380) (lf 15412515334160) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8201201189) (lf 54041652) (lf 8201201189) (lf 8201201189)) (node (lf 8459670569717904) (lf 8386956345506830) (lf 8459670569717904) (lf 8459670569717904)) (lf 202023))) (node (node (node (lf 99979) (lf 200045) (lf 99979) (lf 99979)) (node (lf 30644978820) (lf 25809682456) (lf 30644978820) (lf 30644978820)) (node (lf 8740697647) (lf 8458432923343948) (lf 8740697647) (lf 8740697647)) (node (lf 117443) (lf 5992772710976548) (lf 117443) (lf 117443))) (node (node (lf 10346570253) (lf 45172268) (lf 10346570253) (lf 10346570253)) (node (lf 14645748269) (lf 32253730846) (lf 14645748269) (lf 14645748269)) (node (lf 60661447) (lf 11425715080200) (lf 60661447) (lf 60661447)) (node (lf 12885191691914286) (lf 13491315439654) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 28097979023) (lf 54101582) (lf 28097979023) (lf 28097979023)) (node (lf 15179472425) (lf 12530312833070) (lf 15179472425) (lf 15179472425)) (node (lf 31998451342) (lf 11701129860108) (lf 31998451342) (lf 31998451342)) (node (lf 31777377) (lf 13080619678770) (lf 31777377) (lf 31777377))) (node (node (lf 29173826201) (lf 8739487532224528) (lf 29173826201) (lf 29173826201)) (node (lf 25684176563) (lf 8459666921144374) (lf 25684176563) (lf 25684176563)) (node (lf 42567) (lf 11289886738452) (lf 42567) (lf 42567)) (lf 197939))) (node (node (node (lf 51712645) (lf 221561) (lf 51712645) (lf 51712645)) (node (lf 7661178405) (lf 8459662894612504) (lf 7661178405) (lf 7661178405)) (node (lf 25819966622) (lf 30120394836) (lf 25819966622) (lf 25819966622)) (node (lf 117445) (lf 6486041118662692) (lf 117445) (lf 117445))) (node (node (lf 7189451020506244) (lf 30107549748) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 6589011495) (lf 32241641512) (lf 6589011495) (lf 6589011495)) (node (lf 31325523653) (lf 12662653087752) (lf 31325523653) (lf 31325523653)) (node (lf 15195757137) (lf 12667216490538) (lf 15195757137) (lf 15195757137))) (node (node (lf 47000211) (lf 7188076613873680) (lf 47000211) (lf 47000211)) (node (lf 5480322201191733264) (lf 26889195566) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 10891858449) (lf 10189557213198) (lf 10891858449) (lf 10891858449)) (node (lf 208137) (lf 14319173532732) (lf 208137) (lf 208137))) (node (node (lf 10069198377858062) (lf 32250060816) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8668436978558102) (lf 15420568410170) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 23374361) (lf 19892566036) (lf 23374361) (lf 23374361)) (lf 219457))) (node (node (node (lf 43851399) (lf 16518884679696) (lf 43851399) (lf 43851399)) (node (lf 14107828777) (lf 11978410581022) (lf 14107828777) (lf 14107828777)) (node (lf 25954185889) (lf 7328125834763272) (lf 25954185889) (lf 25954185889)) (node (lf 8671741968485542) (lf 13078728570916) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27829018251) (lf 27691621434) (lf 27829018251) (lf 27829018251)) (node (lf 14914706983) (lf 50364456) (lf 14914706983) (lf 14914706983)) (node (lf 7614145052117128) (lf 8176261622958088) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32409244337) (lf 16378081368106) (lf 32409244337) (lf 32409244337))) (node (node (lf 14430743) (lf 14038120550416) (lf 14430743) (lf 14430743)) (node (lf 16518490709136) (lf 47737908) (lf 16518490709136) (lf 16518490709136)) (node (lf 30253883025) (lf 6486038165872654) (lf 30253883025) (lf 30253883025)) (node (lf 217369) (lf 8177093504442430) (lf 217369) (lf 217369))) (node (node (lf 25946308249) (lf 13764315336728) (lf 25946308249) (lf 25946308249)) (node (lf 7664325145) (lf 26893914176) (lf 7664325145) (lf 7664325145)) (node (lf 65385113) (lf 22322116646) (lf 65385113) (lf 65385113)) (lf 221517)))) (node (node (node (node (lf 4650039322884967428) (lf 213345) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 91811) (lf 7893826718952472) (lf 91811) (lf 91811)) (node (lf 8471737899) (lf 8458294947518536) (lf 8471737899) (lf 8471737899)) (node (lf 59093152) (lf 16379168218162) (lf 59093152) (lf 59093152))) (node (node (lf 13763258682500) (lf 42810398) (lf 13763258682500) (lf 13763258682500)) (node (lf 6588487181) (lf 8738939655454750) (lf 6588487181) (lf 6588487181)) (node (lf 30791801541) (lf 6907425195051016) (lf 30791801541) (lf 30791801541)) (node (lf 17074703682760) (lf 6486041387098150) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 9575649051678728) (lf 14595423774792) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25681546895) (lf 45115436) (lf 25681546895) (lf 25681546895)) (node (lf 27971127436) (lf 11288800413708) (lf 27971127436) (lf 27971127436)) (node (lf 31780457) (lf 12668290232370) (lf 31780457) (lf 31780457))) (node (node (lf 21649239701) (lf 37778448) (lf 21649239701) (lf 21649239701)) (node (lf 8202250773) (lf 17072526508084) (lf 8202250773) (lf 8202250773)) (node (lf 12504566293) (lf 12116141563924) (lf 12504566293) (lf 12504566293)) (lf 216361))) (node (node (node (lf 68101) (lf 197999) (lf 68101) (lf 68101)) (node (lf 5299825684777029154) (lf 8739488605966360) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740691487) (lf 8741144852742220) (lf 8740691487) (lf 8740691487)) (node (lf 100003) (lf 6696460157996068) (lf 100003) (lf 100003))) (node (node (lf 9434640309819914) (lf 26218099758) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 14641547789) (lf 45111336) (lf 14641547789) (lf 14641547789)) (node (lf 14112034373) (lf 6907837511914504) (lf 14112034373) (lf 14112034373)) (node (lf 32409243343) (lf 16377544472614) (lf 32409243343) (lf 32409243343))) (node (node (lf 23798817421) (lf 55658068) (lf 23798817421) (lf 23798817421)) (node (lf 6588486161) (lf 12530313882670) (lf 6588486161) (lf 6588486161)) (node (lf 10892384841) (lf 12663202541580) (lf 10892384841) (lf 10892384841)) (node (lf 26404414603328) (lf 15966837723186) (lf 26404414603328) (lf 26404414603328))) (node (node (lf 7612489329617032) (lf 8458287431325712) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25684176551) (lf 13769684058170) (lf 25684176551) (lf 25684176551)) (node (lf 6165082517612825622) (lf 12114507882516) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 219447))) (node (node (node (lf 43330181) (lf 211867) (lf 43330181) (lf 43330181)) (node (lf 6587436553) (lf 33325903896) (lf 6587436553) (lf 6587436553)) (node (lf 98881) (lf 8742247048732768) (lf 98881) (lf 98881)) (node (lf 29151847) (lf 12116667949092) (lf 29151847) (lf 29151847))) (node (node (lf 10615529999) (lf 83508) (lf 10615529999) (lf 10615529999)) (node (lf 6589009423) (lf 15417615608872) (lf 6589009423) (lf 6589009423)) (node (lf 31325523593) (lf 12662665670664) (lf 31325523593) (lf 31325523593)) (node (lf 15195755057) (lf 13491852310570) (lf 15195755057) (lf 15195755057))) (node (node (lf 11415071251) (lf 8736188997316624) (lf 11415071251) (lf 11415071251)) (node (lf 32392961709) (lf 27426068526) (lf 32392961709) (lf 32392961709)) (node (lf 15192072777) (lf 14315163262990) (lf 15192072777) (lf 15192072777)) (node (lf 206093) (lf 14319978842172) (lf 206093) (lf 206093))) (node (node (lf 25677872783) (lf 10878092065816) (lf 25677872783) (lf 25677872783)) (node (lf 94777) (lf 15421642156090) (lf 94777) (lf 94777)) (node (lf 31765065) (lf 12116681580580) (lf 31765065) (lf 31765065)) (lf 200005))) (node (node (node (lf 6977933276680327) (lf 51191824) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7931189803) (lf 12528165349406) (lf 7931189803) (lf 7931189803)) (node (lf 25953923248) (lf 11291504691208) (lf 25953923248) (lf 25953923248)) (node (lf 15194165801) (lf 22040049700) (lf 15194165801) (lf 15194165801))) (node (node (lf 6132957785691270) (lf 32263430202) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 23802500775) (lf 15420031537192) (lf 23802500775) (lf 23802500775)) (node (lf 8177645701662856) (lf 8388192490790920) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32408981680) (lf 12668021796912) (lf 32408981680) (lf 32408981680))) (node (node (lf 40185479) (lf 37769232) (lf 40185479) (lf 40185479)) (node (lf 5516420955310679586) (lf 14044563013684) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105347729) (lf 6697281838933006) (lf 28105347729) (lf 28105347729)) (node (lf 213279) (lf 16380765722686) (lf 213279) (lf 213279))) (node (node (lf 42283665) (lf 17062862802968) (lf 42283665) (lf 42283665)) (node (lf 16257413673) (lf 8739768852584512) (lf 16257413673) (lf 16257413673)) (node (lf 47643) (lf 22858987562) (lf 47643) (lf 47643)) (lf 216399)))) (node (node (node (node (lf 83589) (lf 220075) (lf 83589) (lf 83589)) (node (lf 5262036981152760836) (lf 15413589079064) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8740173357) (lf 27701320776) (lf 8740173357) (lf 8740173357)) (node (lf 54885) (lf 27959271484) (lf 54885) (lf 54885))) (node (node (lf 71179) (lf 26894700584) (lf 71179) (lf 71179)) (node (lf 14641550885) (lf 26885001246) (lf 14641550885) (lf 14641550885)) (node (lf 8036082504795268) (lf 8385168833792008) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29152811) (lf 6486178826052646) (lf 29152811) (lf 29152811))) (node (node (lf 9575653213214728) (lf 52528712) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 6697148857535630) (lf 26888671276) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 6020685853485732934) (lf 8174063136557068) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65400553) (lf 8386548860481586) (lf 65400553) (lf 65400553))) (node (node (lf 24872563351) (lf 7894512839983120) (lf 24872563351) (lf 24872563351)) (node (lf 8470687283) (lf 65073204) (lf 8470687283) (lf 8470687283)) (node (lf 11968745254193172) (lf 13078214245396) (lf 11968745254193172) (lf 11968745254193172)) (lf 204075))) (node (node (node (lf 9705989) (lf 207215) (lf 9705989) (lf 9705989)) (node (lf 24607805063) (lf 8739763483875352) (lf 24607805063) (lf 24607805063)) (node (lf 8470158879) (lf 33339535436) (lf 8470158879) (lf 8470158879)) (node (lf 27576901) (lf 8385310030842916) (lf 27576901) (lf 27576901))) (node (node (lf 45423243) (lf 14591925725230) (lf 45423243) (lf 45423243)) (node (lf 23264578189) (lf 14179586563112) (lf 23264578189) (lf 23264578189)) (node (lf 10890807817) (lf 6486037360566280) (lf 10890807817) (lf 10890807817)) (node (lf 32275025102) (lf 15965227110438) (lf 32275025102) (lf 32275025102))) (node (node (lf 28093784713) (lf 58820192) (lf 28093784713) (lf 28093784713)) (node (lf 15179471377) (lf 14591905002542) (lf 15179471377) (lf 15179471377)) (node (lf 13040393801) (lf 15961736378380) (lf 13040393801) (lf 13040393801)) (node (lf 203659) (lf 15967641958456) (lf 203659) (lf 203659))) (node (node (lf 42018956) (lf 8458424870280208) (lf 42018956) (lf 42018956)) (node (lf 33200369319) (lf 15418957791290) (lf 33200369319) (lf 33200369319)) (node (lf 126663) (lf 7330601346556948) (lf 126663) (lf 126663)) (lf 203069))) (node (node (node (lf 3936775) (lf 26210232336) (lf 3936775) (lf 3936775)) (node (lf 14103629321) (lf 13765120643102) (lf 14103629321) (lf 14103629321)) (node (lf 8740696625) (lf 5779876012365832) (lf 8740696625) (lf 8740696625)) (node (lf 64869095) (lf 7330603494040612) (lf 64869095) (lf 64869095))) (node (node (lf 27821153931) (lf 13770115551286) (lf 27821153931) (lf 27821153931)) (node (lf 14911036943) (lf 26862449704) (lf 14911036943) (lf 14911036943)) (node (lf 31329718981) (lf 15961199507464) (lf 31329718981) (lf 31329718981)) (node (lf 29678185) (lf 16378081343530) (lf 29678185) (lf 29678185))) (node (node (lf 40184467) (lf 8736601314180112) (lf 40184467) (lf 40184467)) (node (lf 25950509713) (lf 8459665847402542) (lf 25950509713) (lf 25950509713)) (node (lf 6056784125626454032) (lf 11289081432078) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 211217) (lf 15970863194172) (lf 211217) (lf 211217))) (node (node (lf 25543392910) (lf 7892177451498520) (lf 25543392910) (lf 25543392910)) (node (lf 16255315509) (lf 58769466) (lf 16255315509) (lf 16255315509)) (node (lf 56994505) (lf 13078754262052) (lf 56994505) (lf 56994505)) (lf 211273))) (node (node (node (lf 9804456457) (lf 17068642594840) (lf 9804456457) (lf 9804456457)) (node (lf 5372023466279846922) (lf 17063668115486) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 35395) (lf 12665894236168) (lf 35395) (lf 35395)) (node (lf 6489413298765205544) (lf 13078740630564) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 7259959083474566) (lf 14044996081728) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25682075303) (lf 53516328) (lf 25682075303) (lf 25682075303)) (node (lf 10891856397) (lf 5780013988191244) (lf 10891856397) (lf 10891856397)) (node (lf 32407396528) (lf 13080339183664) (lf 32407396528) (lf 32407396528))) (node (node (lf 41758343) (lf 11976531532816) (lf 41758343) (lf 41758343)) (node (lf 24474633362) (lf 14045636759604) (lf 24474633362) (lf 24474633362)) (node (lf 32405562057) (lf 8175437794537486) (lf 32405562057) (lf 32405562057)) (lf 220447)) (node (node (lf 59064977) (lf 23125317656) (lf 59064977) (lf 59064977)) (node (lf 5624718383880622104) (lf 8458431312731200) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 25475669) (lf 12668048011312) (lf 25475669) (lf 25475669)) (lf 211285)))) (node (node (node (node (lf 83591) (lf 202089) (lf 83591) (lf 83591)) (node (lf 5263726381305709572) (lf 7261195211407384) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 11122667829094444) (lf 8742243827507272) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 52803) (lf 13494560786494) (lf 52803) (lf 52803))) (node (node (lf 37558923) (lf 83496) (lf 37558923) (lf 37558923)) (node (lf 8200149541) (lf 27690310686) (lf 8200149541) (lf 8200149541)) (node (lf 20746823) (lf 11425702497288) (lf 20746823) (lf 20746823)) (node (lf 12814822679300140) (lf 7331016079339558) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 28089589389) (lf 16520106008652) (lf 28089589389) (lf 28089589389)) (node (lf 90673) (lf 28499290156) (lf 90673) (lf 90673)) (node (lf 32132931215) (lf 11701117277196) (lf 32132931215) (lf 32132931215)) (node (lf 65393337) (lf 16379155085362) (lf 65393337) (lf 65393337))) (node (node (lf 24870464137) (lf 7261743893483536) (lf 24870464137) (lf 24870464137)) (node (lf 5586648824694721558) (lf 25817546806) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 45651) (lf 6485214337452052) (lf 45651) (lf 45651)) (lf 198961))) (node (node (node (lf 18106885) (lf 211321) (lf 18106885) (lf 18106885)) (node (lf 15828877395078) (lf 27688737816) (lf 15828877395078) (lf 15828877395078)) (node (lf 25954184863) (lf 30118821966) (lf 25954184863) (lf 25954184863)) (node (lf 26511909) (lf 6696735035905060) (lf 26511909) (lf 26511909))) (node (node (lf 53813901) (lf 51207214) (lf 53813901) (lf 53813901)) (node (lf 23667758220) (lf 45636648) (lf 23667758220) (lf 23667758220)) (node (lf 5911824443228325896) (lf 12112909852680) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32138435758) (lf 7330466860392490) (lf 32138435758) (lf 32138435758))) (node (node (lf 7330463521249416) (lf 65111672) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 15183667729) (lf 25815449646) (lf 15183667729) (lf 15183667729)) (node (lf 13040393745) (lf 13075519405068) (lf 13040393745) (lf 13040393745)) (node (lf 198921) (lf 8177092699136056) (lf 198921) (lf 198921))) (node (node (lf 42018956) (lf 8459661820870672) (lf 42018956) (lf 42018956)) (node (lf 33199842983) (lf 15420031537210) (lf 33199842983) (lf 33199842983)) (node (lf 111193) (lf 13076581087252) (lf 111193) (lf 111193)) (lf 208191))) (node (node (node (lf 39654023) (lf 13426105548816) (lf 39654023) (lf 39654023)) (node (lf 7661177353) (lf 41439262) (lf 7661177353) (lf 7661177353)) (node (lf 17070641) (lf 7327988395808776) (lf 17070641) (lf 17070641)) (node (lf 62770887) (lf 7331015810904100) (lf 62770887) (lf 62770887))) (node (node (lf 27824824975) (lf 16518894641206) (lf 27824824975) (lf 27824824975)) (node (lf 8468059663) (lf 14182002491432) (lf 8468059663) (lf 8468059663)) (node (lf 29180138121) (lf 7331424369671176) (lf 29180138121) (lf 29180138121)) (node (lf 29676113) (lf 8177090820087850) (lf 29676113) (lf 29676113))) (node (node (lf 55913093) (lf 12526286295056) (lf 55913093) (lf 55913093)) (node (lf 13217941772432) (lf 33331671086) (lf 13217941772432) (lf 13217941772432)) (node (lf 28105874065) (lf 6696732083115022) (lf 28105874065) (lf 28105874065)) (node (lf 220433) (lf 16386402865212) (lf 220433) (lf 220433))) (node (node (lf 42286737) (lf 20414746648) (lf 42286737) (lf 42286737)) (node (lf 16255315481) (lf 7261750335934528) (lf 16255315481) (lf 16255315481)) (node (lf 65389273) (lf 22053705764) (lf 65389273) (lf 65389273)) (lf 221513))) (node (node (node (lf 4758336132710927364) (lf 26213902366) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 11980319310986) (lf 24469072926) (lf 11980319310986) (lf 11980319310986)) (node (lf 11428729413) (lf 14315161690120) (lf 11428729413) (lf 11428729413)) (node (lf 33481412297) (lf 8388196248887332) (lf 33481412297) (lf 33481412297))) (node (node (lf 10876100109) (lf 16518487007296) (lf 10876100109) (lf 10876100109)) (node (lf 32128197295) (lf 55617576) (lf 32128197295) (lf 32128197295)) (node (lf 5984022775292528652) (lf 11291505739788) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65128660) (lf 23650662448) (lf 65128660) (lf 65128660))) (node (node (lf 78361) (lf 7259957187075088) (lf 78361) (lf 78361)) (node (lf 24474633362) (lf 52465716) (lf 24474633362) (lf 24474633362)) (node (lf 8459670569720008) (lf 15962004813838) (lf 8459670569720008) (lf 8459670569720008)) (lf 207141)) (node (node (lf 7894515137982608) (lf 23393754136) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 33470902937) (lf 8458843629594688) (lf 33470902937) (lf 33470902937)) (node (lf 48719) (lf 14317315465264) (lf 48719) (lf 48719)) (lf 210263))))) (node (node (node (node (node (lf 9733) (lf 212315) (lf 9733) (lf 9733)) (node (lf 84643) (lf 17062862809112) (lf 84643) (lf 84643)) (node (lf 17068248624280) (lf 33336389696) (lf 17068248624280) (lf 17068248624280)) (node (lf 30255981217) (lf 13080633310258) (lf 30255981217) (lf 30255981217))) (node (node (lf 27017945737) (lf 14044987168798) (lf 27017945737) (lf 27017945737)) (node (lf 88621) (lf 7472302250819614) (lf 88621) (lf 88621)) (node (lf 30789702341) (lf 6485212726839304) (lf 30789702341) (lf 30789702341)) (node (lf 17074703682788) (lf 7330054006658086) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 10876099081) (lf 14045667956808) (lf 10876099081) (lf 10876099081)) (node (lf 25681548943) (lf 62971944) (lf 25681548943) (lf 25681548943)) (node (lf 27971127436) (lf 5992632050796556) (lf 27971127436) (lf 27971127436)) (node (lf 64868023) (lf 15966569287728) (lf 64868023) (lf 64868023))) (node (node (lf 5047131659050690568) (lf 37775376) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8201201173) (lf 16521157978164) (lf 8201201173) (lf 8201201173)) (node (lf 8459670569193616) (lf 8177087061991438) (lf 8459670569193616) (lf 8459670569193616)) (lf 204071))) (node (node (node (lf 83603) (lf 203117) (lf 83603) (lf 83603)) (node (lf 15691169481860) (lf 7472851201331224) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740697631) (lf 27702369356) (lf 8740697631) (lf 8740697631)) (node (lf 117411) (lf 6203878945082404) (lf 117411) (lf 117411))) (node (node (lf 9432437527680004) (lf 51206188) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14642600461) (lf 33327476766) (lf 14642600461) (lf 14642600461)) (node (lf 54365831) (lf 8385306272746504) (lf 54365831) (lf 54365831)) (node (lf 6597218146260130862) (lf 14315952306214) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 21647137417) (lf 15421668114516) (lf 21647137417) (lf 21647137417)) (node (lf 8737021457) (lf 14042147088430) (lf 8737021457) (lf 8737021457)) (node (lf 16383207115918) (lf 12113434140684) (lf 16383207115918) (lf 16383207115918)) (node (lf 31777345) (lf 7331842323679282) (lf 31777345) (lf 31777345))) (node (node (lf 29173822089) (lf 26881331216) (lf 29173822089) (lf 29173822089)) (node (lf 24878343847) (lf 30112530486) (lf 24878343847) (lf 24878343847)) (node (lf 60999) (lf 11427313110036) (lf 60999) (lf 60999)) (lf 202035))) (node (node (node (lf 39131781) (lf 199555) (lf 39131781) (lf 39131781)) (node (lf 5513169417) (lf 30104666136) (lf 5513169417) (lf 5513169417)) (node (lf 25819962526) (lf 8742245438120020) (lf 25819962526) (lf 25819962526)) (node (lf 117413) (lf 12116655366180) (lf 117413) (lf 117413))) (node (node (lf 73231) (lf 30115938356) (lf 73231) (lf 73231)) (node (lf 8468586027) (lf 33317480488) (lf 8468586027) (lf 8468586027)) (node (lf 27030030985) (lf 6697693350490120) (lf 27030030985) (lf 27030030985)) (node (lf 15195757105) (lf 7331016616210474) (lf 15195757105) (lf 15195757105))) (node (node (lf 47001235) (lf 7469551592681488) (lf 47001235) (lf 47001235)) (node (lf 5480322201191206928) (lf 7262022797924398) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 15192072781) (lf 12253578945550) (lf 15192072781) (lf 15192072781)) (node (lf 198925) (lf 15968447265852) (lf 198925) (lf 198925))) (node (node (lf 10069198377856014) (lf 33323806736) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8668024526163094) (lf 17069842143290) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 25473609) (lf 7331425980283924) (lf 25473609) (lf 25473609)) (lf 220481))) (node (node (node (lf 52240007) (lf 17068640497680) (lf 52240007) (lf 52240007)) (node (lf 14105727497) (lf 6767377853209630) (lf 14105727497) (lf 14105727497)) (node (lf 25954181793) (lf 10188751906824) (lf 25954181793) (lf 25954181793)) (node (lf 119401) (lf 13491047004196) (lf 119401) (lf 119401))) (node (node (lf 23529856647) (lf 30107549754) (lf 23529856647) (lf 23529856647)) (node (lf 14910508559) (lf 14045636759592) (lf 14910508559) (lf 14910508559)) (node (lf 8177095005538440) (lf 13487299397640) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32409232049) (lf 6486180168229936) (lf 32409232049) (lf 32409232049))) (node (node (lf 14433815) (lf 14175560028176) (lf 14433815) (lf 14433815)) (node (lf 16518490708112) (lf 27400369204) (lf 16518490708112) (lf 16518490708112)) (node (lf 32401366673) (lf 12113702576142) (lf 32401366673) (lf 32401366673)) (node (lf 218393) (lf 8388199738548286) (lf 218393) (lf 218393))) (node (node (lf 30241275545) (lf 14039194292248) (lf 30241275545) (lf 30241275545)) (node (lf 16255314473) (lf 7262025213843520) (lf 16255314473) (lf 16255314473)) (node (lf 8741146621743256) (lf 13079022697510) (lf 8741146621743256) (lf 8741146621743256)) (lf 210255)))) (node (node (node (node (lf 69253) (lf 215393) (lf 69253) (lf 69253)) (node (lf 84517) (lf 8738251655375896) (lf 84517) (lf 84517)) (node (lf 8202774059) (lf 27432884296) (lf 8202774059) (lf 8202774059)) (node (lf 59089056) (lf 24738035768) (lf 59089056) (lf 59089056))) (node (node (lf 13764332424324) (lf 51199006) (lf 13764332424324) (lf 13764332424324)) (node (lf 14642600491) (lf 25811255326) (lf 14642600491) (lf 14642600491)) (node (lf 28642216581) (lf 7329637663262728) (lf 28642216581) (lf 28642216581)) (node (lf 17074703681736) (lf 12116923801638) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 4902734445166467080) (lf 16519569137736) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 32128196263) (lf 24472742956) (lf 32128196263) (lf 32128196263)) (node (lf 106063) (lf 6696319497816076) (lf 106063) (lf 106063)) (node (lf 31773273) (lf 6697698987634738) (lf 31773273) (lf 31773273))) (node (node (lf 20574972553) (lf 7050087903559696) (lf 20574972553) (lf 20574972553)) (node (lf 7664323093) (lf 58769460) (lf 7664323093) (lf 7664323093)) (node (lf 11969020535546948) (lf 12253580518420) (lf 11969020535546948) (lf 11969020535546948)) (lf 197931))) (node (node (node (lf 3412485) (lf 201071) (lf 3412485) (lf 3412485)) (node (lf 5299825134215644166) (lf 26883428376) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471211567) (lf 30118297676) (lf 8471211567) (lf 8471211567)) (node (lf 30929945762) (lf 7329778860313636) (lf 30929945762) (lf 30929945762))) (node (node (lf 9434640309031940) (lf 13767291998254) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 14645746189) (lf 23367539752) (lf 14645746189) (lf 14645746189)) (node (lf 9816541705) (lf 7330049980126216) (lf 9816541705) (lf 9816541705)) (node (lf 32409243311) (lf 7331428396203046) (lf 32409243311) (lf 32409243311))) (node (node (lf 28093784717) (lf 55674452) (lf 28093784717) (lf 28093784717)) (node (lf 15179471401) (lf 6767929756511278) (lf 15179471401) (lf 15179471401)) (node (lf 13040393805) (lf 13075507345420) (lf 13040393805) (lf 13040393805)) (node (lf 197891) (lf 13081412925496) (lf 197891) (lf 197891))) (node (node (lf 7612490269928584) (lf 8739762410133520) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 25684176535) (lf 14044563013690) (lf 25684176535) (lf 25684176535)) (node (lf 111303) (lf 6486176410133524) (lf 111303) (lf 111303)) (lf 201017))) (node (node (node (lf 51718789) (lf 201089) (lf 51718789) (lf 51718789)) (node (lf 14105727527) (lf 11978407432222) (lf 14105727527) (lf 14105727527)) (node (lf 8740698681) (lf 32271032416) (lf 8740698681) (lf 8740698681)) (node (lf 27577895) (lf 6486178557617188) (lf 27577895) (lf 27577895))) (node (node (lf 10615537167) (lf 99892) (lf 10615537167) (lf 10615537167)) (node (lf 14911036967) (lf 17066889341992) (lf 14911036967) (lf 14911036967)) (node (lf 29180138181) (lf 13074970474504) (lf 29180138181) (lf 29180138181)) (node (lf 29679185) (lf 14316489177130) (lf 29679185) (lf 29679185))) (node (node (lf 11422411283) (lf 20438855696) (lf 11422411283) (lf 11422411283)) (node (lf 25950510737) (lf 8458428896812078) (lf 25950510737) (lf 25950510737)) (node (lf 13040390673) (lf 5992632319232014) (lf 13040390673) (lf 13040390673)) (node (lf 197903) (lf 15969252575292) (lf 197903) (lf 197903))) (node (node (lf 25677344399) (lf 6766277536267288) (lf 25677344399) (lf 25677344399)) (node (lf 8739122741) (lf 17070915889210) (lf 8739122741) (lf 8739122741)) (node (lf 23368217) (lf 12254120535076) (lf 23368217) (lf 23368217)) (lf 202053))) (node (node (node (lf 70153) (lf 21917362200) (lf 70153) (lf 70153)) (node (lf 7931188747) (lf 21221632030) (lf 7931188747) (lf 7931188747)) (node (lf 25953923232) (lf 11428943645704) (lf 25953923232) (lf 25953923232)) (node (lf 16267907625) (lf 16377276037156) (lf 16267907625) (lf 16267907625))) (node (node (lf 7258857692533894) (lf 83514) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25682075307) (lf 16519547359272) (lf 25682075307) (lf 25682075307)) (node (lf 20748875) (lf 15961200578568) (lf 20748875) (lf 20748875)) (node (lf 16593398636720) (lf 6697698719199280) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 48050839) (lf 8456088408053776) (lf 48050839) (lf 48050839)) (node (lf 5516420680164066322) (lf 14182002491444) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32405562061) (lf 12663458394126) (lf 32405562061) (lf 32405562061)) (node (lf 215327) (lf 14319986188356) (lf 215327) (lf 215327))) (node (node (lf 50676377) (lf 39866392) (lf 50676377) (lf 50676377)) (node (lf 16257413657) (lf 27430787136) (lf 16257413657) (lf 16257413657)) (node (lf 42571) (lf 13079559568426) (lf 42571) (lf 42571)) (lf 221519)))) (node (node (node (node (lf 99973) (lf 221537) (lf 99973) (lf 99973)) (node (lf 5263726381306497570) (lf 39875608) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8202775085) (lf 8740319682144328) (lf 8202775085) (lf 8202775085)) (node (lf 58981) (lf 31180509244) (lf 58981) (lf 58981))) (node (node (lf 3938827) (lf 30107549736) (lf 3938827) (lf 3938827)) (node (lf 8199099917) (lf 7895339352758302) (lf 8199099917) (lf 8199099917)) (node (lf 8036632260609156) (lf 5992768952880136) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 14657821229) (lf 12254362756134) (lf 14657821229) (lf 14657821229))) (node (node (lf 19499129481) (lf 14183643782220) (lf 19499129481) (lf 19499129481)) (node (lf 8386960926004366) (lf 27425544236) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020121941324106766) (lf 11288812996620) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65400505) (lf 13080607619122) (lf 65400505) (lf 65400505))) (node (node (lf 24870465161) (lf 8457462797598736) (lf 24870465161) (lf 24870465161)) (node (lf 7664854567) (lf 13218583966774) (lf 7664854567) (lf 7664854567)) (node (lf 56994453) (lf 15964432289812) (lf 56994453) (lf 56994453)) (lf 207147))) (node (node (node (lf 18094597) (lf 209263) (lf 18094597) (lf 18094597)) (node (lf 31052357287) (lf 27420301336) (lf 31052357287) (lf 31052357287)) (node (lf 11193036841708590) (lf 8740320487450702) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 27576869) (lf 6204153822991396) (lf 27576869) (lf 27576869))) (node (node (lf 53811851) (lf 16516071088174) (lf 53811851) (lf 53811851)) (node (lf 23801973389) (lf 14591904996392) (lf 23801973389) (lf 23801973389)) (node (lf 14112033289) (lf 12112897269768) (lf 14112033289) (lf 14112033289)) (node (lf 32275025070) (lf 8389845784776742) (lf 32275025070) (lf 32275025070))) (node (node (lf 28097979017) (lf 17074693664880) (lf 28097979017) (lf 28097979017)) (node (lf 8737018385) (lf 17065815602222) (lf 8737018385) (lf 8737018385)) (node (lf 15187877449) (lf 18818824204) (lf 15187877449) (lf 15187877449)) (node (lf 206083) (lf 24724404280) (lf 206083) (lf 206083))) (node (node (lf 82068) (lf 8739899849088016) (lf 82068) (lf 82068)) (node (lf 25683650215) (lf 16518473613370) (lf 25683650215) (lf 25683650215)) (node (lf 102039) (lf 12664263700500) (lf 102039) (lf 102039)) (lf 208189))) (node (node (node (lf 10228231) (lf 13424763366416) (lf 10228231) (lf 10228231)) (node (lf 7663276581) (lf 14039999598622) (lf 7663276581) (lf 7663276581)) (node (lf 17071673) (lf 9638996088840) (lf 17071673) (lf 17071673)) (node (lf 61198023) (lf 8386134664569892) (lf 61198023) (lf 61198023))) (node (node (lf 21378702983) (lf 14044993460278) (lf 21378702983) (lf 21378702983)) (node (lf 8468059687) (lf 29736) (lf 8468059687) (lf 8468059687)) (node (lf 29178038921) (lf 18281953288) (lf 29178038921) (lf 29178038921)) (node (lf 15195230801) (lf 6909216464862250) (lf 15195230801) (lf 15195230801))) (node (node (lf 55913107) (lf 21244165136) (lf 55913107) (lf 55913107)) (node (lf 32397157037) (lf 30110433326) (lf 32397157037) (lf 32397157037)) (node (lf 28105874121) (lf 11426507803662) (lf 28105874121) (lf 28105874121)) (node (lf 213265) (lf 27945639996) (lf 213265) (lf 213265))) (node (node (lf 13078217174158) (lf 8736602387921944) (lf 13078217174158) (lf 13078217174158)) (node (lf 8739122713) (lf 62971962) (lf 8739122713) (lf 8739122713)) (node (lf 65385173) (lf 13491071125540) (lf 65385173) (lf 65385173)) (lf 213321))) (node (node (node (lf 9808650761) (lf 42807320) (lf 9808650761) (lf 9808650761)) (node (lf 5372024290913567754) (lf 41445406) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 101059) (lf 21510518792) (lf 101059) (lf 101059)) (node (lf 6489413298764681256) (lf 7331840444631076) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 74257) (lf 14594751899712) (lf 74257) (lf 74257)) (node (lf 23802498703) (lf 16520352668712) (lf 23802498703) (lf 23802498703)) (node (lf 14651005453) (lf 9776971914252) (lf 14651005453) (lf 14651005453)) (node (lf 127717) (lf 13492657616944) (lf 127717) (lf 127717))) (node (node (lf 48053911) (lf 6767375974161424) (lf 48053911) (lf 48053911)) (node (lf 47802018) (lf 15420031537204) (lf 47802018) (lf 47802018)) (node (lf 30253879953) (lf 13075775780878) (lf 30253879953) (lf 30253879953)) (lf 198949)) (node (node (lf 59081377) (lf 11977605274648) (lf 59081377) (lf 59081377)) (node (lf 25952611993) (lf 8739906291539008) (lf 25952611993) (lf 25952611993)) (node (lf 25475661) (lf 23664293936) (lf 25475661) (lf 25475661)) (lf 212309)))) (node (node (node (node (lf 99975) (lf 207209) (lf 99975) (lf 99975)) (node (lf 23128786052) (lf 7472301445513240) (lf 23128786052) (lf 23128786052)) (node (lf 21723960600620) (lf 32264740936) (lf 21723960600620) (lf 21723960600620)) (node (lf 58987) (lf 15968461967422) (lf 58987) (lf 58987))) (node (node (lf 44898955) (lf 99880) (lf 44898955) (lf 44898955)) (node (lf 6588484109) (lf 28495620126) (lf 6588484109) (lf 6588484109)) (node (lf 54366919) (lf 6696456399899656) (lf 54366919) (lf 54366919)) (node (lf 6561189211801688108) (lf 8175441015762982) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 21647138441) (lf 17069861826636) (lf 21647138441) (lf 21647138441)) (node (lf 6589012497) (lf 30109909036) (lf 6589012497) (lf 6589012497)) (node (lf 32132402831) (lf 6696731814679564) (lf 32132402831) (lf 32132402831)) (node (lf 65385145) (lf 6909217538604082) (lf 65385145) (lf 65385145))) (node (node (lf 29173822101) (lf 7472850127589392) (lf 29173822101) (lf 29173822101)) (node (lf 5588619561984091174) (lf 27428165686) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 48729) (lf 11289874155540) (lf 48729) (lf 48729)) (lf 201009))) (node (node (node (lf 37032581) (lf 213369) (lf 37032581) (lf 37032581)) (node (lf 15829951136902) (lf 8458838260885528) (lf 15829951136902) (lf 15829951136902)) (node (lf 25954180767) (lf 32266313806) (lf 25954180767) (lf 25954180767)) (node (lf 119525) (lf 7330053738222628) (lf 119525) (lf 119525))) (node (node (lf 45423237) (lf 24470383668) (lf 45423237) (lf 45423237)) (node (lf 23264315532) (lf 26862446632) (lf 23264315532) (lf 23264315532)) (node (lf 5912387943877872648) (lf 12250336224264) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 123505) (lf 12117473255466) (lf 123505) (lf 123505))) (node (node (lf 7330465535301768) (lf 6132545443344400) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 5478632320136138768) (lf 7472854154121262) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 15187877393) (lf 8386956077071372) (lf 15187877393) (lf 15187877393)) (node (lf 200969) (lf 14318375575608) (lf 200969) (lf 200969))) (node (node (lf 81439) (lf 8741136799678480) (lf 81439) (lf 81439)) (node (lf 33201942183) (lf 16519547359290) (lf 33201942183) (lf 33201942183)) (node (lf 25473621) (lf 13488899520532) (lf 25473621) (lf 25473621)) (lf 209815))) (node (node (node (lf 43848327) (lf 14044983498768) (lf 43848327) (lf 43848327)) (node (lf 14107824677) (lf 23126890526) (lf 14107824677) (lf 14107824677)) (node (lf 17068593) (lf 9639008671752) (lf 17068593) (lf 17068593)) (node (lf 62770855) (lf 8175440747327524) (lf 62770855) (lf 62770855))) (node (node (lf 27829019279) (lf 47793718) (lf 27829019279) (lf 27829019279)) (node (lf 14914706987) (lf 14594320924712) (lf 14914706987) (lf 14914706987)) (node (lf 31327621769) (lf 8175849306094600) (lf 31327621769) (lf 31327621769)) (node (lf 29676081) (lf 14316496527402) (lf 29676081) (lf 29676081))) (node (node (lf 14588969297028) (lf 19342577680) (lf 14588969297028) (lf 14588969297028)) (node (lf 16518490709164) (lf 24442858548) (lf 16518490709164) (lf 16518490709164)) (node (lf 30253883081) (lf 7330050785432590) (lf 30253883081) (lf 30253883081)) (node (lf 211225) (lf 31972710460) (lf 211225) (lf 211225))) (node (node (lf 50676383) (lf 12527360036888) (lf 50676383) (lf 50676383)) (node (lf 8739121705) (lf 7472856570040384) (lf 8739121705) (lf 8739121705)) (node (lf 59093657) (lf 12116950016038) (lf 59093657) (lf 59093657)) (lf 211277))) (node (node (node (lf 4758337232222555140) (lf 12528863702046) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 23399061154) (lf 13215362741278) (lf 23399061154) (lf 23399061154)) (node (lf 5840188786643076100) (lf 15964429144072) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 32407669449) (lf 15964958674980) (lf 32407669449) (lf 32407669449))) (node (node (lf 6581132809) (lf 16518897262656) (lf 6581132809) (lf 6581132809)) (node (lf 32124526223) (lf 16522768597032) (lf 32124526223) (lf 32124526223)) (node (lf 5984586550283113484) (lf 11703822603276) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 126583) (lf 16378886649904) (lf 126583) (lf 126583))) (node (node (lf 7656974857) (lf 8456225847008272) (lf 7656974857) (lf 7656974857)) (node (lf 8202250803) (lf 15420568410164) (lf 8202250803) (lf 8202250803)) (node (lf 7895689420968080) (lf 19087259662) (lf 7895689420968080) (lf 7895689420968080)) (lf 208165)) (node (node (lf 18979) (lf 13214557431832) (lf 18979) (lf 18979)) (node (lf 25818393752) (lf 28504533056) (lf 25818393752) (lf 25818393752)) (node (lf 48671) (lf 15966582919216) (lf 48671) (lf 48671)) (lf 213335))))) (node (node (node (node (node (lf 5639) (lf 207763) (lf 5639) (lf 5639)) (node (lf 85667) (lf 39872536) (lf 85667) (lf 85667)) (node (lf 33336423064) (lf 7262026287585352) (lf 33336423064) (lf 33336423064)) (node (lf 59093200) (lf 15966851354674) (lf 59093200) (lf 59093200))) (node (node (lf 10464723799172) (lf 16518888349726) (lf 10464723799172) (lf 10464723799172)) (node (lf 6588487205) (lf 7894514719031326) (lf 6588487205) (lf 6588487205)) (node (lf 27567426181) (lf 11288263542792) (lf 27567426181) (lf 27567426181)) (node (lf 16524007557320) (lf 8174478943081510) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 10884489741) (lf 14183106911304) (lf 10884489741) (lf 10884489741)) (node (lf 32128196267) (lf 65073192) (lf 32128196267) (lf 32128196267)) (node (lf 54631052) (lf 6203738284902412) (lf 54631052) (lf 54631052)) (node (lf 33350864054) (lf 8389847126954032) (lf 33350864054) (lf 33350864054))) (node (node (lf 9857679021583368) (lf 24465402896) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 7126927893) (lf 55617588) (lf 7126927893) (lf 7126927893)) (node (lf 43603) (lf 11291507836948) (lf 43603) (lf 43603)) (lf 207143))) (node (node (node (lf 99987) (lf 207213) (lf 99987) (lf 99987)) (node (lf 7394316839) (lf 7895063669542936) (lf 7394316839) (lf 7394316839)) (node (lf 8740695599) (lf 28507678796) (lf 8740695599) (lf 8740695599)) (node (lf 118467) (lf 6485353923890212) (lf 118467) (lf 118467))) (node (node (lf 9434636550935556) (lf 23396643886) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8199096845) (lf 23099103272) (lf 8199096845) (lf 8199096845)) (node (lf 8106588688450694) (lf 11700580406280) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12885191691901998) (lf 15965226039334) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 23794621065) (lf 16521179750484) (lf 23794621065) (lf 23794621065)) (node (lf 15179472401) (lf 15416541866030) (lf 15179472401) (lf 15179472401)) (node (lf 31998184590) (lf 12113446723596) (lf 31998184590) (lf 31998184590)) (node (lf 31769153) (lf 8177091893829682) (lf 31769153) (lf 31769153))) (node (node (lf 7610840062175368) (lf 7262018771392528) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 24878343831) (lf 32260022326) (lf 24878343831) (lf 24878343831)) (node (lf 36375) (lf 6274932737073172) (lf 36375) (lf 36375)) (lf 210231))) (node (node (node (lf 43326085) (lf 201607) (lf 43326085) (lf 43326085)) (node (lf 14103629349) (lf 8742237385056280) (lf 14103629349) (lf 14103629349)) (node (lf 13219822918814) (lf 32267886676) (lf 13219822918814) (lf 13219822918814)) (node (lf 60132005) (lf 7330466055086116) (lf 60132005) (lf 60132005))) (node (node (lf 6316368399) (lf 32255041588) (lf 6316368399) (lf 6316368399)) (node (lf 14911036971) (lf 26664) (lf 14911036971) (lf 14911036971)) (node (lf 31327621831) (lf 7331012052807688) (lf 31327621831) (lf 31327621831)) (node (lf 29679209) (lf 12667229073450) (lf 29679209) (lf 29679209))) (node (node (lf 23930153107) (lf 7891764060893200) (lf 23930153107) (lf 23930153107)) (node (lf 25950510765) (lf 7895341500241966) (lf 25950510765) (lf 25950510765)) (node (lf 13040392721) (lf 21512091662) (lf 13040392721) (lf 13040392721)) (node (lf 199949) (lf 25529711676) (lf 199949) (lf 199949))) (node (node (lf 5155429569463331854) (lf 10878088920088) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8668436978551958) (lf 53516346) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 31769177) (lf 11429486808100) (lf 31769177) (lf 31769177)) (lf 222127))) (node (node (node (lf 43855495) (lf 42803216) (lf 43855495) (lf 43855495)) (node (lf 14107824649) (lf 8737702704864286) (lf 14107824649) (lf 14107824649)) (node (lf 25952608929) (lf 6695219449309192) (lf 25952608929) (lf 25952608929)) (node (lf 16270021193) (lf 14315683870756) (lf 16270021193) (lf 16270021193))) (node (node (lf 27824823943) (lf 30115938362) (lf 27824823943) (lf 27824823943)) (node (lf 14914706959) (lf 14183076237352) (lf 14914706959) (lf 14914706959)) (node (lf 8177644761352328) (lf 8177086256685064) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407659185) (lf 12255704933424) (lf 32407659185) (lf 32407659185))) (node (node (lf 40185491) (lf 14587878461456) (lf 40185491) (lf 40185491)) (node (lf 7933291059) (lf 30089966644) (lf 7933291059) (lf 7933291059)) (node (lf 30253882057) (lf 7330463102296078) (lf 30253882057) (lf 30253882057)) (node (lf 220441) (lf 15968448335934) (lf 220441) (lf 220441))) (node (node (lf 30241275537) (lf 14588952203288) (lf 30241275537) (lf 30241275537)) (node (lf 16255314457) (lf 7895343916161088) (lf 16255314457) (lf 16255314457)) (node (lf 48733) (lf 12117486886954) (lf 48733) (lf 48733)) (lf 213327)))) (node (node (node (node (lf 71301) (lf 217441) (lf 71301) (lf 71301)) (node (lf 7125357093) (lf 24467500056) (lf 7125357093) (lf 7125357093)) (node (lf 8471209515) (lf 7895482428857416) (lf 8471209515) (lf 8471209515)) (node (lf 30255718560) (lf 25543343164) (lf 30255718560) (lf 30255718560))) (node (node (lf 13764334260870) (lf 42756136) (lf 13764334260870) (lf 13764334260870)) (node (lf 8199099941) (lf 8458014432464926) (lf 8199099941) (lf 8199099941)) (node (lf 8036632798268098) (lf 8174062599686152) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29153899) (lf 7330466323521574) (lf 29153899) (lf 29153899))) (node (node (lf 9575653213215756) (lf 17069324955720) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32123997839) (lf 45118508) (lf 32123997839) (lf 32123997839)) (node (lf 10892383759) (lf 6907425731921932) (lf 10892383759) (lf 10892383759)) (node (lf 31773241) (lf 7331017689952306) (lf 31773241) (lf 31773241))) (node (node (lf 24870465173) (lf 7190825392963600) (lf 24870465173) (lf 24870465173)) (node (lf 8201194005) (lf 17074673999924) (lf 8201194005) (lf 8201194005)) (node (lf 6128138514200037396) (lf 12665897381908) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 199979))) (node (node (node (lf 9703941) (lf 203119) (lf 9703941) (lf 9703941)) (node (lf 5299825683971458054) (lf 7895338547451928) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471211551) (lf 8742244364378188) (lf 8471211551) (lf 8471211551)) (node (lf 117349) (lf 8174203796737060) (lf 117349) (lf 117349))) (node (node (lf 9434640309819908) (lf 14042169907246) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 23801976485) (lf 23369112616) (lf 23801976485) (lf 23801976485)) (node (lf 14112034313) (lf 8174474916549640) (lf 14112034313) (lf 14112034313)) (node (lf 32409231023) (lf 8175853332626470) (lf 32409231023) (lf 32409231023))) (node (node (lf 28097979021) (lf 16522790363232) (lf 28097979021) (lf 28097979021)) (node (lf 8737020433) (lf 24473267246) (lf 8737020433) (lf 8737020433)) (node (lf 15187877453) (lf 13487825778700) (lf 15187877453) (lf 15187877453)) (node (lf 199555) (lf 13493731358776) (lf 199555) (lf 199555))) (node (node (lf 15482395) (lf 27418204176) (lf 15482395) (lf 15482395)) (node (lf 33201943223) (lf 14182002491450) (lf 33201943223) (lf 33201943223)) (node (lf 126681) (lf 12251946837012) (lf 126681) (lf 126681)) (lf 205113))) (node (node (node (lf 51726981) (lf 11979104214032) (lf 51726981) (lf 51726981)) (node (lf 7661178377) (lf 21220053022) (lf 7661178377) (lf 7661178377)) (node (lf 8740698673) (lf 33344778336) (lf 8740698673) (lf 8740698673)) (node (lf 29150759) (lf 12254094320676) (lf 29150759) (lf 29150759))) (node (node (lf 4866635141830415366) (lf 13218609922102) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468585999) (lf 47737896) (lf 8468585999) (lf 8468585999)) (node (lf 31327621829) (lf 13487288907784) (lf 31327621829) (lf 31327621829)) (node (lf 29679153) (lf 15965762910250) (lf 29679153) (lf 29679153))) (node (node (lf 11415071237) (lf 6766276462525456) (lf 11415071237) (lf 11415071237)) (node (lf 32397157039) (lf 27694505006) (lf 32397157039) (lf 32397157039)) (node (lf 15187874321) (lf 11289068849166) (lf 15187874321) (lf 15187874321)) (node (lf 200975) (lf 26335021116) (lf 200975) (lf 200975))) (node (node (lf 21516594318) (lf 7047752515075096) (lf 21516594318) (lf 21516594318)) (node (lf 7664855593) (lf 55617594) (lf 7664855593) (lf 7664855593)) (node (lf 31765017) (lf 12666437398564) (lf 31765017) (lf 31765017)) (lf 206149))) (node (node (node (lf 5507387911) (lf 13426107645976) (lf 5507387911) (lf 5507387911)) (node (lf 5370334616419582986) (lf 14039999604766) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25953919136) (lf 12116138418184) (lf 25953919136) (lf 25953919136)) (node (lf 6489413298765219880) (lf 7331428127767588) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 7259957204161670) (lf 99898) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 23802500751) (lf 52465704) (lf 23802500751) (lf 23802500751)) (node (lf 105037) (lf 8389841758244872) (lf 105037) (lf 105037)) (node (lf 32408969392) (lf 7331017421516848) (lf 32408969392) (lf 32408969392))) (node (node (lf 41758355) (lf 8737563386861584) (lf 41758355) (lf 41758355)) (node (lf 5516420955041973266) (lf 17068231524404) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 30253882001) (lf 6697694155796494) (lf 30253882001) (lf 30253882001)) (node (lf 217375) (lf 15970864255056) (lf 217375) (lf 217375))) (node (node (lf 59064985) (lf 7470927055968280) (lf 59064985) (lf 59064985)) (node (lf 16255308313) (lf 7473268886903872) (lf 16255308313) (lf 16255308313)) (node (lf 38427) (lf 22859012138) (lf 38427) (lf 38427)) (lf 201041)))) (node (node (node (node (lf 71303) (lf 199017) (lf 71303) (lf 71303)) (node (lf 5263725831013024772) (lf 7050088977301528) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740170285) (lf 28506630216) (lf 8740170285) (lf 8740170285)) (node (lf 54887) (lf 41998396) (lf 54887) (lf 54887))) (node (node (lf 11278859) (lf 32255041576) (lf 11278859) (lf 11278859)) (node (lf 14645746219) (lf 8739764289181726) (lf 14645746219) (lf 14645746219)) (node (lf 8036632797480068) (lf 6203875186985992) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 15195216429) (lf 6697285060158502) (lf 15195216429) (lf 15195216429))) (node (node (lf 21647138445) (lf 14595960645708) (lf 21647138445) (lf 21647138445)) (node (lf 8386960926002318) (lf 27693980716) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020685853485732878) (lf 11426239368204) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33485083321) (lf 14317562918962) (lf 33485083321) (lf 33485083321))) (node (node (lf 21649238665) (lf 25807585296) (lf 21649238665) (lf 21649238665)) (node (lf 8470687271) (lf 47739958) (lf 8470687271) (lf 8470687271)) (node (lf 55937685) (lf 5992633124538388) (lf 55937685) (lf 55937685)) (lf 208171))) (node (node (node (lf 9710085) (lf 218023) (lf 9710085) (lf 9710085)) (node (lf 12530342511750) (lf 8458425944022040) (lf 12530342511750) (lf 12530342511750)) (node (lf 11193036840655902) (lf 28508203086) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 28625477) (lf 6485628801799204) (lf 28625477) (lf 28625477))) (node (node (lf 38083205) (lf 16518892544046) (lf 38083205) (lf 38083205)) (node (lf 12117892221068) (lf 15416541862952) (lf 12117892221068) (lf 12117892221068)) (node (lf 14114132489) (lf 7330462296989704) (lf 14114132489) (lf 14114132489)) (node (lf 16524812852398) (lf 6486041923969066) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 28097987217) (lf 63014512) (lf 28097987217) (lf 28097987217)) (node (lf 15183667753) (lf 45642798) (lf 15183667753) (lf 15183667753)) (node (lf 10892382737) (lf 16374054811660) (lf 10892382737) (lf 10892382737)) (node (lf 209815) (lf 16379960391736) (lf 209815) (lf 209815))) (node (node (lf 82060) (lf 27686640656) (lf 82060) (lf 82060)) (node (lf 25683650199) (lf 17068231524410) (lf 25683650199) (lf 25683650199)) (node (lf 126615) (lf 6697694961102868) (lf 126615) (lf 126615)) (lf 201023))) (node (node (node (lf 10231303) (lf 21915268112) (lf 10231303) (lf 10231303)) (node (lf 6587435529) (lf 16513910198302) (lf 6587435529) (lf 6587435529)) (node (lf 17071665) (lf 6694669693491208) (lf 17071665) (lf 17071665)) (node (lf 61197991) (lf 12666411184164) (lf 61197991) (lf 61197991))) (node (node (lf 27821153927) (lf 15419383005238) (lf 27821153927) (lf 27821153927)) (node (lf 6319525391) (lf 13769684058152) (lf 6319525391) (lf 6319525391)) (node (lf 31325522569) (lf 16373517940744) (lf 31325522569) (lf 31325522569)) (node (lf 29678161) (lf 8175853869497386) (lf 29678161) (lf 29678161))) (node (node (lf 40184453) (lf 11976528384016) (lf 40184453) (lf 40184453)) (node (lf 32392960657) (lf 8742240337846318) (lf 32392960657) (lf 32392960657)) (node (lf 30253883085) (lf 6485625849009166) (lf 30253883085) (lf 30253883085)) (node (lf 215313) (lf 16383181627452) (lf 215313) (lf 215313))) (node (node (lf 25543126158) (lf 21246262296) (lf 25543126158) (lf 25543126158)) (node (lf 7664849433) (lf 65073210) (lf 7664849433) (lf 7664849433)) (node (lf 56994457) (lf 14315704852516) (lf 56994457) (lf 56994457)) (lf 214345))) (node (node (node (lf 9808654857) (lf 51195928) (lf 9808654857) (lf 9808654857)) (node (lf 5372024291182003210) (lf 12528166399006) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 102083) (lf 13078211099656) (lf 102083) (lf 102083)) (node (lf 33483510503) (lf 8177090014781476) (lf 33483510503) (lf 33483510503))) (node (node (lf 2285640201) (lf 15418975371328) (lf 2285640201) (lf 2285640201)) (node (lf 32124526247) (lf 54041640) (lf 32124526247) (lf 32124526247)) (node (lf 14649952781) (lf 7328126371634188) (lf 14649952781) (lf 14649952781)) (node (lf 127701) (lf 14317294483504) (lf 127701) (lf 127701))) (node (node (lf 48049799) (lf 7048850952969232) (lf 48049799) (lf 48049799)) (node (lf 24474633362) (lf 16519547359284) (lf 24474633362) (lf 24474633362)) (node (lf 32401363601) (lf 13488094214158) (lf 32401363601) (lf 32401363601)) (lf 199973)) (node (node (lf 25946305169) (lf 7048852026711064) (lf 25946305169) (lf 25946305169)) (node (lf 33470902967) (lf 27699223616) (lf 33470902967) (lf 33470902967)) (node (lf 24422989) (lf 13080364874800) (lf 24422989) (lf 24422989)) (lf 217429)))) (node (node (node (node (lf 75403) (lf 209257) (lf 75403) (lf 75403)) (node (lf 30646815394) (lf 7894513913724952) (lf 30646815394) (lf 30646815394)) (node (lf 97855) (lf 33338486856) (lf 97855) (lf 97855)) (node (lf 58947) (lf 25543366718) (lf 58947) (lf 58947))) (node (node (lf 44899979) (lf 13767023562796) (lf 44899979) (lf 44899979)) (node (lf 14642600485) (lf 30106239006) (lf 14642600485) (lf 14642600485)) (node (lf 60658375) (lf 7329775102217224) (lf 60658375) (lf 60658375)) (node (lf 122479) (lf 12666692202534) (lf 122479) (lf 122479))) (node (node (lf 23794622089) (lf 53577292) (lf 23794622089) (lf 23794622089)) (node (lf 8737021481) (lf 32257400876) (lf 8737021481) (lf 8737021481)) (node (lf 31998451398) (lf 7330050516997132) (lf 31998451398) (lf 31998451398)) (node (lf 33481405113) (lf 7331430006815794) (lf 33481405113) (lf 33481405113))) (node (node (lf 24872563337) (lf 7895062595801104) (lf 24872563337) (lf 24872563337)) (node (lf 5588619561984091158) (lf 27696602166) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45639) (lf 6696320571557908) (lf 45639) (lf 45639)) (lf 203057))) (node (node (node (lf 39129733) (lf 214393) (lf 39129733) (lf 39129733)) (node (lf 8104935922943110) (lf 8740313239693336) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25683648159) (lf 33340059726) (lf 25683648159) (lf 25683648159)) (node (lf 61196997) (lf 8174478674646052) (lf 61196997) (lf 61196997))) (node (node (lf 53811845) (lf 26222821428) (lf 53811845) (lf 53811845)) (node (lf 23667755148) (lf 27400366120) (lf 23667755148) (lf 23667755148)) (node (lf 5912387943877871624) (lf 6697281033626632) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 15195757161) (lf 12254899627050) (lf 15195757161) (lf 15195757161))) (node (node (lf 13380115) (lf 10464703033360) (lf 13380115) (lf 13380115)) (node (lf 5480322201191733288) (lf 8458016579948590) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 13040392777) (lf 14312469995532) (lf 13040392777) (lf 13040392777)) (node (lf 201993) (lf 15967643029560) (lf 201993) (lf 201993))) (node (node (lf 10069194215795726) (lf 30102568976) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 6697699689188502) (lf 17069305270330) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 23374409) (lf 14313536387092) (lf 23374409) (lf 23374409)) (lf 211265))) (node (node (node (lf 52236935) (lf 14178127485968) (lf 52236935) (lf 52236935)) (node (lf 14103628297) (lf 11978409008158) (lf 14103628297) (lf 14103628297)) (node (lf 11263474171670576) (lf 6483700898339848) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 64868007) (lf 12666423767076) (lf 64868007) (lf 64868007))) (node (node (lf 23529856651) (lf 51211318) (lf 23529856651) (lf 23529856651)) (node (lf 14910510607) (lf 16518473613352) (lf 14910510607) (lf 14910510607)) (node (lf 31329718921) (lf 8386955540200456) (lf 31329718921) (lf 31329718921)) (node (lf 29663793) (lf 15965763981354) (lf 29663793) (lf 29663793))) (node (node (lf 77335) (lf 13213483683856) (lf 77335) (lf 77335)) (node (lf 16516476655760) (lf 16517131430964) (lf 16516476655760) (lf 16516476655760)) (node (lf 32401366729) (lf 8174475721856014) (lf 32401366729) (lf 32401366729)) (node (lf 213273) (lf 7331843934292030) (lf 213273) (lf 213273))) (node (node (lf 59064991) (lf 20416319512) (lf 59064991) (lf 59064991)) (node (lf 8739121689) (lf 7895069038252096) (lf 8739121689) (lf 8739121689)) (node (lf 65385161) (lf 12254388970534) (lf 65385161) (lf 65385161)) (lf 212301))) (node (node (node (lf 4758337233296296964) (lf 13424767036446) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 11980319310986) (lf 41448478) (lf 11980319310986) (lf 11980319310986)) (node (lf 5840189336398889988) (lf 5851894024521736) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 33481411273) (lf 8389845516341284) (lf 33481411273) (lf 33481411273))) (node (node (lf 10876100105) (lf 17068653080640) (lf 10876100105) (lf 10876100105)) (node (lf 25681548967) (lf 17072526508072) (lf 25681548967) (lf 25681548967)) (node (lf 5984586550283110412) (lf 21511567372) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 31780407) (lf 7331429738380336) (lf 31780407) (lf 31780407))) (node (node (lf 9855475836790792) (lf 23391656976) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 7664330277) (lf 17069842143284) (lf 7664330277) (lf 7664330277)) (node (lf 8458639374389392) (lf 16374323247118) (lf 8458639374389392) (lf 8458639374389392)) (lf 197927)) (node (node (lf 20003) (lf 14039194298392) (lf 20003) (lf 20003)) (node (lf 33336423094) (lf 8459668263321664) (lf 33336423094) (lf 33336423094)) (node (lf 115297) (lf 23664318512) (lf 115297) (lf 115297)) (lf 214359))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179876a11c609315898b6142a09267460970348475824ce8a64683fa31c80661d4998e668871210d8ef241c8f667d18839823c3fa12185c6115608b3a2991a17585da64f99b61219fed811c13e811608732a89c581edf823ba4f9f4038f9d811c5de13f5fb37f38ee91bbc4161bb5f43123993d1d4df421d488ce10586f20a183691d4e07a1058e8a64683fa1ba87221d1874a66d993e7ec87526738c6a326848e10b8eea4228efe117845602b858216a98c67ee99591d4c6ea1d4874e10586f238d8c7a0a18df62038bae8118b317ecc4163a2991a01b9fb1820df5a674607f14799a181ed9a281dce8a646855267460733298c5981bc562140606b35fa04d819c9420145f4365b8e8a6469f42120993e1d2841612c99ce32b86e71b98479812c4161b95fd304c9fd17d0df421d286e97bad9d666d8d267ba46f710586f57f4ce8a64685360fe84e68148d262059fd267546f700f86f57fec6e611f5f4365b841664f9f4216085967ef9f397d0d96e7fe908a3ba99a21058e8a64683fa14da04a6748c7210a842e7d0805601d80667b9828667098b63218b2e0ae8df60d89f097fed93e65b9ffa1ba606367499d67bba04f3478d357fecf1a3bf84163a2991a0fe8722813845230b8c9e00380ae67598c681784e67fe9959817ce8a646a05b14d99a11bac4161ba60573bc883341c8f6620c60530fe850e137604f3a2991a0fe87221d2993e12084551b9c0321b9604b1d3828a1bb60472618b7232a8d11810cba62dc603f38d998d80ecc7a34360373a2991a80ccc72674602780999c180bc0d211e602b3308b71809ce8a646870e634a0230269f31807c40e3a2991a6689f421c199821d29ee540dcf3e41c9035806cdba19f60171008efe3c6845a804c00e1394e8f4238e8d803c67e36c99d1802d9d618898c57e4df9213960073c89fc67d4600334999d5396ce5a0055fff168867d7fcc5827fb80ae66d9ff21165ffb04f8612141439b0e681d57fdc3fe1608456116873202b99b618298c57fccc9e18399d57fbc5820ff872e115845232780ae67586126315feb3658cdd7f9d0724125fe34228f4539cce723b35fd318699b563dd8f62035fc30328b7124bc8ea24b5f6b0348b715b2cca2343564b3288d09399ce663d988394c0cd3619f9fda4114e8b6689fd27d585665b29fd27d5856662d99d23229f6a3a2996e102964a7f284466708a1600889ee1bc998220499b618298c609d81f24c0564b7f09fd27d5856662d99d27da9fca6708a1627b96497f7c0c611d5fdb4238f397f0dfd210285827f0993e7f6847600b85057f0c5823a2996e1029fc17f6c5823a2996e1028cba14199d604f85a663156cb322840a5b284457f5ccae67356cb62d99d27da809e6708a1627b96c910fc40a10f5fd3322840a10f8c8a3a2840a15d808e1114e6f39b90517f3d08a3bf5fcb102809e32384457dac40a3228446008809663499a21c29f69397cefe397904234d5fc73998f057f0c5967efd8c67eec13e14158f70cc98f528ec8ee0328a3a32d894d7edc6fa6685fb36349faf0a186f17eacd221385fa719f9fa33bf908a3cd5f9f3cd86817e6cf027e2d08e3c7444310285d67e284423109f797e5c5d613e5f9334899d13a2ce8a7d55f8f20c84de7e08f61112c40a1125f8b00784fd7e1c8ea0278c8e2495f834228f197dfd8b60d898f57dec47600b84fd7ddc2920dc4e974038e957dcd0723e64e8b15a98b667499a2157995a3a29f6f1028c8a1114e8b04b8d22100850a1028022015809e67089ee0568e8a3978f1a13a881a7dac6f26605f571029f5513dc5da13d443b10284397d9c40a0278c8e1105f634129f5f41c8ef17d6cc7201b84357d5cc8a10f4c132e88c117d4c40202b85ae1165f4f3a981e74258ed1078c1e200b81e57d0d91a668871e63455237d39f425488a8229593657d3df4e548934229793357d3df4e6058a626085f4f2a48a7a6035f4b7d29e722289e617d2c8aa22c9e857d1d9a222c998d7d0ca9e2a18a6e61155234d3935629a9331547c0aa3268459346cd1a5299522334951d7cfd06e3ec5f3b64f996e1619959550cbb22ba8c1106ac1aa0e74d1b34694b233394ad346ccd63369541345cd1a3108d15647c49a120991d7cdcbb63054d6f2ab8a41269c60635b498726989862dc49d73838b71272c9d62d689c97ccc8ea2cb8c8624b53a3160818e4e481964e85f2f2f0835933ad0923fa4ce733a8c223395f2b27689f57c9cbb22ae8c0d7c8c93a2aa8a417c7c93a2925f1b2b38c0d7c5d92e65984a265c5f130c39f0f3b490963ae5f0b1fc8bc60d65f073828c593f7cf964238fdd7c0cd2234d5eff3258d263525efb31e8d051cfc6ce1cf5ef70b182a20c256c32149ef12f3cd923619eb12cecb0e2ce8bce2c8541b50696c25cc87a25b7541b510941a1e694095b0c7be1ea96c17bcc2ca0e05eef67599d2362996d7bac40216e88161385ee70a186ed687c3fa10b5917645806601798b1645da1e0169915) (ReplayFast.packedGroup 6 0x3c7908e3ce8e65002c43600286dd3bcc3fa36786863cf8f3641c908a3bc8f4a4158f0610d800a1b78c3a30ccc323514f073088c263514e671b5996e1608e8a646867a1a1848212c8d7a367993e67399d632e8e3630acc7a34247273bc90724128d351b8c05666d84de660881266846d71c986e1108cc2a30883fa3c18f4a11584221b5472730b8726675954e674472734799d11b8c05666d84de660905a32486e21c887321c9993e66385ee6758c966738c7a38d8d0a1a78f711b8cc9201599b616084de6608e8a64683fa1b899d617885ee17e995a64f98c62078c9a02b813267384ee31e8dc63c890723c18452121a03e34246e330c805666d858213799823a2991a0fe8c9e325993e67385d617a995a631881e04c84ee3c88f1e41c908e3d28f6e1b886d6399827e1bf98d26638e3663d505b674954e41699d5553c05666d858213799823a2991a0fe85e217b85fa656993e63195521cc80ae3c89fc6118505b674805666d858213799823a2991a0fe905a4238f1e554995a17785d6631993e02b87321188f0641c905e55355530fe881e1499fa9416d9d2160905a553cd8235150532cb8df5186cd8e351458b3c190724178d45015ce8a6468056656a07e16240570158e8a64685da17f996e120993d162c0563a2991a0fe858a41c8f22553996e120993e18686167e3458b01585823a2991a0fe8f0616285e617c85f664f98c6675848612380ae327998e673846223087223dcce361ff458b80d80563a2991a0fe996e120993e186861667598c67ba8f2e3de905281840573a2991a0fe858a64f85e617f861a185996e65699d6631850e3499eea3c88f2e41c8f7a3bc905280c84de6608e8a6469f461c398d20fe842e015807667099d27bb9f322778d39162c58a66847530fe8ef23c1842e0008451162c58a65684de6608e8a6468706147858a6568e8a6469f4681e8eea631908a1889f92675458b13799823a2991a176860e65b99d63279ff63bf908a4108eea81699d613799823a2991a0fe9f466749eee31c8d1e34e842e277807680944df3a2991a0fe875266384de65b84aa8249fbe5548eea4228efe162993e3dc955a66d98b6656860a7fc98c562dd55a66d8f72162993e8249fbe5548eea42287526638e8a64684de65b84aa7e4a07a802555b3dc8582162993e8249fbe5548eea4228f1a3bf87526638e8a64684de65b84aa0fe872e7fb8456114995a30ba0113dcc7526638e8a64684de65b84aa1628f727cea0925564f733dc9fba6314f73162993e8249fbe1d4998e3a2991a137996e12a8416165a07a656850604e98b622e9fd1162e0927ef95523ba908a3c684163a2991a0fe858a66d876a80086f67fe8506631995a7ba8f71800c58a66da0927ef95523ba908a3c68e8a64683fa17f861a1859f8e6565ffb031846d7efc4de817996d162c75266384de65b88a68248e8a64684aa0fe858a1609fbe65686066749eee31c853e19f9fda10a5fd382487526638e8a64684de65b84aa8005fbf16285821d4998e137996e229a0923a2991a12a850e5548eea3bb908a4238f1a3ce867e7bb861e6319fd2668458b1d4998e3a2991a137996e12a9fbe656858a229850e82495523bb908e3cea00d7efc75266384de65b88a68248e8a64684aa7ef9fba6319ffa04e98b6800c53a07c95527f686797fec4161415fbb1059fb97f6dfda3bb5fbf137996e105859e7ef5f7b1cb8c9e82355531d4998e3a2991a137996e12a9f451b9ce1e33744df668a07613786e513dc13a13d554f17da0023a2991a0fe858217c84e604c98c53dcd9d632e9ff9137c4de1d4998e3a2991a12184ba64fa0166734f273dc90623c94e672258869226cbbe2dc46e78248e6655344df82499b6668a076137995a8228e661d4998e1058e8a646848612e993e6738cae7de44df105a0761d4998e2268e663a2991a0fe8816554848612e993e6738cae7f598c616d81321378f1e4238f6e1b9872221a46e710586e5822df463ba908a3bfa0897dec5d67de608b3998752663841682284f9824c7526638e8a646871a7eb98d1805c4161da8cae17984717ebc4167eb5f93349a0157e3d9d66319eeb34985be04c84e5399ce6664f9f8e03185ea824995a14299a27e487526638e8a64687127d18eea4228f1a105847611b8cba1da9ee97f5c5ea32b9fdd7e4c75266384163a2991a12e9fd611d5f8f399993e824995a6319f8e16d85be66d99d632ea0997e3e092656813214287526638e8a64683fa66887127e39f463ba908a3c69f917d1ce8a64683fa7d15f8f1d4998e3a2991a6688712399993e824995a14283fa12e99ce32ba09a66d889a2059f8d81ec0ae16b83fa828845a3088c2e10aa07a82760a30fe8efe3c0908a4238eea3c7842a309a09d7d1e03210a4e671d4998e3a2991a121850a1d4998e3a2991a0fe99a27d187126748c7210a8e663bc4f5b07580c22dc47e30fe8c6a387842a1f88eee4238f59827c13216b84e5805c5b2327a015826c416)) (q (ReplayFast.packedGroup 6 0x2404b272c38b2510ac3fa10a44370fe843528acbf628a4b232c38b210e3cbfa0e3437f2fe837d0e2cbfa0e24a332fd8a31289cbf62894a2f2fd8a2d10cc3fa10c44270fe8425005d0720054e7f41c8e7d3e5d08e3e54eef4238eed403d08e4114fc341b8fc13acd06e3ac4f1741b8f153fed0823fe500b420907d3ffd0923ff4fbf4248fbd2f8d0962f84f7b3de9069401cf7a40f4fa33de8fa13a8d00e3a84e834038e813d7d0623d74e5b4228e59400d08a4154e9b4228e992f8d0062f84fff4028be12d5d0022d54ffb3ff8b55398cffa2d540173988015844cc9a117c3fe117610f0b283832fe8381842cb92301cbf2301474f0a2874e1bb61070ec82d20e856c32fe96c182acbc682a43c32f083c13bcc7f23bc5eeb1009ee9811c4128115fdf1039fdd840cc8a37d49a732e89a5111c40a111491f23a891d24ac8ea24a447b103847911fc40e11f4477103847511cc40e11c446f103846d248c8ea248492723a8925253c8ee2534507104850513ec41213e4503104850113fc41213f591b3a29919660c4de66046f310586f17b9c4167b95f0b0b69f0983fc3ba4095fd71039fd5110c55e1105f1b2ec9f1983ec05241682ce0d3600b0f9a00983dc1760db60f30ba887e0eb60ef3218c5983ac93e2dc60e701482de0e760e30df8bde28a4feb40590923fa8b1b2c38b19837c07e046a0db00c82b97efc2c620ccb922fc830e7ef88317eac2c27ea60d701e810d834c26604760cf0a88f1d831c36a0db82b60aaa0c5832cca634460c70588051830c93a2dc49972658b717f9c7ae0b18f1d3e6cd3a7f98f993d1c9367ca89763d18fbd25ccf4a25c4fb341b8b4a3ec897980ce03238860bf2ab8a0582ecbfa0b0838182dcec20c360a382896413ebce5258f4f874208fad3b8cee23e188bd82cc87e20243c30b483c2042834d82bd642393963982ace061fc8e410f3c3ce802609b03aa099829cfca3e94b1f2c38b1d828ce4a58f609b81d82223eb90823ab609724d8979824cfca3a94f533908caa2dc47433b68f521d04e6b005900e39a608f0b08305822c0e20c35ef32fe88667bc4f8f25e9f3e3b14eb73e38eb5820c2fe652cec23ab5927677992612399493f2d0963f252db33699910c4c66e19a92d90bfc3122d082fd3b3cece2fd8a2e3e38fd981fc3ca80960773368b9603a893629b8979818ccee375605f3d390117c5dd221339f15816cabe7c74f3341b8f31815ccce25e47831a788d51dfc77e2db8781814c2c23c7603f0ac82da2eb835180dca36078603333a907980bc6b2238602b2c388f62c64f4f4258f4d809cbba3054ff74258ff62d5601f2b9a01b2ec8c0d805c7066e74f8b3e38f893f5d06e3f5601305d8ae2283600f039830d1cfcdfe1e9873d802caf2306600332b8d0d7fec1620db5ff72b28a497fccada3035fef03983017f4cb8a2a68c053b9cf8e3b94f534208f517efd01a3b0d0823b05fbb3808c59674c2c62179fa9670cbf20d78c0640490960b088626704ed36748ed17eacb922fc835e7df83817e4c1762ad8a097e3c3e63055f7f7c383053dcc2c23dc49430ed83a1048c2e62508b71047c11e00681217d1ccca1e58e417cec0e625d4ebf2f98b0e0b08b922fe8ebd7ccc6ce78a5eef0a48369675cbc61fd82d20e7835a04d80b241659d34259011670ced20e0502721d82ea0e84ef32f18ef106ac2e606a41a3068839d3c7cb862c38f1d408d0223e1d0263e158f70f79f35634ce0662dcbbe3408e41556cbb655355530ac8369553c3ea305505b0ab82a60144fab24e89d13dccbfa212835e0e04ebf2c88fea4248ed63af90160df830207f8c053d8c97e3d2cfea3d1d0923ea4f1f2c883063c6cfea4248ebd3bfcfea4248ed53bcc2da0d44ecb064822130ecdea316489f4098ee120dced24258f7d20ccb92301442f01d842d1d4cba62cc46e32418b311b5c7da2e7830d19ec0fa3bf908a39d44e33308cbe2dc44231038cc280b405710380561d98b72330a095015c40e11c87fe380a029002ce8a64686d665ba05a1b5996e10887523b2805666d99a2227867a64f86e216084de6608e8a64683fa3bc98d220c800a20d8f624228f1a138995a18098c607c9f7d002c3fa3098c3a00248331b5996e1d4805666d99a222786e220c8f493bcc7523b28e8a64683fa8204ecb1d4805666d86d665b99a222786e28154e674098ec91d4c4de6608e8a646870666846df22ba019108c6d665b805666d88ae108467b1b5996e3a2991a12084de660805666d87321b885820fe9f463ba908a3bf8f4611480121b444231b886d665b805666d858213799823a2991a0fe86de631842264f861e18099d66568d261388f1e4238f3a3678685108c732120867a3cf907210887511b7c6d665b805666d858213799823a2991a0fe86de64f873212080ae19e9fa211446df39986de6634e671b5996e16084de6608e8a64686fe12a867a7f69f451b7e01e1b886d665b858213799823a2991a3bc99d6181995a04ca052) (ReplayFast.packedGroup 6 0x1239c0d8cfe3668cf9a361499a158cfc5328cf636769a9cd61489da18d8e36214a854e7206363691851e68a635f14c9ea98d6c48e1269c898d5e3568d69db214a9a758d6c52e1569a398d5de8e764853269663530cb810d8d3dd4216d9aa9849cb7a849634b3ad90298d1c3c60e84ed32de8ed18d0caae303633f1559c71776c08e10e54bf217885a52f5d6f7729dda2079d6d8cec5e213e63371299c498ccc85a1139bc98cbc79e72652874a18a8e2a894614a1d2922a292858cac3ba0db63273558dd58c8ca2e8c7cbd230160c706aa0c58c6c0960278b313fecad23794bdb3b78fd63b68bfa06489363fe8bda28a46e32e986e18c5c28e01449132e989122cc63134028e218c3c08a0248b318c2c1360776307338a3034018ef98bfc3e20da62fb2d88b6a27341af25281ae29062f702383758bcc0221bb62ef05c83758b3e2ee8b3870e1c29ba18bbdb1a701871e6e6620b88288f98bac3ba0da42df0b783a18b9c3e223762e333880fa40ece8240e62df28d8b018b2ce46524489f8b2889e86c61370b9a1358b6c7066d8616f2fd893685b60332e0a0322c862d72b78c198b4c0da27162cb0b2a2c9227c89e3d549ff2fb88f627f62cf6c887066c362cb217873d8b1c61213f62c37d78e918afcb6230560db836a2c28af9d721539a318b0c50e14e853668d62bf147852269260db8369c8a683852a71a60db8369a0a1509c718aec50e14f853676862b7147852677d60db145851268560530a082f17dfc01a836566b0258439533d7527df966a21794cd7dfc86621694fd41ec01e00f82b941dc6ce702495f2f9a051255cb0e2558fe63fc8cea3fd8e7241e830a2578e212cec2c27dfa0b92c9c09a24b49f30398831256cbee276897236989f1255cb0e2ce8b26256830a3ae8e723fd9086255495b256896a3fd907638862b32fb8b218abc9b22638b718aaccaa3298b718a9cbe62c862a32de8b862df944d8a7cc7a37d629b31e8c598a4e2925c9629739195458a4d71a39197218a3c2c61cf628b0b183058a1c8f62c762832b08c1989fc08a0ae627b2b68c1989ddf8a3ce627324482b61d461778078ada85d58d31fb98d13b4ced288c626f03882fd89acbbe34089c1899c01e044626321c88d5897cb7e27c625b04f8051895c64e08862532b08d5e378624f3b08301892c8721e062471e88305822c7de822624304e84fd88fc35e587623b02ea0d5255c956388623703a822188ccbe6301622f2f98bf13afd6220fa8ebd88ac2a2585622723d9e95888c8660638389887c85e0d79012079a10d884c8620e14ebf5888ebe58e53e31fb8e063908cf633f8c593afd6364f993e2884961e585835e0a88ebd886c08e112621703887de20c4bdf0648bde28b62130ee94b9883c1920855633064837d4f8c3e24b853df4f893de2e496314f8cb862de93e1670c0e2670620b3e88ef9881c1c20e762032538b71850c19285449ff2c6a14227f61ff2fb9f2a8508b1986de1b60df61fb321891d87dc93a28f61f32768be187bc0922484feb23d8be62de8a7e3fa8c0587acc8624a61e724d8a25878c1be072805185fc93685f61df2ac8a05876ced230141a30b481a206a9059875cb5a2da8355323cc8e24b61d32a38c0586bcad286b61cf085a1cb0508371871cdea7ee61c32db835986fc2d20d661bb2c78cea4058c0586dcb4e28a49f723c89f586cc85e0d7a10d86bc16a28360fb0b5a0f92f7cbde0df61ab24e8b013b3c2c20648ece0c14f6323d8bee3d88b1d869c092249615f3b0a15d868c1ce0e7619f04d8185866cabe855612f2b9a12d865c936064a196857609b8268b21865cf8625e61932ec8c15863c8f20a48b31862cb4e0c361870508a11860c0b2044617f064908d85ecfd63b761772838a06024892985ccf1a0bf616f2d59f3e25e616b4039031859c07e0444f4b25f8f4a2c6616305a8a09857ceda3f4908d856c07a061802e044615724e8a41854c93628a509302189210bbc2ee424614f2ed8c0d852cb5a3036147079837d27cc8f62c789f2850cfc23fb60e706a8236058816e83949732fb88f625c8b1d84fcba2305613b2ed9f8d84dc2de01461332d8839d84bcbb2307612b32189257eddfb666061273019016848ccea2c8468b6879fda1a2611f2768a29846cbde28a611731a9a1d838c2de0a3609f31f8925826cf1a0c0606f2e88c0d81ace1e25f4a272768a257f4cb663905fbf026892527dc14227d5f973c68b1d7d6cc7e2475ef724e89c1670c7ae7ef591f01f80862cc551f0bb909702f8b71424c2e2014508f2fda0e1422ca6e82647e312e87e1420cb92670461b325861941fcb867bd431319483112fccbf27f4442f31d842d41ccc6281a44f715884f541bc41281b506b0ffa09d418c4966475057129951d411c40e7e5503f0fe9f590e1cbfa0e144530ff84511b6c4061b646d310186d1116c3fe11644630ff8461115c3fe11544e710084e513ac40213a44ef10084ed23ec8e623e48ff23988fd240c8e6))) (q (q (ReplayFast.packedGroup 6 0x95688624fd655b4a6942a95693f595ec18e18e821d95dc1925e465731a788dd95bc7961e062bf2afa2bd46dca5a5f942e70e883a604d82e546cd1b246d805186ac9ce86a89c995ac0ba04565672918a4e24e8b09958d2d203995d9957ca7e4d0655b0d7a5570638385873c2920bea1cd954ccce33492c1953c852212972d940e50253f654b006801e0754fab2ec8aba3ea617b27681920dfa17a28a65471bc8791950cbee833653f0aa82b601446d721282c29199f0e1b5653b52e962e06492e189fc36a89f836d94ddc968ad9d796b0dafa6a9851e6b05e47059836d760dd8276c9e462069e8d760e53676888127606537207881678c653323b8b7194be12a8cd60fb2d8a0f994ac5da175878d0a3c2ce0a340d70b580d5949c4161038789948c6f21e26503212a501947c9d22718c7e24b651b02c807a04553632a48a8a2979361945cb0e2fb8ffd944ca823338f618afcd5e87d50ff46f91ba41641c70718a4d43ed0fa43f80510eae2be0ea650f2d68c1d25cc2a225c650b0ba887e0e862872fba2850b9c2e60a08051941ccd233393c5940c84253d640f103a40d90cc40e90c639b126a399822cb9e82260e7096a0e5068c3b60684f632df8f6125ccb7e25c582360398218e2ca728e2635301fa351849cbe684962b7143a2b5888c2ca888507f1e8907d927cc8692763470b4a345814c0b681464ff020843910bc3fa10b44f710484f593ec2a22e48be62c88fe6079a0b986ecb7a2f9a1b993dcba22cc64f30f7a02506ac3b606a64ef0ec8369550c3e65506257039a25593ac9da8e464e779a9a5227b9e5d938c17215d64bf0f8836e0f8a02e92fa4df3158c4e311a4db789926d92fcc1a09788e182fc3e223aa3363158c4e3118df62f1a2fe23888da1a6a4be0db824e0d682d22245c670f6a025677c8ea82f5927677992612984be719626b23a81762845d6b35a8a4d73fcc4637d59df6779d6a1229cfd63fcaee042506363fa26a4189c5e12b9941935c8ea23b8bc227364d323b8e3a38a8b71933c68e89864cb03888312b8cae292e64c7106a33e154a361930ca8627f522b8db8571483cab292e520b294a12292e920a2968a7e483520b48a8a6648264bb23a8a058cdcbae8cd410b23a88ee0428bc227164b74818e4e49d6227295a22589ad8fe65c9c921229d21848c8ea23ba26978dc35e3b45e277898e52316a4b64819e360da8c5a35e802a013829249d919a37b925a0ae8b7a2f987f62f188da2388636111836e050a4ba35aa4be1bb889272a82d2366839e0d6818a08c80da435821a8488ea992fc7f638182da7eba40e1e264bb466804e23b85f621c869a21e85f21bb91be43591de4468a4e1b39a8a491632f2f188ee38182da2dc5e37316920631683e20f692764668dee4968be643590ee2a882a28494ed33b483816a2c1926a25e274998c59730c6ce8cb5cab72a9e26730870679b5e271bf86fa7365cab72a9e261c49e3592dce4649964b347988f647a64af48f922623d925992ac53e14985567759d86694906f04e906d069c1a629064a72b1a4a30f98c197bdcabe7bd649f2cb8929926cca231662c704fa2c5925c01a00b8185924d3265f38a865ef648f3568c59922d316217930d726c0ae72650570ff905588ec24e88e648702e810d920e302337647f320a21991ece4e54f647739397a591cc84a50a646f1d5a46b32b8471919c35e82e64633208082112645f3a08ef5916c9ba045645732b8479914d2aa2129315900e402546644f32b80ba11e644b2189519911ccba11c64435ada43f5ac8e465aa643b05c836d59cc0c611b52eb59c81924ba64373478d397bfca227bf643332ba40d90bc0ba11d642b02e846d909c0ba908ccae11d641f07b8149906c1ee02980f1905d4b6219959d904dfb28f857bb2e297b9902e40a3bd640f11d803a316640b3a58149901c0aa8f6640321797718ffccba11d63fb1cb84558fdc0aa11763f37ec84298fbcd2613963eb365a3e73258ce18f8c0ae172a3d98f7cd1e3608d358f6cc9e11663d704ca2758f4c88a1e163cf04d81d98f2c13e14163c7404a2332dea2318f0c45a8efcce28eed0063c463b702c81d98ecccba7f763af01984251cecbc639047371ce8b521cd60530c6a0518eac05e68763a703480c629063a30199a1d8e7c9a27e16277349858e1a0a276139639b02b8c9a726c5961a09fa21165b5b3088c2e34e5b376cd9b5a1c79c996cdc70a1c19b358e5c3da0dd639324d8a6628a638f8e39b7272d870e7875823608981629998458e3e38e6d9871a729638f1bf87026d0580f2a2980d8e2ca5e29a9811603ca722a5980d608ca5a29f98218e1c0b60c681198e0cd562518a3d8dfc9ae31f808624a637b0f7a12d883ca6288349ff2df89fd8ddc1820dc63736929c8a1559df58dbc4fa141813a15f636b0218c7e26b89258cdc2b22cc62e71aca2e564bd586333957963fd92e12c849a13298fd64be33612f848e64b63378cd9905046c07e04663676e69bbe) (ReplayFast.packedGroup 6 0x39c837e82e818a07f818e20fa19a0c3a56e5a74a1f92e8a1e8e08c5a48886e24954be351d90ee43a8a272aca1de8e0a0ed189c35e0b08a26062818e2f89242491969e1a78f8e86ca0ba5cf883e0bb8782189874a119a3153e3ceda3b0a08a57b4be34838ab2877a3829968c8645c8c59289c2c20df8ede0798eb2404821e085a23218d80e6287920e2aca1de3778de63218d5e926914618e9171287d8261b8986d27cc9f22948a8e2a6984a51a8a1e60649f3289818a06389f251d90ee43a93f61a78d5e29389463168c7a37549f30d78b8e0b08be282e883e3e38bea88595ee55da19a1e095de1e589f13e3d84a5a5a19a357981a29395e60398cda24c8f8e8224be32e38eda0798ec24048c062fa984a866970260687ce8034a270d78b8e289946a51d8bea301901240681e63e1837e9568b4e8af945a4f680ea3368979289cb8e0b0837e3b681e63b090128228c062fa95e5287ca1e062818e7c78d5e5a54a1f0b0835e9b745d321885d118ac3da0698b8e2fea6e24c5929a0d782c2289935e950816a0608362140862a2948c022998a064d288f21b893722c38b1a3f981e62f88a1e0df462b0b093160d78b8e945818a06692fe18a937284982a24c2462b1a790ce4358df24c2a48e227862a21c930d945c37e3b781e63f59012301a2322f493728e486e24d24a270b0835e43390d62fe8bea2768a5a301908240490164bf81e6289a5161a7a1b20dfa0ba34f93724c3818a20f862e11a8df231666e30f68a76064a6e250a82c29bba542050a6e60df8bd69ba66ef0b08a765e38bea9bae21656a66e30648a760f6835e9b8a542050817e060a6e60df82c24f993da195908a5169f6e5038ad2107882a73366e729d8b8e3b68ede07988323b08fd63ac901234f821e30186362f48dde28aa3922b48b4e516a08a57766e32e3835e86d819251a82c29b7c37e3b68ec282295e5950ca0e2b4a3239af837186dca762fa8c0640481e63f2a1b5874cbea87462132f58c0586dc9da804c19286d4a0b24186e20d88a09174c63a13585d127dd01284248333b781e63f590128c84277063a211069c1a60f88e4e5cd96e22279771069c3e20698e4e39197da8049805069c3e20f58e4e51182c23938bea5dc835e069967695082765f18a7e5b887ce20c80ee57142773938e4660186a20b08bea2e38aee9b297ee5b889da29687ce3018832404901640680da0798fbe3b0837e823818a0a4827627d8751950ce4e5fe82c295066cb24e9ff5069ce4e5dc82c24808e1292d8bea4208a5229f8a5a5f197ee06997fa950e6ca95096e1069c93a0698df289c82ee7c1a0417ddc1427dd5d6303b883173bc7ce95059cf6739cee1229d619b6c9462dc66d78aa8d0946dca8a46d61c32d7a1c19b4c18a884427305082719b3cae247e53fb9b293c21f293f99b2c7de57166c76e8a6c31499bd59afca12927c09a927668b214a6899aec82620b96d19adcf7a3c447d721295a909ec7c21f587da4ed427309c827a0628a5228a66b321297819abc49690166ab21593f59a9c18a7c866a3321892d7fdc1ba3579ff57bcc93629589751d0c2ca2199ef211387419a7cfda3b9837d9a6c86259d66970b09f120df66937d382219a3cc46014668b21596559a1cc7610d668303181d5988c8f6988a1e7295a1e599fc9068cd55cb572981633695e1572ccd233395c999ec7da2ce650f9438a3d99dcaae3076673060836d988e62299a666f23da669992c9da992577b5698cd25de666b2e08bee2c665df8cda52e0aca5dd999ce0a83a6663159a59d4fcc18e06493f1997cac281b4fc77f18e9127eca920518fc627e665b3578a45995ca627ca6653192821d993de9627b9a61992ca6228a66472a189da85066432ec893a2ae89c5819c8ee819663f2b0962d98eca860894fc70878eb63f166373a9822198ccea6087662f2e8a30e975662b05982ed27eca920518d2e27e4fb33ec8ec52d1cbfa2768192298a17a0df8b463ff8ed5989c17289064e31aba4e1988cfd63fb4a272768fca2f88b46289661f5e9884a6005b6b0239f6d6cddb3672b9e161c39b69986c4e211e66173118c4e3425d6b31388ee75a661323688e21a78891983cc4a3148d092c9cc422c9660b0068185981c13697f66030b3805197fc0b2075528b4f380ea4a265fb03a99c5323c09e32365f7248a1ee026837597cc0e656965ef0fa88e197ac09611165e726e8d15978c13607565df0248371976c46e11c80ce13865d784aa4f5974c9a264789250c2cb9e0b08309973c40a104856d972d7a62179749505c89e5055dcb775870a77265c703898f9970cd7a334992d827c99e82765bf1aa88e196ecb5e2d8878596dc87214165b302c810d96bd48223d945996acc8a15aa219969d4921f796090b8c77e1e382e21bc65a3321809224b47730b096311dbc7721db8b71967c13a061659b7f289c9965d7a621896a9964c94a293658f1aa8ddd962c86291965870f8a02d960c93e331657f1aa88d5956d42a)) (q (ReplayFast.packedGroup 6 0x3b68ede0798ec23cc90122829f221898f8e062a2c634f8ebe1748baa2a896b29bd862223587ee9bc4bab2aa86267c8a23262396a2199a6f61889dfe75d881677b4a0b2828aa29c14a0b07990123b78eb22e4a232623986e0648832367822203895f51b8cdee0b0835e0df818a0649f2261e986e2a88be657b97061f1a4c918ac3022e482aa43381a66288aa29a98eda0798ec2404a23262486e20a4972682387c658343030de8bfe07a83f62e482c20aa90ce225a72e2828dee59e8eda3b781e63b08eb2404a23260b988e039862a0c0986e0a48f8e2ea8ebd59ee72e37b82c209da1b2919a73220f967a1fb97423818bfe37aa70a0b8988e49596a211a9e255d0cb925c8970e88c901a40a8ec23ada6e959ecb920b097425b1a24e88c52132518a4d423c11e0024a0b069983e03982aa628a72e2e482c24338a0a3b68ede18a8ec23ac987e0c08f8e0a496422eac6668728225282d83e62881ea9c88f8e59097260478d16583882a33599a50aad0ce0d7837a2ff81ea0fd81a60aa8a0a52590ee43a94822de8a269bf9476516819218a838686ca55a20f941e1fb8781282c2aa433837a2ff81ea0fd88960698b929508362060817e3af8a0a2b48ab692e88f22ea8d02634a6fe3fe86ea10e919646e88ce1e89b352ead8922ea8efe8734a0b950817e0508b920b0908e37a892a8778a062828a523b781e63ac901295ea232484862a61b508f069927249d989260f8a262f9908e61f4bab09da7228af96b5282c2c20d7a7260df8ec2064901a609a22e61b42ab06982aa37b94950aad0ce0698b920aa8dee49c927660f8a269c8862a61f42ab0b081ea2b48baa28292729c89f0e0aa5213485921259e8c5a1a7a48e8184ba72e286290aac90689c86e22e9a1620a482aa819a2d20c0462b2a6819218a50cf0de8bfe07a83f6069942a47791da5eba7365e0a6fe5ea8aa237b979e2f9a2329ca97927c8818a43366ff2ef8ad29bf8c399cdd42a2e482c206997ae2a680e637b979e88c901a3b083020a896d19ccc0e603895dd9cbcaa22a698399cacaa20648be6433d0ce56a55a703895a59c9c35e0b08b920df8192609986e03983020a897057f4cb5a7f44bab2ea8ad234089061b889ca27080be8d4671f1fba2499a9e7229a9a71d9c8d87e064a71f0d7837e0b094959c6d32e39493859c5ccba35a63c79c58aa25fba3c65fe67175f997f69c4ca768f1e70e8f1669f624a67e60f4a2f064a69e28b462b24d86299c3ca7699b670b0a8a125893d01a0a8a24d7eddfb6663508f29d81922e28bf224d901218a8fca423670729d98799c0cbf229d98259bfccee3808e422338de59bec54a68555d3013802a0ae52cf4b380e65745acf33d8e4167bd9ee0819acd9bddf2217e86259bcd60a9b8974d851cea62f5a1459bbca720668d4220c83899b8c0e29b866eb0c082920dca376050822619c866655566e72dea2a59b8c7ae0c366df3218a05433cb920b0902a3ad901a3b080e2433a4c99b4c03a01188ee0758a4199bcfca0798192846c38a0e18b4e84666630b08389996cb8e8a966531f087da4ff4e0f32c8e0d969c18e994639333ea39195bc08e99865172f0a2fa0d549f32e389f15cac8625ca639333c8c598c7c946316631729d97b5885e2164c68aa25f062172a68a964ca4ab72b48a0506ec1ba2ad8a45873cbe62c65d63197866a5554a0b2aa8a094c3c292849462f11a862d490cf9640c4bdf0648bde2d38a31433e1ce0c05083039800909dc35e09d4a1f03a8979189caaa87d41a73918e4e189980618983da39194920b081a64e18a1e5ea835e4208a8e2a6986260e9f22062837e3b68ec28229609420ce4618983da52482c2069938642098622faa21658250831898e460f6949206993865ea835e0b08a1e2e38e123e3963e582a5a6038a08a195a6963b1818a3c58eb27c8822660e811e3458cda669854e1344f8f0608a0e2aaa3212f8c0e60884a1f0f686260698e46524938661e8a1e0d797a9287c19229d82c22e3a1b60df98623b681e618a8ec2404893688c983a62386e25c8829227cc7ce823462739381a6189932e4808e1292d89f25fb8a265f68a8e393862627c97ee5dc81a60de8bfe0fd8b8e5f68bea301901240581e633a8a1e5f197da977a66e5fe4a1f0d7a2be866a6d259d49f339386265dc835e069932e0de8bfe0fd8b8e29d819286d97da9508142060962227c902a3ad821e19595c527cca76393a2325fea33624197c629d8e4e2e38c062f4a3923f48f8681d95c518acede0798fd6404a31e28a4627069862a18990d6433936e28983da06986264a682c218a936e4c590ce4358b8e4d78bea2878a528e08c5a37c89f1287c2c2301908240492fe079869e8afa4664d2883e23592d61e59d6127cd30a73b9371189c62a0f6862650a91da477979228982c25e38bea2a3a6e9189c62a0f681a62e3835e27ca542050817e05a81820d885022f882c21898a523008a9a28188f23218a1e2c48b1a24a8fe63fc81e6) (ReplayFast.packedGroup 6 0x873c3b60e758f32778b1223da5f663c4bdf0648bde98c61cb6378dba63e617385c8f3186ae12e86a8b09871c93e2736187011802a061617f01080260616163321a1a584bcbbe2ed8b09831c03200f81dd826d80a6288e526276067601a0633928e4e6265e7f04f8575795e45e10b5e375839d7f5808e465825d278d2821d730c40a9a3844564bc13e13f56ef970992e33696ed683c3e684f42e70d882e54f8e1060eea2ea0b793e15d1c0a601681ee03e56bf319905623e8f963c051b30cf810d14ec53a683513f22083a143fc22a04d810e0a3805120cc4928fe44f70f687f623888da20c84f61aaa02e1a78dea81891b225498b65d5a2ea0b4a32a0e7916a13e86ea380810604da30a4838c5a43f913d46cc3da1fd88e21a7a0c6236516f0b29e3545ac3da8ba82d20ab914120cc87220c44f70f687f623688e22f1a4f237a836a0db82ae0a99fae11184f61a386a67918832831a5da0b4839e0d680b229aa30a8308e023898d6a5af91b25d1916e30e916a4749cc244b516f44c916e4759cc31e7844e1b39d255d1d1924638c395afde264659caa3608d8e7ac9e7e1be9e5513dc3da1fd88e237a836a0ab8446236836e13d9fae0a48dee93ca09a81996bd43fd0fe45c919647684d620a86ce75f56bf1fd88da238a0c617d88721a685e65d19cc25ea96be5515cc384b9caa3669cc2849979d730dcaa360882a7309d525679e6a1ca9e3184bd30a5c38aa284957475e99746580971a730dcaa20a841e3609cd55d1d7a257e97125d1841e730570b20a86ce1079c9d5afd6be20aa6c670b56bf5af970a86c8efe9b9609b0f687f62388dea0da82ae1119fae0db88da826a0c617d8872585961e58f961a72a86ce3609c11831c832224609b0f6a0670b4887a0e782321af60630f687f623688e22f1869e20c88920db82d20e78a6a0d6603f0f687ea80f51438caa19e0e7513f2d78e0244f8d027bd88ea3219146316513f44f9142871494b28f8a4625281d5804c08272ecc821115c8702b85961165a2b7219cba1269c4d14eda2a804853614e9a69804da2a693854e8dc5a2b154855614f9a49683da2a8049a0e156a371804c5469be5a2b7259a2a1509cd57c8c4e28805f0b0eda43961bc6969238dd55d5c2d20f19f2d5d0cfca079a0115cfcbf62faa1f15b0e5ae51a567b2a7a2552f8ca9a2f855f72a3a1da88853e389fa32a0ad82e506ecd5e06e519f0efa12d433d0120e24f7f0ef83a12d0c7562d04c0325a88f92d0c61611b4aab038a5f1287c1ea88597be2a797fd20cc7f60b69f0a3bc8e0682a9fae90987890e1c35e21283850aac8320df81ea069837a0aa83da2878dee2aa97fa88c8aa26014aab2ac8b8a8e08c4a009a1de24aa2be2aa4a1f0f6980920cc2aa0f68a1e40481e62d0a1b220c8bc640a8eb64058cea0df81ea37b8f8e5888b8a5cd82da1fc8f7e8858c013dfce068304c0360186665fea1263d1829223c8356036a1860894b8b4838a2520cd19e0b68e0620c4b430aa83da5dc4a1f0aa83da246c1a6602437f43382aa0df8a762468b422878c02212835e2a88a9a29d8b8a9c0987a5b08d020798ffa5c18f7e18d88221e688bd2d0d0ce0aa837e29d8a9a2a890120798b4286c8b8b609987a5cf8d0282a4b430df8a1f29d9791246c3da5fb48331fca5250dfd0ce0df883288c8dee61b48330aa83da0df85d2433901240681e63e188320d7a1b20e08b422d397ee5cf8e5282a987a3328d0257b8a1e60948330df9791174d79221297ed0dfc2aa0f690ce07a819237b837e88c979e246838a2e9883234f982e174a3c62cfce5262345d32b48d02374437f06490ce0aa8bc60f681ea404901a40a81e699b8f863ad8b3e0d7891a86c884a0df8b7a5cd82be2d38e061fc95c617497c662d980619c8222036930e0d54b3f404a66e43382aa0f68b3e38187f22e298b65dc8e525ea4b8b40482aa0f6a66e2e293e1246c84a21797fa24697350e2c38a0e18b428844bdf3f281e62f74b8b404a66e06489362e2902a3ad95f61f5866a88d55f740a8eb64068f8617495a14f8e6b25d5491b1fc8e0620f82da1e18bc68cda67e0ac891a1bc835600c81152cfe54e5dc48333b788323f58b3e28c45d303a82161748975433c2aa06997ae4f88a7643353e3069987d433c1a60f693e2433901288c8ba69a750cf064835e43383854f8e66e433c84a6024aab7c88aaa9b48c3a00d80420754f4b953a5013d1cb7a8734f332dfa28529ac22a94646f71da85fe1bd8505255cb9a255495b29a89592f6ca6e2f64bab0eda0c5282ca6e85f497f2df8f491b8cb86826462b2958f450c0cbfe93742ab0de8bfe07a83f606990ce0aa830252590ee52490ea2a8862a37b8bbe520a23240481e686c93e2507462b5248aa218a81e6404a23237b948118ad45a2e294922a881ea86ca55a50787ee21c88d64f6863603a8cd637b948288c901a40a8f863ad897e08985d323ca1850c0c2aa433837a2ff81ea0fd88960b08b920c0862a37b86e2)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae81e60da82925879faa962883e95c9611255c2a2996430b9f787ea4f99eee58e96422e789129f7a0fe5558796306a7d629494ba2fe82c25898cda03b89563ec83099f5e13e58d49139f9a19258ea7de9f5874620fa0fe9f994ba1fa87964f98b92585961e0d79faa9d1829258d891210ea2cd9f5e7de83fa7e686494ba9f087ea55587968b988de1a7963a4f98b9258492e206380e29f567e79f7a0fe590a7e30fa94ba06996399f7c80e588a4f282b67db038a6959f5d4ba587a6970d7a6957cccada81b48432109f319f4d62237ba7cf4f9961658d961e9f2cb869d267c739296419ebe7ae59067c3590963e39196399efc3be52e502322f902288c67bb20888bd9edc2a29eccdee58d67af58694ba9eac89e587494b25281e1827ca0282761a731fa1a59e9cc9a12880ae16ba3b99e8c5ee8ff679f2dc8766986679b3258ce240b9fce16c90559e5cdce09786c99c0c0a60188c6e2598c3e07fa7019e4c50a91f63bf129a3bd8dcc07a093813629a85fa8dc862606163bf326896a0188c6e5af905634ba3bd9e1dbde9e1a6c19e3c08e9e2c50a10e67871429dda60667831429f65117c0aa32684a611764ff142a4fd9dfc0b60ca810d8dcc5f28dc63c31238c9a02ba3c19dec9a29dde75a044677338d880d67ec50a7d5581b60699fe67e852e68066c36e49bb614b9ba16f7dbde154a6c16f7dbde1479c2d9dae4f22c26767326a3b99d8c336203443f142843d9d7c9e60829331606d81a6f7852a70b581b15685326f5508b422981a6f7851270b581b151851a6f5508b6f39bfe14b9be9200e75e9d9a7624d7a4f251a978e200953239386d661680e68079819200ce4e61683be9d8935e2009696192a1926068e4a618a282612819642295e5200c8020efa765200d78e942a76a51a87da38488965c088029dbc8227066763393a762616676b81fa76739398599d8e00a9d7ce4a618674b212835e9d2675b94b8921846c5ea9a046d30f786d13f3cfce3b5a1199d5cdee89f4367859811201e83659d3c0e629b8215969e1362dc43c380ea0a909cc93627682727ca434f24d8a6e28c41a393c971a0d382b25c383c20d3919a46581a24c243c30f0834e0a48a7684943c396997050d3e2ea0d3a4f2904434f93c971a0ec82d22f1834e036a5a60e7818a0f081b24c297065b8958e29d866a0888eb2407a232554970d0f0c2d20ec8bc60d3a5a60e7a7560f0a74d9d5c0b28c2836506fc1be8ba88819d4c2b293b65a746691960ec82d20e781c2868905a969674f0ec82d20e78bc60d38a6a0d965a70ec82d20e781d293c83b2841a2ea2208ef290450ff02c807a43f655719a8221876e5567d3a5a509dc2762a3a1d9955c856955483722f88363dc674b1efa7470a88b399d0c2c21f49f119cfc3ea84f673b2ef89d19cdca3635c673356a886252d66d7320a6d59cbcc8a97a624f105840e1df4c033198c017d4cc9e34985b2893506b7f39f827d48c2e41a672b7679d4e16b9af59c9e72671684a6673672710684be67367230ec839d8eec45a8ee8cdd645c0626456707060a5419a2c0c6180846d868c2d6868404300d804207754ef0b4a1cd531c65e43154c305c8501213e68a21394ee21194c1213c84221394c59c0cfa23a180f59bfccd64d166fb0b590959a2c84a9a2494f26480be253565b59894ca21796599bccb9a88d4dab03986d5226cd0e3428e062264bcf36a8bce7a98d7e7aa4dab7ab9eb636a9eb98ade6f28aea2b675c66f37229cd61469c717c4c0e22e19f1291966eb0a4a2e99b9c4b61279c519b7dd4a1219ccd25fc8f625f659b2bb8d0296690619b1c3ca1b466a70d183262dc668f0cda68d9a7c05e8fd9fb2687668f01f823e96c405797687620155edb31c85568e85ceb7b69cf231b9ce97b6cc7631c9ed906fc2d20ec839e06f81ca416a4ed0b9c08a0b9667f21ea571234c87a0ee88d198cc3d27cd65f31aaa5ed970cac285365af034847595ecbb6956c3be305654f0ba8f7d7cbc2d60419f2d946c2c61ed8305940c316917c2820ae61770d7991d843cada9b7a175801ce6a3ca591f1e68ee2843544b647a5d54cee00641a52cf1808cae7f7528b4a292ce03b80e24ce528b4a294498f1cc7e24a4c3f278896623e46d32ee8c1d136cd8691744071c3827e101a3c63ba9fe21b486da1368c3e396645f2888aa5826cb621d88479819e43670788122079bd5818e09a818a066391980190dc8122069bd913acd2213a447b108847a0338b71904d7265b88e4e5c6443390484318f1c52640f636300b801e045633f6fa84826f15b7b00b801e0435a0b8cfa362156852e6824d8b362a43501cc07201b80766de40736ce8072732637396c80b284181d98b4c3360cf836926fc34a26f811d8a2ce3e26c8d15795c06279580f98a1c1327ba819e3a88f2989ccc6a10c62573c48f2e893c45a00384e588dc7aa8a2622f31f8d11803cb9a803610b2fa8a8e8426223060a329884cd5e377620302ca30987cdb1e7b99c01) (ReplayFast.packedGroup 6 0xfb92e258da00a8b5963e58a8cce25c961545ac1aa0f992e1350c3ee06a91469ef8d41451c0e62e582c28658e1e3784d4303989360fb8b963508fd23e1897a25d8cce58f81aa84f916a23d9635350c93652e81aa3058b620fb8e123df839e0628a2a28c89da45a8d42584887a4514d43350963d45ac1aa89e9629451e0a258842737bc80da09c43ef0fb9641433c7be06f4faf1ef82a28234f572e69fed378c19229b89360b0a15e8034c032d7954d27ccbb2553438f0b0818e300838d1eccb9a039a1950fbc1aa2eda55a52ea4f20fba7d11ebdf6a7c843ef55681ab1ec81aa0fb87ae2f18f8a452914630e47b30fb963a1eb84f63eb96210fbc3ee82b962258e914a451a7c21eb81aa0f6a5864b88de22a3836a7cb962a86b90590fbe0ae588a7c206a89f29f0963a0fb962a82b962245291461eb81aa59083da95095520da816a555963637d82924168c869969f2e8778fee589962e7cfa0750fbe0ae58887ae1ec961a0f6a0ae58881aa0fb88e11ecd63a82b96225908b8e2fa87ae301901633a87b280f96351ece65a0a4844f0f683690fbc7221eb81aa9f096420fb869e4b89612555844e1eca6123d580da03a9756589507f3e28c393fec2da7eb87892e9c1922e9a70e4334f8b3808cee3904ebf3af9dde74d848272d4ebf3af9c8e1249c593afc48612a9d1d257d96664c848264247af58e87ae5888ebe82b8e524f9963658f8f8a585a7b625792e28498de229d8bbe3409ef658b495f06a93e6585a7b625794ba1ef83b69db961d257d3e658587be25796353e2c7ae58893e6394963e3af96364f7a0ae06a88f23e28be658587be9eda1ba2c78ff239ca2360c1961a0af8e0662d96263788a6687381b658b4f8b1eb96223afa7ce52e4ebf37ba0ad27ce5864b847af22587ae3af8dee1eb83ba27c87229eb96151ebc9f21eb93e6585a7b658587a206a872258786ce87c47af06a88e227c87229f093e680b869e55587ae4b89612038844e3d5d8e690a9bc127cc9f25864e67700a01670649f327ca0fe52e47871bc8785378d2e22a6962527cc9f258e4c037d3967927cc1aa5868c02378963637ba24a584961e4f9a58a3b68ec24f9964258589f20a481a60da4de39eca7c1300c8962c48ebe4f981aa236883e587835e93e96150fbc3ee80b4bfb7d8842d2eacbea57d48530188c010bcc03a01382f294c473774e84b274546479b9993518ac8f618a463f113a7e10c2c35e2ce41bb01f82b906ac30a06e962255681a90c4c2c680341bf0a8a17106ec1ba0c281aa1e596267cda13a0efa4f24b894ba4f982c2191a00d06ec1aa0c281ba58795567cda14e8078a522ae8aea4b883120f783be4f994ba94e8f72038a69106ec1aa0c2955a58841ab0c2955606a96221cd963a394963e45291464f98dee1fc961658d961a06f94ba06e96263408baa58a961e0b28852208835e6478ed218d863e2948a5a5848de2357962d2eac8523fe961e18d882285d41bb0b288525558baa58a961e208835e6478ed218f9d6229996124b881ba58b4bab29fa23e3b447430cda02227341bf84181be0b483b20e7a1060a982ae87888811cdd63a0c296169ed87363fca7b22e4a2a51cdc30a06a96221d0961a585a7b61cd94ba0ba95561e58f8a39c82fe03892e20ed8942942883e584961e18fa7b91d0c2f61c887f91cdd6222e48796585a7b682386473ae81e63dc961d06ac30a1fb961a0c287f64f9963a06a830a1e594ba585a7b6674961d06ad63a2fe830a1fb87f6555879658696124f99616113961e21686ce1cd83ba3d58e6638592e206a8baa11b963e1d08646230a7f67b99d11385cb920b1a6e12ead6161fd93e6451914a1fb961a55586b22ea81aa58d846e41f80da03ba59a5894bfb21e914a45193e11d0c2de1bb9d2d0c2e57258e964295ca7c29ea95563369626332a7de1d096121a78ffa58a8bfa0c2a6ca2bb962e2969bf612c9f566eb430b95ca7c29ea95563369626332a7de1d096121a78ffa58a8bea587830a58692e224493e6585889e45a94b91d0d61e9ea95563369626452a572451830a586a7c29f78cca2fe8582113874238592e2190a332230a7e58ccd61a9f095563fe9bba58aa5da2fa89122f093e5385c58233286b22bb8de2911a7fe8cc4743587a7aa5558e160c2961a1e594ba0d787419f9e7ea8cc67ab0c287fe4528bfa0da95560c2a7aa9fb91469ff961a20193e20ce82a658494ba1bb844e219a80691aa7e5a01e5da75767ff230a7f62019f560ac83369ffa8038a78dd59ffe446418a7fb31ea4999fde2ea22467f30ce831e2dc67ef95ca7c19eae5729f08bfa1a788de590830a21e961a9ea94b99fad6720e967e7113961e58586ce9f8c85a74b67ab9ea96159f5cabe87d65730c2a4f220151438ca91427eac08a0da59c323d99c53ecc3ea5884bfb0c28bfa588880a0f7a0ad2fec30a0f68805244ca8e670430b590a7de83fa7e29f7891283f87ea55587960c28bfe4f98b929f094ba58982c203b830e)) (q (ReplayFast.packedGroup 6 0x965953d2cbce465528b2e5ad4d4f381877a32f8b6e81898026028d4e54693ea0eb4d538d28be1353d772069886259d85d61a5a78606a486b381865683f886a628954a4fb8b2f21897ad21ac7661de8c0283f886a626954606988d921accbe1d9877a21a8656300a0fe373869e1aa93ea11d802e13f8b2e35388d92cbc5ce16e8b2d353d6aa06994d1300cc023538d7a381877a2db8b5e3df9f8e3549772912865659d92e21b24d53392886d353cc0221a8e061de8b6e35398a26028af22b98ac23dfa4f222a938a60f987e5528de25254d4f300865621a8e061de87662db8b5e3df9f8e35389072419805353e4f22948dce2b98ac235488aa4bf92aa549811e3534d534f99519353d3ae52d80e64b646571958d9e3608d8e7828d7a58649433538c2e354486f552884a5eb465734f886a3c98dd61dd8e061de876632f8b6e2d793f60dea0fe956a10625083ae52e955e511932e5dc9fde1c88582180886e5718f6e3dd87de4038f7a4ec9d6e3c18d1e1958d35557c8aa22b8e4e5e9884675b86025aa54bb60297ae22a88ae2119d6e18096b54fdce061de876632f93f652e88d655795f7212a61e39397ad557c40e481a299553c7ce83354bb552953e39388d654653f729487662d78af22b98ac2553a4f24fd951a4eb92aa54988aa22b80e604799654fdce064bf53e760297c64cb93e65fb52ff17492fe60297c64cb93e745194454bfc8aa9ac884a91c8de24c54f27381877a1d98b6e235a0626018f7e241d54621297a921acd3e381877a1d98b5e21a8dde3c9486b32f93ea4fd8d3e1dd8e061d98b662d78a4a2418dd258794ba57d88961a68c0e21a8d9a61e989a29d938521ac5d61c892fe3879e4e7b79b0a76d8d1e04c881e21a52ff17593e676252e3175868e4b892fd52ed4ba557561f24193f61d9858217385ba2cb85061608cbe00b847557dcc0e8184b2f6af8e1e6ab490734f93f63818cbe103961a241858211d803a8e48c7a34449072d795f63038b662928c7a2418e0637d4907381a0ca2d789068c69cb9241c7761d98cbe2d98b5e24189c690b86961a786a206a97ee57198025b8932e10787ca29d9cb5241c9062cb96221a796aa5a796525879695588d7ee60097da5b8961f296a38d586ce0632f8c2957dc77a39388962db95f698783ae54f55f72d78c0d557cc0e5aa53f734f8776381876632f8b662d793f66288dde3749fd6292987e55795f64e286b260296161a896b5585c8465eb55f72988a766199ff2627555f583955e57d844217596b690b85ce584dae26a884b663155f77629aba22a85ce4fb555f16e93ee22a9e1e20797ad4fdc77638187662db8b5e35e8d9a3608d8e7949e7a7b7a6d673c86fe5c94f2730388d681847b30b087b121ac86a3c984ed4f9c72217a93f620593e54fdcd2616e886a3db8f767e28f7a13b861a04c9ae54fbd80a1a796b54fac5ea7f752ff1dd877a1d992fe36098065ea88aa76193e72079e154ecdd8e2079e214bfde6a76088aa5dc52e31dd877a228967660185d63609d825dc51571ba86f20b8804e7c1514f0e5860a97f4ff7280a759398c3ba0c1487752e96a50c1ce6221d830621ea43d21dc87621e8dee5ad487721d887a0c196b121dce6221e96aa5a8887639196b521dc87a39896aa4b892fe2a896522f98b7a21e88765978c064068ec213da2ea4fd82920b1a245398e192398887a5a14e6321e8e6255696b5398c87a0c196b24b892fe3988ff65a59c664fd80e69baa5113fdc87a3fd9c664fd4ff721d887a5978dfe0c196b233392e24bf8a9e3988b7e2c382c6039a16e5a78aae3064e6384f887a5a843070c183d28a083060f48e620e78f4f2d8954d398d2e221ea0c60c1a4f20f4a13e89f4b5704da60a8c247b724d88f62769ef28298a291cfc73e4ec80e6558473f03880ea4fb43070ee887a59b8b560c181a20b4a7229d4887621ea2ea8ca9ee602282a604da10273f8df63108c4a31e80520738d7637586aa59795765c296110c1cb5621e96aa8ba829221d887a20f965e5ad93f62e387b60b183063ae8f4e1cf96512d5d2e221d887a2d58e6259792fe55d8dee8ba96527b984f68ca86ce4fd9f7e02280e204398e1398c87621e9656455914e5578dee8ba96660a4a32a2f999d67f993e92d5c87a5aa427329589362c38bee23d8e623fd8b563ef8fa63f582714b8d2e24f954bb39196b14b8df0a4b853e721d887a59753df643849671452e321e81aa1c8957659ba2ea594a32a7b9882a1b3841e022843a727516b21fa54d433c0e64334fb31219de1350c8f67ce4bbb17e86c125cc2d29c843ef17e85f60e941ab06a89720fb96262eca01e58f8e4a553962125cc97235083ee06a8bba0ef916a52e80e61b5961d2eec1aa3ec8d4125cc9724f983ee38481aa2ee9c6630396229f1a63e58f4d4306aa13e25c83ee93c8c1a4f9963658b8ac62ab8ac24b8962a58f80e688aa51125cc1aa93c8d4225c93e5350c1aa2948a6e45a8c1925cc1aa350916a84f8936) (ReplayFast.packedGroup 6 0x442c8ae7ff50fb31a806e8c1842542ecc76882842d3ffc0ba9e84fb3187a3b13dfcc726874153054a2c27b6415301989ea07d815137fcdfe3df9f1613184c26504f7f37f993274584ca74e4dff37f8f7e125849a6644f7f37f99661299de137fc492128849e65c47371cd8dfe68a84921289c911cdcf7e1cd84aa12e9d213dfdc4e71284c67174dff120848e3ec4bf729693652e9d2864a394862a4945d2cdcc728ea4aef75f9605243ca0e2c1890e2844ae3184a3c9042c10a477437f2ef89cd0c4c0e2955410b04290b90c1c85e0b28ed109cc2c27c4410b0c4837e09c810a00a80463138c460c18ffe0fa8ae21418d762bb86aa06a844a3db4aef3138c464424ae30fa869e97b84d723788722014307499837e0c1831249181a613581aa0c4804649184d6140a785135c6aa2e9a43a237923e435883e2cd437f9378312042a73e73f427309ca4f293742730c18312491837e09c87ea82f90d509cc4d62e383da23aa3362fd925a46f90d637f82ca2b898fe1ac923e09c9225135dc66499437f0c49c66499803a0c1837a01181ea0768d7a23aa3360d783124918b8e86d837e06483da01386f26a288126a3437f4918a760dea70e404a2320df922d0c1d11a43e8f7e0c483ba491802a0118c4e311a67e8ca850635d8aee92e91aa8b99f0a1ac830606a84d611291ae4998a5a48f51af7669d7614d9c7946ae4ba963a1852bbcc4e0c483ba99f8d7601185068caa2ea04288ea3118aee46a8ab686186aa97a857146ac31201183ba99f85068ba8f7e2be8ba659a91a73db81a92bbe32a3138c462bb825e442cd123754f7f0c483ba00e8f7d43ec31200ea4de0fa911a3dfcc163068b623df50230c0925d3f3e33637d431340883123f390fa8de926543ed2663ffd54223a802a23b803a2ec8ae63ff50bb04292750c4c312408d26e042927628ace4a481431348190fa489a00a4b6902204292460c48a2a1f690ba29591a542ed0ba3789109469d0d624d8a324464a2b24d923a43291122958a310c4cb9a04292460ef93f69568c1a84f8b62294839e062831248e90ca4b892510c4c9360c48a2a276923d0c4c7da3f48ec2435831246f514b0ba83ad43ec10a42ad0aa4818e4e49950ab92d92613ffc10e2714ffb2e787de9f64fcf042a4b52e9c8ea0608a1128cc35e0b0a1790d5dc1e90d9c09042d24628c835604290ee4998a76466a70a4bf47730d78771042d0d6042a4be00a804e31187ee1bb91be44e84464668b0e5c291492c3c3e290e410b0429205299cbee492478706a83c79319a090d6de26464435713d83562c38bc628c810a4918c560118c4e311803a42d83c644182d294ca7220eca10607785f21889e2647e8dd62f1802a00e8e2e34081160d643c747c8a7623a835e0b2885e3b4a33647a435704283568cb91a10d5c7f601383561e191bd0d5d20a1fd8b0e28c924600a804e011803a20f835646b90aa29d83c62db82d262d90fa2e991a50f1cb0e482835642a8a3246b883e1fd8bc6491802a013804600e8ffa045a1222b491aa2cd90fa0f18a652cdcbea2768a762fd835e0648fce86d8b363ff4ffb29d87f62f1802a013804600e835a0f190fa2e991a6340a4d50d5c7f62f1802a313803a0b68e06634887204584763fe8355482ca323158c4e311920a4f987f601387870b68e061e1520b3158c4e311920a4f9de265d3520b1fd804e313803a0b68e0621c84769484b0f28c810a4918b0e1fda0bd2c3cc563138c4648291f237b91ea3158c4e3119e269b391e692c8b0e3f98f452c3cdee47a8b0e3f2a4ea06294ee441835e5cf520b47898fe2d1de2647e4a3393c8a31299c04600ea3460b4a1be21e839e09081dd28cc10a28c955a95e910528cc10a4918a3255690de299a13a42d4a6737b91ea2fb835e0b08b4528cc35e0429246299819248293e655690de47e82c229e96323b78fd63ac9f1a28c4a674828bb65568a6642d520b55691e528cd1e224d80e628c8d9e088410b4fb810a408e4f243b4a672b78c0d042d266408911a52e884a0d78e5204292fe3b482ca8cb91bd042d2462948a6629d920a486810a43154bb4fb90ed408ce524fb88964bf926e43b920a8cb82d2841a72246f883e220919a06c879a20890d6408866a44e53ef3158c4e31193ee95e9e2652e92fe49b920a84982a246654bb4fba57a49953f70ba804600ea50a077839d485df3e7bc437f491804600e81ea29d81922e9837e076a2326a592162b4924d4fbd11a4bf8b869d291994f9cbb67fc53b32bba1214bfcdee496524b37b92494b8c0e61ed52db2b6a4b93dfc3ea3dfa32a0e7887a08da3093ddcc4e00e869a11d4f6f6f7a6c1353c7ea2354c033478c7234d9f628ea4aab2aa942921bc1925a7486b4e1954606498791dedd2630146571958e061de8b6e300886a21b83ae17a8b2e39396165ad4b2f5aa88465e9486f22595f691e886d21ac77a38187761958c02353a0fe21a8d822cb85d63db8e4676097ad3dbdd825e94b2f2cb8f27))) (q (q (ReplayFast.packedGroup 6 0x25ee5662c0434f2a78b9a03981921ec8d8e2a789360d38fd23f68f863ad897a36e8221744cca2390525b0078505495d25a4958051724c68e7245c971faa249724c7ee8985c836238e466245c6b1aa88dd717ca4e0425c4f5fe8e4e6244b3f2cf97f9712c3be306514729b91454f2c2da1fca5294f1d3ca4f15a277129c4e734855a6895c4f15485566995c4b6a09cfa1539eb11ebc7661d887ad706c08e72e53d74f596dd1e8c7a21ef879a4ee47a356487a24f053d709e87be1ee93d546bd1ae5835b4f5aa8e4e5ad570b6cd941b09e94195b7c27a502970a5b751af3939601144d58255e8a7e55f450f46b8512147850d144c5127334fdf6d48fdd691da469389b4d6d5c7ce73b82a22d4a0316d3db4e7769b55702c05e701c0aa326a2e1700cb5a2d78cc5308cc223098d49144d1ae1449c8d143dd9a1439ded6e7c8ee28f81096d5da461ac81aa6d4e2b66d49b5614485467205b57725852e71a5b538ada2ba154a5356d3c6b2691851714581a9691cb0e0f89b1a0db56672fb966568dc4121c08505631cdde3288de5605c8ee6e781091c0cd5e042a48d152c7021529b511c0ddca152c54a1c58702773454b6d586fa6d345438e08c59145d816152854214598c5150c54a7688542691454b151854a1469a356fdce0a9515b9f2b28a4141fcbc641f5b9b87883a56c8e2965525b1f8aa8d116c6c13a1405b0f33b8c3968ec8f629fa1b9491c9da49155570ea9555529c0e6529572b267a49d517ce825175633138a42d0eac3aa2ea958d57be13e93c82b92eace662ea9fae4b14bab2ea8e67399963270195ee1c4a72e6e656331bf86fa1c09ba29cb9b21399dc1a7008e661c2a72e6c755ef7009c061c59b1953ce05e84252c74b19c1a6e8871a6c852c74b19b9e1c79b1d4b1c7121c59b0d409d0264b48a8a4b150272a88a8e5784bab1bc80227db43570d5a06658c88166f447937969cc61e4871a7eb9b751e4de5a73186fe78a43ab0ea9f3623083aa1aa86a61a3a4f284f88068648c1630690262d68b5e2d88791247e73255d479389f836a99c80320a196362bf87928ff8a4d0eac68e55d83aa24787ee216d5aa216959d247c6aa78d43ab1aa8baa1fb9e362ea87ee1fa88c21a386a61aa83aa84fa192306811e34598ee70e94f234696be35ca7362ab9a922479c3625a956206392c10eac3aa8648c1a345a73653cc11e71098ee70e8d8e53be5624f44bab2ea94ee81f955a20154ef2308baa0b794ee9d5880553bc6aa53b4bab52d868e1a986aa53c87f6556960a58093da4b5957656782c22e48baa9bb95e63e395ed53cc80693c9e3553bc7f678d53cf90595754f2d3ca23d93cd054c556054484f21394ee53c885a21994f953cd72a53c45231489a3a71d85326865a3b155852668e452369d9ce61489db16f7c29249449772e68f863b0a18a25d5bc304f81dd274cdc637289d16c2d34a60981925495ae728d8afd6afc8aa5cd5abb31a84be687564734985b213954d708ca3090e6c0c20e654bf3208d09218d4be21894d558ce066701486321788625914bdb2f6963168ada2a64d5aaf00881150e3c8620e35aa31ab81a96a5c0ae32685968ee5a2b68a9d4d6a2cc5a11a82e10f2c2d20f283a1693c5ae16f9d5515bc56e83681a968cc5728ad81a968ac4be714592f180992d682c33e04750932689091677c1f2675c5a61a0597316699d5396c49a65c4c3702b83fe7f38e5a30d9c8520cc59220c59d7124872a3278455674c58e8fb51b302091b1490d242338599308ea5b165ccc9a721594331a848e3268ce164cc952047591f166a6ad06ec33606e54bb25a94b93f7c57206a46e73be90061b94aa723e8fde2a9562307f89e25885917327a3e2642e6b635258ff2888ea38f88f0e3a8819d631c51269a581760598c668c852e69258c7156853275c58176939d7a14a9df5604cc9601784be25b97578c19a1d5cfd6565f6570b1f495895afcc4235a56a32a68aa2605569700e8046075567b2de8ba9599cb7e80a475b1d6875e2dc565f5978a922a2933d597d3322a89811596c9669d756572009865590c13e075563f0e588ca17c888958ec38a087563700c803e075562f327a69d58ac42e3df9e9d589cd2616ca4067e684e5588cc3e2599f723f884d9587da6e73685567ae498b1da86e9253c93e262894e281561b5869e0e3699e11586cd823639e09585c0e667156073188c9641ca16a33855f7372a2dd2dbcb6e826555f16fa28553bc84e59654bb01896bd521c13679f495b24d895942ec07642e545f016a419512cb9e946514f04f914d244cbea24453fb2e8944930fcc6e30f53f709891b1240cc762404a672fa8a654fbc0da64553e70eca1a14bfc22a98152e375a81094b6c0827db528715aa47d498d9de042520f4838109494cb9e99e49fb19989f9492c55292a495b2df8959491cbee897522f9b4810909ec27a4fe490301d8901407ce0232b87390e2cea63ac81e64078389482ce4a5b851bf14e91ab15f81a9) (ReplayFast.packedGroup 6 0x87c858a77b9df677e8d86347a1a1162d1be3179af287c81aa02aa176779991e3c38e821629eaa735821201780fa25489668699e9d162d1be68c8d1e162a24187cd1be142a20677b9c8a77da1f277e620702aa1768819eba7ab9cda084805e2cd8ef63e78e8230f80fa7a889528696207647859a3c09fce3bb8f361a082127338b367aa5af346f8c5e68c9af27229df6881a20b1429b19881ddfa77ba1f33618c016bcdaf2873d30246f5af385d91be3178dde8739af205c92d16bcc21207e9af1873da3287392ce75561cf46f8c5e68c850a85da1ce7148c0275461cf6e7841286dccae8a661a316284fd779deba14f9cd9317cc5e7799301162cc9e160858a901590b327990a9015de702a9f1668c850a8689c8a77e805e58a8eea7f3a3e28f69aca171a19677961a3142a1ce36c850a873a1a287c9afe736859686d805e7f6962987cd91e3c09fce3bb8f362cd99d66a761cf7ae9cd6647805e7ec9629868c50a8689cca7368c6e3478e5e64761bf4038d35868c50a68c805e58a8eea3bb9fce3ce991e85ea1967a4617b22b859219f4c5f4c08c5e868850a86fa17a72261bf85d850a05c92d207ea18a6a761a368c92ce8689d1a36c9d5186ec3626a1617b77d9dfa3608c0185dcdb23679eb9317cc5e4c0db1a68c4c5f35e850a8688c5e7469c527549d566aa8b367f699d5317c50a35e9f1668c8c5e16085fe85d9c8a7359cca7369cc63478c6e22b930185dc582017a17658a8eee3cea17a86dc1fa1a061af10b9e9d85eddf63009df985ddaee6b29afe6baa16f10b9fda4424c5f3179c8a7369a9e07e85a605c92ad317c50a35e805e85da46e85e8c5e8eaa18a3be8eee39b8f3a85ba04d85ee46a1d98cae11d80ce034a17a38d8d1185ec9b22dc61777c5a17631d842e3be8e6e862a17a81361a31429a324b39d1a7149d527558b363bb8f3a4429d42865c60a48a604f77da04e77e617b07ea179862dafe3009af985dc05e7a79e5e77a9aee31c88ba85d617b10b8eee3ce8c7601799d61a288ba79b617707e868985bd9d607e9e9222b868985ada32180a36d857c07a093a77d854c5fa848cdca9cd611f26b8a15829c9be82955571b188ce55560bb178a0b93f1c05a07b8fc5490d24221460bf17a80b2535862629a60bb158a24182bccae175a42d829c9ba80aa5e60478e2e9be60a340b90327f38f96116800223e4fc78f88fc6053609f3228701090c0b2090609b02ea029823c05e9029ab981dcc6a326994240b90327f38eee116a0670009a1d817c7662dc60333be9006805426b37389ba09a602f9df811626489b69e7602b01e825291650bb27890b92a5ca965a8ca8e5a84bf72fd9355161c5863268ce2401a255675c1fa675601735fa3e540ed74640e8ce17ffce2e2615ff31239fbf41a8eea10b424309081152a5ca962a2a55d4ccc11e0cf83360dd426b09a8b092a5d3562a593314eac12a90753974e593a97e7cc7e8699fbe0dc581f2548af9575c07a0dc55075f397f223d97bd513dfce7e7542f0eea67d4f0c50a061539f038944d4e3c07a96c41232ef81214c4c50a1b24a838e2981e2a098414aed31203b92b94a0d28250b80ea4f052eb4ba939e03a938d532d2ee03b92ad529c18e1cf52eb03894a54a7d29e4ba818e06693214a7d29e5418196532544f03995d54cfc0ee4cf528f4a380ea5135fef0a88b868ac5fe754c953a23d9525748dd222385f9b5f6884a5e359ff70b99fe6e85a536949cae1559e697e3dcd61bf9e31193c64e19095f921bc18e21b531b7e392be03b93197e3c0e603895ad7e2c196785421b06282196f5dc3216c9bd57dad74a22797a506dc10a06d98164b85f6365a81ee6b25f3b1628459517d45e3bd4fd73f58edd4f6c0e603a93d97c8c0e603a93bd581cd7e581494f24e894d3fdc0923fd42772fa82754f5c8964f553cb38193c9588c062588415304a815157dc24657d5ef33649ef16aec05e6ae514f08e914d30fc06230f4b430318b417c5c09282751430ee914163cc95263c5f13129a7991d0c33a1d05f072e1a745101c06e1014a332988a317bfcc6a8f05ef316f9efd7b7c0da9c95edb212a7411ecca6e1ec53971f087da4e55e7f28885ca6454fd73f59e1579ede16824a74d794c7be0bf5e4f382a6d9785c9da7855c5f23b9c5d3b8e0ba1ef8ee1788c0e263950832a69081419ce6a4194acb0428aca6e75e17295a151784cfca9925e0f03887d20c35e0b29081091edcb7e29587b54ead4e61ef93a9778c8ba7965ddf2b0a2111e3dd7a1e359ff15599fd773cd027bd5dcb7a99cce1239d4976dcd02762cbbe7bd56ab39496a90f0e0aa1fc82da381878e11aa2ae0f05d7f2ab8a3d75ecb72138a5ad75dc0da98d5d7324d8a563f2a11d4b7c66219d92dd75bc4fe00784496b6d98679a9e5e798a7026b65d6b15c9b6a15d5d638db9a3174ec96e70141cf88181ce0145d2f0398a6e0885d278208215713dc4e6215d23236868e2245d1f3ac8225745ca860024f871f1a26d)) (q (ReplayFast.packedGroup 6 0x3629eaa7549afa32782027264d8b8738d1e31c8ef6362a36a88a87263df800201b90ba1a08f3e3cd9fc6400a3da3528a226aa4d8b3478d8a7519e7e6bb4ef731c872610b8f7e7a5806e3bd464f16491be377a17668c864e7aa9afa43ec2024b4464f104813a6e7807a1938c721c98f7e01b92d242ec20286e9a8d249d6924be8a622a1969a7c7967d193cc7202e87263df806e6df905a043459346f807a377a17668c813a08a864e7ae9eae2499d5642e9ea28da9eb643e895281d85927a4914e70c50fb08a807a5a950bb27890ba4d589522a6a18293c9851249deae18093fa7f6464f46f807a68c9b9e08a8dde85d813a19389268da910a43e9eb2754a07625496a7860a5de87b510b16685a2750914e6f150fb31c8d1e8daa22a02c822a04e84121c98f7e000806e3bd86f618290fa0768a1a352905e4009fc63cda3da4429d4143ec1d20b995226d29b82254a0751bde5fe1bd96913bde0226df49272499e9e10b8eee3ce910a3a6de8e2c9d14e70b49272498d8a7519e961668ef6182a5fe1bddc4a4c0464f46f822a3779b9e85d9a3204e92ce7f69c4a5a985a21938e9a31d842e3628efa7aa9eb240189628fa464f46f9a3204e822a7f69c4a180807a10480b201486f62c9864e7a146f746f9a3204e822a7f6841201e92ce02c80527798c9643e86f6808a0e143ec07a84182e679681126dd89521c690f9779de8a4539c295a9c6025ac4e9b180864e7a54d8b31c8d1e3624ce7167a17616299a266a99ae33998c2169820228886823cf8f367d78e9a3df8002001819d339c58a46f8ce608b98e9339c58a85d859e66a99ae339993637791be68c813a7f6860266893fb712864d2c9c60203184121bd8756838847e94f8b254c0d2fa2a396a5193d0264b4864e55c4f0725890b9339cc72347859a862459f2cd91be361859d249c926410904a7f39f5e10b8f7e75180021b7c59a8f6459f85d858a68c91be3c19eba7369de666b8c7201e82524c09afe7e88dd67ad859e7558e5a3c08eee4fe459f02ea77a7a8842e3be8eee4018f3a1b785821679e9270189523388ce63248e1e11f875679b46df1b79e9217f95717e8df1682689ba7a89d5610b85963bb8f3a19f88ba70ca16e79b530346f858a3c199ae0949a3201e9de606a9cda85d9302755a2467e8895226e89a27ad9ea285e9941891c58a3c199ae02c91be88de02a3754f0716291be3c1825a09498e93c1c58a68c91be3c1a1a306aa59e01e9037643853e66a4f0785d858a46f850a05e8f06735990e347a2366a785a68919cd2318903672ba262714a3e28688f01898c0ba897c10e0cf9ba1891c5a682689ba71499162868afa88fe4f204762373c19cd6347850a85d9a324c09c52327859a48aa2131829cc64428d46819cf7a3d04f07142a17616291be68c8f068198dd6884a1ce88d9afa7549eb28f89efe3c09c2e2548eee0d8a16201c962988dcc721c993f9873c59a1699aa94fec42e3df806e87ca1ce268a1ee2c293fa0d8a13d88acc963279d4d884da3246f850a819817a88499aa6be9eb202e85a631a903679a810e7fac33e70b50373258e1e22e9fea40d867d884c17a1428c721c9842e3df806e873a1f202ea77987cd8ca865c36263a60677c5a066865a1f26be9e9e881e3e27ec842d87cdf1631c872610b8f7e873c0720d89c21865d9367519aaa26e842e1698eee3ce867e22e9d326f1a16f0cfa0d1819df16826999e630842e1698eee3ce910a19f999a22e85fe91b99853c1c50a85d9a3285ba196754859a48a860a7a3910a3cf8f367d79fc6400a3da3c1a065865d30268c616f68c91be162817a142a1763478c724c0922a160860a3bd88f285ba18b1c98f7e0008e5e8f64ef731c8ef585ee30210b616f7519936268a75a8605fa302c9c079da81114c0c60248a4ef73bd872610b8f7e7a080024429fa28f6472734787253bddd4685b9d41362c72610b4d8706081a9162d1be1628c5f06093012cdc50a873492731c8d89162c58a873468b2548925162c58a142a18a85d8d863179eba7ab9eb67368c722cd821225b805e3bd8efa3bb868a7018e824018f3a22b88ba75580fa33886827a49e6e0288c92160875611f4c5f1428c5e7359cd2733896e5814c5f85d850a3179eaa7ac896e31a9aba8c0a3e97f6c6029a04d87162850a862a17637591be68c8d8605c92d207e9fda7ae9afe7368b368658eee7a48f3a85e5fdb85d991e1669fda3c09fce55c8eee3cd860a4429e8a6ae9cc5862dc8a77d9dfa5868c01361c50a1628dd646f8d867f69eb66bf9cda6ae80a607e805e3bd9c323a0825a03e895225a817a0d88b0a7a8a5d687b5fdb85da18a7359afa7ac99d67f69ab9862e1768629cd26a799d63cea1a34039071862e1762cd8eee3ce99d68624d8768c8d867559af3180a3c9361e176142858a46f8d863179eb231a9aba3be90068fa895225aa1627a74d871628dd668c9c52180a17668ca19673185a25ac4c5f1428c01162da3246f813a3179af2) (ReplayFast.packedGroup 5 0x929ba111ee1761629a3246f84b2120847a2509aaa7539d528da9d463428dde7528d4f08089e205c9355342c25280a89ba02f811e93c8c332938af9250da3246f858a85d847a12a84b201e80ba1a18dd67ad9af679986da7a98a2208081721c9c1167c793651b6c0ba01e825280b468702e91be68c8412826a44e32b9b9e377a42e17f807a05c810e93c8d4e30ea06111ec48212a84b201e813a08a80b2043847a74c833e8cf447b4b3a68a7f69e661d5a10510dc58a10d9cda12b99ad10dc58a193847a32b9a324b3a17646f843637786867359cce6439a9e130962272b9cca2db8c7e8699ffe34246874b384ae12a98c266899861698202288846666688ae250a0661a1447b11e990e1329cd111ec4b212b99a510dc58a193a17646f9a323628436735990e6a78d1e13284c207e85a67349cae7c584667329cc631b86d910dc436162864e85d91be68c84b212b84aa6699986119999a22ba28a32b8b6e06a81721c9847a38b8c291c9c766601a2ae23783ea2c24437362858a193a17646f9a323759f1610d9cd66439cca6a78d1e1308c6e07e85a672b846673186db22b868686f8f3910dd1be3759f16362858a193a17612b84aa66a999e661807610d446717fa46d10dd8c21698c721b6803230c84661c984361bb997a1c3a1f130ce46a1d2997a87c870e59446db63085a6347a4561c8874a65ea196632870e09f903e3ba9fe24008c321b64d8b162a16a1934ce704e8602141464f4f784ae1209935162cb36162459f46f807a68ca59e164c24a6fa458b164858a65a91be06a859e3779dee0609df677e8d8272291be1939df28da9dea27895e1193ddf677e8c723c19dea19390328058bfb254a161193ddf677e8d8231c900e813459f46f858a164996a01e9df677e8d823479c8a094864e1679aca2fe8dd677c8ce602e9d1a172991681d8a1a2548afd339cc729de9c0677a895280c842d2fedf168269dea8819d19193cc722778a0234e8bfa77a459f162859265a80b246f825201e9df677e8d827228c729de9dea10b8efa39ba04d164cb3646f8d861629a3246f8592142a1a240d824a6e8853e70b45931678dde85d858a46f9a3206a8592735990e05c807a7368d1e733813a1939a9e0808a2279f93564d99c522789f1e02ea776732464f733864e714910a327a2121bd464f73386021bd85a2731914e6e845931678dde85d91be33985921939eae6bf90fa0929c31193c59e33981aa46f817216491be85d864e))))) (q (q (ReplayFast.packedGroup 3 0x416828e0b384ba986874a775449310d824a16291be1249d1a8d69df280a80b2342449309284361679c8a16291be1a186da77c84ba775447b36191bd10dc24a68c996a46fa20a46f81aa05c824a68c9c8a162848a74684be77c84b67759df677e8d824b384366b28dde77b81fe4e1443732b8b6e31e8e3634489b2263a2ae1d989d5092cb3646f81aa06081aa85d858a46f843611e9cd60929c528d684927349cae8da9cca1c99a9e3428dde3539ccd1c9c07a08a80b2897424b06a843611e9cda46f807a85d858a68c80ba1a18dd673484c672b86da7338ce66a78a220808726) (ReplayFast.packedGroup 2 0x92c24a31791bd092c43609291be164824a1249dee3778436167850a46f807a77d9dfa3608d1e7228c72162828e746a35a1219df2775a36a26fa77e77aa2aa01d89e234e904a7dc88fa254a0390a3d1be10d807a68c813a1249b9e092859e722858a10480ba1a1810e045805277c8bc2)) (ReplayFast.packedGroup 0 0x28f52692ae55b95669c49569)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(5,7154040715702963204),(16,14179608895631),(21,14869225364647),(28,13491067975685),(53,6977933679333511),(66,105667),(70,13764335571590),(71,26883465353),(72,17144220040839),(84,3840668213714445),(104,41759284),(105,21640823327),(106,88108),(107,27971625607),(109,26218151569),(110,14593398482057),(111,1533938094008709640),(113,16383070527115),(115,979322120102171023842948),(120,14179607584911),(121,211743),(134,4904953263792855048),(144,14389251740292),(146,31990040636),(154,8213379964560009),(156,785105595571998831121),(157,1750498179494460945),(158,25809711673),(163,1059769164133664458038312),(170,7223873149877777),(183,25543392915),(184,16930540973734),(185,6838846670842509),(187,6838365632402564),(188,8670225161075864),(191,19248976242696),(192,63014497),(193,1750392832538721818),(194,1587452561877381652),(196,4902735616621683214),(211,3981272690733585),(213,13080635981883),(214,4331563746012775476),(217,7047889972957830),(223,8776878598490248),(224,19662099985430),(225,19662509981198),(226,9612010123181582),(227,1043558170367718076945),(230,6732192562617994),(234,13286660980776),(240,4494043866082401945),(241,22860077101),(242,30248877721),(243,32405536401),(251,16447757435039),(257,1006322127175255599622),(264,52260007),(265,10277415978813956),(266,10280715588489253),(267,20075359784997),(268,1025597568283200200196),(270,45173380),(271,59853357),(272,23801450149),(273,59853444),(274,30646815364),(275,50672276),(276,10347922430381574),(277,10351222040580135),(278,10351220965264902),(279,20217633197577),(280,10351222040579590),(281,16037322249895),(283,24473325190),(284,30917876903),(285,30915776134),(286,27560855596),(287,15829952974470),(309,4474374150936150168),(310,3101056443290811899919),(311,14317711826952),(312,31061003926),(313,10492233332577802),(314,10492441101620746),(315,10492234943714826),(317,65372825),(318,45701291),(319,23399061130),(320,45176458),(321,45700746),(323,7330466882428973),(324,7895344985958440),(325,23667496076),(328,6696735056362541),(334,23665383469),(336,8495129685755042),(338,6486180192348720),(347,23666968716),(353,271300924698901486188122151),(372,14182002490911),(390,25166254494254),(393,31998188233),(394,850138490570293909512),(395,4295567516517883534),(399,1755653094604706176553),(401,2996169743513440806),(403,5851894030295593),(405,16998316432959),(414,5316783586016496644),(418,15695472822345),(436,59089049),(437,4261783715721736),(438,14387244767881),(439,10351839843208710),(440,3242806748915720),(441,5282166642213679656),(442,93363),(443,47802002),(444,91794),(445,297609487539679305785101296174),(448,16593531788962),(461,8175442374248489),(462,17144228180121),(463,7048852019880457),(464,4186531905344451221),(467,48588439),(468,28641167508),(470,14870032249527),(475,14870032248499),(476,10068167183053329),(478,896327513966534466572),(479,13081444705446),(480,16587347816623),(481,23130097804),(483,4439154939148459158),(484,6697697108588597),(488,6767926801885736),(491,7614007475531431),(492,3664613341934097),(493,2996110820121608),(501,8740687903),(504,1893767567580878885),(512,27412174913),(524,10351223251427879),(525,600638190227451559449),(528,3429003009867935285),(531,13218612853823),(532,22279223282185),(534,24444165672),(536,6415534132065844),(538,8458426757734415),(539,14179574227471),(541,8459665849770030),(550,4331669437105663638),(551,8322989976095),(564,13287601299103),(575,11406619797654020),(576,22276404709925),(577,16518485696575),(579,4331351125388236933),(580,3418182885061137),(582,8738940052078623),(583,23395335720),(584,14595962014340),(585,581410238780397936583942702),(586,15696547383940),(587,15696548432516),(594,4294757173084364426),(595,27567427209),(597,11971014608316953),(598,3981685824983572),(599,1700276840812976820744),(604,41759374),(605,7586881547922321928),(606,4331844944100663438),(607,1876740259131462152),(609,16936316799638),(610,50161319),(613,8671396215729289),(617,16524806543015),(623,16040811896969),(626,15970888681608),(628,4349893976151122568),(629,8741558800706710),(636,59085505),(637,28325467693081),(638,2038869295147262478),(639,3805764098757132),(642,6026877271229082641),(647,4331350711309991953),(649,16589230802082),(650,26222850673),(651,1016014860589587770385),(652,1425851497190273553),(654,32130567823),(665,17141265644109),(666,26881104521),(672,4042487292420735057),(677,8458294955917905),(681,529828845200978394488836),(682,13764311654921),(685,32400315076),(690,32408962705),(696,62740111),(699,17074701262888),(707,50682513),(710,23376993233476),(711,11969020535539732),(712,23376993233428),(713,6731985328592956),(715,15416541872703),(718,1587452352362197524),(719,16521178956372),(720,25684168335),(721,2217760637958548964416),(725,3718155685171633805),(731,30918659735),(738,32400841378),(745,4331350980835713560),(746,48316469),(750,4331877925146140815),(755,16386428559932),(758,1089945952003782355985),(759,1984404021099373068),(760,4903334301642531342),(764,24202299085329),(765,2217327442460668109328),(766,27432131145),(768,2021525594702891529),(769,24202299093072),(772,30254932128),(776,12885191690591278),(778,33349030630),(780,2199205137616995950734),(781,3588775837920835408900),(782,33480606882),(783,22279761463817),(803,28507736741),(826,213845),(837,33349030600),(838,8742243837465118),(848,1549749397164411139404305),(852,6362500580910572046),(859,15489719176334),(865,53811756),(874,2182315153502777873),(888,2784589441151505),(895,8175442374234153),(899,33350868662),(901,9858297366852113),(918,20217631886863),(919,10387101005170732),(920,25954172462),(921,24742805557),(922,7298155903778819076),(923,208749),(924,221977),(927,203529),(928,207625),(930,14315832778760),(931,201485),(933,207629),(934,6026372928535612),(936,524902932689793821971462),(940,217873),(941,221969),(943,3753480931387678761),(944,215833),(946,4902736579635454472),(947,266379987861218873837889553),(948,1750392832935080982),(952,600638189814056498201),(953,221983),(955,201509),(956,17135753573012),(959,174879),(965,217897),(966,174873),(967,3242810910452756),(969,15416558141503),(972,23376050819604),(977,45659499076),(978,24469078591),(979,59081367),(980,8777844702408854),(981,9856644067895313),(982,2272847609628429721226),(983,204601),(984,1876493624525727752),(987,22860087341),(988,19662509981209),(989,13426248470161),(990,208751),(993,9855271826630673),(994,17143556845752),(995,54368941),(997,201541),(998,5858627669931890732),(999,207685),(1000,208709),(1002,15973171958408),(1003,5047133657292357145),(1004,62738063),(1007,213837),(1008,217933),(1009,1025164800434560570377),(1010,211791),(1011,33345865881),(1013,19733113246222),(1015,46224548),(1018,13041441353),(1021,14389265904269),(1022,2181820919266419214),(1023,32124522121),(1024,199535),(1025,208745),(1026,215929),(1027,201581),(1031,17142202322585),(1032,32271074928),(1033,8458287427396136),(1038,529875341137308366412297),(1041,23801714343),(1044,33345866389),(1045,20217631100425),(1046,6836921314907270),(1048,8174891275718697),(1049,6613608760418503684),(1050,13689750181400079),(1051,46487181),(1052,25028816327212),(1053,3429009538486660661),(1054,28494080651),(1055,8777496130569369),(1056,3753161513974903313),(1058,23666966573),(1059,3754043810737332232),(1060,14596634151561),(1061,16934021698183),(1066,33344816832),(1075,1533938095216669201),(1087,3501067281528330889),(1103,6767929781730966),(1104,7190897892338832),(1105,4262747667444241),(1106,25549422222),(1109,8035118279904418),(1114,30247050911),(1115,1750392832942435871),(1127,32405557919),(1129,23130097824),(1130,23665383468),(1131,33344750120),(1132,6520469196968582),(1133,4330716830105901632),(1135,46221452),(1154,25801581108),(1155,63281859),(1156,32004480654),(1157,7659221030466258952),(1162,23668021924),(1163,14319869312144),(1168,529875341137587553456137),(1169,1948551218833166868),(1170,12659028154917),(1172,2182033468608229908),(1173,7469138483677268),(1174,45700741),(1176,59087555),(1184,3609645566042058761),(1185,31319214733),(1186,7472851217065993),(1187,2069643573890423992329),(1191,3717733470827479055),(1198,7046777813606409),(1201,12666437445685),(1203,31317642895),(1206,84617),(1207,4473632454091244081),(1208,32263462030),(1210,7047752504058377),(1215,11978432912009),(1216,2217650646102671923758),(1219,20023913040),(1220,16518490693677),(1222,7050087901442569),(1228,13768763447433),(1230,1913118077396995599),(1231,2069643289109526224905),(1240,7895474917122637),(1251,10464725375625),(1253,8736602373517854),(1255,7895056134709769),(1256,3716535675418321423),(1258,9432437393461764),(1260,17143548970641),(1264,7187526471714861),(1265,3826243860230852632),(1266,8773508116862617),(1267,12530340101672),(1269,33325875769),(1270,20420239881),(1272,13357532398751),(1273,27824829063),(1274,30916562575),(1275,13491065852421),(1276,3717098623224259087),(1277,6521293828852868),(1285,1059491488325995563597336),(1286,17068247822393),(1291,32397155999),(1298,19257708261908),(1299,5318191583411064848),(1303,10311773026261513),(1313,23667744395),(1321,3609012232165531145),(1326,3699591022661129),(1327,17074703682725),(1328,22989314698),(1329,4330326505487098413),(1330,3609011684425080841),(1331,8738254618161215),(1333,7260167389125254),(1339,4330502981410639881),(1340,21384796582417),(1345,2069861580121076435520),(1351,16934030348935),(1352,8458432946446417),(1360,59085457),(1363,4263642637021718),(1364,55918745),(1365,4329976937851148328),(1366,65389249),(1367,2002345645007969798),(1385,7041830011281929),(1394,8458294949892684),(1396,28505354389),(1397,38867589),(1403,15483396236420),(1405,8424486197093007),(1409,3912969836582952),(1412,1921781813005000921614),(1413,2143357926889411850769),(1414,16386420171312),(1415,8385169370675245),(1416,3912966614556169),(1417,2001149307240846345),(1418,5267104630782839300),(1419,1025597638926957038089),(1420,14866804714633),(1421,11978433962127),(1422,896110424189441416204),(1423,25682068111),(1424,6133853018201734),(1425,10492576661261834),(1426,17074705257188),(1429,33339512897),(1430,3681984076846471689),(1431,4042416641282449992),(1433,45656349257),(1434,45173397),(1436,24473325199),(1438,1750392625841323537),(1445,13423693340815),(1448,8458294943588881),(1450,15416546329134),(1455,32275024558),(1456,7473132539513368),(1458,16524813650120),(1463,17068239909428),(1467,16519549735476),(1474,1172921096247883713292341),(1482,31327619733),(1487,33339572300),(1488,7442766772962079761),(1489,9293627406424585),(1493,529875341137308909849092),(1502,8458009464574010),(1518,3826102565609973824),(1539,7262026296771153),(1540,1035020967604187580937),(1541,32397664910),(1542,22859028525),(1543,7895689420939337),(1544,8458432946422353),(1563,4349648509234666146),(1581,17144230548152),(1585,32407134384),(1588,17143548969655),(1596,5638856811778568),(1597,65389209),(1599,524930602805904386298886),(1602,1035021001272032513545),(1606,14311925762056),(1607,20218437193225),(1609,4295601049061874729),(1611,23130361487),(1612,20438913609),(1616,12674084645129765),(1618,144145),(1628,10351840919839271),(1632,14311925769224),(1636,11084274406020),(1648,2143357926891024847368),(1651,2143575159334322085929),(1652,10492577332614666),(1653,2805926620675386121737),(1655,2805926620675386121741),(1659,1921636923615767436297),(1662,84525),(1663,11291505752109),(1666,13768767905929),(1667,59091601),(1671,10280714513697284),(1673,15964967063597),(1674,4185192348230111782),(1676,23666968636),(1677,16593531786890),(1678,6677217972756),(1681,63275665),(1683,8385296055686671),(1684,6485213264769069),(1698,2273063642776066678434),(1701,1108825958293239254543),(1704,32392946220),(1707,13763663172230),(1710,20080191621641),(1711,13218583704118),(1712,5992632336538126),(1715,8777844702417592),(1718,1921998689474551246872),(1721,4331879097008464015),(1724,44912271),(1730,7261745789833231),(1731,17143557358754),(1734,45176461),(1735,8741766574477462),(1736,17074683953694),(1741,6486178581737525),(1747,17072540647982),(1748,23666968621),(1749,2183407727965137433),(1750,12814822678501420),(1754,84621),(1758,20438914697),(1766,1792763079285815452804),(1767,62496963),(1776,7259960828305030),(1781,8385584358776359),(1783,2688407162031191065),(1789,8140671258537106),(1792,16386434642598),(1794,529875304121149777256457),(1798,61164173),(1810,59089055),(1811,17072550674516),(1815,62490254),(1817,59081369),(1818,16587347810976),(1824,17074698109524),(1825,10351221367918095),(1828,17137101790893),(1829,16587345976985),(1834,8386548874665013),(1838,61164164),(1840,11358345694340),(1850,14320000879184),(1851,4263160526942742),(1855,65120451),(1860,8777845780099256),(1861,3753161511290544648),(1863,14958862142806024),(1864,6803252669923486),(1865,738879450250890188808),(1867,4902700982944932366),(1870,529875304437809120547332),(1880,23668017212),(1882,46226090),(1883,15691439756965),(1884,28391767314958),(1885,14505386618921486),(1886,16934028005014),(1887,16385488820934),(1888,13080635955259),(1890,8777501236892356),(1901,17143550546628),(1906,4186670233060145193),(1907,8777499089408708),(1910,45173389),(1911,16591647236271),(1912,6697683821033521),(1922,27969291918),(1923,5047132279674252305),(1924,14536584864473614),(1925,22962928652814),(1928,3320288178654687761),(1929,15836140094577),(1933,33349025832),(1937,45432971),(1939,15903244512918),(1940,9856098070964232),(1941,665327331016819347974),(1950,1425851698781625356),(1974,1533514917451936273),(1975,4186670233060135433),(1977,47802005),(1978,20493313791503),(1979,81941),(1980,12885122160547343),(1981,8495405637407428),(1982,17074703682760),(1983,2021311946117892623),(1984,12814822677698603),(1985,1533409159787852825),(1986,45432465),(1987,147225),(1988,1035020967602979360265),(1989,31327619725),(1990,59087561),(1991,16383207117454),(1992,10455173571081),(1993,59088585),(1994,5984022775561750540),(1995,13837352907399),(1996,32405564109),(1997,65389216),(1998,1035021002921299955206),(1999,217929),(2000,1921456566119264700936),(2001,17144223945273),(2002,14319200804929),(2003,147217),(2004,5378642594998538279),(2005,88229),(2006,16040145817797),(2007,203557),(2008,3175539672419934733),(2009,51730597),(2010,7893822558202399),(2011,84612),(2012,203589),(2013,10765),(2014,10351841726713381),(2015,28494080647),(2016,199467),(2017,27432946341),(2018,11757019470257681),(2019,6274102737269301),(2020,27836909713),(2021,9893142582298644),(2022,14044563013151),(2023,31326310597),(2025,5318192614606395432),(2026,42015365),(2027,91797),(2028,151333),(2029,7331012052806152),(2030,17144361354402),(2031,1244544569842616847),(2032,16934021701255),(2033,203559),(2034,101029),(2035,199463),(2036,33481133752),(2037,31319215759),(2039,30915776143),(2041,7473132541086238),(2042,12733674477628),(2043,23376050809369),(2044,1893942594608318991),(2045,16589228957329),(2046,42017419),(2048,16524007018663),(2049,5388629661773728772),(2050,63292049),(2051,9856648229432337),(2052,61164169),(2054,59089097),(2055,63292105),(2056,53578389),(2057,59064473),(2058,16039726617222),(2061,8423450695245967),(2063,28639063705),(2064,16933632445590),(2065,23801714319),(2066,47801991),(2068,12528190827145),(2069,3027449752200130366472),(2070,16593392079502),(2071,7613455705919126),(2072,33349025984),(2074,3027448872040131490312),(2075,59091664),(2076,17005043352738),(2077,1034911716413032910373),(2078,938299795181423119),(2079,59063961),(2080,18767939905544),(2081,4205497314038876296),(2082,9859944751049745),(2083,1893062500639052809),(2084,171793),(2085,5912387943879447048),(2086,16039733435017),(2087,16593517890210),(2088,1705716888382521411653671),(2089,4331667988211112585),(2090,33481125529),(2091,16035439529609),(2092,4474339380088880792),(2093,14818675486108680),(2094,32124524173),(2095,4294651827334224521),(2096,16934036673174),(2097,14179604701327),(2098,17075643205832),(2099,3242810917794326),(2100,14389256466569),(2101,10464724849286),(2102,12117487982637),(2103,14595412535945),(2105,7366887130079885),(2106,16936052298390),(2107,30921819298),(2108,24607800974),(2109,53821585),(2110,1792258147742279864452),(2111,50687647),(2112,65120421),(2113,49888921),(2114,24202295128593),(2115,32405563597),(2116,10351428197436934),(2117,10281058111080964),(2118,6239131256561290),(2119,8212279915255945),(2120,16452052933775),(2121,13041442836),(2122,27432946308),(2123,8777430504675472),(2124,29167271566),(2125,6836922120737924),(2126,65389201),(2127,59091616),(2128,6019629290724015633),(2129,18772907535374),(2130,59089095),(2131,65389264),(2132,32132915855),(2133,27971654286),(2134,3681986010541005449),(2135,12736899390089),(2136,27432946317),(2137,7047339814490758),(2140,1533938094001367048),(2143,14041901506701),(2144,7047339143139972),(2145,14044990873741),(2147,29046901269),(2148,59085472),(2150,32400839310),(2151,7189451021032068),(2153,16039071025805),(2154,1178087050759530154631304),(2155,5267107931466256421),(2156,38401764895),(2157,31323672226),(2160,16998448837256),(2161,8178677567555720),(2162,8174890463060488),(2164,24202298038801),(2165,13699912116360),(2166,1443442098927313420),(2167,32400841412),(2168,3500961729889246852),(2169,22967089928777),(2170,28506688132),(2171,14595962014349),(2173,31998451401),(2174,28507738309),(2175,1588263248643524620),(2176,7259957204163209),(2178,44898861),(2179,4902701255539038216),(2181,4330505730185798208),(2182,30646815373),(2183,47394352671),(2184,27565316767),(2185,3753896878680609340),(2187,17073763356869),(2188,47270111824),(2189,4349858307372290694),(2190,12185801661065),(2191,30251491465),(2192,23399061133),(2194,16587346243247),(2195,25549696675),(2196,8495406845354159),(2197,3746602165178009931815),(2198,3500820990655270020),(2201,7047339142091398),(2202,53839505),(2204,10281059184822788),(2205,1035018993425958576138),(2207,28496179346),(2208,32405560992),(2210,16524004139705),(2211,5588725115503012377),(2212,33349025844),(2214,31333123234),(2215,65131220),(2216,15420046226005),(2218,31333396630),(2219,16936318898838),(2220,23376455571988),(2223,32400839343),(2225,32123213455),(2226,16513107280408),(2227,12254120585269),(2228,48575113),(2229,30252810385),(2230,1755652461492973095444),(2234,50675348),(2235,23261685905),(2236,47801989),(2237,22187944069),(2238,15969947823752),(2239,50669713),(2240,185125),(2242,7259957204163206),(2243,29046938245),(2244,14820951571083320),(2245,1903624281370101055505),(2246,29046950533),(2247,15695876031650),(2248,53842060),(2249,16592593067696),(2250,50675340),(2251,33471426201),(2253,55937177),(2254,32124524715),(2256,30255718093),(2259,3428586088799426086),(2260,11083872014982),(2261,13079554325549),(2262,6203733590430247),(2263,7323855017498125),(2264,26881365641),(2265,4185614701918446633),(2266,31326309001),(2267,23668020900),(2268,6239682891160201),(2269,53828244),(2271,31328406153),(2272,32407134415),(2273,26883205769),(2276,16592719414434),(2277,25944205452),(2278,2021310365301481487),(2279,14389802781321),(2280,10280714513697293),(2281,27971636871),(2282,10280714513697289),(2283,10277415978813965),(2285,7258857692533897),(2287,1967268544432590345),(2289,16040144767620),(2290,45700751),(2291,7258857692535430),(2292,2272414772104160427158),(2293,1035018993425958576143),(2295,25028816324652),(2296,20218434833935),(2298,6489096157701104168),(2300,10386268704755749),(2301,10351222039006729),(2302,5299826304730288167),(2303,32123735686),(2304,13215362743863),(2305,10351839440555529),(2307,30929935527),(2308,33344815156),(2312,31318429318),(2313,31318429321),(2314,24473325193),(2315,30915776137),(2316,31332588711),(2318,45432977),(2320,17074701294638),(2321,32125836455),(2324,10877021748752),(2326,8212340430670980),(2327,14588969822852),(2328,31317904009),(2329,19662107328025),(2330,31320530087),(2333,30096523834),(2336,5282448598629926952),(2337,11496591528580),(2338,12526288649744),(2340,2069717323639313965632),(2341,14041896524423),(2342,16455287538850),(2343,52529813),(2344,59089041),(2345,59088529),(2347,14595962013253),(2350,54631107),(2352,3805763695026700),(2354,896327230841352891409),(2355,13287603134125),(2356,33471427222),(2358,8460085441431202),(2359,63029443),(2360,32391910545),(2361,6908800123828280),(2363,41759380),(2364,115353),(2365,30254925972),(2367,43323949),(2368,14590177782404),(2369,7047336048251416),(2371,16385489084064),(2373,4186426006743361672),(2375,1996074744839839223940),(2377,16929735394966),(2378,4438028557263656598),(2379,14664681468548),(2383,7507624615810182),(2384,63281804),(2386,11978433175173),(2387,30248890015),(2388,7046786292437520),(2390,59093151),(2393,4331844943832227982),(2394,13766347526788),(2395,14041767813261),(2397,14164004971023),(2398,65389215),(2399,16587347816621),(2400,8671741968487078),(2404,31998155911),(2405,15416541871647),(2407,7189454645172868),(2408,28507736717),(2409,2272847611003360056452),(2410,46484109),(2412,10464725373572),(2413,13288542656138),(2414,14937676148402),(2415,16587346238112),(2416,33483506383),(2417,4184979313552273937),(2418,15417615613471),(2419,23667754636),(2420,4114897349886708361),(2421,7931148401453188),(2423,28641955993),(2424,6132957785692806),(2425,17074703671945),(2426,59853461),(2427,30249676976),(2428,16591643570349),(2429,14595962014368),(2430,2143357926889411858961),(2431,6132957785691273),(2432,3500503713500957828),(2435,33349030563),(2437,33349030595),(2438,14867878456454),(2440,4264879594445385),(2441,23398785677),(2442,3501243961184164484),(2443,7931148401453197),(2444,33479295647),(2446,4902630614198654984),(2448,15489718126728),(2449,11757019470249489),(2451,3753900662279150140),(2452,7188073526886969),(2453,5984022706571452940),(2455,32405564111),(2456,19662099984910),(2457,15903242940054),(2458,23380884757060),(2459,14536653850295825),(2460,53828256),(2461,15490927663776),(2463,16587343872159),(2465,10278585284708868),(2467,12736898866825),(2468,10103418794548232),(2469,1587346799245663240),(2470,6767365236487711),(2472,28507736708),(2473,16931614966425),(2474,6132534844603928),(2476,13753576095263),(2478,17070637),(2479,27567139468),(2481,30253596313),(2487,3752846776486359593),(2489,5851883828957705),(2492,9856649445257748),(2493,14252499100335),(2494,16934022484615),(2495,2291004219652992946704),(2497,63281837),(2498,6677218748953),(2500,3418735867608593),(2501,32274996391),(2502,16518482018832),(2503,17143546867375),(2506,4185333223974271023),(2507,84629),(2510,8776879538801800),(2511,59091649),(2515,4902700979855825932),(2516,55918233),(2520,17068248607369),(2521,1108825958292836601350),(2524,31323157144),(2526,3772200457488108676),(2527,12733407892100),(2528,51726893),(2529,44646445),(2530,43321389),(2531,43325997),(2532,31316056621),(2533,8212346883627149),(2537,1108825958294313782799),(2546,2995146326294041),(2549,32408968905),(2556,16931614962325),(2558,32139216034),(2560,17074839201968)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31286,get4 s31286 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31286 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31689825548cbe9a940f756ea7860bd91ae0d88072904841e7359cda734990e7328d2a186896a02980f639f905d0c9d5ba9e183260d19066138a0ed419d1ae0d883260d18072986874a904841e7359cda71c9cd26439b3a7329c9e34a861a100813203788e609f9065753e17e925a1866c681aa75391ae37a969b5a68c39753c24a1ad858268aa37201e811604386326b4895226489b625c9b822219bd61d69d47128848e72b51af46b95c55a2d68a68b5d1b59a88ce0dd5c9b171963e65e5c8b0d8a785630dc3212f99ae63085ce6665c337369a9e1739cc568ccc9a31a8cde8c0a3a168ada3268a5c271fb98d27f48c31701dafa67a85566a75a5b1559a595a3d68e754424b0929d516f5dcd21499d9d6e0deb27359efe7545a3368c848e129990d6d3deba7ac9cd676899aa7548c6a7c44e63233a7850e9e0fe0ee846e0e993de3985aff6459a3212884a66615ad36be9a8f6a785266ac5a8731a84be9209ab9693d94e7ba98c168ed94e66b85be6305a3373499a61229d4d65edbd66f145c765e85c675585aa769597b7649e9216c9d4164dca6a2afa201645dd4e71484ba74c45c717185ba74158cb3478d3641c8c72734581f293837e2be569b7ee8cc624f89462be568f68b8556714568b69b85ca67a478715e8785581deaa733855669849eb99389ea2789a5d52bc8ca9e153df4f79d5674185be6aa53df4f79a4e16c9afd4f7dda61729ab14bcd68a4bc8a765a3526373285267654adb7668526733445b92594d604d81d628f8b6a450424b71485267414013092801230d8ada1169f1a8c881824f7514f59a8369116d14e77c90ba77d8da668c9c8a5a69d62184860611685826b29d1a2549efd453d4ae3288c7a9268d6623a92627c99dea7be8dee92b4adb30d801209294ae4538de62b694ae4539df2802a01e35e90ba116c45a758514f8028dc231ea49a712914d116c58293c9df63189a3246f9c8a18186124bea1ee7469aca77aa35a32680ae7bf8076116896a3c0996a3bba15a1429a1d57acbc62dc55879368c5930dc24a0048c3642e958556fc0ae9d955873849df652b9a327228c72758858218186127469aca02b95be5619df23288dea9368c39561cda656155bf75894ae3568d5e0428c39561e35a9d94c37004824a30d90ba68c9d621819d1a7229e3612397c277c53fb7d89a493e5c27e0054c3709298ca0048c3642e8d5e042858235e94ae68c91be722860e18186124fe88de7469aca0f680ae5619df2379848e3269efe11689523c08afa8348f962778a0265a885277a55877228dc277b958665a81fe12292d5561e3920474c3735e801252b824a63285823568d5e40f8c7a42e8c362b89df237991be722969a1819aca6c69d1a7bf8182607525b7db925a75a54c30d083222dc54af102841268c513370b9c222789c2530dda322d1dd6a7d54b371048c39250d4c22cd40130048249167d07a141401342e801268c91be758969a6c6860e18181821678dee250955a13d88d638d960630d95f257e93d256190269c249431678dea46f9a326c6817a7588606183813a2b884125a68012250960630d92d244c95be316956622b8d6252b9aea06495e9250cca25b2a49a38d8d662509f262d1459f7589a32181860e004859e23783ea78d8c365f0cca230a459f818859e5818c36582459f3288d667c99ef9004c0125a6859e339569b68c93fa46f4013004a5429c193df6c69dda68c40130048dea42e9a3246f813a68d4013004864f33991bd004cd7a63285821cd9a3219384126c68ae218386062258702142878271a8c7a32183da0d8880601c87220048c3730d84821269cd130ddc5212c9d4d004c67e3cf8f367d7991658a800e0049c5230d9a9d1cdc40a827464f6328d5e1608d7a34f9a321049b1a18386061c0850a31e8df23798736807a4f2047880e19393dd1cdcafa25487365a6880e8b4864d5a6d5c622b96991cdc7365f059177d79fc658a845271458cb42e9d615fddb4e59d57c325095c55abc17206a56a775289e2751569b7319e8a81d9d4159fde2e733870e6df560736c8dba7ac55bb0fda78556dc44a7d98c428778d75027df6e0278bbe4b6a1c555bc61280d556b84d839d559e1360eb54c70fa836d530c2120819a61526da9e6b4870e6a153fb04e94c1124c4926a353df25095b256e95ae570a62256d52fb84f836298b514f1c0922d442c08292150fb25a9de93f1c12a3f150bb6da8ce540fd0aa31650373279f39057dd7e2d6a341055c156001815d3dfc1da0309fc13c1c3e68b54ef73398d8b0609dd9353d4c647e4d3b7df810d342c3e60db44375f497f65f09a3a5ff424b0928436339e72e0dc4c5f62a99aa27b999d2cdd8aa0838e8915dcb3662a81f2630451715d85152cdc1fa08199e9263cb862fb80e618a494322b9de123ee4f227c811d21dc8765ab472730e9fba3908b5a3314687045811e2f1a6f9167c17277640c303081d9164c96a581458b7e09f51124c1fa63a44376da8249) (ReplayFast.packedGroup 6 0x4980710a3c28e6aa85aa6ac428f17085b6741407301c86b21aa869e06aa33a0f1a4968ff86aa1ac81aa8ce83c69258dca056869e371828e37b84f6144a0d668a45130f186ae061802202285111abc03e41e851389fa2ea232891e0c9428f06a83c60a39ad2925840601e8116043a19a0f6955235d8c4237d440768a92d607f83a764399aa0e6c526653407337180720db83721e185e2141a33a00b86ae8d4834646ba3fe68a4347011801e1048dea37b8b367ee907a9408cb657a431f1bf871a6d7407337283461a583a60d1816605e86961ab8dc637280721018dea37ba5a221f9a2a272957628e839a0c7836a1448e3a38aa6a62dc83920fd4513144885b10591550c7dfae1448e3a38a8b720a0831e0ae45131df885a7a18792144439b58f88820e6836a3819fae2dc8e3a1e2487f29a9d8a880440742a91ae68a92fe02ca5b20eca4ee554905a3128df501cc34605e86961ab850a82e8dc635e840637ba5a201c887e296d57627a885a452891d27adaea75085ae764487f82e8dc668a887e9ca8656123a34e741487f37a917645c9fba30e8cb621f8e3a8578b7121fd8b641f811d01cce12220888a82a82ea0e7836201c887e68a95769ca865658a8c6a3be8e6e4018cde30b8c9a34d9d5121fce06043811e2ef951d101d1ae5fd9a2a9ca841e195a15e1239d066aa85b6750888222287221d189720e7810e0d880a2101465771c9c5216b9a9d101c48e7419d5274a84066d2441f75199150d1e0ba06a8346095a7850e9ccba35da3a611d434782e8dca06a815a1ada18685f8d5a1c08c3a32191ae904841e7359cca278973d03dc01203d812796a8ce503dc01203d86b21aa869e06a84fa0f1a4960d18dd20a383a6049846e11d9c263108cbe3308a4e2be94ae0c9891e19587628108df5195c8da1da845b0f6a239049c6b21aa869e13e83c6049828f92581369788186022a2e9049c6aa1ac83c60498dd2925869e6b483a60a383262479a2a01e810e0f6836a0cd88d90a3c24a1aa86b20f1a4961a78d7a20f88c2232905e0da808a808845a045810e2548abe8cd9b820a384a26f5445b6bf95750d1c6b21aa81aa1a784fa0f1a17e925a18631e8dce908854211681260e9815a4bc94ae0c98f262968a8e4bd415b2b69ea9049d3de171813658f9faa06140f700480f61ab86960498dd2056836e0dc87868088412141a3ca00b801e00f80468d4834611d8cc260791ae30c876a1d0880d0d1da2a46b8dea37b87260cc82b9056cdd203d86961ab850a35e906e05e81660568e1237a8dee968834610386569038c4e3248e02330981e846a5a638e876a55d859221f82e601c962a3be8e6e2409a867ad9d9e16e9e89240d9aa66b9072669487f58f887d164dcd67369cd26438592732487f63a9a867ad8c027ac476b1da9cd264384ce72b476b1da84b612e99a50d1c0f61ab8696374906e05e8166056834664d9a2a72695750d1cdea71793de45c9699056d1ae5fd815a195834659c80c67f7a11a53582ea3109e4e37da4122eb880e202876a72b480b09e93d61f194411dade6612f99850d1d7f60d198c27ad9d9e16f9af5195e23a90aa42e02e81160b689b6999434710397f642a888222287561da897255aa23a0d89a3a904949a72a9b3616f84b671c415b68a99364f7412700480f61a586ae1428c7a373a4326e783460db83721e18412141a3ca8e49b0e00781268d897f65a2865670c815a0cca771056c06646b83727eba0221df880a0568e927dc8df62c48902797a52e506480b317a6e69394657220888a0ba89726c78b2a2f243473739b9e1a586ae41b817a059865637b9b0e3408e2638da3c60d1804228f8b6a949888217191710d1ca464f78345195d7f64f785c658f88820e6836a8089fae195878a3f3a771195db9e2d9a07228f804103dcd7a06a80f60db83721e1961e808850213ea046411802e01185821a89c065a3a35202b86566899a2a46b90363848c269d946571e184123739b0e46b973e31789ea1229cd503ddb1a03d825e1a88aca0958232374836a2918c7a808a4324f797f637b9b0e34083474569162459a22645740f76c681aa86186b685f80f631e8dce8e49b0e3168542869a0ca46b8caa32b834618c8656202897221f9c8a34a505f72b924a79a4d2b90486ea5c2480b09295ba72282f60da94c26b684869b9990d195c65625ca0b1195d5ba9778df50d1ccae85f86b6925a18604d85f2076818684182e6008836a0e4a4129dc9bf61bb970903de17e1ada18635e8dd275385ea03d8dee30ea5a2330981e88e86da41f40f706a9b1a1ad85e60c985ea85fa18646b80f625c82e60eba23a2da82ea293880a2be8d2a8be40f746b81aa6c683266b4858285fa49686195ba03d9c8a0da8d2a0d1807a04583220d089929868b72195877672aa41134ae17e86180923218186316803e11aa4121bb9b361e79abd0d1e5168758c3103dd73e56e86da0d180f50c9dd9273185267a340f70c980f50d1cc86858a5a2)) (q (ReplayFast.packedGroup 6 0x66b404330d801241b81260108591245c75a7aa8da67a9475b36b8db67ac45938188bbe37ba5a227289c2093807a2d980be7f4812204383360da404330d906e049804205c819911dc4767ab8d827aa419b0048c368188cf606685fa8558d65066c0128188cf638da1f66e7a29a0669eae7aa9e62360a6de44b419b06684773668dae7ae419b61e90c22989231010cc36004906e01041271d6819a05e81721428012818a16237a84760499a2a107811e045834a38aa6f9049c0128188e1216081263589136561412735995223249d4a7aa9cea7a99d9a3698126348a25511dcbce164811e29aa0aa25c84751d6c19a05e816605c80123458c7a38d8e2638c8d0e5b28f523138c5232aa1360bb8a3e03084772218631066c01230d804306a86ca0958f6d004c042004819a2b48a0d066c0128c88043010840e004819a2b4a4ba30d875a1a784762898dd111dc0120668ad2010840e92ea391010c012060817e10e80120609b1a30d801205f817605a875a1a7819a2b4804211d8dd22b4a4ba2ad894e26a885227a8d7600da19a075810e83f82d213d89d5214cc5232c8b7202da6020434477004818206a824a01085b632685c2066895230d875a1a7816a35e8b1268a8ce240b9fce8fd8722004818206a8c361d6869e3db88ca0ee93ce0c94043004819a2b4818206a8c361d6869e05a80422c489ae2814043004819a30d8dc61898cf22b4818206a815a92e875a1a781768a680426b493de07f909d066c01205f818210e801230d875a24581822b69b1a060816a06a817e05da56a1a78b1216d88523728cba9118fb2056847683f9ad225b81fe8e992ee4cd819a4a8485316d85c21a789de35e8dd22ac8a021bf86ae6b4885225a8f9e4138bae12f8b352ebd56257381964b04b377359c723488d312b6c01230d89161038dce32ba4ba8a6491730d875a1a7801205f818224595b630d891682e8dca371875a004818206a869e281a49e8ba836a23288ce0c9841e247491730d801224587592b2c8ca3db49171a7818206a816a05d8d7a6c6a5aa2458dd22808aca0478a6a0f6836a0cd841e2cd4acb2779a2a2b68b11245e5aa0609b1a1a781aa05a81763738aca281811e9278b120da873e207c8ca171475b0048c361d68dca92e881e1038cba17b89e9242c3623db481f004818205f843a004891630d875a3728a06242a0ba06081aa05d824a1ad8dc616d8dca056895235e858217ea2be17d87026b483261059efe7279c7220790ae4718a764724a2732e89eb2898d75245c01205f818210e875a004818230d81761ad85ee35685fa82e81aa6b48c3682e8dca004818206a815a92e8dc605d817e281a1ea2458c5a1018036045475b004875a2b48dd233e8cf23408bae27a840e40f4baf104903d27ac0120608c361d68ad2374928606a824a30d80121d68ad2374928606081aa05681761ad8d0233c8cfa92e862631691ae1058a0626b89ea1229cda71c9c9e2eb9a9e17c832620791d92ebc1fe28890bd2cdc18206a9b1a2cd9ad202b82492cdc18206a8d7a6c6905e16d824a4f78e1e170a7652b6c5b609286ae1708c9a25a92411d6c0122b68dd2280818206a817605f89de35e8c361ad85822eb82f61d685d617aa56a10e80636b485b61ab83a601880a625a88523e48fa24008e8603f84be7369cd63478c96351475b2eb801205d8ada05f8b360458a6a02f8759107d9161079e661219cd11d6c972004818230d81761ad81aa6c6863296a888616da0aa46b841e0d287592cdc0120608c3605d8b352ebc0120608c3605d86b62b68dd22ac810a06a816a05f8bae10385e617585ea55995b92ebc01205d811e0608c362cdc6b61608ada3748a0235e839b06a9b1a96a839a1ab4b1313f83a52b6c01230d8dce2b68acb92e816a05f8c7a281a3c62eb8dee2b2a22e0b582ce31480512b6c01230d8dce060817e281a3c64a181aa9dc8dee417a41220291ad2b2cdee6c74a3b736852676949eb30d9286004818206a9b1a0e945cf6309eb66bd85ce7a2473f1cf94ca49e490321f890227a9eba7ac9cd67689afa25a84be16f956127acc6e1ac487f410904a7e09f5e21f89ea71c9d9e12f842d27ac9ea6ae9cda7ba9a9d27adeb67ba9af521fda4e66b46ff03194d5164da2a16486fe7a79ea2300999d1bfda2a10b8c763be8e6e24086b27ac896a6d346b36329f02769439b16d824a0e69b4e25a99a90e6e3be0e6990d1abd2627a7428f232981901cc0727a6896e66740f70a389e901cc96225999a5004c01201c80f516bc24a16d85c26b485ae56f465716d8e62107415368a86560549ea673386ae752465767a9aaa6bd9a326a7415368a865617081526859c5264381f60169d39054c6ae754815268b46af68c8c9a6a198a9195deb2734815269945c33188c6a73545b76f59eb116bc24a6b4a72a19585ae31a994e07f896e70245137a99cce12f99a1048c1220cf8739048c10e04781220fd43c70cd8739049ce6e4018cde32696a66d64073) (ReplayFast.packedGroup 6 0x18a23a82f80ba71786ca416844d018c0c2010801230d806206081aa05a817605f86be10385e617a9ad2717956630e8cc22938869018c04206081760048c361af801201081764e1818206a83a607180c22778c3616085ea2bb9ad271780e20f085920188a02144424b05c9eb23609eb5030c04206081760048c361af804206081aa6c6824a071816a05d817e2778c3616080c238484f637a835211683a616b85b60e694ba2458a021ab45af30d8042060817e05d816a6c681c603084f637a835211681aa0c9824a2258e36389840623682e2191872e0ee92b652882aa565445b8dca0d6047863200d803a02f8bbe2148c590e6c5b6170824a68a83a602aa7650d4c1c630d80420609b1a2b281a9030c04206081aa6c6824a004835203085b63699cd61239e35030cc3600481c6010835227581826c681aa05a817605fa60e31e8c2a345a6165928ca69bda2ae84d80c227a43530718c36010818206a9b1a0048aee195801201081c630d8aee0609b1a06a8c7a59289ea8dc89b1071c0420608c3600481761b2404330da5aa01041733638da67ae40430048352010a7160d48c3605c825e00481c601086be05985c625e435330d817209780120e6804105cc1c6010801230d845a9c580420718c36004845a2cd835208c8f7609385ae05c81aa05b8dee37a9b1a164892e05683a616d8a46272982225b98310d4cc360048042071845a9c5835230d801201081c611686be059817a15885c617384f688e45cf30d80121af850a6e78dee37a859224b8a4627295222409e950d4db9e30d801201081c6116840e0048c361af816605e85c616ba23a02ea42a0458bc20f6905a1fa82ee0d445c759ca0fe84645af0048c3621d85922bb85ce2308769164c40e86d445b1a385ee17585ea1a681aa11d815a6b483c24dd8bf67c78a950f0c1fe0e9845a3db41c7010801230d81c609783c20e6c5ee17a8979071c01230d83c2004a062010840e30d85ee17585ea6e7847637b8dea9688c5a2918cae16480f67aa815a73a9e961ac887e049c24e01ea56903dd82262640430048c3601081c60e685ae05c817a04980f6171a12e2c289ba2ad86f639088da38083da66492e2835803630e46f71bd8c35171c0122cd40f7049804230d85ae158817a05c839a071801203d85c62c289ba10786f7233875903dc3aa55c83da232999203d45c7049804230d85ae158817a05981720e6801217189261bd8ada03d46f75a486f6772881e8da88ce44c49272c48ab51bdd3025a445c7049804230d85ae158816605c839a071801224985c61bd9dca38d881d249c8c2232881e65e86f71bd8925207e6de798475b13d8dee0da9f7e83541270108c3616b85620e681c6289875a20783aa232812657d8a59049c12655d481f26d80411d6cc36004875a57d881e0ea957223280f5289c39a0048a262cdc4762458b133288d69289c04230d85ae05c801226d83aa57e83da0d888ce40993d26df99a20be9e6126dc9b230d475b30d80121d6881f1918e3668a475b0ea881e55c45af30d85ae09581aa6c68f6d16bcc360e680121af44077619e6a1499cad0e6cc36010869a1a3a496861a17e06a81c600484f637b9b1a30ea5a28358406056839a1d68ca211d44072c28cf686a439b30e9b1a06a8582384815a0e6a7fa17e9a2a16b439b6c681aa1ab839a0e98e3633d896619195d9049c5c6049840526cc6462339bc663a848a6e8440723283a9071cc36004804210189d60978b022c281c641b89b255d826a68a841e26d88ce857836a0cda68e201897a7938d6909ac01230d826a31e964a04949d711d97c2245440730d906e010801210181c621d89b30978b022c2893a1af8b12059817a26c8c7a9838c2a985964a32989d625e41c70978b022c2893a1a3a4960719e3668a841e01e810e23387420da41c7097868e861a17e2c08b0a24e826a9fe81c60619e3602286462338369101cc3641b84060958172469440730d906e010801210188762898b131af816605e8ab678d80f668a8adb02c810e841a5fd2adc8c2232841e0ea4a2731e86be345964a87d85c64f788c2232a20219183a9101cc3641b8042004868e06aa17e861a4960568a262ad9ad21018f6e01e83da0434ab71a3a37268a9e35289d06e1a381aa9fe8d1687d89ea04d85f207682e68ba49eb2b28631010c01230d80420f045af16b8159275e5a63d6494f2a7965d0f0c6ba05c86c5010c01230d80420978b0a2c08a06253a12e1b2817a37b8dea968a1aa275897a17d8d62561803604383c22ad8a2610789e9275c5f296c81d20f086ea2ad841e1ce89d638089ea7894ab70ca8e2a8304a070048b0a30d826a2538cf633f8e2638d8a0617d95860b88a2627a86472ad864674c4ab72ad848a9b99cad2add90e1219985289c4165d391f647488424634a072c0897a17c81d20b886ea2759e2604989eb44a8e5244849d7241974e7969d421ca9e29253c01281841270498d827359d5212299a9049dd56736848a))) (q (q (ReplayFast.packedGroup 6 0x1fa93821c98d391fac7ea25f92911facb964a6930a4d7934a0a880ee3d8463f060a6722338f8e2438cf90b2d4f28a342b31fd87ea0f682b21aa9c6a75a8892554860ea0042b30f69e461fa8d2a71987f60ac88c21a383aa389a2920b2974a3c986ce144953e910818e18fa11a6b542cb0b294ce41d8b350b2ce2e2cd42b371987f68a487f61fa83da7198e2634a82b25d286ce0b298964de95fe19c9be10b2d74a227953d0acc7f61fa83da7198e2634a836a0cd82b22cd86ce1449b22720835e0b2885e6f898e20848ed138bc89e6c84e2724697a536bc17a0aba3950b1d42a4c5978e0b18c51362e21e8424d470b0a08a7c3838134dd79a1c98d3534ed3724d693462e599c134dd77e63c978934cd4ee63c95d925fd3564d08cda03b897d34adee60da4d1f1a38cd65a04c2730998f933fc5765224cfb7db857d33ccbb29474ce7521a5fd337e04a11b4cbf52d81a65834ca74eb81a65254c5f0b08c532fa8a8e9324c3754c89124aa4c33731870e78a4c2f5a592e1309d6ee562971e33596f1300ccda5de427709d98652f2c0326ab46cb2a886c92ebca765f942df21e82dd2e5e5529bf4b67380a0e92cdd74e3919751246c91a5ea4abf2af89c9297cd5630e426709989c1296ca8e296497f2fb897d27eca5e27e463302c86310d9c50a0d946571959e35066c49a0664b13021a7792bbcbee6d547d39749091173c8261f440f717380f5253c1ea253431f1c4831d2b7c05a4ea46ff17a86fd031c616031422b08a938d2b6ce023d4484320888412b2c49a6a54ab7122962d246ce465eb41d3074810a878483724695191f4c84a19487d220d4a832de97b9296cbea0518779292ca9a2a397b127ec6660518192276821e27e8ea62f59741289c84a20d4a073bf966527add723ee462b2df8629275cb9a2fb82a223d9f963eb49b72d3a00d26cc0e698e49978528a4925ece060b687f21e249433789f461ec48533d28851249c7727d38899245c5f21b043674b7865e4e0403700d803a0d940370d985b6006803602c9569240cade285489b29e8ec921fcb9681548775fa87ce5b6485390097350b7c2de6e6481f2a780e600286c265b476b4c2a7ca4dc462b2fb8629138c4e24fa475b0efa13230747271c980e203a94551c9d34603b92951bdd3da57746cb2a2931d1acd2c281692c918cc2ea0b6a54a043407301c86311abc76281746a72fd9375195da4646b428b0a286ed124c4925ac46337a999a225a9e95173d80e2a04447020844502fc0be27045c723b9e09170e71a4df45b700ba26516bd32e4e28e4e4df459f250996a692820a77b4513144937d165c02601282b9076c626076459301f8d3915de2ca52545134e18e464e244935aa967511dd5c65828e52580445b26ea0d1031c22e0314043010a469031c0c60e5a5e1034c9ba020a569010ccae90880d2010444f15d93f910ddafa1469ab1107c0e663a43c31249be90e6dd9a8d79a610a3c28e8d5435316a963e7a3426b7a381c758f9c2d02dc0b6425419b1659fa639641233898e32048415338b8e3e9df81232658685033cafa37440430338899004c04200480c33398785018e5922c1401301080120188c3617580c1018c04233980421e18062004844e0108786018801230d868e17883c1018c19a00480421e18062030c1c60544063010878610480120188c3617885de0928476717839a8a686922818cf68c840130108ce60308c3601087861758012818845a30d801281880c20108786175835278d40c30108ce630d801281881221a9869a0304123004a062018804230d8ce60db837223288ce2759e36107812209a40630108ce610d8062010801230d878617585120db837237b85060f59079144c5d6818845b1a984f910dc04233980421e1806230d85d600486c610d844f0dc8dee13d859d10dc01230d8062010878617586c62bb83530dba3ca0f688ce4b885061649b7a1da434765399aa14c98a9018c062066c04233940630108c361e18062178819a071c36e0dc8346141419b30d80421e18062178801281881c6066412319188da0cb8121066cc3601087868ce8061048c41e191811e26ea11d018c0421e180620488153104836e0dc8dee37aa3ca1419c5e0d4412301880421e1841230d85de7178dea30e9fba048a32233da581048cc3601087861779c5e018841211380121a38dea7ee836e0dc86921428e1225e819a38d815201f8121066cc3601087861778062113869200485da1a3a56625e8dea37b83720a49c5e104872606695227d28435113cc3601087860f0c5de717839b104836e0dc8dee37a85020d4d07a3169fba2f183160cc8f51071c6a6004a062010878630d836e2bb83da23385066de8645030c04213e8785018c0128188042628989a0db81a68ca9545010c0623628041018cc360048042060817603081c630d80c2018824a7f59c5e164406301081826c680c2010818205d801230d8062071c5ee1af4063030840e010816a05d81820048c36) (ReplayFast.packedGroup 6 0x285724a2a1260a5442b073955a13482b2465850a225801220e8f667f19f5e02788d61ba857642e842915cd3b656092b2420957910ae3760bc8b0a0c18dee87e850a15c9cea17f860e3af842a72d9c8e7169ca665c9cf515dcdea0d6c35a31642b3134809e23888d607386ea13d955a15d82920d8a5ce37b8dea5749f7e31682f22c1a1fa8598b0a9cb856e17f82b24a2937223080090accb0a1448ebe84982b2201937d15dc6ea00490ba0c745132308a964df44d30278892235441b10687161c29e1d106db661be9b710c7db360c787161be9b310c1c8c22a593050b7ce0274442cb6dd9b621be9b6d0a5cdea461918a03a96ea0bc8c5909dc09e74841cf02781ce97c8296627829602781ce96f83ba0f68276933938a55282a60c142770b78296073809e96f83ba225954a2e482750a5c2de073809e96f83ba95f883e97c82a60a5a4ce0b2953e073809e97ca5be0ee82de0a5a4ce0a9a57e20f82ca7da97190b2c1a653f953253d94ea0b292a90b7c1ce027a5be0ee83da97c82969339496329942650194164e9429707386aa0ea41cf0a9809e07383ea7198c1a9cfa1920898a5297d82960478d160b787261069e221f18c25106cd1634e93810b7c11e34587de788890d0a5c11e345929a0a58b3694184d1073c2a6027a292073868e93387ea238889e0f684190a9c1828dd8a123219051073e29207386ce0a983ba0b78512910889e0638cfe027889678d8b6603887c623287ee1bca5ba1df85763c9998a6b7863258c45770aa85751fbc032008963604398bd0b7c512910889e0638cfe02788925339e3603882dd1b3c3da0a9c7ee8a441cf8a481ce0ee87ed073e2920738cfe9108512227818e1fb81a65e98ffa78d41cf8a4809e0f68dae089a67279187ca2e982d283f836e8ba89729d48d2a0a996728a79cfe37d8c4a41681ce1b39f2e2c095221b84ba702783da791a672236a442144889e224818e80f8c2e0da8df631296be4169f2e2c288c22529ae12d9c512227a442063a29278d86421f180e26b18ce66594b537cca10d2c1c1823e38b062834aab37a8c5a6c382f23758d562be497f17198c630e42775ad938a09d97ad253e31a8c3857d246c09e224a57d230d6a223048d39a4a661231c2f6038908d09dc2aa09d48c325398322a19851201c2f64e7908d1fdc17a98a438f8939a890a7c35e5ba838e5934297523872630040170a7829600547ef0278ba91fac09e1a388d11b8dd3679d84a666346cf02c905a43f463f23b88ea270462f3c68f550ead25a48a43372ef8b650bcce022ef9acd0b7c7c66b7998a9529991089c3aa238809f2c3809e0ee836e791817a08987f68ba83ba37b8e3a38a8dea89f95d201282de55aa5a68c7a0c50acd3be4f193b64ee86ce792422702783ba79182261aaa67e09cc50675a4227027a0fe201809e8baa0fe841a75271989720cd88c221ea10259ca29e4189e35027c2b208986aa9c182721fb955a38d8e3a38a8dea75a8de637582f210487022978c3a48a809e2be43071fa97ad09cc2260ac86e218f953e0ac82261b8863e9c186aa1e5827275a84120c188c64eb891a37c897e52c92a654b911253980e22a3a10a316901a40a8ec23ad8f860a4837205081660859a36141818a18b497f4eb8b9232f92aa4469532316a10a3148e0a40682be2d4900a3888cca3368dd65498cb6810491b37d8c7a3798a5253aa70a54e46e31aa83ea201830675a463f089a7061aa82b275a841218f948a4df86e237c97a6627835e58092663fe8d46316818a064a59661d870248446e30b0891a57f9882615971603882a22fb86e1246c2c2616988673b971918fc22609c86aa75a83069c182b21e581a64e2897e32f4307791a5b671a42c72fa8be661342730ac8805089c2b208987ee556863e09c953e53d93ae30d94b509cc22618f955a1fb82b21e58dee24682c697297a6522960209c98850b1c2c60c182c22aa959e31497392aacb9286c8eda0798ec24048e1687495e50c1c35e2e994820c1941d0b1d5aa0b1972d246d37292293160d7929a7c19309227db2254f441b1068512627891a1fad4966198d8a5d4441b7da8e465d3889e5ea42270ac863e089841a0faa13e3058c1a2eca28a23ea1fa34692aa4ba9fe6671441b089953e6c8822718f82b21fa82260faa13e3058c1a2dd8bb28a288fa1068aaa0ea8cd257c8d325784cd31bda1c92aae1fa1e58aaa1c98cd2617988a63c9835334cc029a598fa872818e3474c03519947e5158cd66704aab2aa8b36038983a61898f26234b37518947a51480ea33699c12aaccd297184d35b0a5fa516441b56a8d363008aaa63e422778d82b21fa8b3662782b21fa863e3898b360d7879633f82c20388d46822989a616a5963b186723348a921a38f163ac82261348142106857d2cdc63e1e59e3615dc57625fd496317986515dce4615d8c5e618463f99c83ea18f47eb0ac85120faa13e3058c1a99c93722eca28a29488fa87e87ea4b5490f4dc87eb)) (q (ReplayFast.packedGroup 6 0x4ec88ea02790ee446a32e89a83d68cd8856223a4ae70d409f23b810a0139ff645d981606281b6499911a89a8856998923e0798a6629f89f5013d0d602782d2483835a054802a013804600e8dee495922648f920643391990d6c10a23a9db5027c09e43b42d302790ee9378bb69568152481a4de0b490d623a810a990911a489835a1ef91990d6c2c28038eba0798f72477432b25899b90b4c09e00a803a04341d70a89e51048d22e5a58a4e372803206a802a3118121054c032011850205481d6089c03206a9dda6d441d723a810a00c8152861a1de0138dee556809e3158c4e3119dda00495d21bca27e0d688ce0c7415337b809e5748371027c4f6075a32e02782d2054913d075c3b20f6809d074c8b6004409f074809e04288ee0118c4e00e81d648b85062938d6a3728515074c02a013804600e9cc2089a32e027857e0744227027804e00a804600e82267308785074c02a0118c4606a844a14088522218521060c1aa048c44a836409f311809e060802a1129b1a04881aa11f81528cb84f621488867079ba61479bd9048c10a2f1809e048847e05488ea8cda32e0f681d10c6cd4e199866242d41d3042818206aa4ba2948ab2074917e4628e5246441d3214801220b8319048c3de99d409f93c81d211f81520489c5e0629b9e294804600a8186050804e00e809e0ca918a00490a622888b658e432b00c917d074c47e05481226e78a52011802a061803223aa336050a32e63d88520c681d2004431b47c910646891ea45b91c1074dc5e0629b9e29488b615b882208791ce0e29101054c02a0138c560748971048c47e0428d5e04885c605488ea9348e3693c832a86a4153011802a06180328cb8886214804e1bb919a011804e00e802a73087920c783622ea412311f804600a818623a80320428a361b4919a188861e17e8d5e2f1a32e00a804e0118c4e311803a2148122730815234381161449ec6418800a7af896a449415323a802a23b863e05489c5048e32e01386ee2f188ea00a88ee13f851218f89c6048831a804831e1e444ff7a19e3e1be9e7111fc47e00a8046311854a06084fe06a844a6d4454b11f920e06084f61b0447f011802a0618bc604288ea23b803a1529dce045847e15c922d15bd0a620890b111fc10a2f188ea011802a061854a7738c4e00ea32e11f804e23b9cc2045856e15cc2d20ec8b7238aa1c115bc03a00a811604288ee01181d62938dca370906244e454b00ca32e30b888284144df59b94fe2159771134c84a21194d110ac18215e441b3608d8e7b34307759848a67642df3678db27b842b37b799ce7d099190a7c82a5dc429714b9a9909dc276679855a6a94277154854e67c427309c85521539a0109cd9f61569bb5099c266273422717885de71741cf1bd92d500ccb0e00c409f43c90f60144033027803296f83ba07380321aa822672483a9089c1ce00c809e95f86aa556891a9c19d6a104860a183897e7178aa900cc1ce00ca63202782721a383ba13da0fe888836e8ba90ba089817a37b8dea0ae9f7e16595d21648282316846e0bc8ada2c2851238c82b109cc03202783ba2384033073955a00484f602782767248dee30b8032465930a0a59f7e41e81d609c90ba1648dea7eb8c5a0bc85062c183062c296d20a788ca08996120b7995a20699810b7d4a64ba429f381a5ba0b8a4323904273073955a09d80324c291967248c2e13d809e37a8c5a0bc8b0609c4297073955a09d80324c291967248c2e3818dee13d809e8dd829618d8dea31682f20c18b0a0a782c60b7841a90c8e4296e88ca0da441b027877e1e288ca1fd83750b7c11e13783721cf928a4ba8142063a2a21de42978dd81ce556827600c930a4659c9230b84f60278dea31682f209cc3062c28dea30b8c5a0bc811e48a8e8a7db9b6a1cf92ea952818e67b403307382767248c2e3818dee13d955a027827242e8dea00c9f7e41e85961649fae0758c5a0bc85062c18b0a1449fb61cf829690c8e4296e88ca39942970738e06027877e1e288ca2d882260b7961272a85ca16f9d0900cc1ce027827237a90ba09d9c9230b8dee556801213da3760c784161bc8c5a00c802258d836a0bc81122328b0a2168cc22909522137928a0a59b8a8498f250a5c71e1c59cb509cc1ce09d9c9230b8dee13d955a02788e209c907a0d885069cb856d09cc0128dd8dea09c854a0c7840a31682f22c2841a2308a9636f937509cc6f200f827109dc1ce13d82961a390ba10a8dee09d442b073955a8dd809e13d86ea10a829613485760bc8b0a0c18dee87e850a225801220e8f6a39b90ba1a3837273a889215896d215c8862760a4468f79ec90a7d4065b394e20a7971115cc8925b196d22189e3e79c872a75644d3428917a46190da4608912447442b0a590ba1a381ce1ba955a00484f60278dee0c7827741e850609d42b36739ede1b884a264f427715e836209d4297073955a13d809e13482b2465930a10a829237b85767df82f28598b060c18b0a) (ReplayFast.packedGroup 6 0x56c481f1549969202c5de777478f08f86c516dc0aa19e991d143c2da1fc8e062f1878d09ec80a09e436731e9b1d057c66605741e703982c207a8366079987e057ca9e25481ea0bd8aae057a3422078b5a16d8d6e0fc88d2860808214341e72268ea60798fca2824a43258806a31989e62a9485f13f84dd1b2c74a337447f1d587f900ec03a1b2847d00ec85e4c98a9200e485f2a38a8a4ca46cb290885e18986ca5f4485f2178bae4ca4a4300e97ce189885d28ae6a60fd485f21797e229e9325217caa229c932118cc85e5b142b73548bf1032c2b618c87260328729142cb7a2e4940113dc05e109438b93c81ab06a9722601838a5ea41cb072861d06ac01213d803215c9721013c50a013402b00a81a9253c94e06a43ab0ea81a90a9c2a606a403300c81a9289c50a86749171428915207c50a2074a1f142a49527dc50a74649c71429d6d26ddd6a06a497f99c81a9246c50a890490f142992d23bc50a2d548eb142a795235c50a45048d31428bb9230e70606a48bb142a21913ec50a13e468f1a381a9227cf8e06a488f93881a9216e43a06a4857142a59d211c50a918483b8dd81a9201c50a8b147f7142a1591fbc50a81146c31429045159c56606a456b15a81a905ec17a06a455f15781a9158c56206a44f313c81a9059c16606a444b14284491adc50a1ad46bb14286b91afc50a1af469714286c11a4c69606a45031a481a90fcc50a14043831e5a0cd08dc2ea9994183060803a0e093860f9823655143834e1a4f284e83e68b59a0e52498a25cf988e0b09cee5c8418300e89f260e803a9cf988e00e955a62887ee06083f21fd838220182c255397210e0cfca07983ea3068a527198bd62f48bee0e094622aba14251b43830fa8c1a29489f2719803206a82c2039838220f88da23787964538636803811e6358ec663a854e74747f71fb81820fa8c1a2948c162dd8fa63ae87f620182c20398f568038b1681a480771994911fdcfe60fa8c162dd9eee2c847ef0fc9385060dc660098182551403b5c887ee00c81aa00e97a11fbd7225ff838a5e8442b10a81a91fac50a59a47cb560958a069949d1e8cca633f869e3c9479f49f93be03a94211cfc5be1cf479300c9f55195c6564b5458b7f3858900ac02a1fd438f00a838d1dfc02a297472b00aa5a51c9c02a55a46fb00a95651bdc02a6c3454300a85411b8c02a41f46cf00a9fb91aac02a84d46a700a90fd1a3c02a61b466300aa3910b9c02a0b9463f00aa0f918cc02a94f42ef00a82ed188c02a926461f00a905917fc02a30e443b00a8c59014c02a01443f30fc836e00c83f230681aa05b825e6c6843a6d442370118c163068b6208d839d171c02a7fe9059165ce667b992c515fc55a72f9c62127992115ec55215e9996121994515ec4b61229d3d15dc57615498ba12d9a5515dd8a6681849e684457320a8e25105d60610585521569a2115bc79e1f29731152c5521569a11148c7a21e787ba1f1941113fe69a546427b09e93d6570447f8858a1e4c943a300aa1360e8441773c854e69f427309c99fd104c416104847e2988a76614447f1a984174d8841629c8a7a4d444174d8934e2a89841104d8722fd8a8e61143d300a833630e402700982d30b492010c6df0a06a40270098bfe465838a476404b1ef882228940270b4919610483d20d6802644591da4808636208835e3b8a4f243a402701280260c644130f482d2105883e4659202476884221291ba95391150f4d1860b491ee472838b20880110d6c40a1048fdd0c6c1220ef95ed0b4d19600c81aa476882a0b480110c0c52e72f42d3312955a9cf8df506dc3ba3db418779181a9060c3d284f802a0f48c162d88c1a00c80464f8839e89fa0e621e91422aba0c5054c2c299888d23b688ba82d41230ef8369042e2ee06a409f00a8412896404f10e808e145403b20a801100ac04e49d802a00e815228a926d00acc563138c46789902200a809d00ec03a9978109011c3be0db403b00e810a011a2822b0a00a0ef9b9e357922d011c046027c04e42a404700e802b483802a0118c4600c9a4606185028ca809e1a78181027c10a23b812100ec10a027803a48d8f8e47581aa06d801220a919106dd1d623a810a7e490c6013926a2ab9f1a93c8152712921a43891fa36a910d00ecc4e3158c46789810a7c9804e00a803a929a4f2044815206d8f8e2ab81aa0c68a2a48790ca20790e506dc04e48e8e4a4794153042a4a600a804600c83ea3068aae0b4409f013810a00a8c560118c4e31189de0279e267c98d06929a4f206d815200c83ea0b4c1860db41b70138e4a49d415300a803a044804e23a91fe47a91e243790b633388f6585409f0c0810a497924e7c9921a23d8c46313804e341926a2e0810a23a802a00ea4a693c90c604490e22a180e66718e1e99a8fee3fc9f3e39c89b6350404f027926e3138c560138c46789404f013810a2b1a14d027c10a970809e0139a46481409f01393b2489889623b810a0139ff645d81b6)))) (q (q (q (ReplayFast.packedGroup 6 0x48a5a1f0487371584a664447c3214888621ca20a15344d728e84d51eecb52004454f15387ba156855268647bb6969cc515bca0a4af428f009869215b99fa0a3a20a0c047a7004879b20b818d15bc69e06387a615b87ba1f0879a56647a71b8852115bc56e57087a65644a9b04784060024a97292a4912a4ca9a8c54a8b0a88f85296e10617c897120dc83660049f77ac94ba7a7481f2079299236c3ea23642df5868dba0b7479f27d879d22ddbf222d9c2127dd2ba7c895a50adc2b601149130db82e60da405302c8051237c3ea00c836e0daa20a1fa8f6d224c5ee1b1486f3618a1115cc01215ca2910aac2aa4c2486720a818d1f2c3ea00445c701e80320f683e26de93c10c7c18e1bc831d153dce669d854e7a3441329484127c7851115fc57e11244a379a84a2754457f025a2f50c9c8720c942976b09a8e1548295056c15a15f852e1549c7915fddba1479cf115ed90214b99210a5c2966b044cf7ac99aa1339e6914ada7e14a9db9049c12695a80821e1454b1529a421569dbd152c52e14a9a81142c25e306428f0a39a51135ddc67ae851e74042b70b98121065c86e54d819653441a70faa13e2d480321e4a00a71981a61e182b60da41a706988e10a3c54a695854e72f41a71a78575068c50a191418f2a28032068818e9e2a78e00785c6606418f2a2818e06880320a384d624681a50a3ca8a00c81a209c427709d9c05068ca8a0fa818d00fc03e00893c1063c57a068818e2a280320a387ca219857e9e3801221cc87214b851e739487371d855276c486715e8a8a00c869e218c04e3f747cb0a3857a2a287ca1a78fde0238a8a9e280311f2c1a206388910a3c57a068818e2a28032145869e0a3857f594886253688665ae457b2a280328828a8a1e4857a1a791bd15eca8a15dc4fa00c450b15d857a15f42b7022907a4f041a32a281a250b80328baa32a13e808a9e28f6d068c3ba2a2418f2a2a0fe06381a20fa8a89068c18e0688a8a00c82b684f84fa84081a70898a89068ca8a135818f0ad94ea2a28912068818e594869e21ca24a72588de1e587ca5c682aa069940a31796fd063ca8a0ad94ea00c8582063a03e84084fa2a2818e0f682273db8031063c9120638a8a00c863a089971a27d8a5a5c04227244818e2a2803216081ea068802608942b753a8a8a00c891207a81a2009a71e594818e55682b6089cb8a95084fa07882269e3a7866b082aa232801214b8f266ad42b753a89122a2955a9c79652063803218e98d20098dee29f82b65c68a8a00c89121428a590adca8a00c89125b996fa4ff82c218e818e0ada1462f84a8b06896e129ce20a3f7491306896e26919309238c03288291bd1eac70237544d71a79c660fa955a13588e1068ca724c281a21ea8bfe2258026904801222c88a237b970e29f940e24494ea9c482c25c18b8a5c08c5256349131ea8bfe004a6ba06882ea1ea80262258bfe9048dee5c388c20f497023fa96f5068c8961ea8bfe904802637b8a721ea8a8a1bd96522308912068930a53a96c65c3967a5c049131ea8a722a288c24c296c65c0940e244958d2a2c7aa2ffa6ba0044a7f1fc86e1250c0261bdcdea1bd868d1ead71a29c841e4c294ea1ea972693ca01e50396f603986d65b447ab29c841e53a930a63d8bb6970a14e50397062b996f637889421ea8e065b14a7b5ab837129cd6d2802801220996ae6a890ba46a49f72e48b8e50248b322c8011089c22614548c707a88c527ae36e3f7498f2959245253c0769a145c70fc8031040c3d604085c60da4253094a0a5161c49a16148d727d803118aca6223d862a08181fa27a9f29200cfee4858fee3f08fe63f288f62fba65607b9e151edcfd6998462b1ed81f218a453b93da62e9759f8614e894d107c8d6263812201181420a483be84f8c16306a0262d88a520e7818a10788024dc8a725208a7703987da7494a730efa13e200919e60b48034678a72235898e107934a2d488020efa026467945a46783be8a098262fb8c162d8839e0628b7604882921f6a2b23c78fe62d39e1129cc3be3058b62048839e062919e80980368a088d6263829229c8a7a3cc8fe63f29e1629d947529ec3be7cd8b525954a731078b52235898e20083be3058b620e7818a04882923cc8fe63f29e160efa2824db441f2d4812201183be3058b620e7818a467a02600d8c1a2948b768a0a13e235898e05082927cd8a7229f841e4d68a664da441f29e9466039841e08588b28204a7f46783be7cd983d29ecf323f98fca785947229dc0e663c4a734dc947e60a984e79e9869235cb5200c8f4e235498f26383be84f97f9263d32e46797c601181420ef8b5281fa28251197ee26397d9299c8f687f4a5f59881965d749971239939167c08e020859d207d3a24fc9391101d31a4a04303101830271b855276343031478301202c0ea74545472b08d5e202899514fe166575811109ec27a5b7453714d853e207990514fc53e151990d14dd976648853666a4a0b56b8a86) (ReplayFast.packedGroup 6 0x7ac84b631f8042254895a1eea002754848a29544b76be9a6a7aa81f62659e9e285965a2799f1e4d340437aa8c7e01084b61229e6a75485d632ba46a9088b6e1d9801a24989868f140436be8a2234f89962959d5217586b20104aa331a8c9636484be25b9039298cc1e0044a5b02b85ca3a84a5702b85ca63f49ff0d89b85265dc2e263c3e6004495b7d6892781b8011245caf200448b7754859a513991d227c496132853f75492ce7ac40ef04780ee66a423b02c823a14f48932b1885d0d3c34e59f443710d9ac921fcdca224437f326a0a233841a346f88ce8d481a1014c07a04d80510aec24e05141bb0ae81ba026837d025c09672e480b21f916a93ca13a50394ea4c28dee5b4880a5c3487f2258036154487399496fd215c8961548e5200d971a84e8dee95e930a5c394ea5b4a4f2503880b7b6958d1eaca0202488551e9c8de7cda14e1e983f2007813a9e291be09b81451e9e14e7cd88de1e9825a9e381463f747a77cda14e145826e23781451e6c786156c7ea0dc42e322282e114ac2e21ba439b0e6852a156852e68f47736a88de51cec82215443330cc87390cac32a66d9ebe25a9ec50cac32a66c896e7b0432b25983291adddf67ac8d967ae43e30f8a0f51a8d28e038933d1a7d95614c98b11a4cb2e6004673371878d19bc27230a45530639721142cca2359434f0d39b661c79ca50d3c70a1c19b410b9c636079ca7246f416b3608d8e73e415f09c87a9051c6b609c931100dcd7a818814600da4f25254037051980a05782f635ea062051965649c9f1a3c1983e4e280e619d81e6552812201183be0b980361548d8605a98de2458725079c14635ea0623c1938a7c6983e079834e227987d057cd7a8188146057850a4e2867619c983e0518d7a8188bb2956866d19cc14635ea062142938a19d8672624a13e0ef866f19b954a01297ad19cc14635ea062142938a433866d142c9de0f995429299a0e97d983e61f989225688f60a488b61428375057d80a051cd7a3848e4a818814636e8d8e36d8e1e3338e1a5f18bb27c99f1a55097ee5cf932e276a4f295694465468bde7dd8ecd051c14635e8e12818815e0c3cd867c6a6be20e415f384973e392815e5fe8d7a818a4f25118aee19b415f3928d7a384a06293c94462e7814684f9a0e81b83be19b82a64cb8a5254687ce5cf82c205797c67c997ee5dc8a321dc8b4a8c48ed9057cb9e039a00e3b18e727cf908621f8b4a388414735e8e128188e4a19c815e5cf8d2e93c8046511951a2e782c21a4932e199814627e97ee7c997c603989b23ab8ec219b87ce0c3469335e8e128188e4a0f995429299a0e0dd97c65fb97fa0a4898d057c6723848e4a35ea0627c697c693c80463c19446546932e057834e5fb467335e8e128188e4a19c9f1a5f1a4f23c1816a511932e0fc815e039977219997ee249951a04883be00d87ea0e94673384973e34b814235ea06239286724cb83e65509a0e30697c65fe8a5227f4673384973e34b814235ea06239286720ef951a27e97ee7c997c64bea4c25fe467335e8e128188e4a84fa1925fea4c25f1450b0f9850919bd20a5c945cf76a995225a9dad16bc66e19c932d15ec99621c456f69e9a7235f9a75154c17e0db41cf07380ee4d280e2516427309c8692147c7ea96a8371023c08e289432f914932d09cc2721a480121a7879a00488665dc428f5cf8a5a16b427309c86a21a48b5293c8a1e835841e807828e2b0a3ce0cb82960e980ee6c243a70e9857a154851e65840ef07393da03b92990cbcaa209c428f0a3a4f21a7a14e3038b5e2d8832e203a5290cbc6923038b5a853a01e056832e3578a3d0cbc2721a486a22d4a4f21078a1e1a7a3ce0a5832e5959b0a2a18a564db432f0cb932d09cc27293c878615185d617785da1a8841e2d486921a785ce8539f368078dce834854e09d87a6202840615b814662998aa15498b9202e4f21078b52228880a68a814657947a74cb92d62289a29173c2721a8841e1a4869e1e9929a4cb92d64aa85ce4c547a709c878615185de17686a21078b521a487a65958146202c2768079b0a04793da62a88a262b47a709c878615185d617786a21078b521a4869e1e9a01e047840609d856e0518b062ac47a709c878615186a22d4869e807832d15bd7ca06495010cbca52047856e0cb880a29b97c90cbd7b229897b509cc7862b686a21a4869e2aa87a609c832e0dc47a71a4869e1a88ada2aa87a62c38416373828e82a883609c4b0f1a4801217782761e986a21a7932e07f81f62c1d8ba15498a52b6ca0a83c828d1e9c7a61a44ac722880112acda1668b9a623739a2612395c52abcbb639040bf020811e0438ae62ec80bd2aac3f609c47c37549da26bea7a67ac428f1f0869e0a38c4231285fe1ff4aa71299c452a8e20a1a447c31a787c21ff828d296ca622a3987528eca3a743848a6574a3b12f848e64a49972659d5e12299b9265c4be265487321c9ce1282c5de1e147c31a4843e1a7828e1fe98f6)) (q (ReplayFast.packedGroup 6 0x66a807646f9fea08a426b735826a77d8fde12c848214f426b735a68e0539eb21239d5210385ea59c874a1a9a3ca1e1414f26580b226f814e1e1807a4fd8a61053c0b2265813e1779bc297f80127c9a6c604740770059cd679a807612a84ba121813b77d80f37ac9fd67544077005804266a9e6a73580f26e1806e04e813e053826a0fc807509ac04266a80164b39d527358eea7f39f7a3a6414f005804266a9e6a0318d3e053413b73580f26e1806e005804266a9e6a0318d3e04e814f2f3855104ecfde23e899604e8eea051807503cde6a005804266a80b2735899601f80f27ac814e3ba826a3f788fa045814626ba1ad09ac04266a80160319eaa09a9df6368855109ac8fa177818e1e3414f03c9eb201099aa0059e6a0319eaa7359fce04e92ce7549f7a7a3860a154818e3689df623e878d04edf827f380162659da23f788fa7f59d520519f5103cc01601099aa79a80c67aa8d9215440c702c9cd67e3871a0099b8601f828602780521e1407779a9cd610ba1161099e9e7ac871a26b814d010c01673580da017804277d807603c9fd60319d5279a864604e83fa109413b73580163ba9fce03fdf7a09a40f37aa8d3e7ac8bce31a9811031c0760109df67aa80167358d3e7f59d5203180f276840c7122803201780c60bda77103cc996158813e177894a0118011031c5b29018f0e3a08d2602a80fe03c8a6e2a7990901dc0420d29df5010deaa7358d3e26586360848da212b804237692d1010c04200586363f780762439d5101dc63646f9cd612b9eaa084805e16d89522599e9e31f80922498929010c63646f8fde73584ae7aa8da2084801622d9eaa084860201085a27a380c670b404326592ad005dcd66be80420059df63f785a601d99aa12b813a7aa8a22368a20a6758f3e3cd9f5e4008c228ea413b6be801601d99aa73580423f7813a0fc9df612b80ae3bb8f3a36799d502bdaba10b9eb27c59e9d01dc01677d804273580760b985ca02880ba75484821b78f023bb80ae01e8fde04e89961ee93c1172c2e601d80420058d3e88d44131b69e690b9c01634f8dde01dc01677d9afa34f899601d9eaa0808a223688a464d940af10b9e9e28089a28584077010801677d9afa735899601d9d5202b84821b78f023bb82e610b9e9e2688ff604742e70058a720104077010807a0059df67358996826a56a7ac89522688c6a12ca3ea7a7903201d8eee0b99a1d005c0426be9cd6265801666a807a17285627689eea3c89f5e7f184127aa866e1b99d52826a56a1b69eb22689e6a31a9e9e12e807668746e78f886af121848e79a82527ac466f26580122b9a23d104c5ca6be80421589da27ba8f2e3de85be349801666a8a227bc9eb21048d7a09c8d4a9098c9e754441300599aa01085ca3669afa28885627689eea3cb8f7a16f8d2634f89963528c9e7548d8688ea4f210445cb00599aa23e82ba01043fb1c69f8e7eb9b85005c0da005429b38d866d005dafa010819e73599aa01780a60fe801607f9eaa70b83626e1834a1589da204c9eea3c88f2a7d79f726ae9eb27c59e9e2398c7610b894e39a80ea0a688fd0d2c19e0bec99605140170109afa73589960048bfe93c929a0be8272005932e0608e4a1e99389005c01226590d202983fa1588d8676881325579eea2868a223c89eaa7d78afe6ae8bb28649eb20d89f166e18b3200593710bec01293c899605186c6158a01e1cf9da1067c0120fa9c2d010dafa7359a6a46f8786010819e0be99aa0d294c6004434b37389961b180a607b806604a89961759d521228a5a8f88a1a3c38e8203e89522bf89de3f142fb46f819e3738786735899626ea0ae0478bca97988fa75482f638486c602b85ca32785da4f29e8e1bb9e321cc84623c28f5e0be9e6a7e384861f942fb2659331067c78646f9cd62659eb206784ba12f848e79a99aa75488fa175a42e90a86c633080121ab8ae60d2419f0679e9e7ac8c967358c6a69a878646f89960be99aa07b80a625a97467958e763a19fce40186b28f88ce27548d7a17586950bedeb23259cd669a80661e191be26582fa175a42a23e86c61b9801279a8ae62b087ae0d2c34a04748fb26588fa00446e731a899605186c68458d7a1b942fb7359eb269a806646f8996754a3e23c08eee1d9a115067deb2265819e0be99aa268895b6829c2d1d9c1461acc8de00442fb2659a6a07b9cd604a91be70b88ce051a08d067dcd67ac8c6a69a806679a84ba06799aa07b80a60be9b861ac843203e46b37359e6a12e9a6a0198e7a3bba2727eb9f8d0bec4ba019871a0be945e89c4433254a49d067de6a735899602189a295a9d5210c871a053e49e6e140436be9a6a34f89967aa81f6288804266a814e7ac8bce2909e9e0679e6a12e84b729192c9067c086265a77e29192ca4d9848e09c9d5258c89aa95a414f01099aa6be9a6a7aa81f6288806604aa0ae75480ae172819e3a78e8e12d9e9e279814d12dc9268df40436be9eaa2889a6a07d812a34f8aa2) (ReplayFast.packedGroup 6 0x157806e02080b246c963e768a5b20459e6a7a38d2604b8bc20c885ba13984e23c89d527f1a3f9014c00669a801a7aa800234f89966be8a2207d84b5001c01a7aa8002005856a1599df67688da20019afa080a3d5001c00603c99a9001c01615a9df61599da2163801a7aa8da2000821289d8682001800e3cf8e7e03e896e03f401b005801a66a805a77d804e0819b6a69a404f00089964b5401b0678019008c032020840a01481360238a6a189a3b6831887a0ee83a1006c04e754802202c805a77d801a768858e349851600580820008d3e265824280a89522689eb21ad9e9e319837e16189de023404f005840a016801a145802201480b20209df60008996442a56a1b68bc20b3899279aa61a58c8b7218587767a39d8222995a1008c05a0069da2005808277d80022659afa04c8022754a56a03489522689eb27a78c668fa902e7e0a4fe67440236be9da234980020058c9e0139339006c05a77d800200580621599a6a0069d52327806a0219afa72181f204a8f023a38021021c99602c80dd006c0161599a6a020805a77d800234f899602e910a95a80d22f089522689eb21ad9e9e319a3ea4018f426779afa02782ce006406b00580621599a6a0169df601a8f023a380866be81f204a8021021c05a005806201a9fce3cd9df61669e6a020800234f899602c8b267a388a619fa45a1ad406b77d8c9e79a800220ca3e27a38b266be406393f8015016dc2e005805a15789961f28145016c05a76840230088015016dc2e00089960048c0a01899aa01692d5018c01670b87ca265814615a9a6a04b8d2600080627548c9e16c933a5919afa3c880b258f9fc646c9e8e115872e79a4063005801226583de442405b0059c2e1f28996051856a69a805a07b9d526be85ea13880860e481e1016c002005856a589812e69a40030009c2d008c14a055806a277a39e7a740030089afa265805a05388fa05180160109a6a1579da20009eaa049827201840037ba8f2a3a5812a28881f605280025574063265805a05388fa05180226be80161579da27ba8f227f185be0108d3e05c80a202e9d5232784621c880621169eb21fe84a1018e4f2041806105ce3520dc412723e89961b18dce0049eb22b9812668284a1053c05a005814e05c81c61579da1071c01601680226be814e05c99aa69a9eea3ca8e962b7417326581461f288d615f8c82133414f265856a04ec19e051405b0059b6a77d801601699aa04e9e6a131a0127ac413b005805a66a844600580226be9df669a81f201699aa93f8d3e2658c827ac86b68e69d5202e80df46c9c2d016c0226be9df669a81f2145801613084ca1259e6a7ac9d523208cae119843e7a38b6e008899600c83ae0cb402300580f266a813a0089df62278515008c01603c99aa04e80de7f59d521279e6a2658016235814666a9fd675480aa01b9a6a008858217785f27689e8e349812e1398f227f184621c8873278ca2f272e40230058c8266a9fd675480aa69a805a0539da2349812e16c81c6008414f271855d008cc8297a9b867f59d520ff814e72e80221bc414f7689e32760827e13b915280140df03c99aa005813a69a805a2659eb213384a675485ea11093ea2d086ca7688c427a39e327608402349812e97a85ba4b984ee4549b860378f963c8413b265813a77d876615a413b13280ff7069eb103cc016265808296c80af93c8011010c8fa0ae8569006c60258c40172659cd6005804200680ae66a80b203c91be1e188fa04f85de02181dd03ce02a7ac848e12e841275440af12f84ae1228139006c99600580420068fde46f9c2e02b99aa88280b203f860a7a380f27548c9e77d9cd63618b127a78c7610b8eea3be9fce401883279a833e08e895226ea3ea7ac40af03c9d5200681e602b40ff005801a8f28fdd03cc0160069af23f740af00691be77d8042735991e7ec80ad006c01605c878601b87ee006406f3278c9603c401b05c9a6a05380420059cd6265801a7ac8dce7f595567549e6a01b8f023bba3ae10b871a7a7972a6e1406f79a801603f9cd5006c06e66a9cd66ae8efa4018c6a00581721e1813e053804226580120948d7a2b08b522b98ce2077896a006a12a7a7425300c814e26586c505cc14e01b99aa0108016735817200c80ae1588eea768858a75486fe021c99602186c505cc9961ac86960048b522b088ed053dcd6160806e66a801617a9d529018f023bb8042177878602b86b23c48f7a7688d2618688ea7ac40772808092289406f005806e79a80c601d8551021cac2004407723e801602c804235e80767aca02a282878d01dcd3e05c406f23e80420059cd6265a68e0519b8601b807635e86c617a85de7549da21e1858a0948eea8459eb101ddcd6005a68e6e1806e26588fa051804201d895226e9eb231a8c965d540772658959010c0167358d3e2659eaa01099aa02c807609a828623ea68e05381466e19eb22f3806e31a8c968458efa4018ce2254896204580867a742870058042))) (q (q (ReplayFast.packedGroup 6 0x10a06232e808202181aa16b9e063639e01021c02e1708476004811e002847e12486ca1909dd277f996e204879d020d01e04781ce7ed407b31ea001002c02e04788c62a6800a5248e521a8406f00b801201b882e010406f00b8063018804101ac02e5f6406700b980100cc02e010806237b8031018c02e0a7801100cc02e38a802638d893a0f4874e00c817a059a5a200a872a2738886214805f4b6a052008403324e80329fca6a60dd403324e83720a081b900bc05e00c802e88294c5017c05e1e480323f788ce3db405f00b83ea1e4822615da5ee17688d9014c13e252403f6c18d8e6c0402f00c805e00f83f2882836e0dc83da41e8dee00b403f00c879206d80321e48786242879200e8032004878601780260daa2fe23388ca018803e0c0831e0c985fe37a805238094ea5b486be0e38631017c0320178861018c3da23388ca00b80320c987a200c83260c085c60e980620389e361e0891d018c6561f7938900bc03213e83f288286c209c869a00b836e0dc87920689e35017c032882855a238403b00e81761e1405b57187d652d403b10a8fde00e8145010c5525c68e525b8403b2378896009842a0f887863f7801200e88ca23383ba0d883260c0804215c85fe3808dea01494ea0aaa5960e3a5c9014c7161c49b4614b9b2d010c42a3f7803a233830223283260ee83da0f8802609c818e2e2891e07887c6207829500ecf6e10a40230088c326dd40230089b3e1c29ca1008c71e8b6401b1ff8595005c1a6001e01e93c929a1078b524cb832e4d2935e4aa9316919835e3b58cea599937237b92fa4e29bde0dc400300189964b580122ff80060009eba265801600c801a06085ae77d86c617d9e8e0cb83be0fb401b0048006265a4f280780ee4d240170048996006801677d81a60514017006801200180027ae8996194932e02b83ea30680163709eb1006c0122ff8006060801200189961969df605189f25568d162e59eb1005c99612c84ca12699aa754910a735400700480160019df60009eba265a4f20069afa07e81f266a9c2e69a807a30283620088d7a3708b528079eb214e87f687b81127a780ba02d8c667548aca0668e1238788ae3839e6a1d79e8d008c0220069afa70b8016302a4f20019df607c9a6a07e99aa01e80160009eba2658d661428c9232e8cb27ac9d5202d8e5a1268dba0448f1225489a24019e9e3198ce1008c00677d801a6be9c2e00581fa66aa4f27c9a0d1006c01a0ef9c2d006c0160009eba28d8006265a03655b8fde145813670b8c0a3df8cb21cd8d65005c00677d9eaa08382020849a6a6be99aa004a4f208a400706780027ae803a6be801666a80220019eb1005c0027ae803a6be85fa0059a6a082a1227aa400700e9afa0009eba854803a6be80b20019d52326801a0009eba17e82fa0059a6a2659c2e58f804273587860198c6a84596423be900626586c635e8ce200489520f2811d010c996020810e0d08c0e004401b0009eba00e9afa17e801669a8006754899600686c67358dca37187ba7aa9eb2004892608284a232399aa70b833e02f403b0059a6a07d81ee7aa99aa4b680027ae8dca265878617886c5005c99670b801666a803a05180067549e6a12780aa0009eba82e9da215a9cd60149eb20109afa58f9e8e16a872e1148f023bb84f61c689fd010dfbe07f9e9e7c59ea900ec0027ae899600e8dc6328829a1b1403b00599aa2658042735805e70b80027aea0ba76880067549eb21298052016803e00e836235e9b861a585824158f023bba2721c386f278c405b00599aa0019d520009eba26589de1ee869623485826be89f607f8a027aa40531299aba3ba9fce41a90560d49af900ec006754801666a84a670b80027aea0ba768899600e9eaa37280526ae8eea3be906a4019afa65089526b940530009eba70b801666a803a7aa8dca0019d52265869623485826be9efe25480e62c2804f93c9491010c14615a403b0009eba82e9da20019d5226581fe25b9afa58f9e8e16a90563c490066509cd60238569005dc2e00180027ae89960058d7a37180122d4803a8079a0900ec0427ac9e6a3879eb21289e6a7548c9a01e80027aea0ba76889967358c6a1f0963e289804e7a3401770b8006754899605180120009eba82e9da2265856a005803a8069a0900edcd60009eba79a80527a388aa00e872e6be802203187e27ac40530009eba26585f61b1404f79a9cd616a803a1cb9afa11580c68fc403b7359e6a12183fa81e402317e8671006c0027ae899612386c63719eb1005c56a73580027aea0ba768899637280166be801a0478ff67a786ae7ef401b26e89a27ac9ff27a7401702c85fa28da309001c19e00180027ae899621f40070009eba3ff99aa32e9eaa07f93ea6be40032658002013813a77d80020069eaa0058d3e265820e0808212197859e69a9afa66a9c2e04d808e02c88460088dda00e86d20ef81da86040030069eaa0008016265800669a8052013820e0829df666a9c2e) (ReplayFast.packedGroup 6 0x8c84fa422419f09b8375010c0360604017005931601082f9005c19e4c5a4f24a68bfe00581820be803637b8769067cbfe00581824aaa57a00d41372ec800503de01a00140c30eca10625ca4ee0db81360728139023c1e2039819d014c0c2005808e01480f6151822d03dcfde0938785030c0c203be01e00140c307a895288f805303b854608b841e03d80069978ac22d4805287e80c108bc3e6989836d014c05203b85460238dc627a40f7014a65e0238ac22d4893a2eca64294789d202491bd014cac201483e6943405303b85462b0841e01440ef2b0a06e02387862b08b5203ba1ee024893a33c40f393c81cd03bcac23038b5a712a642001808e3f782720308dc628f408f023841e93c80f603c8ac22d4a06e03b9f26323a54a001a182030408f02380f22b08771023c0f6023823e08ba28108fc08e03d80f22b0831608fa7823ea80061fb831d023c0f603c8ac22d4808e05183150c7c0720e6854a258896e1a799c90c5cdda201851500bc02e2a5401b00b80190c0c02e1a4428f00b828d0bec02e4cb42f300b88350bac02e71342e700b8a5d0b8c02e101427b00b82790b3c02e28a42cb00b84fd0afc02e13742bb00b8a81016c02e01642b300b88750abc02e24142ab00b929d0a7c02e5fd429b00b9f990a1c02e541428300b91ad09fc02e213426b00b973d099c02e23a426300ba761015c02e015425300b85d1091c02e1ff424300b91ed051c02e051423b00b86b908ac02e1b1422700b83f5084c02e5cd420f00b96d5081c02e540420300b97d507dc02e5f441f300b97cd078c02e4c741df00b97dd076c02e5f941c700b97ed070c02e50d41bb00b975d06dc02e5f841af00b97f906ac02e5d841a700b9439068c02e5fc419f00b9431066c02e511417700b976d05cc02e5d6415700b9765053c02e203414b00b888904ec02e220413300b966104bc02e545412b00b9511049c02e542411b00b94f9045c02e546411300b9399043c02e221410b00b9809041c02e5b8410300b980503fc02e5dc40fb00b976903dc02e03e8ac203d8c1a0f9814503de01e03e855e09c80f22d49f8603d40fb03c8ac237940f70018ac293c888e1d6811e03040f38078c822b0a14e8e08d1103bc27289440d33559c01030c02e01c888a0ca88a221740530148a4502dc42a1588a0d02bc35a3798622377407b0288dee01e837241e8506030407b00986e238d8e2a0db83320dc40075bd802e01e80d202ba4f251680b660e8b525e09222802800610795269ac835e012a7ca18d864a197982e5a186f62e8853a6f7983d031c3ce10740b702d978100dc02e00d40b701e80b601e80c619d934a392a13a60f40c7031a4f2516807a01296f5031c02e0318035037c6e20e240d301e8bfe02d40c795e952502fc02e2a48b8a29240bb25c93e693b81c218740b702b8e52004873a5e040af5dd802e5ef801220896e902ad99e27b98a9028c94267e827246f894209c8a71027c02e0fd8ba9021c02617f40831818fdd01bc06e1c1871e123a3667b99b2901bdb8e1c1871e6ef9ee66c4406300b87f9010c012002882206340332d18fdd002c02e818800a01b802625f883a37b886e927809a94083d1002c00a010802e00480325e9404300b800a39480125ea80332088041002c02e018802e020a06237b8b3e00b800a8188bbe020806a0098dea10e8cf60bc893e00c91b688ca126405829233a8f4623c89c22c08266042408300b800a47b97ce818808202883b250f808637a82be02740a300b8082002a06247b80620da836e022818637a86aa027c33610e408300b950e020943e0b0800a81897ce021c02e47b8dea37b97f2010843a2fb83820bc408300b800a8188bbe47b804237a843a0208cf60bc893e0f580320cf8b029ce408300b8dea10e8cf60bc893e82a874222188521ba80226da837501ec02e5f1400b00b802601ba06211d807a0028b0a2bd831a42e8a7a0208dea37b843a38089463318086358888a2248579020c00a2c28af631e8d0e5b28caa0208246293408342e806e0028b0a5ab91bd002d0ba00ba06201b804211d807a020809e31e8d0e32a80261b380a27eb8e3638c8ebe002a2aa00ba3867ed80aa1489d361229cb502ac3160ab818618f400b00b8476818897a1e282ea0b8850200285c1028c34e1ba834e38d8e321db8529027c02642e82b237a8dee1b380860dc817a5ab8685021c3c6837408300b807a11d806e14480f65ab8082193802e0c6802642e8502222889215e8102098810a06b8119020cc7a34396ca32a8a3d01ec02e010802601ba062004807a020831a5ab8086028802e37a843a380901e3908b620278522221885278687061c29cb29cb82c9028c02e01b80825ab80a21fe83d60db40a300ba06201b808238187620288e3a75e40a35ab8502193409f00b846a8f440877eb8371020c02e01e8476010a06200485c21448b0a02090ba1b185e6002a10682a88521ba9e3e1c19cdd020c02e009a06217f802e01e8476)) (q (ReplayFast.packedGroup 6 0xa780a60a48b2a51282fe08480e608d8005029c372050816605e86aa029800626c9f8a18da32607140a72fa893e1d4a04223c8cb2995a7d6071408f07a808a002836a7eb818603f808e10e868e14180a60528355029c36a244813a3828df62ca80c9023cdf20ba836a4c38065022c00a230866231e9f9e10e8df68cd8cae0a090ba073811e053827a6638dce257407f2a38bea1de407300c82726a8814a13e801e1478325007c01e0b282bd00cc3b6058836d007c4d20af40030008c8a00088ba007400300c801e000a0ba01be7860958145000c002882801d000c072007807e00c80020e984d6149801201b81be03d406f0008d82004825e005806e0018ae62b3808a0008d8200480060a5a7867c983be21a406f0978016039806e373804d01cdcda01f9cca01c8032007990e0238266056408f00096226a78232051407301f801e00c80720978145007c0fa007807e02a93ee00c80021e1812a04f8416259808e06780ea09d80a605b8239023c0021e1808e09d819f1778239023c20a30f9f723f8896627884da02385e208e416f6858786000858217585e268b808e122867a901413f00c816e051803104ada5e1559cc903ec01e018801102ac01201f80fa01c803202a80062ba814502ac12a03e80aa00c801e01f813e697819e00586be07b85de6bb419f01f807200c826e025413f03e812a02a801e25a807e01c8032699813e05bc26e0db413f00586be07b85de6bd412b01f80fa01c80320048af205140fb004803203ea00a05140fb00c814601f801284e8d1652f8aea2eca08502ac03202a814632080fa09b857d03ec032051807e007800203e839a25981b102ac07e00c80aa01c40fb697853276540ab05187ea067401f0d198aa000855664380aa320844a00783f102ac01201f800202a803201c99a636981462408aea09b8af25729f36617407f00c807e05140eb07f820a67a408f69b8556736407f01f8092026898e0dd407f01f813e04a892101fc032263807e097836d01fc98e304801101dcdee00d4043273800500cc0fa010816e074a79201d808e01f800600c81ca95b408f9e081d101dc0fa074a79205b8042005808e01d8a021ea843607e80e9074ca7203e41cb2b3801105bc1e603ea79205b4043010a4a20044043245801203e825a7cd8bfe07a804106fdd962599d9903ec01234280f906cc13e001416f9e0807104fd542004412b3c1801103ec016113851603cc13e0fc408f0238002146a20a65340eb0008536146a56e65340c32b48005023c6660238012030808a7c68006039804d022c1ea2878a2693c808a5248122039a3ce037df2600140c3023801207e866619780720f09aee6bd8c0a25a80067c68faa27381f6076893293c83be524812a28c80f9023c1fa19781ea01c87ba28780120148ae693c841e00192fa8f380e60239aee23d81a5025d8ea70a896a708407f65a90fa77c406f767896a7654063802a01e03c400f004800a063882e0189aa20058272208802601595aa01e856a158803a003813a004882e0028822015807a0508dee22c81d205e8a7e00a80c250983d25e19796038806d003c00e0028012063882e0189aa2208805601e802637b856215a803a0d8814200582722b188b2074802205e81661ba80c20bb850e0f497865e594261e7806f06f8005018c012002818e20b882201580a20ea405791d97ad006dfee3c681d5003c012002818e20b8d7a2b188b2074801a00380620db400f004800a063882e208801a00380562b1806e037856a0dd406f0028012063882e6a88822003801a01587f22b1806e01f81ce63b874663887069cb98d501fc00a004818e20b9aa201b800e0098d022efa72e01e8dee37a8562022803a9a8a1c610e406f003801a004800a063882e20880561fc8dee164405738188b2074800a6f998b66a8800656a801603a98e6047868601f8ef1003c36e0068012002818e208882e35e8ac622c81d2018856a1588baa0039c3e6ed87461c19c11003c2721c8818e35e814e0b6806e34880de098833a00380963738dc601587561d7874606c98d66eb836605b89866ea41b31c18c726389bbe2ad9c15015d8ee6e99c420158c722ad9bc9037e2ce1d19ba61c79b25025dbb270e87061d19c0d01bdbda6e487461c19bd1003cc621c89f02410904a7f39f827d784ea003806e0259aba6e987566e34097636875663b406f117a11212398d5018c7226f99bee1d187566f89bba1c287066c59b9602585664b69bfa6f39bfe6378d223188e5e117401b0028ac622c81d20069be66fb82460288139006c01a004800a063882e15aa72e0dd401b004800a06388222b181d20378272006806256a859638d806e04e9ba5037db961c787066c59ee66f840630638596006842201880a22f1846e11c82d63808b71030c012208800a35e978e37ba6a22fa8a8e5e7a70a2de8fea50a877a00180de1fc80c276d819505bcc6e2788f9a30f407327280720014163058816e5ab80261c981b2) (ReplayFast.packedGroup 6 0x4080720d6800a011a4f2016815a01b9f3684f8c1a10ea10205389b600f8dfe00e4067061850626d400f002804684f806e02f8c1a93c80920168082158809a056814a00780120da85ce2069fae003405b002808a02d80f100ec08e184860e13c809a01d864e0d6814605e85661be805a002806693c815a00e80ca0d88dea09e855272c871e6db408f02680060238c7e03f408f026835a023404703b804502dc13e011402f00b8045018c062011407b01e8045028c15e011409f0478045024c0c6011408f1c08045020cdce0114077370804501ccd5a011403b00e9e8900fc5ee0204007034807e029800a0278046028805e00180ce7f2803e01c808e02485e6175824a02d807636999e212f9d0101dded201d9dc102dcd8e360841a67688a20388199024d9263638d820c18169023c07217b85f61789a2a15e80c201dc816004407301182de3f789a6418403f029800a02780460239fca00f807646f403f034800a02980b6956809e01180a200180ce7f28072024878617785da016803d024c0a6002809e011808e01dc09201da6a101cc0d217880a6002805e7f2878602780463598c4201d8071034c00a02980b6956809e0118006035814a007841a03440d7029800a027805e35c40d37b48da67b540cb6fb98ee07e9a91030ca3a6408aa671f40a732184320dc809202940bf0248d86034403f15b803e10681ee66f409b09c8045019c09e011403b666896a7a0401703e80663bd806e3618a1203a806e361837201b8d8600e802610c809a023801603080be033815613c85de17685d61be80ca035861d032c0ca0db403b3bd8039014c05201141030b780a903fcde601140f3306800902acdd6011408b04e8009004c00a004808a03c404f04e804d022d5aa00280fe040801295ea14e29496d253f82c237b80aa5e7978e2e189d6022805e95d4013002801205d811a00d8045046c102031805203b811a06e91460544013040800a00d80460318b5201494fe09a979203b8012054c13e04e8c19048c1460dd404f04d804d040c07e50a40f304e9f35029cd861a240572dd8b9a013c0a23074047002804e040805602983be04880469569c4a95ea13e0a481422d88136294839e039818a0858a763aa8eae6228cea3b08f329bc985e5d3897e45a80f20549089056c1ea64c415707a8229054c1ea1af40cb07a8225005c0ca00541475ab801504fcaf2005413b0f9801500cc03200541332df880104ac872083411f01b86f5042cbee18a40fb01b82a501cc09201c40eb01b8479034c95224840072678005033c9a200140cb2b5800502fc98200140bb33d800502dc99a00140b324f800502bcde222a8151015c05606040ab01b830d029c1025ea9546002a4f25248bfe0608552012866a58240a30018aea005409f2b98005023cace001407f93c800901bc07e67e806e29c407f01b99fa46f406f01f806e147878501fc51e13e85da09c806e153800a01b80461e980360ab406f882806d01cca0224b40678538009000c826000405f2ae8005015cbfe002402f07a863609c82aa088402b2e6862e2c740233b0897686382fd004c1929918de21ed8fda2298eb674b400f78e997e25a9e41002c056004800e002807202896ae246a78e3f74013002807a015400f015800a005802606380a20038dee004807a0508dea361816605e843a9688e0233b802e0b1802202f82ba017802a1ca8e3a0198bc604782e20ea9fb62be8dca0348a4e26283963994067141802600586fa062877a18d89b500ac05e015800a0638dea009843a380802a2dc8e3a2f1809d017c056002818e028801201e8dea009843a37b8d869688cee008894632d80cd00ac056004800a37a802610e8e0201e817a37b8b622da8f8a0b3836a9fca45d008c17a05980262ef8336871802a1aa828a81492da04e827e008402f015800a0048dea009843a33b807a37b8d8696880a2063830200b814a0198bbe0cda1c600a828a01740670028056028801200b814a3848d7a0038e56426900e0098dee068830201e8d8607c816637a850610e8cee968814200580060a1a4c27b09daa3189f0100bc00e00280560098dee068801201e8d8607c8dea10e8cee05e816605080161aa83d2001828600b8b7e599a1fe3fb81b63ac877e25180ba3758a4e0b886360864013002818e004882a0158dee00380a200584fa05581aa1e6818e20a813218e8b7a050806605c807e3fa818a0b9a19a001406700e817e9e240570198012002805621980fd015c066004882601540670038066294800a0238c4231e8c8632287723798dd2005827202d8d7600ba19a2af9ef62b880b22f0a0d61e1408f294800a23080ae09a8072005828e2a3824215040670038065022de0e6528311019c066005885a0c682f1019c10a0b4808e019800a230826a2fa8b8e30182f240583b233a819a0228df206389560ba408b2e3800a230826a2fa8c0640a8eb64068ec24058fbe4048fca07a82d210e8df6063808a1f3868e))))) (q (q (ReplayFast.packedGroup 5 0x14802200f8059005c01600e403f7cd803604e4017004800a21280360bd813a015806e7cd803e0a4830a1ef801500fc13a048400f003804202c808500dc03600ec07e00e4037002802e01e80120098dee018803e00d87be20880462a28ec23e088be20f82b601a404795e804500fc07a0129eda00f403795e8035005c01604a400327e8001020c89a000407b19d800101dce520004073367800101ac01654c40670058069018c016613405b005952d014c01654a404700594a900fc01655f403b005946900dc016537402f00d8001008ce4a000401f00280022a78a5203d400f31e80ba10e4003003807a00e800a93c80924eb801600b803a0028046016801e29ba4f202480520398b9a00fa06e2e880020a480264e580220bf8fd23b19f3e8258cca37c9532028819678540030058ba20048b3237c80a61f4800100fc02e00e800e0028046024801601680e60dc954a54c953a0a487da85c402f005800a011a4f200e80920448b9a01680e6081801e29b805200f812e0188ba2019a0963328e1e0088fd23aba1e600b8d3e02a40670028092011801e00ea4f2044805a0398a6e00380523ed8eb600b864d018c016081805a0498bee23d81322c6403f003807900ec01600280460078936016803a00f8b9a0b08de21ec91461e58cca004835e28c8bda0808dfa2ab403f00e800a93c819900ec016016800a011801e00e819293c946a9918fda3b9807100ec19229b80e62e680ad007c00e002804693c8052007807a00483720d782520a4803a51d925261f403b0a481c22e682b22ce401f00280920149535003c00a024805200e801e0039535007c01600e800a0149849003c00a011805a2a1803a003836200fa4f693c8052004825200781c20778a06919401f004835e007835a00e8142002804693c8052016a1da51d969e03986d6027987d00ec00e0d8800a011803e93d814293c805a29b8062064806600ea6460398fda3b98eb6087810a06980730e18011019c0160168062064800a0118a6e050a4f20a6a66e3a9a74e51a406300581420028046024806254c8b7e0168a6e29940630038362002804600fa4f6024953900fc0162fe403b991a092883401f002804693c805a003806e056856a0268362024814a007803a00f98ce644871e154403f002a4f24f6403b0189999003c00a011a4f20168c1a84f806e02f800e00e8082056809500ec00a7cda13e84089ea37d8c7a00e400f0029f3684fa29e003806e019803b) (ReplayFast.packedGroup 4 0x3806e002801200d802e445813a8538bb637b800654e803e00094e9004c012002806e003801604d8c0e001804e01180623b78eb200b801a020802600f401b002800e005804e011804a0379705005c00e00580120188ed633a8039005c00a003802e37b803604e80465c3804a004400f00c807e4eb800a00480160138046003401701ba4f2005802e8538006004837a0528dee01694820159e82010940d005c06e00580460518029005c016004800f0d7806e013801e04d802293c949643aa14e017800651d800e01481925d09d75005c01201ba4f20058072010802e7cda14e37b813a001815a52093da015999d005e4f2507837a04386ea0198069000c016006800101cc80a000406b2158001012c04a00040672108001018cf72000405b9aa8001015c8f600540532768015011c07a00040432088001008c022000402b04e836d000c016002802e7cd813a93c819a8538002071805e95e81160b08dee06b8bee23d802a0a88105000c01600b800a93c819a95e81160b080120d782d27cd813a8538a522ed89da0008a2e5d0800601c8ea6020803f03680e6003403b599801500dc00a7cd802d005c0160194033002a57a00b4017005803600c401701d8016)) (ReplayFast.packedGroup 0 0x32)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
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
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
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
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  intro h16 h63 h64 h78 h84 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u125 := (R (R u126 (R (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) u118 118) 126) u128 128)
  have u122 := (R (R u126 (R (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) u118 118) 126) u128 128)
  have u111 := (R u125 (R u109 (zu 44 1 [46,60] (by decide)) 109) 125)
  have u105 := (R u125 (R u109 (zu 44 1 [40,60] (by decide)) 109) 125)
  have u101 := (R u125 (R u109 (zu 44 1 [36,60] (by decide)) 109) 125)
  have u77 := (R u125 (R u109 (zu 44 1 [60,12] (by decide)) 109) 125)
  have u121 := (R u125 (R u122 (R u113 (zu 56 1 [57,60,48] (by decide)) 113) 122) 125)
  have u58 := (R u122 (m.sepC 57 (by decide)) 122)
  have u61 := (R u125 (m.sepC 60 (by decide)) 125)
  have u117 := (R u126 (R u125 (R u109 (zu 60 1 [61,52,44] (by decide)) 109) 125) 126)
  have u93 := (R u126 (R u125 (R u109 (zu 60 1 [61,44,28] (by decide)) 109) 125) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31286 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1462 u90 90),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u64 Z2449 64),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z172,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),Z172,Z172⟩,⟨(R (R Z1093 u93 93) u117 117),(zp true [14,31,37] [] 0 0 (by decide)),(R (R Z1093 u93 93) u117 117),(R (R Z1093 u93 93) u117 117)⟩,⟨Z1756,(zp false [3,17,20] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2671,(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),Z2671,Z2671⟩⟩,⟨⟨Z363,(R (R (zp true [31,62] [16] 1 0 (by decide)) u63 63) u127 127),Z363,Z363⟩,⟨Z1186,(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1186,Z1186⟩,⟨Z1982,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z1982,Z1982⟩,⟨bk107.2.2.2.1.2.2,(zp false [23,39,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1310,(R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1310,Z1310⟩,⟨Z2099,(zp false [6,30,51] [] 0 0 (by decide)),Z2099,Z2099⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 53 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z932 u84 84),(zp true [11,31,59] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1573,(zp true [37,38,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z247,(zp true [21,35] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1109,(zp true [14,55,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2797,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2797,Z2797⟩⟩,⟨⟨Z386,(R (R (zp true [38,62] [16] 1 0 (by decide)) u63 63) u127 127),Z386,Z386⟩,⟨Z1207,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1207,Z1207⟩,⟨(R (R Z2044 u101 101) u111 111),(zp false [5,20,51] [] 0 0 (by decide)),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R Z3103 u128 128),(zp false [24,30,51] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z609,(zp true [7,35,55] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1385,(R (R (zp true [26,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 8 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z990,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z990,Z990⟩,⟨(R (R Z1620 u93 93) u127 127),(zp true [41,47,59] [] 0 0 (by decide)),(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1148,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90),Z1148,Z1148⟩,⟨Z1864,(zp false [3,24,39] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u64 Z2842 64),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11,31] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1224,(zp true [22,35,59] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨Z2061,(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),Z2061,Z2061⟩,⟨Z3357,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,55,59] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1408,(R (R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1408,Z1408⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,55] [16] 1 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1006,(zp true [14,22,26] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1656,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1656,Z1656⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z341,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),Z341,Z341⟩,⟨Z1165,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1165,Z1165⟩,⟨Z1884,(zp false [3,33,39] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2872,(zp false [20,51,54] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1251,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1251,Z1251⟩,⟨Z2083,(R (zp false [6,20,53] [] 0 0 (by decide)) u118 118),Z2083,Z2083⟩,⟨Z3434,(zp false [30,33,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z808,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z808,Z808⟩,⟨Z1426,(zp true [31,35,55] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,26,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1467,(zp true [35,37,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R (R Z2483 u110 110) u111 111),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u118 118),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩⟩,⟨⟨Z189,(zp true [14,59] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1097,(zp true [14,31,55] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1772,(zp false [3,17,30] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R Z2678 u84 84),(zp false [18,23,24] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z372,(zp true [35,41] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1190,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z1190,Z1190⟩,⟨(R (R (R Z1994 u101 101) u110 110) u118 118),(zp false [5,17,27] [] 0 0 (by decide)),(R (R (R Z1994 u101 101) u110 110) u118 118),(R (R (R Z1994 u101 101) u110 110) u118 118)⟩,⟨Z3052,(R (zp false [23,53,54] [] 0 0 (by decide)) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1318,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨Z2155,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 53 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,(zp true [11,35,55] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1578,(zp true [37,47,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z270,(R (zp true [22,28] [32] 0 0 (by decide)) u93 93),Z270,Z270⟩,⟨Z1113,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u84 84) u93 93),Z1113,Z1113⟩,⟨Z1837,(zp false [3,20,30] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R Z2812 u63 63),(R (R (zp false [18,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z392,(zp true [41,59] [32] 0 1 (by decide)),Z392,Z392⟩,⟨Z1212,(R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1212,Z1212⟩,⟨Z2049,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u64 Z3284 64),(R (zp false [24,39,53] [] 0 0 (by decide)) u118 118),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z614,(zp true [7,37,47] [] 0 0 (by decide)),Z614,Z614⟩,⟨Z1390,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1390,Z1390⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,23,27] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 7 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z994,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z994,Z994⟩,⟨(R (R Z1624 u93 93) u127 127),(R (R (zp true [41,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨Z2575,(zp false [17,23,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z309,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),Z309,Z309⟩,⟨Z1153,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1153,Z1153⟩,⟨Z1870,(zp false [3,27,51] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2846,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨Z459,(zp true [7,11,55] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1230,(zp true [22,37,55] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z2065,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2065,Z2065⟩,⟨Z3375,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z755,(zp true [11,14,22] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1412,(R (R (R (zp true [28,38,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1412,Z1412⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [7,62] [32] 0 0 (by decide)) u63 63) u127 127),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1015,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z1015,Z1015⟩,⟨(R Z1672 u94 94),(zp false [3,9,39] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2646,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2646,Z2646⟩⟩,⟨⟨Z346,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),Z346,Z346⟩,⟨Z1172,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1172,Z1172⟩,⟨Z1888,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),Z1888,Z1888⟩,⟨(R (R Z2887 u118 118) u128 128),(zp false [23,24,39] [] 0 0 (by decide)),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1275,(R (R (R (R (zp true [25,28,62] [] 0 0 (by decide)) u63 63) u90 90) u93 93) u127 127),Z1275,Z1275⟩,⟨Z2087,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z2087,Z2087⟩,⟨Z3460,(zp false [30,51,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z813,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z813,Z813⟩,⟨Z1430,(zp true [31,37,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z898,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z898,Z898⟩,⟨Z1520,(zp true [35,38,55] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z193 u84 84),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1101,(zp true [14,35,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1779,(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),Z1779,Z1779⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [35,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1194,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1194,Z1194⟩,⟨Z2006,(zp false [5,17,39] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z3076 u58 58),(R (zp false [24,27,53] [] 0 0 (by decide)) u118 118),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z596,(zp true [7,31,38] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1360,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1360,Z1360⟩,⟨(R Z2178 u58 58),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2178 u58 58),(R Z2178 u58 58)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z962,(zp true [11,37,55] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1586,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1586,Z1586⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,18,53] [] 0 0 (by decide)) u118 118),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z275 78),(zp true [22,38] [16] 1 0 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1124,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),Z1124,Z1124⟩,⟨Z1849,(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),Z1849,Z1849⟩,⟨Z2832,(zp false [18,39,51] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z396,(zp true [47,59] [32] 0 1 (by decide)),Z396,Z396⟩,⟨Z1216,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1216,Z1216⟩,⟨Z2053,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2053,Z2053⟩,⟨Z3321,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z708 78),(zp true [7,38,47] [] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1394,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1394,Z1394⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),Z88,Z88⟩,⟨Z998,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z998,Z998⟩,⟨(R u64 Z1629 64),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z328,(zp true [26,31] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1157,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93),Z1157,Z1157⟩,⟨Z1876,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1876,Z1876⟩,⟨Z2850,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2850,Z2850⟩⟩,⟨⟨Z475,(zp true [7,14,35] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1237,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1237,Z1237⟩,⟨Z2069,(zp false [6,17,39] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z3388,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(zp true [11,14,38] [] 0 0 (by decide)),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1416,(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),Z1416,Z1416⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [11,55] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1064,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1064,Z1064⟩,⟨(R (R Z1677 u94 94) u128 128),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2651,(zp false [17,30,51] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z350,(zp true [31,35] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1178,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1178,Z1178⟩,⟨Z1955,(R (zp false [3,53,54] [] 0 0 (by decide)) u118 118),Z1955,Z1955⟩,⟨(R Z2891 u128 128),(zp false [23,27,51] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1280,(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1280,Z1280⟩,⟨Z2091,(zp false [6,27,39] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z3465,(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z817 78),(zp true [11,21,47] [] 0 0 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1435,(zp true [31,38,47] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨(R (R u45 Z2312 45) u61 61),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(zb 39 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z907,(zp true [11,31,37] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R Z1540 u14 14),(zp true [35,47,55] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1105,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1105,Z1105⟩,⟨Z1784,(zp false [3,18,27] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2755 u62 62),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z382,(zp true [37,55] [16] 1 0 (by decide)),Z382,Z382⟩,⟨Z1200,(zp true [21,41,47] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2021,(zp false [5,20,23] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u122 Z3092 122),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z603,(zp true [7,35,37] [] 0 0 (by decide)),Z603,Z603⟩,⟨Z1371,(zp true [26,31,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R (R Z2203 u105 105) u110 110),(zp false [9,17,24] [] 0 0 (by decide)),(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z984 u84 84),(zp true [11,38,59] [] 0 0 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1603,(zp true [38,47,55] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z287 78),(R (R (zp true [22,62] [16] 1 0 (by decide)) u63 63) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1143 u94 94) u118 118),(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1858,(zp false [3,23,51] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R (R Z2837 u117 117) u127 127),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R (R Z2837 u117 117) u127 127),(R (R Z2837 u117 117) u127 127)⟩⟩,⟨⟨Z400,(R (R (zp true [59,62] [16] 1 0 (by decide)) u63 63) u127 127),Z400,Z400⟩,⟨Z1220,(zp true [22,31,38] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z2057,(zp false [5,30,51] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z3339,(zp false [27,30,39] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (zp true [7,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1399,(R (R (R (zp true [28,31,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1399,Z1399⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(zp false [9,27,39] [] 0 0 (by decide)),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(zb 30 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1002,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1002,Z1002⟩,⟨(R u64 Z1638 64),(zp false [3,5,33] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,27,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z334,(zp true [26,55] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1161,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1161,Z1161⟩,⟨Z1880,(zp false [3,30,33] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u64 Z2855 64),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,19,25] [] 0 0 (by decide)) u84 84) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1247,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1247,Z1247⟩,⟨Z2078,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2078,Z2078⟩,⟨Z3395,(R (R (zp false [29,51,53] [] 0 0 (by decide)) u94 94) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1422,(zp true [31,35,37] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),Z162,Z162⟩,⟨Z1071,(zp true [14,26,31] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1731,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1731,Z1731⟩,⟨Z2660,(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),Z2660,Z2660⟩⟩,⟨⟨Z356,(zp true [31,47] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1182,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1182,Z1182⟩,⟨Z1964,(R (zp false [5,6,53] [] 0 0 (by decide)) u118 118),Z1964,Z1964⟩,⟨(R u126 (R u122 Z2989 122) 126),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨Z559,(zp true [7,22,37] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R (R (R Z1305 u90 90) u93 93) u121 121),(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),(R (R (R Z1305 u90 90) u93 93) u121 121),(R (R (R Z1305 u90 90) u93 93) u121 121)⟩,⟨Z2095,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2095,Z2095⟩,(zb 17 2 (by decide))⟩,⟨⟨Z823,(zp true [11,22,38] [] 0 0 (by decide)),Z823,Z823⟩,⟨Z1449,(zp true [31,41,47] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 44 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1463 u84 84) u90 90),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R Z2457 u16 16),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,(zp true [14,31] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R (R Z1094 u93 93) u117 117),(zp true [14,31,38] [] 0 0 (by decide)),(R (R Z1094 u93 93) u117 117),(R (R Z1094 u93 93) u117 117)⟩,⟨Z1768,(zp false [3,17,23] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2675,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2675,Z2675⟩⟩,⟨⟨Z365,(R (R (zp true [31,62] [32] 0 1 (by decide)) u63 63) u127 127),Z365,Z365⟩,⟨Z1187,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1187,Z1187⟩,⟨(R (R (R Z1990 u101 101) u110 110) u118 118),(zp false [5,17,18] [] 0 0 (by decide)),(R (R (R Z1990 u101 101) u110 110) u118 118),(R (R (R Z1990 u101 101) u110 110) u118 118)⟩,⟨bk107.2.2.2.1.2.1,(zp false [23,39,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1312,(R (R (R (zp true [25,38,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1312,Z1312⟩,⟨Z2100,(zp false [6,30,54] [] 0 0 (by decide)),Z2100,Z2100⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 53 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z933 u84 84) u90 90),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1574,(zp true [37,38,55] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z263,(R (R (zp true [21,62] [16] 1 0 (by decide)) u63 63) u127 127),Z263,Z263⟩,⟨Z1110,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1110,Z1110⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,18,53] [] 0 0 (by decide)) u118 118),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2809 u63 63),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z389,(R (R (zp true [38,62] [32] 0 1 (by decide)) u63 63) u127 127),Z389,Z389⟩,⟨Z1208,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1208,Z1208⟩,⟨(R (R Z2046 u101 101) u111 111),(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u64 Z3281 64),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z610,(zp true [7,35,59] [] 0 0 (by decide)),Z610,Z610⟩,⟨Z1387,(zp true [26,47,55] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 59 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z991,(zp true [11,47,55] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R (R Z1621 u93 93) u127 127),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u122 bk113.2.1.1.1.1 122),(zp false [17,23,27] [] 0 0 (by decide)),(R u122 bk113.2.1.1.1.1 122),(R u122 bk113.2.1.1.1.1 122)⟩⟩,⟨⟨Z296,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z296,Z296⟩,⟨Z1149,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u90 90),Z1149,Z1149⟩,⟨Z1866,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1866,Z1866⟩,⟨Z2843,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,11,37] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1225,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1225,Z1225⟩,⟨Z2062,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2062,Z2062⟩,⟨Z3359,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1409,(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),Z1409,Z1409⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,55] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1007,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1007,Z1007⟩,⟨Z1657,(zp false [3,6,39] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨Z2626,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z342,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),Z342,Z342⟩,⟨Z1166,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1166,Z1166⟩,⟨Z1885,(zp false [3,33,51] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2873,(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),Z2873,Z2873⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1252 u84 84),(R (R (R (zp true [25,26,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2084,(zp false [6,23,27] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z3436,(zp false [30,39,51] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z809,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z809,Z809⟩,⟨Z1427,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1427,Z1427⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 37 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 47 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,26,47] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1468,(zp true [35,37,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (zp true [14,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,(zp true [14,31,59] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1774,(zp false [3,17,33] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨(R Z2679 u84 84),(zp false [18,23,27] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z375 u16 16),(zp true [35,41] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1191,(R (R (R (zp true [21,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1191,Z1191⟩,⟨(R (R Z1995 u110 110) u118 118),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R u64 Z3057 64),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z592,(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z592,Z592⟩,⟨Z1319,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),Z1319,Z1319⟩,⟨Z2173,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2173,Z2173⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 54 0 (by decide)),Z35,Z35⟩,⟨Z958,(zp true [11,35,59] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1580,(zp true [37,47,59] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.1.1.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1114,(R (R (R (zp true [19,21,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1114,Z1114⟩,⟨Z1840,(zp false [3,20,33] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2819,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z393,(R (R (zp true [41,62] [16] 1 0 (by decide)) u63 63) u127 127),Z393,Z393⟩,⟨Z1213,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1213,Z1213⟩,⟨Z2050,(R (zp false [5,27,53] [] 0 0 (by decide)) u118 118),Z2050,Z2050⟩,⟨(R u64 (R Z3290 u62 62) 64),(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z615,(zp true [7,37,55] [] 0 0 (by decide)),Z615,Z615⟩,⟨Z1391,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z1391,Z1391⟩,⟨(R u43 Z2225 43),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 6 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z995,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z995,Z995⟩,⟨Z1625,(zp true [47,55,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z310,(R (R (R (zp true [25,62] [16] 1 0 (by decide)) u63 63) u90 90) u127 127),Z310,Z310⟩,⟨Z1154,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1154,Z1154⟩,⟨Z1873,(R (zp false [3,27,53] [] 0 0 (by decide)) u118 118),Z1873,Z1873⟩,⟨Z2847,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z463,(zp true [7,11,59] [] 0 0 (by decide)),Z463,Z463⟩,⟨Z1231,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1231,Z1231⟩,⟨Z2066,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2066,Z2066⟩,⟨Z3378,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z758,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z758,Z758⟩,⟨Z1413,(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),Z1413,Z1413⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [7,62] [32] 0 1 (by decide)) u63 63) u127 127),Z139,Z139⟩,⟨Z1044,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1044,Z1044⟩,⟨(R (R Z1673 u94 94) u128 128),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2647,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2647,Z2647⟩⟩,⟨⟨Z347,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z347,Z347⟩,⟨Z1175,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1175,Z1175⟩,⟨Z1889,(zp false [3,39,54] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2888 u118 118) u128 128),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [7,19,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1276,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨Z2088,(zp false [6,24,30] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z3462,(R (zp false [30,53,54] [] 0 0 (by decide)) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1431,(zp true [31,37,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 10 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z904,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),Z904,Z904⟩,⟨Z1521,(R (R (zp true [35,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1521,Z1521⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z194,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z194,Z194⟩,⟨Z1102,(R (R (zp true [14,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1102,Z1102⟩,⟨Z1780,(zp false [3,17,54] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.2.2.1.2.1,(zp false [18,24,27] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [35,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1195,(R (R (zp true [21,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1195,Z1195⟩,⟨Z2017,(zp false [5,17,51] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u122 Z3080 122),(zp false [24,27,54] [] 0 0 (by decide)),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z597,(zp true [7,31,47] [] 0 0 (by decide)),Z597,Z597⟩,⟨Z1361,(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1361,Z1361⟩,⟨(R Z2179 u58 58),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R Z2179 u58 58),(R Z2179 u58 58)⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 54 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z979,(zp true [11,37,59] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1589,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1589,Z1589⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z281 78),(zp true [22,41] [16] 1 0 (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1127,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1127,Z1127⟩,⟨Z1850,(zp false [3,23,27] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2834 u117 117) u127 127),(R (zp false [18,51,53] [] 0 0 (by decide)) u118 118),(R (R Z2834 u117 117) u127 127),(R (R Z2834 u117 117) u127 127)⟩⟩,⟨⟨Z397,(R (R (zp true [47,62] [32] 0 1 (by decide)) u63 63) u127 127),Z397,Z397⟩,⟨Z1217,(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),Z1217,Z1217⟩,⟨Z2054,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2054,Z2054⟩,⟨Z3322,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),(zp true [7,38,55] [] 0 0 (by decide)),(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1395,(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),Z1395,Z1395⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z999,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z999,Z999⟩,⟨Z1630,(zp false [3,5,17] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z330,(zp true [26,35] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1158,(R (R (zp true [19,28,35] [] 0 0 (by decide)) u84 84) u93 93),Z1158,Z1158⟩,⟨Z1877,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1877,Z1877⟩,⟨(R u64 Z2851 64),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,14,59] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1241,(zp true [22,47,55] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2072,(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),Z2072,Z2072⟩,⟨Z3392,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(zp true [11,14,47] [] 0 0 (by decide)),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨Z1417,(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1417,Z1417⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [11,59] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1065,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1065,Z1065⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2653,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),Z2653,Z2653⟩⟩,⟨⟨Z351,(zp true [31,37] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1179,(R (R (R (zp true [19,37,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1179,Z1179⟩,⟨Z1956,(zp false [5,6,17] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R (R Z2892 u118 118) u128 128),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,22,28] [] 0 0 (by decide)) u93 93),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1301 u90 90) u93 93),(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2092,(zp false [6,27,51] [] 0 0 (by decide)),Z2092,Z2092⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u78 Z818 78),(R (R (zp true [11,21,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1437,(zp true [31,38,55] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z908,(zp true [11,31,38] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R Z1541 u62 62),(zp true [35,55,59] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk49.1.1.2.1.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (R (zp true [19,62] [16] 1 0 (by decide)) u63 63) u84 84) u127 127),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1106,(R (R (zp true [14,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1106,Z1106⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2756 u62 62),(zp false [18,27,39] [] 0 0 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z383,(zp true [37,55] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1201,(R (R (zp true [21,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1201,Z1201⟩,⟨Z2032,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R u122 Z3093 122),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z605,(zp true [7,35,38] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1381,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1381,Z1381⟩,⟨bk43.1.2.2.2.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 59 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z985 u84 84),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1604,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1604,Z1604⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z288 78),(R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R (R (zp true [19,22,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1859,(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),Z1859,Z1859⟩,⟨(R (R Z2839 u117 117) u127 127),(zp false [20,23,39] [] 0 0 (by decide)),(R (R Z2839 u117 117) u127 127),(R (R Z2839 u117 117) u127 127)⟩⟩,⟨⟨Z402,(R (R (zp true [59,62] [32] 0 1 (by decide)) u63 63) u127 127),Z402,Z402⟩,⟨Z1221,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1221,Z1221⟩,⟨Z2058,(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),Z2058,Z2058⟩,⟨Z3351,(zp false [27,39,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(zp true [7,47,55] [] 0 0 (by decide)),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1401,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),Z1401,Z1401⟩,⟨Z2242,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,(zb 30 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1003,(R (R (R (zp true [14,19,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1003,Z1003⟩,⟨(R u64 Z1640 64),(zp false [3,5,39] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.1.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z335,(zp true [26,55] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1162,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1162,Z1162⟩,⟨Z1881,(zp false [3,30,39] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u64 Z2857 64),(zp false [20,39,51] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1248 u84 84),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2079,(zp false [6,20,30] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z3399,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z805 78),(R (R (zp true [11,19,25] [] 0 0 (by decide)) u84 84) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1423,(zp true [31,35,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 35 5 (by decide))⟩⟩,⟨⟨⟨Z163,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),Z163,Z163⟩,⟨(R Z1089 u93 93),(R (R (zp true [14,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1742,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨Z2662,(zp false [17,39,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z357,(zp true [31,55] [16] 1 0 (by decide)),Z357,Z357⟩,⟨Z1183,(R (R (R (zp true [19,41,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1183,Z1183⟩,⟨Z1965,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨(R u122 (R (R Z2996 u90 90) u121 121) 122),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u122 (R (R Z2996 u90 90) u121 121) 122),(R u122 (R (R Z2996 u90 90) u121 121) 122)⟩⟩,⟨⟨Z565,(zp true [7,22,38] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R (R Z1306 u93 93) u121 121),(R (R (R (zp true [25,35,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R (R Z1306 u93 93) u121 121),(R (R Z1306 u93 93) u121 121)⟩,⟨Z2096,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2096,Z2096⟩,(zb 17 4 (by decide))⟩,⟨⟨Z828,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z828,Z828⟩,⟨Z1458,(zp true [31,41,55] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 44 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1464 u84 84),(R (R (zp true [31,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨Z2479,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩⟩,⟨⟨Z185,(zp true [14,37] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1095,(zp true [14,31,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1769,(zp false [3,17,27] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R Z2676 u84 84),(zp false [18,20,39] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z366,(zp true [35,37] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1188,(R (R (R (zp true [19,55,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1188,Z1188⟩,⟨(R (R Z1991 u101 101) u110 110),(zp false [5,17,20] [] 0 0 (by decide)),(R (R Z1991 u101 101) u110 110),(R (R Z1991 u101 101) u110 110)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z589,(R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z589,Z589⟩,⟨Z1313,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1313,Z1313⟩,⟨Z2101,(zp false [6,39,51] [] 0 0 (by decide)),Z2101,Z2101⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 53 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z934 u90 90),(zp true [11,35,41] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1575,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1575,Z1575⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(R (R (zp true [21,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1111,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1111,Z1111⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2810,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2810,Z2810⟩⟩,⟨⟨Z390,(zp true [41,47] [32] 0 1 (by decide)),Z390,Z390⟩,⟨Z1209,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z1209,Z1209⟩,⟨(R Z2047 u111 111),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z3282 64),(zp false [24,33,39] [] 0 0 (by decide)),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z611,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z611,Z611⟩,⟨Z1388,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1388,Z1388⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z992,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z992,Z992⟩,⟨(R (R Z1622 u93 93) u127 127),(zp true [41,55,59] [] 0 0 (by decide)),(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨(R u122 bk113.1.2.2.2.2.2 122),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u122 bk113.1.2.2.2.2.2 122),(R u122 bk113.1.2.2.2.2.2 122)⟩⟩,⟨⟨Z300,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z300,Z300⟩,⟨Z1150,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u90 90),Z1150,Z1150⟩,⟨Z1867,(zp false [3,27,30] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2844,(zp false [20,27,39] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,11,41] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1227,(zp true [22,37,38] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨Z2063,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2063,Z2063⟩,⟨Z3372,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1410,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),Z1410,Z1410⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,30,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,59] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1008,(zp true [14,22,31] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1659,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1659,Z1659⟩,⟨Z2628,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z343,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z343,Z343⟩,⟨Z1167,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1167,Z1167⟩,⟨Z1886,(R (zp false [3,33,53] [] 0 0 (by decide)) u118 118),Z1886,Z1886⟩,⟨Z2876,(zp false [23,24,27] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1253 u84 84),(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u93 93),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2085,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2085,Z2085⟩,⟨Z3437,(zp false [30,39,54] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z810,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z810,Z810⟩,⟨Z1428,(zp true [31,37,38] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨Z2294,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z2294,Z2294⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 47 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z883,(zp true [11,26,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1471,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1471,Z1471⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (zp true [14,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1099,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1099,Z1099⟩,⟨Z1775,(zp false [3,17,39] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R Z2680 u84 84),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z376,(zp true [35,55] [32] 0 1 (by decide)),Z376,Z376⟩,⟨Z1192,(R (R (zp true [21,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1192,Z1192⟩,⟨Z1996,(zp false [5,17,30] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u64 Z3069 64),(zp false [24,27,30] [] 0 0 (by decide)),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z593,(zp true [7,31,35] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1321,(R (R (R (zp true [25,47,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1321,Z1321⟩,⟨(R Z2176 u58 58),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2176 u58 58),(R Z2176 u58 58)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 54 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z959,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z959,Z959⟩,⟨Z1583,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1583,Z1583⟩,⟨(R (R (R u113 Z2521 113) u117 117) u121 121),(zp false [17,18,39] [] 0 0 (by decide)),(R (R (R u113 Z2521 113) u117 117) u121 121),(R (R (R u113 Z2521 113) u117 117) u121 121)⟩⟩,⟨⟨(R Z272 u14 14),(zp true [22,35] [16] 1 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1115,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u90 90),Z1115,Z1115⟩,⟨Z1841,(zp false [3,20,39] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2820,(zp false [18,30,39] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z394,(R (R (zp true [41,62] [32] 0 1 (by decide)) u63 63) u127 127),Z394,Z394⟩,⟨Z1214,(zp true [22,26,31] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2051,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨Z3317,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z616,(zp true [7,37,59] [] 0 0 (by decide)),Z616,Z616⟩,⟨Z1392,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z1392,Z1392⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,24,27] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 63 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z996,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z996,Z996⟩,⟨Z1626,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1626,Z1626⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,24,27] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z320,(R (R (R (zp true [25,62] [32] 0 1 (by decide)) u63 63) u90 90) u127 127),Z320,Z320⟩,⟨Z1155,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1155,Z1155⟩,⟨Z1874,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1874,Z1874⟩,⟨(R u64 Z2848 64),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z469,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u63 63) u127 127),Z469,Z469⟩,⟨Z1235,(zp true [22,38,55] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z2067,(zp false [6,17,20] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z3382,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩,⟨⟨Z767,(zp true [11,14,31] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1414,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Z1414,Z1414⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),Z141,Z141⟩,⟨Z1056,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1056,Z1056⟩,⟨(R (R Z1674 u94 94) u128 128),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2648,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z348,(R (R (R (zp true [28,62] [16] 1 0 (by decide)) u63 63) u93 93) u127 127),Z348,Z348⟩,⟨Z1176,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1176,Z1176⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,51,53] [] 0 0 (by decide)) u118 118),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2889 u118 118),(zp false [23,27,30] [] 0 0 (by decide)),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,21,55] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1278,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1278,Z1278⟩,⟨Z2089,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2089,Z2089⟩,⟨Z3463,(R (zp false [33,39,53] [] 0 0 (by decide)) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u78 Z815 78),(R (R (R (zp true [11,19,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1432,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1432,Z1432⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z905,(R (R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z905,Z905⟩,⟨Z1524,(zp true [35,41,59] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1103,(zp true [14,37,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1781,(zp false [3,18,20] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2744,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2744,Z2744⟩⟩,⟨⟨Z380,(zp true [37,38] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1198,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1198,Z1198⟩,⟨Z2018,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),Z2018,Z2018⟩,⟨(R u122 Z3082 122),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z599,(zp true [7,31,55] [] 0 0 (by decide)),Z599,Z599⟩,⟨Z1362,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1362,Z1362⟩,⟨(R u122 Z2197 122),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u122 Z2197 122),(R u122 Z2197 122)⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 54 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z980,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z980,Z980⟩,⟨(R Z1594 u63 63),(zp true [38,41,59] [] 0 0 (by decide)),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk49.1.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z282 78),(zp true [22,55] [16] 1 0 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1133,(R (zp true [19,22,41] [] 0 0 (by decide)) u84 84),Z1133,Z1133⟩,⟨Z1853,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨(R (R Z2835 u117 117) u127 127),(zp false [18,51,54] [] 0 0 (by decide)),(R (R Z2835 u117 117) u127 127),(R (R Z2835 u117 117) u127 127)⟩⟩,⟨⟨Z398,(zp true [55,59] [32] 0 1 (by decide)),Z398,Z398⟩,⟨Z1218,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1218,Z1218⟩,⟨Z2055,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2055,Z2055⟩,⟨Z3325,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(zp true [7,38,59] [] 0 0 (by decide)),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1397,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z1397,Z1397⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 29 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,26] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1000,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1000,Z1000⟩,⟨(R u64 Z1632 64),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z331,(zp true [26,37] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1159,(R (R (R (R (zp true [19,28,62] [] 0 0 (by decide)) u63 63) u84 84) u93 93) u127 127),Z1159,Z1159⟩,⟨Z1878,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z1878,Z1878⟩,⟨Z2852,(zp false [20,30,33] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,14,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1242,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1242,Z1242⟩,⟨Z2076,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨Z3393,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z775 u111 111),(zp true [11,14,59] [] 0 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1419,(R (R (R (zp true [28,55,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1419,Z1419⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [11,62] [16] 1 0 (by decide)) u63 63) u127 127),Z160,Z160⟩,⟨Z1067,(R (R (R (zp true [14,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2654,(zp false [17,33,39] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z353,(zp true [31,41] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1180,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1180,Z1180⟩,⟨Z1959,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z1959,Z1959⟩,⟨(R u126 (R u122 Z2983 122) 126),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,22,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R (R Z1302 u90 90) u93 93) u121 121),(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),(R (R (R Z1302 u90 90) u93 93) u121 121),(R (R (R Z1302 u90 90) u93 93) u121 121)⟩,⟨Z2093,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2093,Z2093⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u78 Z819 78),(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1445,(zp true [31,38,59] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z930 u84 84) u90 90),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R (R Z1545 u14 14) u62 62),(R (R (zp true [35,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [19,62] [32] 0 1 (by decide)) u63 63) u84 84) u127 127),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1107,(R (R (zp true [14,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1107,Z1107⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2757,(zp false [18,27,51] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z384,(zp true [37,59] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1204,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1204,Z1204⟩,⟨Z2041,(zp false [5,20,30] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u122 Z3094 122),(zp false [24,30,33] [] 0 0 (by decide)),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z607,(zp true [7,35,41] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1382,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1382,Z1382⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 59 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z986 u84 84),(zp true [11,41,55] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1606,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1606,Z1606⟩,⟨(R u122 bk113.1.2.2.1.2.1 122),(zp false [17,20,39] [] 0 0 (by decide)),(R u122 bk113.1.2.2.1.2.1 122),(R u122 bk113.1.2.2.1.2.1 122)⟩⟩,⟨⟨(R u78 Z290 78),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u90 90),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1862,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1862,Z1862⟩,⟨Z2840,(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),Z2840,Z2840⟩⟩,⟨⟨Z405,(zp true [7,11,22] [] 0 0 (by decide)),Z405,Z405⟩,⟨Z1222,(zp true [22,35,41] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2059,(zp false [5,30,54] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z3352,(R (zp false [27,39,53] [] 0 0 (by decide)) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z724,(zp true [7,47,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1404,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z1404,Z1404⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1004,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u63 63) u127 127),Z1004,Z1004⟩,⟨(R u64 Z1643 64),(R (zp false [3,5,53] [] 0 0 (by decide)) u118 118),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,27,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z336,(R (R (zp true [26,62] [16] 1 0 (by decide)) u63 63) u127 127),Z336,Z336⟩,⟨Z1163,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1163,Z1163⟩,⟨Z1882,(zp false [3,30,51] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u64 Z2858 64),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,19,28] [] 0 0 (by decide)) u84 84) u93 93),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1249 u84 84),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2080,(zp false [6,20,39] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z3432,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u94 94) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u78 Z806 78),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1424,(zp true [31,35,41] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [14,26] [16] 1 0 (by decide)),Z164,Z164⟩,⟨(R (R Z1090 u93 93) u117 117),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R (R Z1090 u93 93) u117 117),(R (R Z1090 u93 93) u117 117)⟩,⟨Z1754,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨Z2666,(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),Z2666,Z2666⟩⟩,⟨⟨Z359,(zp true [31,55] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1184,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1184,Z1184⟩,⟨Z1967,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1967,Z1967⟩,⟨Z2999,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z579,(zp true [7,22,55] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1308,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1308,Z1308⟩,⟨Z2097,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2097,Z2097⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1460 u84 84) u90 90),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1465 u84 84) u90 90),(zp true [35,37,38] [] 0 0 (by decide)),(R (R Z1465 u84 84) u90 90),(R (R Z1465 u84 84) u90 90)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R Z188 u84 84),(zp true [14,55] [32] 0 1 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1096,(zp true [14,31,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1770,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1770,Z1770⟩,⟨(R Z2677 u84 84),(zp false [18,20,51] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z369,(zp true [35,38] [32] 0 1 (by decide)),Z369,Z369⟩,⟨Z1189,(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1189,Z1189⟩,⟨(R (R (R Z1993 u101 101) u110 110) u118 118),(zp false [5,17,23] [] 0 0 (by decide)),(R (R (R Z1993 u101 101) u110 110) u118 118),(R (R (R Z1993 u101 101) u110 110) u118 118)⟩,⟨(R (R Z3047 u121 121) u127 127),(zp false [23,51,54] [] 0 0 (by decide)),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1315,(R (R (R (zp true [25,41,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1315,Z1315⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 53 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z941,(zp true [11,35,47] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1577,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1577,Z1577⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [22,28] [16] 1 0 (by decide)) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1112,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u84 84) u90 90),Z1112,Z1112⟩,⟨Z1833,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1833,Z1833⟩,⟨(R Z2811 u63 63),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z391,(zp true [41,55] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1211,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1211,Z1211⟩,⟨(R (R Z2048 u101 101) u111 111),(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R u64 Z3283 64),(zp false [24,39,51] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z613,(zp true [7,37,38] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1389,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1389,Z1389⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z993,(zp true [11,55,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R Z1623 u127 127),(R (R (zp true [41,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.1.2.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z308,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),Z308,Z308⟩,⟨Z1152,(R (R (R (R (zp true [19,25,62] [] 0 0 (by decide)) u63 63) u84 84) u90 90) u127 127),Z1152,Z1152⟩,⟨Z1869,(zp false [3,27,39] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u64 Z2845 64),(R (zp false [20,27,53] [] 0 0 (by decide)) u118 118),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(zp true [7,11,47] [] 0 0 (by decide)),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨Z1229,(zp true [22,37,47] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2064,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2064,Z2064⟩,⟨Z3373,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u118 118),Z3373,Z3373⟩⟩,⟨⟨Z750,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z750,Z750⟩,⟨Z1411,(R (R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1411,Z1411⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [7,62] [16] 1 0 (by decide)) u63 63) u127 127),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1009,(zp true [14,22,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1668,(zp false [3,9,30] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨Z2645,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2645,Z2645⟩⟩,⟨⟨Z344,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),Z344,Z344⟩,⟨Z1168,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1168,Z1168⟩,⟨Z1887,(zp false [3,39,51] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2885,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1255,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u93 93),Z1255,Z1255⟩,⟨Z2086,(zp false [6,23,39] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z3439,(R (zp false [30,51,53] [] 0 0 (by decide)) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z812,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z812,Z812⟩,⟨Z1429,(zp true [31,37,47] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z894,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z894,Z894⟩,⟨Z1477,(zp true [35,38,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (zp true [19,25] [16] 1 0 (by decide)) u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1100,(zp true [14,35,55] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1778,(zp false [3,17,51] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,23,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zp true [35,59] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1193,(R (R (R (zp true [21,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1193,Z1193⟩,⟨Z2000,(zp false [5,17,33] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨(R u64 Z3070 64),(zp false [24,27,39] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z594,(zp true [7,31,37] [] 0 0 (by decide)),Z594,Z594⟩,⟨Z1324,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨Z2177,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 54 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z960,(zp true [11,37,47] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1584,(zp true [37,55,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2522,(zp false [17,18,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z273 u14 14),(zp true [22,37] [16] 1 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1122,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u93 93),Z1122,Z1122⟩,⟨Z1847,(zp false [3,20,51] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2823,(zp false [18,30,51] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z395,(zp true [47,55] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1215,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1215,Z1215⟩,⟨Z2052,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2052,Z2052⟩,⟨Z3318,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u63 63) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1393,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z1393,Z1393⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,22] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z997,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z997,Z997⟩,⟨Z1627,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1627,Z1627⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z323,(zp true [26,31] [16] 1 0 (by decide)),Z323,Z323⟩,⟨Z1156,(R (R (R (zp true [19,26,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1156,Z1156⟩,⟨Z1875,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1875,Z1875⟩,⟨(R u64 Z2849 64),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z474,(zp true [7,14,31] [] 0 0 (by decide)),Z474,Z474⟩,⟨Z1236,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1236,Z1236⟩,⟨Z2068,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2068,Z2068⟩,⟨Z3384,(R (R (zp false [29,33,53] [] 0 0 (by decide)) u94 94) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z1415,(R (R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1415,Z1415⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨Z147,(zp true [11,31] [32] 0 1 (by decide)),Z147,Z147⟩,⟨Z1063,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1063,Z1063⟩,⟨(R (R Z1675 u94 94) u128 128),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2650,(zp false [17,30,39] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z349,(R (R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u93 93) u127 127),Z349,Z349⟩,⟨Z1177,(R (R (R (zp true [19,35,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1177,Z1177⟩,⟨Z1943,(zp false [3,51,54] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R (R Z2890 u118 118) u128 128),(zp false [23,27,39] [] 0 0 (by decide)),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21,59] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1279,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1279,Z1279⟩,⟨Z2090,(zp false [6,27,30] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z3464,(R (zp false [39,51,53] [] 0 0 (by decide)) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u78 Z816 78),(zp true [11,21,41] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1433,(zp true [31,38,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 39 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z906,(zp true [11,31,35] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1530,(R (R (zp true [35,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1530,Z1530⟩,⟨bk49.1.1.2.1.2.1,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94) u118 118),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1104,(zp true [14,37,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1782,(zp false [3,18,23] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2750,(zp false [18,24,30] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z381,(zp true [37,41] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1199,(R (R (zp true [21,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1199,Z1199⟩,⟨Z2020,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨Z3087,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z602,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z602,Z602⟩,⟨Z1365,(R (R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1365,Z1365⟩,⟨(R u122 Z2201 122),(zp false [9,17,20] [] 0 0 (by decide)),(R u122 Z2201 122),(R u122 Z2201 122)⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 9 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z983 u84 84),(zp true [11,38,55] [] 0 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1597 u63 63),(R (R (zp true [38,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z284 78),(zp true [22,55] [32] 0 1 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1142 u94 94),(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1856,(zp false [3,23,39] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2836 u117 117),(zp false [20,23,27] [] 0 0 (by decide)),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z399,(R (R (zp true [55,62] [32] 0 1 (by decide)) u63 63) u127 127),Z399,Z399⟩,⟨Z1219,(R (R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1219,Z1219⟩,⟨Z2056,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2056,Z2056⟩,⟨Z3328,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1398,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1398,Z1398⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,27,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 30 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1001,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1001,Z1001⟩,⟨(R u64 Z1634 64),(zp false [3,5,30] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z333,(zp true [26,47] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1160,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1160,Z1160⟩,⟨Z1879,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨(R u64 Z2854 64),(zp false [20,30,51] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1243,(zp true [22,55,59] [] 0 0 (by decide)),Z1243,Z1243⟩,⟨Z2077,(zp false [6,20,27] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z3394,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1421,(R (R (R (zp true [28,59,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),Z1421,Z1421⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [11,62] [32] 0 1 (by decide)) u63 63) u127 127),Z161,Z161⟩,⟨Z1068,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1068,Z1068⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2659,(zp false [17,39,51] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z354,(zp true [31,47] [16] 1 0 (by decide)),Z354,Z354⟩,⟨Z1181,(R (R (R (zp true [19,38,62] [] 0 0 (by decide)) u63 63) u84 84) u127 127),Z1181,Z1181⟩,⟨Z1962,(zp false [5,6,39] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u126 (R u122 Z2984 122) 126),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,22,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1304 u90 90) u121 121),(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,⟨Z2094,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2094,Z2094⟩,(zb 17 1 (by decide))⟩,⟨⟨Z820,(zp true [11,22,35] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1446,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1446,Z1446⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 51 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z931 u84 84) u90 90),(zp true [11,31,47] [] 0 0 (by decide)),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1572,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1572,Z1572⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [21,35] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1108,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1108,Z1108⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2787,(R (zp false [18,27,53] [] 0 0 (by decide)) u118 118),Z2787,Z2787⟩⟩,⟨⟨Z385,(R (R (zp true [37,62] [32] 0 1 (by decide)) u63 63) u127 127),Z385,Z385⟩,⟨Z1206,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1206,Z1206⟩,⟨(R (R Z2043 u101 101) u111 111),(zp false [5,20,39] [] 0 0 (by decide)),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z3098,(zp false [24,30,39] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z608,(zp true [7,35,47] [] 0 0 (by decide)),Z608,Z608⟩,⟨Z1383,(R (R (zp true [26,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,17,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 59 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z988,(zp true [11,41,59] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1615,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1615,Z1615⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z291 78),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R (zp true [19,25,37] [] 0 0 (by decide)) u84 84) u90 90),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1863,(zp false [3,24,30] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2841,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1223,(zp true [22,35,55] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2060,(R (zp false [5,39,53] [] 0 0 (by decide)) u118 118),Z2060,Z2060⟩,⟨Z3353,(R (zp false [27,51,53] [] 0 0 (by decide)) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1407,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z1407,Z1407⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,38] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1005,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1005,Z1005⟩,⟨(R Z1646 u16 16),(zp false [3,6,27] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z340,(R (R (zp true [26,62] [32] 0 1 (by decide)) u63 63) u127 127),Z340,Z340⟩,⟨Z1164,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1164,Z1164⟩,⟨Z1883,(zp false [3,30,54] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u64 Z2860 64),(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z512,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z512,Z512⟩,⟨(R Z1250 u84 84),(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2081,(zp false [6,20,51] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z3433,(zp false [30,33,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u78 Z807 78),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u84 84) u93 93),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1425,(zp true [31,35,47] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [14,26] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R Z1091 u117 117),(R (R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u93 93) u127 127),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z1755,(zp false [3,17,18] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2668,(zp false [17,51,54] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z360,(zp true [31,59] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1185,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1185,Z1185⟩,⟨Z1969,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1969,Z1969⟩,⟨bk43.2.2.2.1.2.1,(zp false [23,30,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1309,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z1309,Z1309⟩,⟨Z2098,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2098,Z2098⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1461 u84 84) u90 90),(zp true [31,47,55] [] 0 0 (by decide)),(R (R Z1461 u84 84) u90 90),(R (R Z1461 u84 84) u90 90)⟩,⟨Z2435,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),Z2435,Z2435⟩,(zb 42 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

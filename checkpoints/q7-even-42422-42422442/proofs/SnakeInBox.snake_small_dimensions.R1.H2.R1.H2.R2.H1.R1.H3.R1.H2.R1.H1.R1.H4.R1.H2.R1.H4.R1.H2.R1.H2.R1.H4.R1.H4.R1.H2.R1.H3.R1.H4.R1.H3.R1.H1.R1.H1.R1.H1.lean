import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s39625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153060609606910172) (lf 130849266171916) (lf 57349)) (node (lf 88255274378863047984037892) (lf 10201096216) (lf 9003074085033454960744) (lf 88255274378863047984037892)) (node (lf 35738356146207) (lf 9150422813661565763608) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810525) (lf 9298167921729048674362) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3178765) (lf 7674611236765148987428) (lf 110511187370119)) (node (lf 1044931881915957384) (lf 1135014320964337722) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 46734412128261) (lf 6863008537417445982238) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 136354475212896) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288473615) (lf 3391803) (lf 9445795906519405789222) (lf 3288473615)) (node (lf 61026049810471) (lf 9371630615761105649680) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 102265856147496) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 6125057697579801018376) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 3162479) (lf 8707800049377184710706) (lf 1253401)) (node (lf 34638307680295) (lf 9150593946049359642640) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 105558217064494) (lf 729159) (lf 729159)) (node (lf 16712130791) (lf 8781587002582412951560) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 9445881521099733975230) (lf 738668408241160206) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 1008913529518686238) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200686117051) (lf 1008889885857775640) (lf 140200686117051) (lf 140200686117051)) (node (lf 778271) (lf 8265096213702441074752) (lf 778271) (lf 778271))) (node (node (lf 7379454317793767399558) (lf 3424537) (lf 882795691481989156) (lf 7379454317793767399558)) (node (lf 837764100167843978) (lf 954873085252239432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490512007) (lf 9371810767442782191646) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 14965768204) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559497) (lf 3342661) (lf 882798990016872490) (lf 114910844559497)) (node (lf 35737416622097) (lf 8264898028930557345808) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405532717199) (lf 113260972589096) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930598572) (lf 8560036922513145774088) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3959676955) (lf 3187075) (lf 1153025966801928248) (lf 3959676955)) (node (lf 35737953558569) (lf 711652309108768792) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827015) (lf 15033172014) (lf 1827015) (lf 1827015)) (node (lf 113643749955258445950812216) (lf 747687700647411724) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11074183301) (lf 14167680482238421270592) (lf 8781451897892126474254) (lf 11074183301)) (node (lf 57727112241189) (lf 900827139401121836) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592317) (lf 139648178307096) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 116561655005256) (lf 843877) (lf 843877))) (node (node (lf 9887797121270128132100) (lf 3227943) (lf 765703199876530214) (lf 9887797121270128132100)) (node (lf 33538393350181) (lf 15033172003) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147973) (lf 9150539910550412492830) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 129756532932668) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1243006692703223812) (lf 3473749) (lf 9445795908718429044778) (lf 1243006692703223812)) (node (lf 105564995944592) (lf 7084369458605781860368) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395921) (lf 7084369473998944649260) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896947) (lf 7231916385199915925512) (lf 7986896947) (lf 7986896947))) (node (node (lf 1302559) (lf 3342721) (lf 1153025966801928252) (lf 1302559)) (node (lf 34638710399019) (lf 6715389545532692463640) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901657) (lf 105565330604086) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410180968664) (lf 1071947978161569804) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 7305658333200028598407) (lf 1157563659344150720) (lf 81367887446036) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 1597486) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953567408) (lf 774706000413687838) (lf 12953567408) (lf 12953567408)) (node (lf 1892547) (lf 1144052852273938508) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955787) (lf 3309873) (lf 1071947978161717286) (lf 113810124955787)) (node (lf 1062946280693907620) (lf 1135043458626453624) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 94569274638376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129196200) (lf 936823494652559368) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14295408773) (lf 3473761) (lf 1153018270220517424) (lf 14295408773)) (node (lf 133603213631667) (lf 9150449830861283524624) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 123156845821996) (lf 1990867) (lf 1990867)) (node (lf 16980549875) (lf 855758700152324104) (lf 16980549875) (lf 16980549875))) (node (node (lf 6510092319) (lf 1144003925214478352) (lf 1099008059235991612) (lf 6510092319)) (node (lf 35738222026797) (lf 10200924184) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007691) (lf 9371954895824997842998) (lf 1007691) (lf 1007691)) (node (lf 70926889558125) (lf 1071953475719790604) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023726655) (lf 936856480001851404) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 1144021517937393688) (lf 9445831974898843418734) (lf 95119098552453)) (node (lf 34638576148511) (lf 864774696439644184) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 139650460008506) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499205) (lf 3326221) (lf 792723698397610020) (lf 110510650499205)) (node (lf 32438613270539) (lf 954868685058244672) (lf 32438613270539) (lf 32438613270539)) (node (lf 97926681115943859833552900) (lf 7084387480700872769566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 9372063005305799114848) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 3195197) (lf 8560090984400371990570) (lf 26939175837705)) (node (lf 34637770711055) (lf 6862900443329807499280) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 8265006128515753967656) (lf 1695823) (lf 1695823)) (node (lf 68726792429645) (lf 738665109706276872) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3825410069) (lf 3178869) (lf 9445795913116475555890) (lf 3825410069)) (node (lf 93696104730989123407757334) (lf 138548129792016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974931) (lf 12885426222) (lf 974931) (lf 974931)) (node (lf 17114783975) (lf 9445777875628221857800) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 2105473) (lf 747675607227482126) (lf 872488965)) (node (lf 100616656707719) (lf 1134996726899245086) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015911309471) (lf 1143997876692156440) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 9150593972437638709312) (lf 1826975) (lf 1826975))) (node (node (lf 2885787659) (lf 3440927) (lf 1071946878650122276) (lf 2885787659)) (node (lf 1053944578863022218) (lf 123158389325900) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646665) (lf 9298059819944828796958) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 122606552842276) (lf 16577798375) (lf 16577798375))) (node (node (lf 114361021636750) (lf 3457353) (lf 1071950177185005610) (lf 114361021636750)) (node (lf 91880723694654925561987088) (lf 6862963493724590800912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8781650092566125297806) (lf 9150593959243499175976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584176538450182190) (lf 6494019600652427411464) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1532059) (lf 3416479) (lf 1044949469739221048) (lf 1532059)) (node (lf 66524279136297) (lf 9150296712871999160344) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 16643981358) (lf 2023575) (lf 2023575)) (node (lf 141303956300021) (lf 90163711868940) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1006706695) (lf 141304358969569) (lf 1152999578522812430) (lf 1006706695)) (node (lf 31338833174537) (lf 13087637548) (lf 31338833174537) (lf 31338833174537)) (node (lf 70922862583857) (lf 756691601904173086) (lf 70922862583857) (lf 70922862583857)) (node (lf 876647) (lf 139651399532616) (lf 876647) (lf 876647))) (node (node (lf 43432789811215) (lf 3457321) (lf 792724797909237798) (lf 43432789811215)) (node (lf 59927477755949) (lf 1117015863829921888) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035269) (lf 9298167906335885885470) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757367775272) (lf 140751649374268) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10268876947) (lf 3424599) (lf 855780690384846896) (lf 10268876947)) (node (lf 32439284424723) (lf 9150404794865009737744) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912858284177) (lf 9371765739143089799212) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 9002803816279254106120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014032031887) (lf 878288798419763216) (lf 1071964470836232252) (lf 105014032031887)) (node (lf 105015911276715) (lf 774702703892070424) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 9298059833138968330294) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 93462246801420) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 9445795896623801139220) (lf 40134926016521)) (node (lf 128104447402149) (lf 107214598144054) (lf 128104447402149) (lf 128104447402149)) (node (lf 140750441922736) (lf 774706002426953758) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925283) (lf 136353267253326) (lf 1925283) (lf 1925283))) (node (node (lf 927820697673220230) (lf 3227955) (lf 936839987327369254) (lf 927820697673220230)) (node (lf 26941189349415) (lf 6198790635077291409424) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 1008898681950552104) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 6272532570977943535624) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691241495) (lf 3309923) (lf 9445795912016963928112) (lf 3691241495)) (node (lf 12013838485) (lf 8265042144118633463824) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632900) (lf 837769590141796398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114405) (lf 1062924286098374664) (lf 16712114405) (lf 16712114405))) (node (node (lf 6510092305) (lf 774708756306296856) (lf 8560226103384309628990) (lf 6510092305)) (node (lf 1423172670715281452) (lf 7084369463003828371480) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810635) (lf 9298276005921082507318) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658419804) (lf 855781789896425484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1335429) (lf 115457138711701987074490430) (lf 1062977062656868364) (lf 1335429)) (node (lf 15369347237) (lf 878301993499017246) (lf 15369347237) (lf 15369347237)) (node (lf 69823216705567) (lf 9150449835259330035736) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980386013) (lf 8265042170506912530496) (lf 16980386013) (lf 16980386013))) (node (node (lf 92919001391241) (lf 3178773) (lf 9445525689442251440164) (lf 92919001391241)) (node (lf 90068884532267570048622626) (lf 12885426211) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 7379562407478526738462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 139654889193596) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398541) (lf 3211583) (lf 93462515351594) (lf 44533509398541)) (node (lf 91277957943850287122169894) (lf 9150296708473952649232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100948774286038799349235726) (lf 9371810772940340330536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 8707601867903835865096) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 84122774184073) (lf 3309941) (lf 114354578489400) (lf 84122774184073)) (node (lf 135801968418983) (lf 9372080975723843518480) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 13422362670) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 738668406630367244) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 70927023808609) (lf 9445480641351349747726) (lf 2483134469)) (node (lf 1035927981128999074) (lf 900827139132686376) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 864796144299327646) (lf 9150539907251877609496) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 106390194929471084095537232) (lf 138551351017536) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 13624270987) (lf 3178789) (lf 8781505953182282924068) (lf 13624270987)) (node (lf 26941055131661) (lf 139648916504652) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 1134993975838081054) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 122606955495466) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 3359055) (lf 8707718980185845383210) (lf 3422724115)) (node (lf 11215908654132681310224) (lf 9150359758868735950864) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535523156041) (lf 138549740404776) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 7674611221371986198536) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550627475) (lf 3359103) (lf 1153049056546455608) (lf 12550627475)) (node (lf 66524816023577) (lf 6715371531134182948888) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 1144050653250650158) (lf 5973385289) (lf 5973385289)) (node (lf 141303956283609) (lf 1044925280483049484) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 10134560903) (lf 141304224751809) (lf 1044913185855340558) (lf 10134560903)) (node (lf 26940786647049) (lf 107214866432046) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575921) (lf 7379454321087469649950) (lf 4362575921) (lf 4362575921)) (node (lf 106994141370981130044981282) (lf 14227767372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81605370651179753903570950) (lf 3309867) (lf 9445525690541763067942) (lf 81605370651179753903570950)) (node (lf 59926403915789) (lf 16644333688) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 139648580960286) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 738665108095467528) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268876933) (lf 3391835) (lf 1153018270220484656) (lf 10268876933)) (node (lf 11289920813158002606098) (lf 9150422809263519252496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912791167120) (lf 105564659515436) (lf 114912791167120) (lf 114912791167120)) (node (lf 66528306045013) (lf 855758700152291336) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 999903581552459918) (lf 878307490117713936) (lf 1062963868517138492) (lf 999903581552459918)) (node (lf 138001528610987) (lf 9150359763266782461976) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 1144014369366573110) (lf 16711885001) (lf 16711885001)) (node (lf 16980598971) (lf 1044928579017981964) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 8560036937906308562980) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 13087719478) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 819741997224280094) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 123159530176596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 3473719) (lf 1098969576328626214) (lf 1187857)) (node (lf 34637904994343) (lf 6862873421732043227152) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 7084369471799921393704) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 7010402333927667777544) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3260777) (lf 1062947375842525234) (lf 10268893319)) (node (lf 11946721428) (lf 9664299024) (lf 11946721428) (lf 11946721428)) (node (lf 134704738771141) (lf 12214255662) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513108) (lf 7674701293364533772296) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 417827) (lf 878304192119652376) (lf 9003056050843736145988) (lf 417827)) (node (lf 1564735) (lf 100065759117336) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 12482871354) (lf 1826971) (lf 1826971)) (node (lf 139105067245805) (lf 129749620293644) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1335431) (lf 141304358887615) (lf 1071986461069115404) (lf 1335431)) (node (lf 30239321546759) (lf 900827138461597726) (lf 30239321546759) (lf 30239321546759)) (node (lf 69823216607263) (lf 8265042148516679974936) (lf 69823216607263) (lf 69823216607263)) (node (lf 2072797) (lf 12885524544) (lf 2072797) (lf 2072797))) (node (node (lf 6198790635083801870468) (lf 3293461) (lf 1044925280483213348) (lf 6198790635083801870468)) (node (lf 102815948431499) (lf 1116999922857476160) (lf 102815948431499) (lf 102815948431499)) (node (lf 6912811079) (lf 8265006123018195828766) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 1004417075240370184) (lf 16443547813) (lf 16443547813))) (node (node (lf 5436219409) (lf 3178821) (lf 1062942977796014122) (lf 5436219409)) (node (lf 35737416622125) (lf 6715371526736136437776) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858300559) (lf 1008898681950797864) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554371817700) (lf 6567788562548890320904) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 972861642219094152) (lf 3424633) (lf 134148203708472) (lf 972861642219094152)) (node (lf 1107989974220161174) (lf 6715326495137909162008) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777815) (lf 136347495530542) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 855761998686830604) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630814725) (lf 70926889590849) (lf 7010555459613533536270) (lf 4630814725)) (node (lf 1384489) (lf 13087604776) (lf 1384489) (lf 1384489)) (node (lf 1144019871287656606) (lf 9298167903037351002136) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714764496) (lf 9372081002112122585152) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42334217707533) (lf 3309861) (lf 8781695104366632828964) (lf 42334217707533)) (node (lf 59926403964965) (lf 14228414548) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877828) (lf 9150512888952648220702) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 129749620514872) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 8707800044979138199594) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1008885487811018768) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523123217) (lf 837764092583591980) (lf 44535523123217) (lf 44535523123217)) (node (lf 139654017630414) (lf 6567833598545164107784) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14765211796) (lf 3473791) (lf 1044939574134423612) (lf 14765211796)) (node (lf 11511308765289750265880) (lf 8264898033328603856920) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120967257) (lf 102266795671606) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410315284712) (lf 792724797103849484) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11208351879) (lf 1157564759124410560) (lf 8781505941087655018510) (lf 11208351879)) (node (lf 57727112224777) (lf 113262784528430) (lf 57727112224777) (lf 57727112224777)) (node (lf 8657575993) (lf 92369580261406) (lf 8657575993) (lf 8657575993)) (node (lf 1876163) (lf 16643981388) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431691) (lf 3506479) (lf 882796790993584166) (lf 113809185431691)) (node (lf 130304007577771) (lf 16912449603) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 774711497971826728) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425608) (lf 74770548883464) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14295441557) (lf 3318163) (lf 1044931877553012784) (lf 14295441557)) (node (lf 16308953267) (lf 7600923328666862616592) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 11543347244) (lf 696403) (lf 696403)) (node (lf 13724936103172250566740) (lf 1062924286098341896) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 4362330137) (lf 10939924496) (lf 1071984262045827132) (lf 4362330137)) (node (lf 1126004372998078634) (lf 864774695634190360) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778333) (lf 9298113876334496874550) (lf 778333) (lf 778333)) (node (lf 16846315707) (lf 96761050169356) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 84122371432583) (lf 3211529) (lf 6567806592340562624548) (lf 84122371432583)) (node (lf 792726454291169416) (lf 900827140340645946) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 46734412161093) (lf 1008893184392413214) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 138552693194836) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898509) (lf 3211577) (lf 8707800042780114944038) (lf 44531361898509)) (node (lf 61027123601455) (lf 8264825971336519286800) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710789) (lf 100066832859176) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 6272559592575707807752) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3244397) (lf 1062947375842558002) (lf 10671546503)) (node (lf 1499191) (lf 113259361976336) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 954865381221548078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800691) (lf 8560172030501967134728) (lf 8523800691) (lf 8523800691))) (node (node (lf 1466531) (lf 954870333587488792) (lf 9445831951809099235396) (lf 1466531)) (node (lf 69823350956091) (lf 837753098675372056) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 8265096210403906191418) (lf 2056395) (lf 2056395)) (node (lf 139104664527069) (lf 107756703416332) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 90117) (lf 1139548161054703836) (lf 134148203708428) (lf 90117)) (node (lf 10773348921001831055364) (lf 13087473688) (lf 9445795942803289505896) (lf 10773348921001831055364)) (node (lf 69823350956079) (lf 9297996766251510611992) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321749) (lf 9371954898024021098554) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261111943) (lf 3195149) (lf 8560054952304818077732) (lf 110512261111943)) (node (lf 1044931881915941000) (lf 1144021520219095098) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 97926090784102505085681668) (lf 7084369466302363254814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 138553498501216) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435957263) (lf 3506491) (lf 792726996932493354) (lf 5435957263)) (node (lf 34637770743823) (lf 6198817656675055681552) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551661581) (lf 9371783751342576058408) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 6272631650169745866760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301653) (lf 3285391) (lf 9003056040948131495986) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 9298167898639304491024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974937) (lf 927847081589604398) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 9002947931467330224136) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597587) (lf 9445881521099197104318) (lf 7010501416418004992014) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 10940039198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691372703) (lf 10201169944) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 116561118134336) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793767399556) (lf 3522841) (lf 936838887815741476) (lf 7379454317793767399556)) (node (lf 1053944578930204834) (lf 13423370312) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 8265042151815214858270) (lf 15503843527) (lf 15503843527)) (node (lf 7449927751) (lf 129756532932620) (lf 7449927751) (lf 7449927751))) (node (node (lf 96766755192968) (lf 3375433) (lf 936842186350624810) (lf 96766755192968)) (node (lf 26941055115281) (lf 92368640737296) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405532684431) (lf 8265096200508301541416) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554371768492) (lf 8707610875103090622472) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1302683) (lf 3219847) (lf 1044942872669356088) (lf 1302683)) (node (lf 35737953558553) (lf 7822131139562495524888) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023647) (lf 1117015860944044078) (lf 2023647) (lf 2023647)) (node (lf 113643491687329514818043960) (lf 765702099425329164) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221666949) (lf 141304359002361) (lf 78069352562702) (lf 13221666949)) (node (lf 31339370061863) (lf 107213927055404) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356228145) (lf 9298275989428408090648) (lf 35738356228145) (lf 35738356228145)) (node (lf 876645) (lf 123158724870216) (lf 876645) (lf 876645))) (node (node (lf 9887797121270329483268) (lf 3260711) (lf 765703200144965670) (lf 9887797121270329483268)) (node (lf 26941055082509) (lf 15033720928) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 9298113863140357341214) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004648) (lf 129749620613180) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10182981044251920580612) (lf 3490133) (lf 801737494722134064) (lf 10182981044251920580612)) (node (lf 105564995911824) (lf 819734302119346192) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750363153) (lf 819749695282135084) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 7674638242969750470664) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563215) (lf 13086605347) (lf 936856480001851452) (lf 2080563215)) (node (lf 33539064487979) (lf 6862963498122637312024) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 9150449851752004452406) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 1153012772662198284) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3162371) (lf 1062930883168108564) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 138551552344110) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140750441922736) (lf 6715389548831227346974) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892515) (lf 116562057658446) (lf 1892515) (lf 1892515))) (node (node (lf 113810124955783) (lf 3326257) (lf 1153012772662345766) (lf 113810124955783)) (node (lf 129754184655018) (lf 1144050657881211000) (lf 129754184655018) (lf 129754184655018)) (node (lf 8560262142083443769480) (lf 819747494782418984) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020815994978472) (lf 1044909887320064008) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1237015) (lf 3490145) (lf 8707800048277673082928) (lf 1237015)) (node (lf 133602945163411) (lf 9298023783451228373008) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 136350985551916) (lf 1728659) (lf 1728659)) (node (lf 139104933028069) (lf 882780298319200264) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 4362280977) (lf 1144021517400522768) (lf 1153051255569743932) (lf 4362280977)) (node (lf 68723839311931) (lf 1116976278525034520) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608356753915930) (lf 136351656640566) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558077) (lf 1098975073886666764) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 1106053) (lf 115457138711704186634747998) (lf 1153029265336860684) (lf 1106053)) (node (lf 11342749829) (lf 774708756708950046) (lf 11342749829) (lf 11342749829)) (node (lf 69823216705591) (lf 7600923333064909127704) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 9298276008120105762874) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325701) (lf 3162383) (lf 8560081973902582349860) (lf 92919001325701)) (node (lf 58827831877675) (lf 954870336271843392) (lf 58827831877675) (lf 58827831877675)) (node (lf 1026937276696404162) (lf 8264979101420431556638) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443580645) (lf 9372081019704308629600) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 3244349) (lf 8707664936990316838954) (lf 44531361882121)) (node (lf 61027123585063) (lf 7084261372214724771856) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806735) (lf 105564391079976) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 7231862342004387381256) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 31337759285257) (lf 3195253) (lf 9445831941913494585394) (lf 31337759285257)) (node (lf 105015642841255) (lf 139647641436176) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 1116998268757737518) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 9003074032256896827400) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483101701) (lf 70927023841401) (lf 747675607495917582) (lf 2483101701)) (node (lf 127005875314855) (lf 1135014319085289502) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866551) (lf 113259898847256) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297))) (node (node (lf 2885804043) (lf 3473695) (lf 1098968476816998436) (lf 2885804043)) (node (lf 1417261) (lf 1335372) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 1008893184392658974) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1062965521542905892) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256136) (lf 3375437) (lf 1098971775351881770) (lf 936845489248256136)) (node (lf 11215908654132681343016) (lf 7084324422609508073488) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8781650092566125265038) (lf 9298167911833444024360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503516619794991923246) (lf 765686707202113544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671579283) (lf 3441021) (lf 1062977062656868408) (lf 10671579283)) (node (lf 66524279136281) (lf 9297870665461944008728) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 16912449582) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905775554793) (lf 90163980304396) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617319431) (lf 141304358969537) (lf 855761998687207438) (lf 2617319431)) (node (lf 57728185999399) (lf 1116999921515298860) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738222010417) (lf 6715371534432717832222) (lf 35738222010417) (lf 35738222010417)) (node (lf 942183) (lf 9298276015816687157320) (lf 942183) (lf 942183))) (node (node (lf 43433863553039) (lf 3162411) (lf 8560081975002093977638) (lf 43433863553039)) (node (lf 59926672416781) (lf 1117015865977405536) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 9371954882630858309662) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757233557544) (lf 140746079068220) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10268876947) (lf 3490135) (lf 1044931877552980016) (lf 10268876947)) (node (lf 63225878470707) (lf 9371765723749927010320) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709085573265) (lf 102266124582956) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 9445525674049088651272) (lf 2007157) (lf 2007157))) (node (node (lf 105014031999119) (lf 878294295977984016) (lf 1098986069003108412) (lf 105014031999119)) (node (lf 105015911276699) (lf 7600833261072361553944) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 1008906378532192310) (lf 15101272265) (lf 15101272265)) (node (lf 17114833147) (lf 93462515236876) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 6494001601647080685604) (lf 40134926082057)) (node (lf 97318121824393) (lf 954870335600754742) (lf 97318121824393) (lf 97318121824393)) (node (lf 17181450416) (lf 94568603549726) (lf 17181450416) (lf 17181450416)) (node (lf 1990851) (lf 138552290541646) (lf 1990851) (lf 1990851))) (node (node (lf 927828394321764490) (lf 3359031) (lf 1044926379994873894) (lf 927828394321764490)) (node (lf 34637904994347) (lf 6346364587667236257808) (lf 34637904994347) (lf 34637904994347)) (node (lf 7181279307) (lf 11274666024) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 6493893499862860808200) (lf 7449960491) (lf 7449960491))) (node (node (lf 84022336846697872777953286) (lf 3178857) (lf 9445831940813982957616) (lf 84022336846697872777953286)) (node (lf 16443138213) (lf 109960827043856) (lf 16443138213) (lf 16443138213)) (node (lf 102762089264516544363790356) (lf 864791188308672558) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114389) (lf 1071931485487333384) (lf 16712114389) (lf 16712114389))) (node (node (lf 303139) (lf 878296495538143256) (lf 9003074061943710777406) (lf 303139)) (node (lf 11658900736126696767532) (lf 819738700165857304) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056413) (lf 105565599039546) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658288700) (lf 4026990604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 1071984262045827084) (lf 1597573)) (node (lf 8412490009117514285188) (lf 878304192522305566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638307647519) (lf 9298023787849274884120) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843421) (lf 109964048269376) (lf 1843421) (lf 1843421))) (node (node (lf 110511187435657) (lf 3195157) (lf 801730897652367396) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 12886237248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1026937276495052932) (lf 864777994974527518) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 9372081032898448162936) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288473609) (lf 3350935) (lf 855777391849963562) (lf 3288473609)) (node (lf 91277957943850287122169870) (lf 9297870661063897497616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 8265042157312772997160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944442740780) (lf 9445471630853560107016) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 84122707067016) (lf 3252619) (lf 127550328635448) (lf 84122707067016)) (node (lf 105015642742935) (lf 6198817661073102192664) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 113254932774958) (lf 1827033) (lf 1827033)) (node (lf 70926621139061) (lf 747675606019325964) (lf 70926621139061) (lf 70926621139061)))) (node (node (node (lf 4630618117) (lf 70927023808577) (lf 765690006005432334) (lf 4630618117)) (node (lf 1035920284480454790) (lf 107213658619944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1144019871287689398) (lf 9298113859841822457880) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 141302345474257) (lf 139650862661696) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476885643) (lf 3195173) (lf 9002866882067200196644) (lf 11476885643)) (node (lf 59926672416811) (lf 139651063988300) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120437257) (lf 1144001175227039774) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 116010288382000) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3408207) (lf 8781505956480817807402) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 9371720687753653223440) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412365) (lf 139649252048936) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663206) (lf 8707628889501600137224) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12550627467) (lf 3383707) (lf 1099008059235991608) (lf 12550627467)) (node (lf 66524279021593) (lf 7084306412609045069848) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 1144052852273938478) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 1062939679260966924) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208302727) (lf 141304224555201) (lf 1062927584633257998) (lf 11208302727)) (node (lf 57727649128485) (lf 107215269134382) (lf 57727649128485) (lf 57727649128485)) (node (lf 8657575997) (lf 756691603917439006) (lf 8657575997) (lf 8657575997)) (node (lf 1892581) (lf 15033172044) (lf 1892581) (lf 1892581))) (node (node (lf 81605370723237347941498886) (lf 3326251) (lf 8781451911086266007590) (lf 81605370723237347941498886)) (node (lf 59927477723149) (lf 16644595832) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668971721) (lf 9298275992726942973982) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 747672307484426248) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1253525) (lf 3440987) (lf 855780690384879664) (lf 1253525)) (node (lf 11289920815357025861650) (lf 9371783738148436525072) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123159329751184) (lf 9371810775139363586092) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724936103172250681444) (lf 882780298319167496) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 999903581552427150) (lf 900827137522073616) (lf 1071971067906097212) (lf 999903581552427150)) (node (lf 102816351084699) (lf 9371720692151699734552) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 113261912113206) (lf 14564270233) (lf 14564270233)) (node (lf 17114816755) (lf 1062942977795899404) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 8707610890496253411364) (lf 79791760605869319544422404)) (node (lf 128104984289445) (lf 1135014320695902262) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 837756396002197534) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9150593983432754987092) (lf 1876069) (lf 1876069))) (node (node (lf 9346855575561) (lf 3506487) (lf 1153012772662378534) (lf 9346855575561)) (node (lf 26941189316623) (lf 7084234350616960499728) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053955576127045770) (lf 819747496258879528) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 7674485120582419595272) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282175639) (lf 3309929) (lf 1098976173398360114) (lf 12282175639)) (node (lf 16376021156) (lf 1134986279256686608) (lf 16376021156) (lf 16376021156)) (node (lf 134704470204565) (lf 864793387331960878) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 8707718961494147710984) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 878307490654584856) (lf 9445777908613570691140) (lf 1351843)) (node (lf 35738356244535) (lf 9150404799263056248856) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 1116994970222952506) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 134148203675660) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597575) (lf 140204578824383) (lf 1099008059235991564) (lf 1597575)) (node (lf 56628540153895) (lf 107212987531294) (lf 56628540153895) (lf 56628540153895)) (node (lf 96111964126363120197550110) (lf 109961363914776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794719) (lf 1116998268757835840) (lf 794719) (lf 794719))) (node (node (lf 7379382255801213173892) (lf 3277079) (lf 1062939679261130788) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 1135014321366990912) (lf 129205167038635) (lf 129205167038635)) (node (lf 4899528711) (lf 105563719991326) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 122606552645644) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 3195205) (lf 1071950177184972842) (lf 97316511015049)) (node (lf 26941189365777) (lf 7084306408210998558736) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405666967751) (lf 11274911784) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930598572) (lf 747672308692598792) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118757524684936) (lf 3449251) (lf 140746078781496) (lf 118757524684936)) (node (lf 1107986125593821334) (lf 6862900447727854010392) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728711) (lf 13825065006) (lf 1728711) (lf 1728711)) (node (lf 70926621024313) (lf 1062927584632881164) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 10000343173) (lf 70926889394241) (lf 8707655914397899292686) (lf 10000343173)) (node (lf 26940786663461) (lf 837764099630121004) (lf 26940786663461) (lf 26940786663461)) (node (lf 1144019321196298398) (lf 9371954879332323426328) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1153045214564942040) (lf 13422395464) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9887652990688889487364) (lf 3326245) (lf 8781713118765142343716) (lf 9887652990688889487364)) (node (lf 33538124898317) (lf 14228676692) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135164195684672269221896) (lf 9298086841542593069086) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 130856849883192) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3375445) (lf 9445669807928862441514) (lf 1220629)) (node (lf 106114751733905) (lf 9664053264) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750412305) (lf 864785690750468140) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712696983758) (lf 792708304966385672) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1802394) (lf 3506559) (lf 1062953972912341052) (lf 1802394)) (node (lf 11511308769138242289688) (lf 92369177608216) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510288921) (lf 864791189114060854) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315284696) (lf 91263223513100) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13355835527) (lf 9482770506747171569856) (lf 8781713106670514438158) (lf 13355835527)) (node (lf 31339370061833) (lf 116561319460910) (lf 31339370061833) (lf 31339370061833)) (node (lf 8657575985) (lf 9150341752166807830558) (lf 8657575985) (lf 8657575985)) (node (lf 1876131) (lf 16912449612) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 3178801) (lf 936839987327336486) (lf 87420906365063)) (node (lf 130303739125925) (lf 16913031292) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 6862963506918730334248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425576) (lf 74770817318920) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1220741) (lf 3375457) (lf 1062946276330930224) (lf 1220741)) (node (lf 12550824083) (lf 7822284257551779889168) (lf 12550824083) (lf 12550824083)) (node (lf 942163) (lf 1116987273641558060) (lf 942163) (lf 942163)) (node (lf 139104933028083) (lf 1071931485487300616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6509813785) (lf 13087408144) (lf 1099005860212703292) (lf 6509813785)) (node (lf 1126004372998078618) (lf 83567984361496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 123157516910646) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 855780690384781324) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 92918464454791) (lf 3227913) (lf 765702100364902436) (lf 92918464454791)) (node (lf 1044931881915957412) (lf 954870335869190202) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 55531042054213) (lf 10603577374) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 139652204838996) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973577) (lf 3277113) (lf 8781695105466144456742) (lf 1140973577)) (node (lf 61026184060943) (lf 83572547584016) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 9150404808059149271080) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 666607515668217864) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 3260781) (lf 1153019369732145202) (lf 12282224791)) (node (lf 34638441930803) (lf 9371873810140984098832) (lf 34638441930803) (lf 34638441930803)) (node (lf 9002984002601856041108) (lf 1008908577555300398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 9445615746041636225032) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 1008913529116033048) (lf 8781695128555888640080) (lf 1351717)) (node (lf 35738356211759) (lf 7822257240352062128152) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 116560715481146) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131228) (lf 114354578489356) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90119) (lf 1153060609204256988) (lf 140746078781452) (lf 90119)) (node (lf 10773348923200854310916) (lf 1116999920173121560) (lf 9445831971600308535400) (lf 10773348923200854310916)) (node (lf 69823350956063) (lf 9371783742546483036184) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 136351925076026) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 3244301) (lf 8707628904894762926116) (lf 84122371432581)) (node (lf 1400875) (lf 900827140743299136) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 8264961087021922041886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 139653010145376) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398543) (lf 3522875) (lf 8707655929791062081578) (lf 44533509398543)) (node (lf 61027123585067) (lf 6346391609265000529936) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114947140) (lf 864783492532666408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 6493992579054663139336) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 3342703) (lf 9445777898717966041138) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 9371954874934276915216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729111) (lf 954868679756480558) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 9445669789237164769288) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7158066364012550996100) (lf 9445881518900173848766) (lf 8707601871202370748430) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 13087522846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117047) (lf 1116976278525280280) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 9150539929242110165056) (lf 1827023) (lf 1827023))) (node (node (lf 1138699) (lf 3359007) (lf 1044925280483246116) (lf 1138699)) (node (lf 1053936882281627786) (lf 1135017070347386952) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 109961766567966) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 129757338238988) (lf 7449927719) (lf 7449927719))) (node (node (lf 114358941237384) (lf 3408201) (lf 1044928579018129450) (lf 114358941237384)) (node (lf 35737416605713) (lf 9371702673355143708688) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297862) (lf 116559507521576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3375485) (lf 1098986069003108408) (lf 1269907)) (node (lf 66524816023607) (lf 8264852997332330070040) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 1135030259721961518) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445145505848) (lf 792723697592205324) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13221798021) (lf 141304359002337) (lf 1044913185855307790) (lf 13221798021)) (node (lf 26940786663433) (lf 1008913530458210348) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592313) (lf 9372062965723380514840) (lf 4362592313) (lf 4362592313)) (node (lf 942181) (lf 136352864600136) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 3309863) (lf 8781415882289246978086) (lf 1171471)) (node (lf 59926672416805) (lf 15033172035) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 123155906297886) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 129757338239036) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1243039678052057092) (lf 3539285) (lf 8781451916583824146480) (lf 1243039678052057092)) (node (lf 864788446778294416) (lf 8264961079325340647440) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12396576851988690042896) (lf 100067101294636) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880243) (lf 8560081958509419560968) (lf 16577880243) (lf 16577880243))) (node (node (lf 4228112399) (lf 734170311808974864) (lf 1044942872669356092) (lf 4228112399)) (node (lf 34638576115755) (lf 7084324427007554584600) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 8265042165009354391606) (lf 14564368585) (lf 14564368585)) (node (lf 8523849851) (lf 792726996127137804) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 1062930883168141332) (lf 22541666230281)) (node (lf 97318121824421) (lf 878304194132918326) (lf 97318121824421) (lf 97318121824421)) (node (lf 17181450430) (lf 6862963501421172195358) (lf 17181450430) (lf 17181450430)) (node (lf 1990891) (lf 123159127523406) (lf 1990891) (lf 1990891))) (node (node (lf 711647915559436422) (lf 3162419) (lf 855775192826740774) (lf 711647915559436422)) (node (lf 129753983303844) (lf 1144052856904466556) (lf 129753983303844) (lf 129753983303844)) (node (lf 8560262142083443753096) (lf 837761893560336424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 1062924286097981448) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 3514795) (lf 8707908134668730171440) (lf 2080579607)) (node (lf 133603213598867) (lf 9371810759746200797200) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 138550008840236) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 936823494652952584) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6509764625) (lf 878288798956634136) (lf 1153052355081388092) (lf 6509764625)) (node (lf 68723570860077) (lf 1134990677302951960) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827037) (lf 138550679928886) (lf 1827037) (lf 1827037)) (node (lf 70926889492541) (lf 1153018270220419084) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1138821) (lf 115457138711704186634616894) (lf 1062963868517138444) (lf 1138821)) (node (lf 15369314469) (lf 878296495940796446) (lf 15369314469) (lf 15369314469)) (node (lf 34638576082975) (lf 8265006119719660945432) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369933) (lf 9372062984415078187066) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3211535) (lf 8707655926492527198244) (lf 110511187370117)) (node (lf 58827831894059) (lf 1008911880586788928) (lf 58827831894059) (lf 58827831894059)) (node (lf 954873085387358340) (lf 102265185058846) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241477) (lf 138555109113976) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288473613) (lf 3277117) (lf 8781451913285289263146) (lf 3288473613)) (node (lf 61026049777679) (lf 8264852992934283558928) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 9150449844055423057960) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429788191944845590572) (lf 7674584199774221926408) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3825410057) (lf 3228021) (lf 104457765879864) (lf 3825410057)) (node (lf 105015642841239) (lf 9298275985030361579536) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 1135012667535654958) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 9445795890026731372552) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 70927023841377) (lf 8707610878401625505806) (lf 4630585349)) (node (lf 127005875298439) (lf 1144021518340046878) (lf 127005875298439) (lf 127005875298439)) (node (lf 140200551866527) (lf 8265096191712208519192) (lf 140200551866527) (lf 140200551866527)) (node (lf 8657838173) (lf 9371954901322555981888) (lf 8657838173) (lf 8657838173))) (node (node (lf 10403045515) (lf 3490079) (lf 1153011673150750756) (lf 10403045515)) (node (lf 26941055131685) (lf 1597516) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 10603823134) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1062972118612672548) (lf 15638257831) (lf 15638257831))) (node (node (lf 114361021636744) (lf 3457357) (lf 1153014971685634090) (lf 114361021636744)) (node (lf 11215841098488869093392) (lf 774698305845559312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 9371954888128416448552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 765686707470549000) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579275) (lf 3506557) (lf 1071984262045827128) (lf 10671579275)) (node (lf 35737953443865) (lf 9371657641756916432920) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 17046683694) (lf 1777753) (lf 1777753)) (node (lf 141303956300009) (lf 882795691481792524) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2617368583) (lf 141304358772929) (lf 882783596854083598) (lf 2617368583)) (node (lf 57727112241161) (lf 1144008874291871788) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575929) (lf 6862945487022662680606) (lf 4362575929) (lf 4362575929)) (node (lf 942187) (lf 9372081006510169096264) (lf 942187) (lf 942187))) (node (node (lf 43433863667727) (lf 3195179) (lf 8707655927592038826022) (lf 43433863667727)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906181) (lf 136350046027806) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 140752454680636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220755) (lf 3539287) (lf 1062946276330897456) (lf 1220755)) (node (lf 11289668611578869858322) (lf 8264979093723850162192) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085524113) (lf 9150422824656682041388) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528306159701) (lf 7674647250169005228040) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 999886538786652302) (lf 864770297587589136) (lf 1153029265336860732) (lf 999886538786652302)) (node (lf 138001528610995) (lf 8264916047727113371672) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711950553) (lf 12214435894) (lf 16711950553) (lf 16711950553)) (node (lf 16980599027) (lf 855777391849848844) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 747687702123823140) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 1008913531129298998) (lf 128104984289447) (lf 128104984289447)) (node (lf 1597507) (lf 9150359766565317345310) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 139651802185806) (lf 1990819) (lf 1990819))) (node (node (lf 927828394321764486) (lf 3408183) (lf 1062940778772791334) (lf 927828394321764486)) (node (lf 26941189349391) (lf 684626311284719632) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996939) (lf 1144006672784932904) (lf 5167996939) (lf 5167996939)) (node (lf 8255266859) (lf 639585917635510280) (lf 8255266859) (lf 8255266859))) (node (node (lf 10268893331) (lf 3211625) (lf 97860561862706) (lf 10268893331)) (node (lf 16443138197) (lf 9150485859658302554128) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632852) (lf 100060658843694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549861) (lf 1098953083654209544) (lf 16980549861) (lf 16980549861))) (node (node (lf 319523) (lf 107212584632344) (lf 9445669822222513602628) (lf 319523)) (node (lf 1423205656265465914) (lf 7822239225953552613400) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810587) (lf 109963645616186) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672121417788) (lf 104457765847052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1138823) (lf 141304358985919) (lf 1099005860212703244) (lf 1138823)) (node (lf 1368103) (lf 864780749256523806) (lf 1368103) (lf 1368103)) (node (lf 69823216672815) (lf 9371810764144247308312) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353237) (lf 9150485886046581620800) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261177481) (lf 3227925) (lf 90163980468260) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 12885450816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 7600923336363444011038) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 116007603994632) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435957257) (lf 3408193) (lf 936842186350592042) (lf 5435957257)) (node (lf 91277957943849737030778894) (lf 9371657637358869921808) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929432590) (lf 109962437656616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 6272640657369000624136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972861642219094152) (lf 3375481) (lf 129749620326456) (lf 972861642219094152)) (node (lf 855784546461073558) (lf 6346391613663047041048) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777863) (lf 123151745384494) (lf 1777863) (lf 1777863)) (node (lf 70926621122665) (lf 792711602964119564) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2483200005) (lf 70927023611969) (lf 8781415869095107444750) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 1008898686447255592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588751548574) (lf 123155503644696) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345441489) (lf 9298276011418640646208) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624500363) (lf 3227941) (lf 8707800041680603316260) (lf 13624500363)) (node (lf 33538124898341) (lf 13826023502) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259970569) (lf 8265069173412979130398) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 122607358148656) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403094675) (lf 3440975) (lf 9002866885365735079978) (lf 10403094675)) (node (lf 106114751766697) (lf 864770297587679248) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523155985) (lf 9372080988917983051816) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877774) (lf 8781415865796572561416) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1261716) (lf 3408255) (lf 1153051255569743928) (lf 1261716)) (node (lf 11511056563710617518104) (lf 756688305382555672) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385241) (lf 7084387493895012302902) (lf 5973385241) (lf 5973385241)) (node (lf 141303956185305) (lf 1098968476816801804) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 13355786375) (lf 141303956119745) (lf 1071934784022216718) (lf 13355786375)) (node (lf 31338833158153) (lf 109964249595950) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362543153) (lf 7822176178857304195102) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 1117015860944044108) (lf 1925349) (lf 1925349))) (node (node (lf 81605370723245044522893318) (lf 3375405) (lf 91263492096038) (lf 81605370723245044522893318)) (node (lf 90673421238057828838834188) (lf 16912449571) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013001) (lf 9372062969021915398174) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835899561) (lf 765686706262343688) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295441557) (lf 3490139) (lf 882802288551755824) (lf 14295441557)) (node (lf 12550856883) (lf 7379562399781945344016) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 109962706092076) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724918087124272316500) (lf 936823494652919816) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8191210140077751713934) (lf 1008895936393117712) (lf 1153035862406725692) (lf 8191210140077751713934)) (node (lf 138001260109995) (lf 819738698689396760) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711884953) (lf 8265096208204882935862) (lf 16711884953) (lf 16711884953)) (node (lf 17114816747) (lf 1153014971685486604) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79791760605869320014209030) (lf 3547567) (lf 9445480653445977653284) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 1144021519950659638) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 864777994169073694) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9371954912317672259668) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140973581) (lf 3522871) (lf 7674701309857208188966) (lf 1140973581)) (node (lf 61026184060967) (lf 684626313297985552) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 7822239234749645635624) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 8781289765007005958152) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 3342697) (lf 1153019369732112434) (lf 10671546515)) (node (lf 16376021140) (lf 1143993478645645328) (lf 16376021140) (lf 16376021140)) (node (lf 9003002018649834406084) (lf 102259682132014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 8781505937789120135176) (lf 8523817079) (lf 8523817079))) (node (node (lf 1368227) (lf 900827138058944536) (lf 9003074065242245660740) (lf 1368227)) (node (lf 35738356244527) (lf 9371765728147973521432) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056403) (lf 1144016568389828666) (lf 2056403) (lf 2056403)) (node (lf 141304224719069) (lf 140746078748684) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204363) (lf 140204310388927) (lf 1153051255569743884) (lf 1204363)) (node (lf 30239724199943) (lf 954870333990141982) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115691405495) (lf 9150485864056349065240) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 1135012667535753280) (lf 778319) (lf 778319))) (node (node (lf 7379454313395251101828) (lf 3375385) (lf 1153011673150717988) (lf 7379454313395251101828)) (node (lf 129204227498123) (lf 1144021520621748288) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893181639) (lf 9150449838557864919070) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 122606955347980) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059465) (lf 3227973) (lf 1153014971685601322) (lf 114908697059465)) (node (lf 35737416622121) (lf 756683907336044560) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858267791) (lf 1116985074618302504) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307833233580) (lf 747672308961034248) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 118757524668552) (lf 3506553) (lf 1044939574134423608) (lf 118757524668552)) (node (lf 1107989974220062870) (lf 7084261376612771282968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023635) (lf 1008922871206674478) (lf 2023635) (lf 2023635)) (node (lf 66527500640313) (lf 1071934784021839884) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 11074084997) (lf 70926620958785) (lf 8781442890692871716878) (lf 11074084997)) (node (lf 31338833174565) (lf 878304193461829676) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 136349643374616) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 113263120072776) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797105876965343236) (lf 3162407) (lf 9003074047650059616292) (lf 9887797105876965343236)) (node (lf 59927477723179) (lf 1135023667417153620) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877768) (lf 8265096195010743402526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500755017) (lf 127557509644348) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46730922074131) (lf 3391829) (lf 8781695107665167712298) (lf 46730922074131)) (node (lf 105564995944616) (lf 1116971880478523408) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750395977) (lf 11543101484) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 792708305234821128) (lf 1990771) (lf 1990771))) (node (node (lf 14765211796) (lf 3539327) (lf 1071961172301299772) (lf 14765211796)) (node (lf 1531963) (lf 9150341748868272947224) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 7822284278442500816950) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521933528) (lf 91263491948556) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11208417415) (lf 1157564759124213952) (lf 9003083042754686468110) (lf 11208417415)) (node (lf 57728186064937) (lf 123158389325870) (lf 57728186064937) (lf 57728186064937)) (node (lf 96718788228421268288241712) (lf 9297915704756752678942) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925351) (lf 17046683724) (lf 1925351) (lf 1925351))) (node (node (lf 113809185431687) (lf 3211569) (lf 1044926379994841126) (lf 113809185431687)) (node (lf 130304007577765) (lf 17046986878) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 7084324435803647606824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 855758700151930888) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295408773) (lf 3408225) (lf 1071953475719888944) (lf 14295408773)) (node (lf 16308986035) (lf 8265006115321614434320) (lf 16308986035) (lf 16308986035)) (node (lf 1745107) (lf 113261241024556) (lf 1745107) (lf 1745107)) (node (lf 136905641320661) (lf 1098953083654176776) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 4362330129) (lf 1116999919636250640) (lf 1153049056546455612) (lf 4362330129)) (node (lf 1126004372998013082) (lf 954846689523777560) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 9150593966940080570422) (lf 1007709) (lf 1007709)) (node (lf 9372081034555501134010) (lf 1044931877552914444) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 110510650499207) (lf 3293449) (lf 765702100633337892) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 1008913531397734458) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 46734143692805) (lf 1116979577059917854) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852630117) (lf 9298276022413756923988) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854089) (lf 3309881) (lf 8781713119864653971494) (lf 26939175854089)) (node (lf 34637770743847) (lf 9150269686876188377104) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162629) (lf 9371765736944066543656) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 7674512142180183867400) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 3309933) (lf 8707718984583891894322) (lf 12282159239)) (node (lf 31339772796967) (lf 116557896908816) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1116994970222805038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130803) (lf 8560226073697495678984) (lf 16712130803) (lf 16712130803))) (node (node (lf 10773096719422698307588) (lf 10200834072) (lf 9445795929609149972560) (lf 10773096719422698307588)) (node (lf 35738356211743) (lf 8264979098121896673304) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 123157785346106) (lf 2056347) (lf 2056347)) (node (lf 1153060609606975724) (lf 127550328635404) (lf 1153060609606975724) (lf 1153060609606975724)))))) (node (node (node (node (node (lf 155655) (lf 2089087) (lf 1062953972912341004) (lf 155655)) (node (lf 11611218085) (lf 1135014318682636312) (lf 9445831973799331790956) (lf 11611218085)) (node (lf 34638576148527) (lf 7379562404179991855128) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389402717) (lf 138550948364346) (lf 8389402717) (lf 8389402717))) (node (node (lf 92918464454789) (lf 3293453) (lf 9445498667844487168036) (lf 92918464454789)) (node (lf 32438747504683) (lf 107215269232704) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115941660810297348) (lf 100066161770526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 9298276029010826690656) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957193) (lf 3178813) (lf 801734196187250730) (lf 1140957193)) (node (lf 61026049810447) (lf 6715326490739862650896) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114897932) (lf 7822284270745919422504) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 738665109437841416) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1677893641) (lf 3482023) (lf 9003074055346641010738) (lf 1677893641)) (node (lf 93696104730989123407855638) (lf 136349106503696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 1008911876090232878) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 8707908112678497615880) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 9445471634152094990350) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1116999920575774750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200686117023) (lf 1134990677303197720) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 123158187999296) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3408159) (lf 1062939679261163556) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 116561319460940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 9150485867354883948574) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 116009483075620) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256136) (lf 3424585) (lf 1062942977796046890) (lf 936845489248256136)) (node (lf 35737416572945) (lf 774698303832293392) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191291231262545068174) (lf 123156577386536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 9445480638052814864392) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269899) (lf 3391869) (lf 1153029265336860728) (lf 1269899)) (node (lf 31339772715033) (lf 86871619387416) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 1144037459110920238) (lf 1630359) (lf 1630359)) (node (lf 113643749955257345633878072) (lf 801730896981164044) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1105927) (lf 141304359002305) (lf 1071934784022183950) (lf 1105927)) (node (lf 57727649128487) (lf 11544059948) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592305) (lf 9372080980121890029592) (lf 4362592305) (lf 4362592305)) (node (lf 827427) (lf 138551887888456) (lf 827427) (lf 827427))) (node (node (lf 25840603766799) (lf 3326247) (lf 792724797640802342) (lf 25840603766799)) (node (lf 33538393350157) (lf 15033983072) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147913) (lf 9150593953745941037086) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 140746078969916) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1243039678253408260) (lf 3359063) (lf 96761050234928) (lf 1243039678253408260)) (node (lf 1466419) (lf 100065222246416) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 9150404810258172526636) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 8707655911099364409352) (lf 16846315699) (lf 16846315699))) (node (node (lf 86441664369572064459407374) (lf 878285499884830736) (lf 1062957271447273532) (lf 86441664369572064459407374)) (node (lf 94905178124558541550600218) (lf 7379472332187444281368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 109963377180726) (lf 16711885013) (lf 16711885013)) (node (lf 8389615675) (lf 801734195516096524) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40133852274697) (lf 3195139) (lf 1153002877057728532) (lf 40133852274697)) (node (lf 92919941079177) (lf 878307492667850806) (lf 92919941079177) (lf 92919941079177)) (node (lf 140750441922736) (lf 7379472335485979164702) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 9150593980134220103758) (lf 1925315) (lf 1925315))) (node (node (lf 7600770206283894702214) (lf 3195187) (lf 882796790993616934) (lf 7600770206283894702214)) (node (lf 129754184655012) (lf 5829855753602429288464) (lf 129754184655012) (lf 129754184655012)) (node (lf 1663051) (lf 864783491727212584) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1152996279987568648) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691192343) (lf 3228003) (lf 8781713125362212110384) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 900799095412162576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 139649520484396) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 1044909887320457224) (lf 16980582645) (lf 16980582645))) (node (node (lf 6510092313) (lf 878294296514854936) (lf 1153055653616320572) (lf 6510092313)) (node (lf 68723839311917) (lf 6863008534118911098904) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810643) (lf 139650191573046) (lf 1810643) (lf 1810643)) (node (lf 68727329366077) (lf 97860561813516) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1204357) (lf 115457138711704186097745982) (lf 1153035862406725644) (lf 1204357)) (node (lf 11611185285) (lf 819744752982736926) (lf 11611185285) (lf 11611185285)) (node (lf 69823216705583) (lf 105563317338136) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305045) (lf 7822320312737077985344) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111941) (lf 3293455) (lf 9002803831672416895012) (lf 110512261111941)) (node (lf 90067113590792198824411146) (lf 1008913531800387648) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1026930679425286276) (lf 9297996769550045495326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 139654620758136) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435957261) (lf 3326269) (lf 9002812842170206535722) (lf 5435957261)) (node (lf 61027123585039) (lf 86871082516496) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465414) (lf 9298023796645367906344) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429720636300764741676) (lf 8560027915313891016712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84628054252196339615170568) (lf 3277173) (lf 107756703416376) (lf 84628054252196339615170568)) (node (lf 100617327796375) (lf 9372062961325334003728) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038938879508502) (lf 1008916274136809518) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9372063017957968363702) (lf 9445831918823750402056) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1409392645) (lf 70927023841345) (lf 8781397854696597929998) (lf 1409392645)) (node (lf 819747502366670982) (lf 107213658374184) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 140200551833759) (lf 116558433779736) (lf 140200551833759) (lf 140200551833759)) (node (lf 8657838161) (lf 136352327729216) (lf 8657838161) (lf 8657838161))) (node (node (lf 11476787339) (lf 3522847) (lf 8707718976887310499876) (lf 11476787339)) (node (lf 33538393350187) (lf 138551552344140) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259986953) (lf 1116979577060163614) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1004399485335765034) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 3490125) (lf 8560145027595900534826) (lf 1204243)) (node (lf 11215908654132681342992) (lf 94567664025616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 136350717116456) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 7010528434717234380808) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550660251) (lf 3539325) (lf 1099005860212703288) (lf 12550660251)) (node (lf 66524816023593) (lf 756688303369289752) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 1135043453861691438) (lf 6510288981) (lf 6510288981)) (node (lf 141303956283625) (lf 936838887815544844) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 9597689991) (lf 141304224751841) (lf 936826793187835918) (lf 9597689991)) (node (lf 31339370061861) (lf 1144021519279570988) (lf 31339370061861) (lf 31339370061861)) (node (lf 70922862567481) (lf 7084306415907579953182) (lf 70922862567481) (lf 70922862567481)) (node (lf 942147) (lf 13825065036) (lf 942147) (lf 942147))) (node (node (lf 81604190059559036492267526) (lf 3244331) (lf 8781442903887011250214) (lf 81604190059559036492267526)) (node (lf 59927477723173) (lf 1144037463741677664) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502109321) (lf 138549069316126) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915945) (lf 639585914816921608) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14295408787) (lf 3359067) (lf 1071953475719856176) (lf 14295408787)) (node (lf 11289920815357227327522) (lf 102264245534736) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123159329751240) (lf 9371783753541599313964) (lf 123159329751240) (lf 123159329751240)) (node (lf 68727597867093) (lf 74770817679368) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 999903581552459926) (lf 864770297789153296) (lf 1044949469739221052) (lf 999903581552459926)) (node (lf 105015911211163) (lf 94568200896536) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 1135007169977614390) (lf 15101272217) (lf 15101272217)) (node (lf 16980599019) (lf 936842186350477324) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 79791760533807327459983364) (lf 3293443) (lf 7010510435711887654948) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 12215148598) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 9371720695450234617886) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 9298276019115222040654) (lf 1597603) (lf 1597603))) (node (node (lf 927828394254614662) (lf 3424567) (lf 1071947978161750054) (lf 927828394254614662)) (node (lf 61026184060971) (lf 6715299469142098378768) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 6863008542915004121128) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 639585917903945736) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671562903) (lf 3228009) (lf 1044932977064607794) (lf 10671562903)) (node (lf 16443023509) (lf 927820693310636048) (lf 16443023509) (lf 16443023509)) (node (lf 102762974708232082422267924) (lf 1008906378532012078) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549845) (lf 1152996279987961864) (lf 16980549845) (lf 16980549845))) (node (node (lf 352291) (lf 878301993096364056) (lf 8781695121958818873412) (lf 352291)) (node (lf 1423205656265465900) (lf 8264961083723387158552) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1827019) (lf 9150485882748046737466) (lf 1827019) (lf 1827019)) (node (lf 114852675792886373586534460) (lf 127550328602636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1204359) (lf 141304358953151) (lf 1153049056546455564) (lf 1204359)) (node (lf 30239724216359) (lf 878307491057238046) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672799) (lf 7822320290746845429784) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810645) (lf 1008911876090331200) (lf 1810645) (lf 1810645))) (node (node (lf 110512261243017) (lf 3277077) (lf 855774093315080228) (lf 110512261243017)) (node (lf 90068884532267569981440010) (lf 13087801408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 7822284265248361283614) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 950373879711924232) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 3547567) (lf 1044928579018096682) (lf 44533509398537)) (node (lf 1450033) (lf 756683905322778640) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 9150485872852442087464) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 6494001586253917896712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118757524684948) (lf 3408249) (lf 130849266171960) (lf 118757524684948)) (node (lf 1107989974220161190) (lf 711652307095502872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023641) (lf 622638) (lf 2023641) (lf 2023641)) (node (lf 70926621122617) (lf 78069352218636) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 4630683653) (lf 70926889590881) (lf 792711603769704462) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1008913530189774888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1144019871287689374) (lf 9150593950447406153752) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9445746397716005191888) (lf 9372062987713613070400) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 909820593553129611) (lf 3260709) (lf 8707908128071660404772) (lf 909820593553129611)) (node (lf 24741897609229) (lf 1008922877850550356) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 113260301500446) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 14160461880) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3457359) (lf 9445615764733333897258) (lf 12013707411)) (node (lf 97318390276241) (lf 79169937850384) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412361) (lf 819749693805674540) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017663182) (lf 9445498652451324379144) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 14765211796) (lf 3441023) (lf 1153055653616320568) (lf 14765211796)) (node (lf 11511308769138242404392) (lf 7822176175558769311768) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288969) (lf 8264979114614571089974) (lf 6510288969) (lf 6510288969)) (node (lf 9445854497302812360920) (lf 1153011673150554124) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 10134610055) (lf 1157564759124410592) (lf 1152999578522845198) (lf 10134610055)) (node (lf 57728185999397) (lf 13086851118) (lf 57728185999397) (lf 57728185999397)) (node (lf 70922862534705) (lf 8264898036627138740254) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990885) (lf 1144037459110920268) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3457327) (lf 855775192826708006) (lf 87420906365067)) (node (lf 97318390292645) (lf 16912769148) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 9372080983420424912926) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 792708304429219848) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268876933) (lf 3539291) (lf 936845484885508144) (lf 10268876933)) (node (lf 12282388627) (lf 864770298393133072) (lf 12282388627) (lf 12282388627)) (node (lf 123159329702032) (lf 954857684640301100) (lf 123159329702032) (lf 123159329702032)) (node (lf 13724936101522781798484) (lf 1044909887320424456) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080579601) (lf 1008913528579162128) (lf 1062977062656868412) (lf 2080579601)) (node (lf 855786745484361882) (lf 837753097467314200) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9150593986187708924056) (lf 116560447045686) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114816699) (lf 96760781733900) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605869320014209028) (lf 3178761) (lf 6494019616045590200356) (lf 79791760605869320014209028)) (node (lf 128104984289417) (lf 878307492936286266) (lf 128104984289417) (lf 128104984289417)) (node (lf 1613893) (lf 927828389891784734) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 136353669906516) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854093) (lf 3178809) (lf 8781505954281794551846) (lf 26939175854093)) (node (lf 34637904994319) (lf 7600743184681767469072) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162635) (lf 8264961092519480180776) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726059) (lf 9445372551661757775880) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 3195245) (lf 1044932977064640562) (lf 12282159251)) (node (lf 16375906452) (lf 8265069165716397735952) (lf 16375906452) (lf 16375906452)) (node (lf 8117540287063797563540) (lf 927843783054671918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147447) (lf 7674728314962298044424) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400995) (lf 107212584878104) (lf 9445795923012080205892) (lf 1400995)) (node (lf 35738356244511) (lf 7379535382582227583000) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 9150512904345811009594) (lf 1728667) (lf 1728667)) (node (lf 141304224653533) (lf 104457765879820) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1335435) (lf 9445881521099734106334) (lf 1153055653616320524) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1008895937332641822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405471) (lf 954846689524023320) (lf 106115691405471) (lf 106115691405471)) (node (lf 1040479) (lf 113262583201856) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793297612932) (lf 3408153) (lf 855774093315112996) (lf 7379454317793297612932)) (node (lf 129205167022219) (lf 109964249628744) (lf 129205167022219) (lf 129205167022219)) (node (lf 15503794375) (lf 9298023791147809767454) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 122607358050316) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559503) (lf 3293509) (lf 855777391849996330) (lf 114910844559503)) (node (lf 26941189333009) (lf 7600815242275805528080) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405666967695) (lf 1134999473396219944) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554371817644) (lf 7674593206973476683784) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1269787) (lf 3539321) (lf 1062953972912341048) (lf 1269787)) (node (lf 9076653868811560468630) (lf 7379409281792660979736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 14227767342) (lf 1728663) (lf 1728663)) (node (lf 113643749955258445950943320) (lf 1152999578522468364) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 13221568645) (lf 116061638510497148659564608) (lf 9445525677347623534606) (lf 13221568645)) (node (lf 22542605918217) (lf 878307491996762156) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260921) (lf 138548666662936) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564909264) (lf 8265096218100487585864) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 81000834017446539126980612) (lf 3211559) (lf 9445795905419894161444) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 1144030866671910996) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485861384) (lf 116558836432926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 129749620514876) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46730922074117) (lf 3424597) (lf 9003074050948594499626) (lf 46730922074117)) (node (lf 97318323159184) (lf 1143993478645399568) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535388905489) (lf 6863008545114027376684) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679219) (lf 7010555456314998652936) (lf 7852679219) (lf 7852679219))) (node (node (lf 1802388) (lf 3211649) (lf 1098982770468175932) (lf 1802388)) (node (lf 34638710399027) (lf 9371702677753190219800) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973286937) (lf 8265006136212335362102) (lf 5973286937) (lf 5973286937)) (node (lf 1153058410315186392) (lf 1062940778772611084) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 13356032135) (lf 1157564758855778496) (lf 765693304271880212) (lf 13356032135)) (node (lf 57727649128457) (lf 1335342) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744817) (lf 9371702681051725103134) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 1135043453861691468) (lf 1990887) (lf 1990887))) (node (node (lf 113810124972175) (lf 3244337) (lf 1062940778772758566) (lf 113810124972175)) (node (lf 96768634470564) (lf 17047249022) (lf 96768634470564) (lf 96768634470564)) (node (lf 8560226109437932765320) (lf 774711499985092648) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 882780298318807048) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1745045) (lf 3440993) (lf 1098975073886765104) (lf 1745045)) (node (lf 16308920467) (lf 105562780467216) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 16712114419) (lf 1152996279987929096) (lf 16712114419) (lf 16712114419))) (node (node (lf 6509813777) (lf 1135014318145765392) (lf 1071986461069115452) (lf 6509813777)) (node (lf 1126002723126591642) (lf 1008889885857529880) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007699) (lf 9298167919530025418806) (lf 1007699) (lf 1007699)) (node (lf 2072701) (lf 1062946276330831884) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92919001325703) (lf 3326217) (lf 7010528450110397169700) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 13087752250) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 55531042086981) (lf 1134993975837835294) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 9372081013107238862932) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 3359035) (lf 9003074048749571244070) (lf 44531361898505)) (node (lf 25841409253391) (lf 9297843639466133225488) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 8264979106917989695528) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 8707529810309797806088) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 3342701) (lf 8560226096787239862322) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 123154966773776) (lf 34638441930791) (lf 34638441930791)) (node (lf 778329) (lf 1144016568389681198) (lf 778329) (lf 778329)) (node (lf 17114800375) (lf 8707800026287440527368) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773348923201055662114) (lf 10939990040) (lf 9445831958406169002064) (lf 10773348923201055662114)) (node (lf 69823350956087) (lf 102264782405656) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956932425629850) (lf 9150593969139103825978) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153060609606975708) (lf 129749620326412) (lf 1153060609606975708) (lf 1153060609606975708)))))))
set_option maxRecDepth 524288 in
private def p39625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c15182a50ff21fc41e78f5c90e3050c7c18f1f19be49847aa8871241a064c1b58f4d06fa0f0c5e0841d178521c666f926110e10f4e1b58f4c82873c7c66f8efd24c23d540a1837f1ee20f4c7be82730d1e49ac7bb85671dc24a2422f833c91334a2c44043d3a4c23d541bf8f711eca337c1e987df0fce1f8c7bf8f850d2a117c38d86f71e6221c67aa8ee1241a064c15d844d17890f4e7aa87990cee337c77e824b0d420f4c36384a912e21d644c888711132355a946c471008a1a6c2474d5799be3bf4770802f241a051a4b8c5650ace3ddc449c471008a1a6c24843d39eaa1e6433b8cdf1dfa25b4434898b0eb215942b38f77077311c4022869b0925050e78f8cdf1dfa3d540a1823904e63df433b87990d420f4c2b285671eee11c4022869b092212a4363897110da23ec1dc43d39e3e050c1398f7d0d423d543cc86770472337c77e86c303da25ac4b6886510d222f444984e50002001c0a243b987723d520a1ccdf1dfa49847aa926b1eee1a0c01b856707a63df43cc86a10496050c47ec8bd10ca25ac36141439eaa092c0f684e5000e3bf47aa833d087a0edc90688fd028621c444c47238d2a498439143d399be3bf4930926b1eee159c3a5868f1eca24641e987238fbe1c8a48ccee11eee3a5c7bf850305a6355c30b857c87a749849358f7719be3bf42b3868f12323d340f982131dc23d94944800d0d0607b41e98f3101520aec38e865d0dca1bc436d8f810f220c043ac829313124a2e4d088ca87a71bdc38d82a70fee0f4c0de52899eca1a0c7aa8f8524ae1f8c3cb8759131a21ac48583ef05a60aec7bf8f3124e31bdc38e491983da337c77e92611eaa04c439f837d06a223944328919131249c49358f7708de1a0c01b85670eaa121c943c7910f3212a43708f7ca4e33d541be81ed0e7e337c77e813106a2239443288f7047209cc7be8799077348341dc4cdfa4c23d540f9804119be3dfc34a821304720994139836906de3c7c7be8f651e9a3e0c0f686a106fa19dc39f92710fbe1c6c37886f71f023cc418083c304420d3c942c8bf2507268c4734cdf99be3b82938c73f03e24a0c7aa4cdfa4e23cc402092611eaa0da41b78f651e9a3e0c16987e703e21cfc33e8cdf24d64a0e11c826504e63c7c7be837d0f321d4c4c48865117a23942728d5b800e0d4266fcf831e9a49847aa81f31eee140c66f821304ca09cc78f8f7d06fa1e646a18d5b0f060e6c2cc87bc99bf49847aa81f30ca61954347820d1efa337c1258f1f250308cc93fc015054949c605482bf24e23d9293cc599073949ce91c81bca4c349847bb869b05ba3dfc7b28ee105ae3cc410780a90dd20aac9388efd24e63d341b58e9724f149f6060927b92fa221e4ac8886a4f311c4247849324ef171493ac6170af149ce0178471015207bc1e18131052a232c4328891028a159424952718dd207bc1b4836f1eaa3d347c183c30cfa1f9c39f82951196233c432886b120e262447483eb0ea60e941a752619dc20b5c79880a905ba3dfc37481ef1eca0aac33f8503006649c47a683c3052a49844655271806611bc1b4836b1dfa3e0c2b380c1091249be442926d93262472930c86524c149ae0f980450d36084a934c0a91dc1499e45e886511ee0eda932c9931169498e38080b5054d498644080c092cf21ac4b38650a4bf3bcc7c080af0dfa0a9292ec60f0b8618e238fc71f0caa1c8a452c1ef009a0bfc11140ed93662292075c0eb002a03b229cd25d0a722dc42988b78a4bb2dac71d85351c79496e1d783a507622ec292cc3a907662fa292bcf651f0a113c7aa45398a7e14e47274ee39ef23e1c2818ee2a4ab012c3508222a4a734c4697874f1a493dd614082790d1e1b627aec0b50bfd3cd63a1868b0ee13cbe7978f5f0f2a3d72797c79b0f323e3a77ac5930b2202b405885fe9de302bc37b82a89dd33bc47748ef506063cd2774c30f060a3ba2778cf2f1de20c1c7ba46e38dc63292494c9871251494678f8f4305d23cc2927c6230b96153431c524d81b64922371cc590d7e3332370c6e30ca61b82925c24704763c3a924c1a3039948be312922e8983133426085aaa48f1bf439a524587920d9c33282a8a4871bfc15252418df61cc291fc3df0fb71f6c3ec8670a43b48740ea923d835a0092272c6a10449137e272859509bd48ee23885730d2e124a37dc6fb0df217fa0ccc5d3033148e60d281a7004948de2e9819aa46b2574365c9a912791b2636586410d9148ce0d680b6a46326a44ae522d8b96188c2a3922d246217a440c8636a463188c2a3922f893a14aa916c49d0c46151c293522b8fae208a914c7d11005489e78b8f3b04963d1239cc6fd05511cde39c865d0e6d489630c81bea4471e2c21b52218baa066a49cc8ad12ca26ea0cec2a1054a06a437f87010bfd064e0ce859903250f6648d89a312710f5e1ec85fd07ad487e34f86eb0e5548760ba81ab03a9486e34586d8a4331c5438b8670a42f06bc0e752158b4a165c04b84e0a42717041d587a0a41f483c9098cc703ba2e02909c1e103d22c42907cc9d1c52077c5b045d98bb2327471481db182117669078cc703b230da2bfc5590afe17642b652118346073a907c1e703c22ea2906cefd03123d52905c6050c3615042dd86309f5b07bc18283c105213c2e0f582009dbf3c2c018802b1dbd3c2e7d680291e15) (q (ReplayFast.packedGroup 6 0x3d52389c9a111c9191e1e083e886a721d4451432f8ffa17ac40240279eca0cbc7c181f31d2e3a6477087130d2a009c32186450c8e19dc3418f7d1eee49ac16d8f3112fe02a414988cb119e2194435888111d2083c77e83691e9a21c41e187e3069e3e141bc837d24c23c7a107cee1015200dc7a1802f1789009e1a980270fbe1c4c107871e86a73d9438980371e86112c1a982db1e6225fc0f7891906d23d341e187231196219448383e8a4c31ab411a86db00ba017c3da87ad0b552466770871306a60b6c79880a903de25fc01b8f431dfa00bc48c8293119621944408bc5821a02ea2b3c5650ace26362498f769233009c3ef87130d2a1b9438c40278e261a5477080371e863d94225832f1f0621c4013835305b60da4798897f1dfa07bc05483ef120e242c432886b11962634149864d0eae15942b38f770eb311c42494027806e3d0c7b2844b065e3e0c013804500823ddc77e846f0ace0fbc485886b123a263424392870eb121c61978f4d10e20d4c020837490e307c438980371e863d9422582db1e6225fc438486d80be16aa389c713008a11c401b8f431eca112c1978f831efe1f9c48c82110cfa124c94685650b8a21b41b48f4d0e7e2f143ab497b90321cca436ce9724e91c4e7b2832f1f063dfc3f3867d1dc23ddc281926110da25ec38952a38d4e1b72930cf7f065e3e0c01b8f431eca112c3f39260a5431a9c36d52979306263a48ccf65065e3e0c93583531eee010477e8567123121c61e1872310e20faa930c90d07dd2f164c6886b12160fba4bbc70d06564a644bb4353806e3d0c0f982130d1e3df412e8ce0865f3d947708353065e00dc7a1836f06d63bf47aa8f4d005e112c0f8813107d2241c484890b10ca21a443588e511ba2254272832b074e0502197c3bd06a600dc5e28f4303e60cbc057873905523e0432e929f1e3e07b4352836b1eaa3d342258243252e498294fc05904650cbe77080371e863bcc07b80a706de3bf47aa802f089602ec19788832533268c46e4353978a00dc7a181f306a60ef494e8f1f253208cc00a80590e723bcc17d8f80a53b00dc7a181f305ea0bcc94dcf811de602bc39c5299806e3d0c0f9865d0d660aa47c080af05f63bca94bc37906fa3c7c94ac22f0462005432e82a886a73b8401b8f4303e60dbc1b58efd1eaa3d34017844b03e204c41f489071212242c432886910d623944b6889509ca0d4c0a0837906fa191432583a707563c7c361929384624a463568f7c978b00dc7a18f3103de25fc1b58f551e9a3d94770844b07862f124bfcf31006e3d0c92882ed12fe0164779497f9e6200dc7a181f324a20bbc11986b31f0121ce439897ea4c34984195528f934222f2942c6a725031ebc36d526191be0884460c86b1181490e37986f50bfd1c8e01b87231e85337e7988f4324a20bac1c58f70931322f44d088da92e319c4012822d0ce200943c6817d07391c8e77080a905620a3a1f6c8bf0287268c4664037a4c207cc0a1826524be3cc41f68f71006e084c005822f07163d3439183c31ec91c8e930814324be3cc413283ed1ee207cc01b8213001608cc3598f810dd608bc1c58f4d1dc202a41bc928519be3bf427288e91eca21ac15d88cf05290fb60a1928524860fb201bccdf1dfa1a647c1926102860994935868f09be25c47aa8f7d0f3219cc329925f1e624a147bb803708de07cc1188233008e016477980ab1312355c7b8838b1e9a04c439f80090eaa1c8c431498986f2337c77e86991f0649840a1826524d61a3c26f89711eaa3df43cc8673250a0fb47b8838b1311497e13281f324be084c329865525014a16132926103e607bc0f88f311e9a497c10986530caa08c41aa82a2a4bf002c00682330cba0a92921c26524c207cc1de8d571e620a8c1508655001a084a6abc3c11ec926267a6873f09ca1d544728723934226221f6ccdf1dfa49840a1826524d63ddc6ab8f830ace1a0c7aa8f65087e246434a872307da242c435898d0eb21e443cc8f7d0d5a1b6a6abc14304ca337c77e92611eaa07cc34c8213001a0dac7708f4d1eca04c41df837b087e0d344728865120e0fa416982bb1efe3cc4327c6f70549050e0a18f6489cb04c41a643d385fa497c79841438c9e3dc40a18f8309ca0efc1e944e5a4c2193c9428f3102863e0c9218f1f24c23d543278f7106fe050c7c1869903da337c77e81f3001a02bc1098ef3047209cc1b5804d1efa3d3427281311aad490e0f982a124860dac0d483daa4bf0c2c184925ea5130a9437e8f80a50b3d543278f71087e3c7c0f682fd078249a65e28ee09aaf4a141a64bc581520aec1f4828f10e34a2c483464f82863e0c4388f651efe193c79882bd0dd23c7c0f68cdf1dfa3d541b58f4d02620df41e1834d11d221ac4678867a4d20a52327c1431f0621c47b286991e3e07b466f8efd24c23d540f98bc5042608e4139836b1efa3d34098837d1aae02940578ef31dc2013401784e5117e21a443388e70012193c1a84d579dfa3d3409886a103da3a5c74c82a50542199c38086fd077a0f3c7c0834d11ce21a445f822109ca0c340238ef3004a04e42d381cb0a4a03ba5e2cf7f008a3b847bb850305a63562438c8711ec92646906814090e3050c7c1869924c207cc74b8e9910e2264479882bb1dc121c693081431f061a640f98e971d3221c479889918dee) (ReplayFast.packedGroup 6 0x9c78681eb0d0200c410288b5132625e443547119eaa009c78681eb05560b647bf86811dc200c47b282051162268445e92c7116e260c4c788b5132625e40fc813706da3e0c3f392c9259a3dc49678f1f047a4b441bc83590e220aa439c86671f020094352804704491c467aa80271e1a08f40f582ab05b23dfc3408ee10062081445a899312f222c44d088bd03f2008414e92a50d3a192435086710e223df4281868d1eed4b4609b8f5503f23a5c74c8367248a1cf43a380b501661d4c2ff87910f2e3e1430c861308be2182967c1f907160d9c922865f002a08da966c7e7004e3c340f5868100623d5410288b51326242c21f83eea59707ac11e830b04414b260138f0d0d0200340218f770a061c4437282a8a58f009c78681eb0d0200c47aa8205116a264c48583bd07923dc421f83e8a58b184c31e52c3815e0a92960c691257f18643ff4227917a232c113441b838a106a95ed28b1161247e4ac891ea577009c78682cd1ec948fe3ef87190ca61a443998f83103248fa95cc0f101754ade3428f82a56b4a3c45852b383d60812958c0b7255f17a40dd52ab804e3c341668ee0844f0bf41e08291051e19240028226a54b07e40138f0d03d60aa400e80af06ce3bcc1bc804d04494a762508024a4d302a4060523f8fc63e1291dc291119e264c45a81fe9f5b1cd40e0850901a93d3640384329ab707e432e8665046e005c1b34d579f023dc469bc6eb1f592c9e4599299065528fe0fc8a3e871f07e41c78a3f802a007411b865f06cd0e3e0fc8a3f046e005c02c83671de61994176838e947f197435982a91f020bbc79848e7804e3c340188ee090eb07ac34281fe90d71b9c38647c1814e03dc05d47ab919622f4148828f0c920014111467d916a264c48583e8871f0aa479841b38152009c786803103d622c40d982930c8608120d9c8b1004e3c3401881eb119e21ac47481b31e3e07f411e8f54841f17142d541b39162009c78680311ee206cc7be820f051a3d321bdc68b0db90a3635681f5004e3c340f58e971d3208140fe86730d0a1a1c11c8f831eee1b6c36e87ab09820e3c02e8234841f22c40138f0d006207ac1e282050c8a0d3c1bd8f54836722c40138f0d006207ac33d8204806f010c91d4027804e081c1078f550cfa3cc401b8f4310ea0a3417588e71ee2337c7b2844b0365083e7b28b27147e083c7b847b98f72165c3e04bc591be25be4c9896e841f083c1c588e710eb21d469e48e7841e19f479880371e8607cc4734a3f8cfa3cc401b8f4305d6355c51f4b27806e3d0c7aa844b0cfa3cc47a683c3147e0bac0d98f70947f009c01b8f431eaa112c33e8f3103de21d411c8291255e232a4bbc6f10e3506ce013820d0416083c33e8f3110ea00dc7a181f305de0bb47c08ef30d66016411b8d4b083a28fc91f81b1836606c401248e785de0bb47c088699de61acc1afc059046d083e33e803724a23c7c79881ef10ea009c11c8f5506be083c7a6837d044222fc43488cd11ce3d941e18bc50c9a0a42107c0371eaa3d0c593835f0cfa00dc9288f1f1e6221d401382391eca0dac7c1820f1efe1ba43f3929d1105083e013803705021a3c10786f1254a1c72107cf81006e19f4928802710ea08e47988f1f06be1bac107888383de22f44658223000a0a4a432c9a311050d7e01382071eca0d7c01380371e3e19247aa867d24a23cc40f7887504723d0c225897705220a4c6ab80051ee2087c45e8d3b1a6e219421188db11ee318419481d7076925de01b8f431eaa112c1af80271e3e19f49288f3103de08e446588cd10ca21a447b88bf076a087c0028d5b1e9a0da4906435f83e6009c01b82810d1e3c7c3528f810d3a19243208f550cfa494443a82391e860df47a6836b1eca3e0c225926900460d7c33886f112ee3dfa94ec865120e0fba934c67d006e49447aa802705023c7c3528f8103e60df47a68f6524d20ef47a1844b06fe3dc41bc887506ce1994930846b1a7549a601b8f43089619f479881ef24d1083e432888106d2083c77e4d5b8cfa00dc9288f1f1e6207bc43a8027047219243258293119a233c434886b1eaa22fc474837d1ab6087a944d20d07692cae332873290c7218c004467d806e3d0c7aa867d164f112c7b2467da54a21d401b8f4303e64a247b8867d1e3e4a7400a80af1dc2049c77980f7164e2cac17d8f810dfa1acc151841d046d4a769448f710cfa3c7c9528875006e3d0c0f982a1054a1bf47c08d511a7a107417d92ad1de519f69448f71254a3d5443a8027047200dc7a181f325560df47a683c906d63d9494e8f8325620a9c37286f71efe19f44bbc7e712ed4ac69448f711eaa4aac1be8f4d07920de495281f3003a0d9c33282a2a5574a9443a80371e864aac0578ee1024e3bcc07b82f3164d4abe43288db06554aae9448f71254a21d401b8f4303e60a8415286fd1f020bd469d841d1a6d4a2694480af25554a269528875006e3d0c0f992891a794ab602c82a50cba08da955cee1254a21d401b8f431de6049c07b8b2ea55321a444180baa5130be494452a785f20caa952c207004d4a1e1de83e8a4c31a9c4bd4bc583da0df41a7497f917a268446d832892331a5438d48e59326242a451c1cb01c921d601b87238e463d0a438c6ff0bfd20164c989788ffb26241984027806e3d0c01387239dc20b1c7b24027804e))) (q (ReplayFast.packedGroup 6 0xcd41558f651eaa009c78681451e3e08f41db88b3134623e411383cd1de60a1406a81811d2e3a641e5844d10320ed41dd83790f2223ec42f88590c221bea0d9c2ab1eca3d540138f0d028a3c7c11e83b71166268c47c8227079a3bcc14280d503023a5c74c81b306023e041468f8508be0f2c14bc6f105c90a3622783bb0f221e5c3cd8f831efa1a2c95041b3804e3c347aa823d19d505167aa80271e1a3d9415581f903d60a340a282571efa1ab447385711de63dc405583030365051606a818105560edc45888b31342268c46588f9028a07e40138f0d03d623dc118801700b2197c35983671de63e041de80ab0dd60c1c14b428d804e3c347b282ab03d608e41db88b11342232c14686b310ce3e0477984938dd60c1c0558292851b03540c08f6504720aac0138f0d076e22cc4d188f9028a22c44d0888b119609b47be833503f207ac11b8017008e016477980ab051a3dc424983071f0219041de82950dca1ba43998f7f103221d47c24641804e07e41b384330e8620641bb8f851e5e1cf2249c0ab004e3c340f5828f05260ef437286eb08623eb47c0428d81560fc41818640828b3d541bc838b076a10fc7b840d583f20a3478f80d500b2124c0a28f3105563d547b283b7116a264c4858867046e0e2c7b8843f0c8d219e02c88f709260edc45b8983112e22c44d088cb0cbe08ac3598f810dd621ac0fc80271e1a07ac1b383bd10cd23de24983b71162268446581f9046608bc359838b1aad239e356826d253d124e7aa81f9004e3c3411c8257252208ca06ac28d1e3e124c0a28f3103f23a6477980d506060c1c7b88f8107161acc2b8823704720cd402f87330e6a149c40c881b0bd23d947aa8f85089e21d47bf88010fca38c243ac2ab1eaa0edc45a89931216113c91f83ee81ab051479880ab051a3c7c24982ab03f2009c78681eb1eca21d4320838b076e22c44d088cb11160a4c14786eb077a3e0435987350ae208dc2848335008e03540e08430876f009c78681eb076d190615580271e1a07ac32048759eaa009c7868f65051a3c7c0a28f31055607ac11c82571efa1ab42b886419ee206ce1e0828f119626840d98ee0851b051479882ab1eaa009c786823d044e0a3477983cd809a0bfc0f583cd0446190432481ff257a26421e6c1eb117a22fc4d089a3116223340ff86431321089e0138f0d047a0aac0f58f7106fe3d9411389a111620ede47381fc851b3d540138f0d047a23dc43a81451e6224347c08e991d2e124c10a83cb1f0a124c1558f55004e3c3492b8f771efa1a9c39980271e1a3d541558f771efa124c0a281f91dc20b940188689051a22cc4d188f9076e1e443cb86db1f060cdc3a1867100360084533842f01c90f2e40c92810e661cdc21b86530a420f341e585ff05ca1fdc38c490d9eaa009c786823d055607ac37583010d4a1d5c11089a1117e22c44d188cd0526000c146487591ee0854249802706f221d44868bd91f024a06930881904fe1cdc06f871097b33d540138f0d047a051479882ab0dd60c043ab89a111624a045ec844d1ec94a060138f0d03d648340ff836d256d243647b8f55004e3c3411e81451e6210e440c8f651f0211341808bd918ea339c0eb8337166921d67c288f706f23d540138f0d047a0aac22c92c50756483439e83bd1eca4a0443a87e3116e0fac4c1890c8e7b04dc0fc80271e1a0d9c39e87431f063d9434288750fc622dc94b8752a58b3d5422c8c0e91f70f2c0e4843091ef3d540138f0d047a124c0a28f3105563a6422f833506723e1447b88fb17763d541d5920d258e3d540138f0d047a184c96252c7a41a3d540138f0d047a3a6431e92c596463d540138f0d047a07940eb8ce91a52315c1b68301084e1ee47c092a58d4e1cca47dcbb1163207949628cf691ef10f47aa80271e1a08f40f58379251223dc47d89a1130622f445b81fd03fe00043208224a5133d541db83b50f2e4834940c36d1f053dde0f5867b0f3607fc1db88b3134623e2249c4931dc1264605582ff052526367c187e707dd220e7aa844d07d11d5e180875690d704bc09b80348eaf1a944414035804e3c3477e803513211c4622f83428ae307e41c5823089271b940a28f310556009c78681eb006202a42498f7f0de23d947c0828d116226844658295052634dc1de83011ee23c7c1c58d5a851b0aac7aa80271e1a07ac10281fd0cf608f47be828d1e3d159e30785788927009c0a2870505c90e362e886d70f79051615581f9004e3c340f582d91eca3dfc77086810062081445a88b71326260c4bc8897258e1c4477e838d000e0d9c00e800f004604bc15481450caa1b942b2870f0a0626321c6c0271e1a07ac3408031040a22dc4c1898f03f2195c332866b0e7a1d0c1548f83001a1f9c2b38756800f0de477080271e1a07ac15582d91efe1a040188f55040a22d44c988851162268445e81f91d2e3a64003800d0042029414e80c106ee140c7bb86970926123c33885710d3a1e3424f84e30b561ab4353838d1e3e3e049658f70800f0de47708f651eaa009c78681eb05560b647bf86810062081445889a1117a22dc4c188971166268c47c81f905521ce432a865d1f0221ac3f387e51f063e140038f71087e4a2411c825725023df2944d2891ea9001e1bc8efd004e3c340188f5503d60e2c78f823d0d4a0894003899090d7) (q (ReplayFast.packedGroup 6 0xe2c1c78d5b147e10fc1548ef31e6202ac24982931f02190c32686e90d663dfc11b8231002e0a0c1b392610d121d0c7c28f830e321f7c0d9443f80b2087c141822e876f001c39143299eaa009c78680071e86093c19442eb9eaa009c78680071e86093c1af8f3105d6110c15683b687d72374195435f9eaa001c7a18443004e3c34127835f07a63bcc7708329858603dc0a083b506510f4e06a8f55004e3c340038f43049e07e405782a105560ede5938140876b4a64459435f81aa001c7a181f905f20bdc94d40d59eaa009c78680071e860ef406a8f7108863d94160867d02810a461bf86a52595087e356835e82833d540138f0d000e3d0c12783b681ab0ef47aa80271e1a001c7a1824f03d60f2479882ad076e22c44d088cb01aa3e0417786eb052103567aa80271e1a3d940038f431e620ab4225824f076e22d44c9890b07d61f7c45989a312da22c44d088cb02820b7c06a4141800e3d0c0138f0d1e620ab40fc81eb052a0a44055925119be21a206acf55004e3c340038f43049e1b9432186490dd23dfc38d86910d123e0c7be80358f321b0a003c0271e1a3b8401880d50282001c0f58035077a0f2495d8f3103fa02a445888b51342264c465890b052a1b9437486eb1efe3e047b2923f0e3a0fac329897b24ad00d606a8f6525560edc45888b31342268c45e88f9043e3cc41e98f8524ae00d41bc9288806b03540fc8f6525560edc45889a1117a087c79883d31f0a22dc4c188971eaa0ed43cb8f830e860db41b3812f00690ed67b292ab01aa0edc45889a11166268c45e821f1e620f4c7c288f90e7a0ed210fc0d50282001c0fc80271e1a07ac15082a3003a02bc33286fd06ce4b3c7798f8106f23c7c186804d043d0f4e77080a90282117c06a8f6525560edc45a8993110a009c7868031000e4ae41a043cb8d661cca1ddc0b30bfd0ed67aa920d08b20eea06ac1411eaa009c786823d04ae3c7c06a8f7c851b1a443ff4141879605041aa828d087a05041de83b504720f4a20dc8e511690ed6146843d02820ef41da83d39eca19f41db43b59eaa07e40138f0d047a0ed2147c5d10b550a367b880071eaa07e40138f0d051a0a3c7b2843f1a8233741bf83b584ae4a4c78f428f86aa0502146c141077a3dc400381f9004e3c340f58239051a3cc41478f1f07a60ed43d5428f847209b40138f0d1efa19ec1468f310282001c1aa83bd1ee207e40138f0d03d60a3c11b86b31f021bac182923a851f3dc47aa80591de60c0c69d843f1ec90a360a08f71000e3d540fc8e9907aa3d9421f83551a820dfc78f8d3b082a354c1138f81104e0c3c35a828c844f1acc37e927f046d05067b881411eca08e495583b7116a264c48582271e620f044414227800e07e415182a10dfa02bc7c08ef3061e34f20a2c6f7054505060a08f71000e3d540fc80271e1a07ac113823d04ae051478f8f7d1e62239c779830301563d9421f92ab07822f0c14783a7119a268c488841a844f3dc400382271e623d9495583c119b5089e7b8822707974aac7b24227800e07e411343b5934222c41db422799b20a8415183d3002a19741198f1e82833dc47b292ab02820ed47988227028b001c7aa81f9004e051478643b583f24aac7aa843f000e009c78681eb1d2e3a641e08cdb047a095c78f8f7d0d5a239c779830301560a3c46689a312220ed41bc841a876b336c0fc8d3f046a0ea400b805f00ba35341b385d50e8a16aa0a0c1f91eca4aac7aa8f71087e06040038239076e22c445989a11346232c47c83b502820de41bf8f311e3e0f0469b8d391f020c0c434428d86be3bca113c3b71166268c47c8140828b08f41518f1f0cba0512102c6890d5a09b436d414585420054119414183023dc40038f5503f23a6415082a3002a003400e8021015e199437e83671de63e041bc8173061e0ed490e8d3907ee318206ac1f907161ab41368230800f0aac0138f0d03d63d940a28f3105b23dfc77086810062081445a899312f2089c7c086e7000e3e0c3f3870c800f1d0c0138f0d03d60aac7aa8f65028a3cc416c8f7f0d023b840188205116e260c44b80d5030207e40a0828d087e3dc41e4800682831d0c0138f0d03d60aac0a28f3105b23dfc3408ee10062081445b8983112e03540c081f9077a001e1b68efd000e05040978366851b051479880271e1a07ac1558f6505b23dfc3408ee1006219f41024227828a3cc437e8f55004e3c340f582ab1eca0b647bf86811dc200c410288b51326242c74c82271f0a0a347b8843f131a0aac7b281451e620b647bf8ee1004e3c340f586810062081445a899312164a1c3a181451e6207e4154801d06ce0db4003428d8dfa07e41e4881905521ccc39b80af016a1ac42934227804e3c340f58f550d0200c410288b51326242c227864083671e5c3a941459eaa009c78680d503020aac74b8e99028a3c7c11e8227079a0edc77988b1116626844d188f903660cd413f83cb1f021a9c1468f8524ae0ed41dd83790f2e23ec7c187570dca1ba439987351efe206c29086470bfd1d5e0a28027036609fc1558f1f1eaa3c3411e83b7116226841e58f81051a3e1406a81811166268c47c925707761e5c7c1868b0e860ed41bc86a711960a140fc81eb1dc20b9405486f1052a19c41de802306cd191e34587f90e3119063f283ee87971bac3ab428d8366) (ReplayFast.packedGroup 6 0x7d4118422f83ea08ba2bec55d0af915de2ae85768af715742bd44f388ea13ca246c4710919123e238848e8a4f1894293463f8c4618fa154c1f705514ce60fb82a2854f07dc15342a583ee0a92294c6250a51149631285248a571894295452d8c4a14b2413c627104d207e313881e9047189c411436783f20d9a910c1732441074e31481d2839b18a40e641cf8c52073a410c627104120963138824a5b31f2c96c52cf884a4b3a6a9c7851aa5239e0fa88e6a4c707dc931525f85ae497a99bc025117a05b40ca53358c2618ee31185cb0c754cce41488b6a663188c2e6863a83ab18a40ea532f87e2484631492108af3171c2bc532d8c3217443b387bb0f721ffc3c086d3260915e630b855d02be15e2995c5eb0371127e24f85aa8ed712742a484e28af31dac2bc5329834606da993c91d0049074631481d0a64b4a1c3d053218c4e4c82991c68b0ee2197c36d532182f610bc908531f82ce0e223a1c7890e854c7630b81baa593185c2ae815f2591065e2d48196a637189424e85aaa633065c0c985a900c61ef435d84bea62f0934836493d9202229a48ec629127920163878805123924be4b2892ea62b250c4d653138d1e1b72988c21721e54c3e43584b8a61b035c06d8024a617178c49189b3129d4c261cb87eaa60f265c3cf53058f9e1f3433853038bda4c062fe8802924f266c49352ff8ce21c343be87b6a5fb1e944ca89b19366187c4d8880c9f03188c7c048e9932623a297dc7830ece1eea97cc7c90c3e102c3bd880ca5ef1e0c3df52f58ece1ee269fc629093a152469f52f38eee1e92194c629085e0ca22b5c5590ad54bc6311863aa5df17cc2d552ed8d7e355225ec49709793c7e2e38f1ea5d7128419752e983e60dca973c84325c31dfc3dd486f86e64b841ba40098012256443752e58d1219c21afc62706bd4b8e2ac813b0ad94b860208212928725944a152df8c46173c31d4931936624c2327c1f70c9d4b7620a92d29e3f157478f52db8b3216a43dd52d98c4e210c3bf8820889710b4313844a9e3f1d9478f52d78c52112a90bc629242d4b5687685011f79489e8658261244d4b4e10b838891af261c46b49a78f420e5e1cb89a6a5a34aec3d04161829a056c012414f82c2053a1cbc9a9132d0e561ca85a9072d4b3e3c592318c4e211c91852cd8bd617b41ed52cb8ab21d3c2b652c98ede15e2427c629109d0d7e215835ea58f173c7a1c1731e854b1628f80eaa57b024c91b52bb8d96265a95cc08500f2009295bc7750c8149de2ae9276920326a448052ab8ab211e42b4529b8c2606ea94cc7c5119523ae4d988ea919b185c46652978c32054c0df529382a64a460d4923ea51318644bc5287921a2652940c497128f26cc4a3858ea4ff1e143c48670a4eb1ffc40086f10d221c7292ec61312f1495e2ae9274a4a304ec0dc524d82a648fe30c81b8a47726e449bc987126d48c63e58820a41b1dbc30a87fe9f5b214c7c04f858c5210b490b4f83908a3e06308863a9eff10742304f7d834625ea7bbc5610bfd3dc635686dc9e9b48e40dd4f4382a6065a45bc6230b9a22da798c7830f753cbe3148f2e8b47168c2d48f2f883e485a78fc6150af1159e2ae8566915f245c45748ef933623ba786c95f1143266c4504efd8f021df4338414f829e0092779c6191dc31f443ff4e998c4e109c41085fd039d3a5e31384272421355e3ea87d30ce1354e2b087d30e913536183915c9a83189c3eb842d104d34fe06f85269a7715742bc4d378d121c6a2bac55d0ae9258e4b2896299bf18643fd44a18de20502051c179094216aa050c0a10016028a66ec6110ffd336e3538cd98d121b725ecc75f0ed219c2593c7c707c61faa533c6191001263e1aa83da931b17540cb497b8c52108c0bd81ce8e4717543914979834606ea49fc179249924f60d680d70399249630981b891eb245c47a47638ec624f2441c6230b9a220a488c95b121b26cc4d848fb8f0605ec47cc355073123de30f877b07fe2032472c153037123360aa81b89197187c3bd8417101922f60a88149004919f6311867c916f184c31d48b5893a138a456c9a9134d225e49f87eb133626aa441c61310aa18ea43ac4bf10d724f44d4892490d317543a24867933624fa427c42902f6485a320c61f0f8a20bc320880d0f57269c3b1c9a913691d5e49e89a9113d1d4e3eb877f0c4e212c21088208cfb173433e474582de065a3a1c6a7103d1cf691889a68e4705cc0cb470d8eb61d8c33846e592ca22b233ec611109e18ea323c96312ca2672320c82f089f1f143f5444b82de485a221c62324b910fe3bf876b07a7171c3dd4201807208021e6c071117a268443b43b78d6e1ad42d5438f8dfa1cca1afc7d706531e2c41042eb8cee1e5436142038cd21974029823283671a2436d41418d121c7206ac1eb0405001e7aa80271e1a001c7a1824f036609e41db80d524a20b7c66c40d585d63bcc0d98f1f01aa0edc0a088b11342260445e8f55004e3c340038f43049e07e40f5835f015e3dc415487390dca3e0417a86a507a60884394843d06f23d32175c1b31e3e0edc0a088b1134222f47aa80271e1a001c7a1824f03d60bcc1e6804d1e62088c1af86a50d423dc47c08f7d0dfa49847c28ee108ae0ca20d9c0d5076e050445b8983131e22c44d088cb000e3d0c7aa81f9004e3c340f582eb1ee2)))) (q (q (ReplayFast.packedGroup 6 0x50ee63681db17a1502e345940aa84f20c4a13441b83fe106c1f749b1936218c2a1ccbef190a075c5a24b4d99162ff40eb8b4ca86f075c5bf54358c52189c21d4b4b8eea1ddc5a554278c064e9aa12d427284950ce3ba941ea86311e42b5542fa62a113aa16c76325314c963e293251019191e3d086470c6150ae3ba877717e950a63ba87771bc1509ea138ba903be30daa13c1e503ae331aa12cafd1622076c5c05423866a0b9aa10c8f51379507e2d9874f0c164e9aa0ec5fd03714cae2fe932aa8374a1c97c414382862372a0cc09702e648daa0bc1a907b5500ea0184da936326c44ad54158e9e1e82a09c6ad046d5046006809aa6d716c49b5540f815e00924c1c0af1305503620e8462a8171a2419754098dfa0a9248cc6f712314e369c68514a80f17a431b54058f92103c4065403807e1d62918d3f70c32211c3e588010d22189c0d4842124560f7491886f103ee167493f940188ea17fa255c4ab0f454ffe3679304a7fb11e48e153fb9aae207a47cc5990b2e107447c53f9883a06a43e8898ea7ef211c3e592bea7eb1a443788670a7e7212c97053f1872a0dcc92f83d6a7db06a49f653ef8f161cbc9f353ed86aa0f6e3eb83daa7d749bc24253e98dae1efa9f3c4251aae20829f2c92111754f8e414892ca7c3173c49653df8e5e1cb433853dd8d26123a9edc1ad01c20732496c61325e1141e2b4892d0a0d4aee95d879ea7b31f1c4a649af8d2e122a482c905135d4f5e3eb8826a7ab169427153d3893a14929e8c4e912994f3e3be8748a79b1a5c24853cb892e49529b1c6030b5e14f423c9362a793037401253018c324c029e3c059046d4c06980923ea78b1dfc3df53c38122064a9e0c16f123a24fc45e53bf90861f2c9dec77f103d4eee048819a86c30d843a453b98ef64d629dbc6d50ce14ed60b792489e6b0dc479a8376a76716a40cd4961926e258299bc171266d4ec624e8552a75f10bc0e753ad8b864b229d5c09b007606da9d4c6a70e6921d623c860910ea15aa9d3d2d10ad94e9630c81baa747057c0db53a182be15da9cfd3150fd14e0e9c189b8a73b143c91d880aa737038c92453998b52073a9cbc77f10b94e563a58568a71706a43e8938aa727013c04d5391885a4e3e3eb8820a71b24dc455538b90021ffc2ff86910dea1c72971c74b25c54e2627093878b4a1efa1acc78706b21d229c2c5e1101526862e189a0a70724dc28953818f8a1dd4405537f91964a1c909537d835e07529bdc03b013521ae345921b097f197c3b84177897e21ac2b4413982ee04e237dc6fb0a4213ca979c3ab25e54de624e8526a6ef4c143ff53758ba2169c2d484db0f7a1a5c3ac5373807e12329b8c613249d266e0be899aa6df1f143f45235a46a15a23b5c0950ba21b5c3b5536da476143a9b5c4790ad64da6282892d925a25029b3c58b09754d9628a923b101d4d8e2b586cb26c32574318530f8c1211e4987856a929f253c4dd535f8c2649ca9aec17500494d6e3ba93598f8a20329abc1cd035e10ca922c5d10dae4914270413986ae04e29aac697091d4d4e95d8568a6a3184c31c534b82be4d2a9a7cf0b076a0cca9a6c603106e1d3c31892350ad94d2e0d193498c2e06da9a3c17502714d163598236a68715f494683768ca31f2c4114009801219429a0c7c91019001e003802706e54b763c58820a55b1a342475295906e1d3c90952598f96207a92ac4e90a1d492e1b48269073549162d287bca43b010c24749c18d1a122a4d9c17d135301542d549a38d221a4c3db85a509b526863078636933705dc01249998a0a143c498892a93271bc438e49918c5248720cec1f70339262e3bd92dc930f07e492242018d0e0802051c629014505160fa8144930b07dc94a498383ee4ab24c0c1f7028925d60f68990844f07dc1134965875e4962272c245249507c60f884e4922f093492a42a383ea0a8a1a8c1f106a10d3e0f8834e869b07c41a6422383da088a110c1ed04410a4e0f78292852b07bc14a448588de1212243c46f090d120e2378482891311bc244456f8ab215ba0ffc1eb03fd144630e85108adb15642b645698ab215a2318c61b0c61203630f880c838f18840e3480f8c3e203a405c61f1015204e30f88128a2b187428a450f8c3a143a289c61d0a2507f60f581fc920b245c482494f92ca253a44dc965113522564c9889490f7264c43d49699346262a48dc9a3123524264d189089167268c459492d930e24b2464c987119125264cd894892b3266c4cc494b9352252a4a6c9b3129923fe4d988fe9227244c4e04957922626124aac91312e924864898920911f2564447487d92b221f20b5c98302d5218e4d0886292a726844c0488b9342222a328c9690ca1178e4ab85e292a3254c2f1494f92aa178a4a6c94f0bc5252e4a885e28b1f25342c749499292163a44dc94b0b1d05ae44d816a844b07b4112533f83464cf60b781ce9023187c40852138eee484a3a1c6270e854bde2ea92f69f07189c7c14fad8c463eb210fc1f5043d124e0f78492a58707dc961529f83ea4a7a49fc629127d492631492489de307dc778533b8d66491a915c62724551ce60fb8738891711c4245449188e212423a4c5610e9104e62b18138842707cc109423583ea08d211bc1f5046d0a860fb82a08c7b188c31e46398c4618e231bc6230c6d08ce0fa82328463) (q (ReplayFast.packedGroup 6 0x242c474834eaaff0fc4230557d8d0a00c40539559256508d63568234aaf7325c23c8c90aaf319141a855778d6608c2abac059045d55c6ab88dacaae7077c63d5571905a36826c1cd8301922cd2ab7c6e70e1d55b620284171ad5487e285921eaad720ac6d1556980a608caab3c053045d559602995638d5a08caab0c0f3009201b2aafd55f18be104c67e555f883210546254baf989233a40ed8baeaabb0ce4230555b8952153a95ad2b52a85383e2db8e0eaab3513c05d55578466006c3385555910e02eaaa9c369073155460259538aa9f1acc119554d86fe0882aa5c04b0449552641e88391d15551e3758292aa8b1a7c3625543809a0c34a9c554180a60092a9fcce519da1044624553d8d4e189431386f10e6154ee0c6806caa731a94111553790623a0aa9ac0af0e7154ce11195318d8a2c0e4aa88c695d32ba462b8b9303ca2c0a574d53103b6077c57455319772075c590552f82a606d2a96c6b3253d54ae01881fcaa5317c42f281baaa4f02bc02c80ee870b17543df4383870a16341c155258ba2175404f47a383221e8aa91c033090a49bc05e552180563c2aa8fc6f705b24b0aa8dc69f2a3554760548142aa3719eca459518a97f1bc435994beaa3300c4785551789964a320a1c6eb05de0cb40a18292aa2b0134350898985e60cb44c48222aa2702a41748292aa231c9c407550f892e14dc288550d8b52207c41086b3072608daa85d50b1c7614dc727550b8a6614f471e55098de21c62a83c5250a5a541608e8556aa0701440c89078aa03171c30a87650ae953fe0709232a6b720ac9ad45078b62141aa7ec6890d221edaa7dc5b70a6e18c2a7cc135015a0092a7bc5b729eb181c31854f380b25292a78c17b0846074aa77c9b9137624dc4b1850f0b0218c2a76cfd921120b448ad54eb85ce4ce2a74c6d50f79539e01f868d09a2123aa72c6f70d2a0b6c38e543da87a3a125cccaef03be2e6284cc1550aed3c3ea72909920e2092478754e5a9ca08f412a8f20a9cb3d5c11f90dca9c718543ac54e18d261a5c197506b89fe12c471d4f01a0d6094c123825f1e0141ae835825904823c5a835d06b1e09537e84882cd1fc93f8e84782cd1fc5537697690a51ffa0b0c8ac52eda5da3f741608fb0a5db0b34163908aa20f33849768d62a0f300ec04f4fc78a4e1cd27d3cfa720f2441c1668fc6a0f30ad415b8fe69f4f41e484982bb1f4d420684090a3056e3fea840c2bb056a3eba7e7d1231f9e0b3484054db86ee461609b83668573536c8c28fcb05723eaa8c2c2bf2309536e7ff90a7056e449aa6cd4d905760b3484254d99fa60ad47d954d78f1208c2a6ac241048e4222a69c0ad01c953463e58a66a99f533ca6891310576401aa68c2bd05a63f32a67d1bb223e0afc7fb54cd8786352aa65c84708c953265638a25298f076c50154c59776076c62c54c38032006c93f54c1a23e0adc7fb54bf8a3e1cd2a5ec90b24ca4acaa5dcac7154614f455654b99fd61e6c8024b9b97360f141df9124973746e41e1912e969b401415b912c96132d345cd81e503b62c228c5d40b0db54616168907ca3071bf499c5173842e438a835c24d20d545be8b7917523161e648c2516fa2e6460c3cb916ea2e71e6c3ca9172a78f1acc9e3542b8c1e170c97844ad900e50ac25654b795f6150461154b580860092a59d0030f2a3ff29a0c775268152c63028630a95f109c98654ad8c0a14f431854ab81c6038401254a98cc2199c39a54a78caa1cd2a52c2370f121acc41354a3835206eaa50d2191001527e2f585ed07b952762d381790a4e526e2788024837f10549b6415d8c2e05740df536d8e4e125c274936d10254c36a3f930ca93348e498e530da61a48f6a3f81d303a205e491e5497a4fe2092a4ac1a7034a524e043807b004906d60da85ed037d52463e387eaa91f068c0da548d81be04a2095c0950255522e362948992aa22eaa43c7c91361507630c941d0ffd52160d781d0a90716642d384e0a903129406e852697372e6c0ef8af0a84f1dd4a13547f835605d40e7547d905a31129f2d3e509094d1e0d5934691e723cc37281c68fdf1e841cb87eea8f7186499454798cf64d3aa3bc6c500e251d643e8972a8e71f5c2d18820a8e3147c2a9546f89d2144a9aec17926b951b620f8466a8d7152c31e4c178b6616f460b5469909a4e649788e998b2e166474c546785ce3bc416f5465a8ca2e2a9ccc5ed0bd6109c9cc9462a8cb20ac5c45463884e2082940c61d250151862e5854d0c7d517e3e2937ea8bb199438e545b834a13cc2ff538d819a4e340e35459835206e2283c60908f2141aa2bc1d7168d51565d5945383ca2c4aa28c777283d513e9328884a89b1c2c3f6544b83ca2e324cfc99f289a512c88182cd1f89513615682c305823f2aa25c2b5056e3f624cfc99f21123e9415d9076933f267c7d182c720f9512615682c50582449aa23c2b50572456a4cfc2b1055e3eaa3d1c13302fd15fe2dc944689571564255893b128a1b2c4a38353132e063c25787a28adf010c3ac44ad8ef62fca255c5590afe15bc256818f113a0d4c4a3899f095512b625684b5128e26543d1491190222444318450d838e143440954478b66170461644c389a6130c2d554458d561aa42d554438c0615b2739cc310b7639caa20cc35286e3312a1fc1db199950f662081db19a1) (ReplayFast.packedGroup 6 0x151c45a5629ac52333a603c3970fd12d565aa8c0703ae3242b20d08d055a44128b8d19522320f0c8b8563f82b606d28bec1a7037544c64e881d7142d442e885913122fa0f0c8dd510bac7e449c1df910aac7f0f141e0917898172d6460581d71929516e239855f0b55328600e856328b530566078c9b03ae2d7a5b2cca1182a075c5b247a78b661e9ab1ec1b30d125602b19c0e70b924d54b1953378b324cda0cbc597032d47ce23c86bf23e558ee0fc81f5073558e630c95c8a2934524226845522c145268a8845123351106220844d088a11548a9444188824524228918c8883111c2209146ac6f138c26e96358d1a1d620e1c5590c12252a03bc7751262070c2ef407580ea000403b53d990224e7e91d946e8f4f4d4c3d3535f83424f62508c5b3273d283e5078a11004928a65148a2b004923960d488e480f3021403c935eac67055492b464187f20f8c3205631827606d29d1c61703524e8ab17c54926f1248e31084e9092e12e44918931128e070e0e185108c831dd4304874f0c8158b6928941eac57172c2a38638ac531c2c63556278c1a11e496856258e9634ee3098d3aac4718343a78479164e4c542b44d3b8b86057c69d45df8c3e24344a385df2c2d58862a586390b2a166429385fb039958663049430826705e40998024ac17582c0ee81e115f1582e5d281e915cd555e0fa9556aa2b091ca8a54278b72509a37dc5e90df521d62d88874a61f16c498749a38d12268aadec6f72b7955b620c956caa270ac4a8954d78f16535a942c68b250951ce0ba81cca88f10b4a3942ad855a511a739c57f1ce54bce2e092f2ab6320ccb0c550d8c4e582aa35c61328d553fe30195b08ae71a5c2b948f78f8a23da9f6c6a703654ebe02e950c8f4701443d144f189e253fa60bc5c1182d10ae21593ec840305ec9d741eb83d608020a2c2d90289587e16c8980ac3b05bc79755af8b8656bab0dc5cf1f5958663e483f92c2f1dd4406549b8a5614a4252949a841f157410752d18e9e4b442b456158a6e125c28756138aba185cb08c5ff0df702c437d49a78eea269c227499989d22662b07c1af03994e86238861727415836b06883b106e2a62b06ca9b107a2b82b05c55f08e617543bf85aaac130ce41715607a32a3fac281918ea99318640dd85fd2c0e25e4a9794c8ac0f199c32c88532bbe1c74400560590a650aab01c1290246580604a854e941b076c50655ff8a5a153aafec8512bf31d9c1975163a272458c15791d0abe716ec2da8ab6abdf1864a51557f86720b9a9ced05d15b547c604886dca13316bc305874f106e225c2b6505d955a1c2c5244a39936a22b43f440e78c2e4262064d39d110657bcaf184710cd6198432c89db15a62b6cafc81d70c261dc455d8a030c1616cc3a792df0b9e213431c8adf0192151c36c8aa3155a11e48fa91f10ad21c2c35f893b149228e448683352afe4d6a064d39d0c26276c0eb8a0325be213456f95e315b6220c56995f915761d3c32c866b0ee2199c0108661003607040738ab50e620324afe905ca73b220caf195f310522134afa95e9156a2b4c5568aa315b62b7c29884e9092e1dd43e2939d2bfb1c9c53055fb8b86183c2ba55e988ea199c23986610a9657a2afcc4712bef170c30793a0abeb11c423986610cb2172c2a684db09ba025436d55f3a856518432c86610db219ac3b8847115a62ab45518adb157611e43a791f123f21e6c8d255f18fba17faaf7c6590cce578c38c539f8e9e4e7aaf6c85708d5578eaf18853252e531a840c097210157ae3ba9486abd31ccc29255e78e6614b2af1d2972bc557961388212abc71864ae486192bc6200433386592bbe1c72af1ca0303ae276a255c777075612aa845d08b13ae075c4fd508b83b6077c4e350718bfa2002780d5c910011396780908b09ca41c41288f20a10311c423985d309c13f3e8408fcea98f531c56355e190a25732aefc33908d557762fe92beabb707ec15c82cf29b157661e785feabaf53ac17055d58fa22002ae1c78b2b85574e30c84750abe06a43e885feaba3455482682ed224142662e49098a7fb1f2c31384750abe18640d185fe95c74ff441e883515c54ff654c88311539432e29893fca1173c047a2908b047e432aae7c27310dd57363b395cb8c321ffcae4c5fd0375571e0ed8a06ab8b17542af84730f06570e0b985aaab83077c4e855bf82f60e72adec2d90e3956ee3a9842506cd56e616e832eab6f0b447f555b581b213c429355b3aa121c64379881eab6316bc318539f8c164e7c2b655af8c1e15da2b9c573092123de41788f6a76f1b3c9db534d8b724d32ad6c0af281156ae414846aab53076c0ef8aea960b0794582541b8b82506c9794af383be2bcaad3c3e5161156960f28bacab470adc75055a19b5a36844188da8ab3f1ab4132868f0426002c119559d84e6084aac9ce2b193e076c6094ead85424ce400695929d4b313c68481db17653a6e7568ea11d360b3c752559b9d023a344168e8e931307e40fb83de922f01344c441ed83da245aaccc0530131565e32e82a4ab2b522436155938caa084aac8d58301a9563e0f38b94ab1b135c04f558b8d5a08c2ac4c68f04ea561e01e82129d5b3ab416882cd1d8956164a9896aab0721f445c55818cba1c72756cea905a63ab2a8ec2b12a3923a674888351d05226644c8492869f))) (q (ReplayFast.packedGroup 6 0x384c55c8dc10b72181429e863112be25640d1923f1c624a54a47499d82561d447138c0f03464fe46e0877707562674af5c13b02be4e94711941f1c6126760d1923f1c622674a47d3491c4526761d587770b72068c94a81e5133a2d7c4b194b10a66387cb1685e91a7d4fe609587511c4e303c55cc17b0c0a0794427921124922d7c6f580df1572482e2998e1e957316e41f8842f2bd638ca3a8cf7d0ea22ae461a8ddb1c8617041d593f91efa376c3bb920aa7f33df46ed8777034651ec7419627269239c255cd3f9291e2ae40d1815f274a39e255cd48f27f216e4302815f02b630bc55c8abb1c82079429e8b7d0c624c344ad83f1084e24349ad8e7aacbb1dd46f353f99efa068ca47813b26c6306c6e383ab0eee507c9d28e468ea31d4461a8f7d1bb61ddc1d581b524174fe49448e828ea31d440da920b0c0a068c0af815b185e2ae455d81e516fa4c346cf8427083e39ec6fd81bb0bd234fc73192f909d214cc39394eea4173df40af8dd68ea31d443a781b502b6053490592890eee16e430281a3187e2b6c56b81e5171224fc986802507e2109c20f80d71d22381c0dd87c90bd226c4b1785331cd5482e7be92891bc91d467be8751241625e29d3c0df2491482e2dc85e90c2e30bc6eb9213133a258ca58920b0a662df469f8e628ea34a242dc86051efa068c3a88c3f1bca0eac3bb9213274e267409d89632962482c0dc8533171217a469f8e6a8ea316e430281b502764b2c9a686cb0a5e150429989970f22056c0a6965d0eee484c3d089ff14062bec3a8930d084e215ab2ecf7d14de29c45a38dd301be5274924565b83ca2d1a9d8c4e12762137ab2cc4f526c5595e3e289b0825754bc09596559c4e326c0ed8c0eaca7165c9c7412baa5e04aa7a1c5d31e8559460a98192ac9f1a4c2b75629893a56d22efc7750bbd4d0e13592f380a60272562c8ad0d9618342d9874f0ad22b140e152358a7a11e491a863082574bcc5d39651190e331409587df0f224d0c42b81e508ca11ac587841d0672593a9a1c7df084a10ac64681e508c22c3c19d833918b231ac38f962907664d0ab28cba72ca204aab27cc8d18d61c7cb14964eaca30eac3bb93532c9732fcb24c15f03694d4eb18941ea5e74bcc61a812b0fbe1e44b25964926a6215c23295df083a1c7c6b08dfd0e16593e1f291e2a6a7109421584611bfa0cec19c8d2707664d4ab26c5290a5a12742ab564b986a04ac6ed8777075606d49fcc13b02be507c73853538fbe1c7c6b0870b26870f948ca52f38256076cb2489ff140606d409d815b029a057c617934d26c614bc2998c1b18561274ada802500fa03740924ac589f21fa2095c12b199e2b14964d52f187d2b160ed8e8295834a342be412ba52e04aa2efc53d13610d4e29e8b6a82570d4c0958ba7198a079458785df259e33443ba86050b82289451193f909d6323465f87c9158231641d98c7b280a103c4da89b713621b2c4ac852f0a661e9465b86bb093a56d40da813b02b605342b5802508ee01f426f4ac18c0a0cec04a846107e226c44a2c52f02591dbe91c93a48bbf04ac1a98ba7198a079458795ef191a321c1d587770c0a17042758cbf18f6177ca1e93f70e9658c49d345df880e0eac0b3877725f226dc4ac88ef25e6262c1c486bb18b2085419d8095050113d609d922482570d4c30c84f5025627fc5018c3517e216e43bb81692c9257bc5ff81a10812177ca1e884727ee1f2c400874b0d222f843a887a1132a26740768963038e52c406280cd0a5e30ac917876127bd1d461d48499893211aa2efc409034205a43bb85b90c0a188497c87c9136a26ec4d886e509d614bc29981c7185e30ac06281c3093a139c293412b89ea0d4c0b2964903b6376c3bb83ab2bde37f40d084090bbe3a149fb874b242636844ca80ed11d6071c1c480c5019a085c7328d270a920cec09545df8812068431092f90f92177a27ac62106a64b3c9fc84f502ca59240ed943d1bfa1dd40d084110f9220342efc9b513761b940e380c50bbe070c2758e708bbf139c274962f1cc913d69fc92cf0c420d4c61a8c4117fe18142dc8775034210443e4880d136226d436584eb185e070c27a84edac6215aa275c5c52591126e14383c689330cec5dd435386a62e9c6628ca50b82181429e863112b6257c48689590932321c909874b27ee334497c95ef191912661a98ba70b8233143028ca50a7a18c44ad890d259e33443ba93f9191a501463d43538932126c2e0835303b6390c6fe8ddb09d63a1442393f70f9648343a58e712426182423c935289d70eac3bb84091c8605942e092f90f9226d44db937f0d9623bc3a58387068e1dbc1ba8e71027658621a9c499093605942e08619246250f40ed945927461dd47218ddb027639c41d584170c1211e42b5893b128a1b2c2ef8353132e063c25792f2893730d460d86050b7214f4318895d0d96126cb25884727ee1f2c906874b255630ba24dcc350c3251649d1813b26c630ba24cc621259e4fe4b2585c102ca50f40ed87751c862b145608dfd034210443e4880d136a26dc365876f1ce215643048479027f15ac09f813d038625242b484eb09da126c24c87510e9a00223b7c61902be1dbc9a1564b98821dd461a8c1b17fe18142dc853d0822521ab24d44103b6591e0ef8afaac8b58fc24656438016003407248b58b96) (q (ReplayFast.packedGroup 6 0x2b54309862328ba3eb442985910b962b64a7089510142075c5be8b6b1a022c8a4a8c6230c26214c7d685910b96538456c863d0b2e05942e08791067251ac090938b0dc206d40dd85fd034e1ffc40082a106da1a4438e86f1223a207cb3e83b30eea2542a70cad906760cd49c5967b29c2075c5b554e183ae2df45a78b3b165e11e489bc287226d5176a70945d0f224dc473c8d310dc2391c1d986bf00d611e4b46d1a326e63d5aa70cad50676517256acad52d2230fa4a7c5590c12253aa2fc47917f547ce5dd86e123e5253e274894f2c2d340623c806b1ef525463108d011a4a348468a81a10f92156430484e9092e25264a4895095b353842454ad595aa5a44a2f4ad5ad2205942e086130c424dc456a8e7915b2391c2ac86092d1a11e474887752946381c0d0813f8f921044b0b89b5136e1b2c09f569190a611aab46c84d08d55a2e21e812aa3171d0c8c55689834e4e92b43c6550cba1b6ab40c6912b7959ee8be819cacdb13d4a18565d89ae1b82b29c36f1005536ea6d8372ac5b196c334871caaff08bc118805d076d159e0af8566a97b069c15345678b86159c9aa95aea8bf30fca2ec1d71711515e05a82a8a89b195ca2e54338dee0a9a114c07b045209e2831c1f303ee0b7a77fceff20c55016423966aa7e3165c2cc839a99eb2134210965325e12ede5db83b3075633d2991c46b08c2108442b52cb840e508a956c46b08c2109442b51b789924ab28d2c687297945d62d992ca895f12bc0da4eb98d1212f40d94dfba2162c225dfcb2503ae2efa6a2c5190bfd2b1619a846a913f1bdc38c47a58d121b6425ec65d0e3112be0af9175087a04ac25784bd109a11ac23295df066a1094b469457236d12f621e812b0c26528c25e46a383ae30ba25ec15f087a04ac257965d02761834351874f1bf639ec61781a1082205940eb889f26b62df44db89bb26e20ce449386e51c82071c0628129024614bc2a580631cc6063c3cc84bc8d4712bc0af917502761834b48814d02b61a8c3d283b315891e96306843d02565a44382967b0c2645f431087910f4a5a0419a820708c25a5c17083730caa19743348667130e0e2c012827904f6020c36c47a5867255fc0dd8461040e067c1f88d332c5a3492351c43d02561a8c3d281d7185e50cc62047a596fa50cc5c546a3a6463fcc28191a4895f057c8ba843d025604ec3ef871f095e2134232842508423514351874f1abe30bc38583ab23691a8e3ef871f236e481c1d5870b179d12be09d843d025645d40af965d0fbe1c7c3068621289a0ef49f8816528be1d3c1aa8d5f1cf6375ca0286a30e16105c94c8eb9113e26dc4dd81d71136063c4ac8b7d0f4a4dc42578e40a8bf04ec0af93f1087a45d4a2683bd06aa1a8ca2f53f198821f14b494355883a3dfc1aa93f0a89b1834b44874f1abe37eca268e7aa99b1c2c6af5323a6e2123c94686932afd45d621e812b0c2604ec3ef8791006e057cb42836d06de5a1c426863b08d6119421284212cda53348be957f066a0aa499180a128ae44768cd91a722ea44748d88f5f078612d46f654cda67253346a283ab17fe1f1cb494d459a8a1f1c6dc54cda36a466c8ba911d0e1653325dbcbb707522fb2b43c7910fbe057c1b796850e9610f40958613027659b4b4a917d2afe528cb4346a38756375c3518de6a8bf5014a0f8c2f1cf6517c6eb5687ad0e5a5c19a8ac507665a02b43cac52d0e1dd4a0f968aad33165c2cc8398ad2f0aa41705695887a04ac30994a32d131834310967b2d221c2c6b38d4b03425a22b48d67b142239ec6fd8411147135166eb96911a895a4e6178bcf2d231c2c5084ac58c422ffc0d08ac4913f227444f890d0d964d6c9658e7aaccb16642cb839b2c765992b47c04f013128e63e28a38a5bb213421292dcad131044b44568d8e9e30bcb45c1d716f95a266b3962d1abd5a1e0eb8b8aad0b19543328770acbb16cc2e08c2ea80b1ddcb2e4ac5acf630bc5ff8c4117c22b143ba89b528093bfe0c4818d1dfd5a0e0c49064ad032eecb3fc1d7164559f662083b31a6559de16e871eacdb59dcb365457a8ae2eec1d48bf0a8af0eaca2b567b8f8e1f14704567983ae2eeab3ac78b104928e651c935a8b27164c2ff4bb9acea2fbc1d48bb8acef195c3328718aceb0eac1d98cf6a0c7418c0c38f58979b2f341f28bfcace71094230535f8c424d7a71fc5b30b7a38fab38c4e90a661c9ca778810acdf079458353c98a6652c24cbc57f259630b24a9cc070f41242e20e81a906aa4b340dd490781b24f22433c29907b91a8e3e287750c1a05942e086210ab21d3c965941f142224ec365886707661c243858707121a251c4cb89ab26b6202c351879f089e10641f4890b120e25bc4a986c5092e1caa93bd277082210646bd52779c0610346d34ac18c2e49dc560566d8d221dc2b35c7cb100159a630b85feaccf075c5c1544d88225132283c7050a0d59961148024acc710849155661934a243494c565f83124262b16cac5136a4d6a482d3f907ca0a1c48255eb881e26c29fcc7c727f149e62cb9278a91f069409c544da6b61f143d593f8920b24141e353f987ca51329b7c20704f544ee8ea913b057a47f294ac74f0e164dba55cc421271d04aea97812a933b1f243a8c541136104ae09581a30ea2389c6078ab91b821ddc1d595eb02561d446078e27133a) (ReplayFast.packedGroup 6 0x7d41cf5301848a5542969c54902514b2eb1f876ea55b07e40fb83d6a13b057c9124897a13a225c718529d82a64f0a25dc4970a6212ea44bd09d1c32225c3158076a2eb05a420992d2983f081c19b82e6979b01dc70c4bb983b630225adc65d0e35225ea9788968ec74d6c3b18b5a976b17ec0dd4897a13a1e449ca929d112e45d460495f717d60ea49e58bb4912f4a749ca909d0f22303c60f8bfd0f8e06d409d815f112e30b45e68a11282a1c149658bb8983f42749ca929d22ea303c9569649036a04ec5fc87c717d6307c1d4909914222ed41f2870525962f22956d09d253a45d46079649036a04ec5fc87c717b6307c2068b5b213224ec1f2890d17924d6c19c967318514a769ca83ab26024a740ed8dcb07661e4468c833b25594e5684e879128624e549d191751812307cafb962292a71dd43e28952a72b50c484e879122ea3024b249395185a2ff43e381b50276225ca0f8bcd0eee50545f75395a86245d4b2493952805588e9688beaa72b4274a189175181259249ca55f788561074a40c85708c950c6980942783b6394aa0ac3392559500e5f592d1183d4f2e19d9322a5a31ddc9a94953a5a2191c27e8952a72b06d409d8bff0f8e307c3a79099284e0f946148bc9084a5572980c1db00ed4a7684e91a583b6389a8bac12b213b54bc2ad81d9187d3e0e2d99414994354bc7c145bd8b7a589a2add52f1f0610f42ad8ca0a0131d3c3d0489782be225c3058c2c9f070784af84dbd805603520abc1570325337e3a78b26880310046b44ca183b2308a472c61311c9305609d941e9817016407249fd88f227f45b2c53127952d6e305917496ab07840ec8c20952b182c5934a919c761afc68d4a8b8c0e191e2dc8646951305540da49fdacfa27f2500c47913f923664a188d893fb16cc3048568939f11e46ea49ab9fca3d2c079903e92971e3424f492f864e349a47fc69309151fbe27484970a620334288479f88622082384c7770fdd1af623c91ca895f12742a4963680ef54bc257969d00ee07744e7413f89ce252a03bc4af2d3a1c2409f879f00ee2bea287c8c1110901de35e813f0c264dc403b87cb108a3e0ca15863d0b2e16b4297881f0e4a306c6158c2f09d2125c30484790a1e266449987050d964e5466f4077827e01dc35e48b5892e4c3a03bd371183630ac62085bd09d214c424b840500ee4dc460d853109d216f4495893b275a30bc3048479286214142b4813b0e0a1d2c980479f827e2bec09f86bd0f3e57bc5ff479fa6e2306cb588c2f0c1251ac4228c41182e56c44da86cb2cd91c2625789cf2d391c1e2e585470c6d1af62ad813f187d156e4e781dd0ab513ce38084f28ab7156c09f937115f5156e4e781dd0ab512e649384b88b0f470c2818ffa8ab7273c09f8afb18362a2461784430a5e152c615855b116a2ffa2add62509d228044fe892f0e161c1c38487c707c60fdc0d0849709d216f43068621164e26944d588ff12624d7c2c38959078e14442c4855b09261e7c46786bd12cd24be3e383e30c1a1fb44d6892f0a0a11dcafb4a898b7a588c27d8bfe916b06a445a49cf827e303a4e6c6530e69253e2c59254924b11cc94e413f89f604fa45ac15f124913ee0d4929a827f076409f44ab8a8e12742e59403116904fe6f584ab09f604fc4a78613108a1f2c3ff880107560ecc311946b125a165c40f86f1194206d4b1f917d06da342c6e08a972cc913ee255813f09f6253e0e08c1489f721143e592bf0eda184c40093ad0fbe4dc44968ad90b2e207c378871d055606d41b78ff5213a466c8d38033234a0fba09fc4ab0c264eb427d813f034218840e081d716ca58ac5ad87c90822253c605413f8382075c5b28b55139e273409f8b5a89f74eb49b88a91152a38cc711813f1c2512ae0ec84ab1c6104fe23c86090ab206840b285c10c421dd409f44f9a7be207a27bc78b103d12ae0e096b3095630540c483ab0766184c9b88a8b1aa206d4b1f917d2c8a05345448deb0c1a45d449d85590f8e4d7c50884e909f213ec27b8e1f0a964022545c1890e16388c50887c71bd52a265458a891a0e36f44cb802489570704b598c1502ca18849b896ad1c26184c0dd81b5027658fcb5a84aa8f4f152ca4044ab8c1a170454b8a931c4648e423c84ab0f4e370435f89971a155ab6b568d50ad6b1d3c71156b3982a4d56afb8d3b26e205749aa56b18a96110ab57c04327b95ab66f58d89034210344824f5d9eba06723d0c777074a1e82b55c0952d531a2436c4997840e0cdc11448978276057c61689970e9e225ab4ed69d18695a9e27481c2a7f318349fc56a583da012c1e656a39b420c646b056a19b420c74693569d83b25a72b4fc4050802369ab4ec4af1c4d24163e3860d12095a6e20083fd1add5a5e2a4922ead2b1ce4a2b81a70bfd5a4e19b82deacfb24dc4a0458789d224c44a6858724a959ee096851f024557c60ec8c34a99b533473c55e7846e128c359852c897b194c25e478f8cc219ac3c7945aa9c319ac33384752be1517632c86610db1087e13c821f050547ce33084730cce11d4af35137a3563fbc28191a2a23b196c33186da895f54bc2574d0185b21c7a4a8c04f01c912be257964912a25a2a56ac33b2d21254630986230f222b544a88c3f1f5a214c2c885cb15b230bc60d847923e60cd45e7938b17c259ec89b8bfe92a3))))) (q (q (q (ReplayFast.packedGroup 6 0x389423c8e149b7b05c44d44d73952239621fec3f707f92d6e3298b5a8d0b1a146de4d6b9dd6041c7ca4d699ae631d42048d6a87030f1417e83811ad135160e48d4491f710a447d576d86be5b4c8c1881e89231aa4a2284c10922171c370428f8dba1b6c3c1828e855b5db4a2482ad22055db684490a7056641f2b9dc5c70c2a5ceabb5c3a700ca063abb4d19b215a08f4879576785760ad47d85765883e108c1b3576386d206d2bb0c27305ba0cfabafd75f0f361e5c8ed575fa3ce1e648ee575d84aa0924836575ba1d208f4851518b8f96462abaccf091e5a0adc76d575784e61b72433c0250362219abaac627084a1e2c2d585f510415d4e23c81768fb719c436d87db0ebe0d749e757518d020b44a8c574f85ea1caab07c16f2c1d4e0e39380cb2706202aba6c93f25955d2e498890d24aa162c40541cf8f060e62099c1af039e3ecc0ad8133037602bca4f5749883a1192ba3c41f08c94e3624b938ca7334e644bc473d8b6e14f49fc873d2961126e3e383e509355d1639384e929de5442ba1c05f04655d062e79350931b05bc0a9898cae7f144c4ad573d82f64842b9dc7ff0f721eec3549304810305c404092369e031864780431386265bcab9cc7690d121ee2b9bc77f10495cd640c8736ae671ab494f569dad3a389ab98c4fd09661212b85c2ab0e39130e26186e0ae135c24b85494b82e6174c4a542958dd20a52b97d60d1b1b2a3c56688391595362e6c68d8b1b4620e46c34d8b907620dc6c54d8d9b5e369441e8d8ca56b4ad406a5357a6ae10e2545c8371515156e41c855aae5b0054006809cae570b6cac45729998e33244158cca987730ec61c882b186d5c9e41b8831188d2e165c28831106e2e425c2cb8510562e0aa6cc015001a026215cc2b929b20b4c15e8fa2ae4b4554850823b21cd5c8e39f8350ae0300b4b808070815702ac24980d3111e2342b90c67b01a9192e1be864aae3f088c0028292ae3b17f40ea571b8a9a172c31b57198ba62494012808109b902260968129037606d4044807d29f15c5e49d9472ae2b109ca6541ab83560732b89c1a3249958860ec8bbcac17152cb1050d1847e09448684c0dae1e4ec42ab4af3ac162e745798c0cae233dbc25a91ccae1f17442e6855689df13bc296570d896e2daab85ce2f1d0220d47475709ae1238cc4188e26ae1320cc41e8e84ae0f349cb82cd2f106e34c2b81ccd5105a334ab80d58303d55bfe05782a8adfb0a0c13d8053046d5bee21681af271e48ac2d495ad03a9192e94787132a96192c1a856f9906e20ac74256f7815e0a82b7ac82710ad5bce0d081690812071ab78c049005203cc03856ef8cf207b4242891b117d3e96027809b001a03a2162c2c51f495bb60d787d71a8256b41ee54a5a94a53cc0bc81d4aa9b090caa656eb8c52068ca0056e982a206d2289c931121a144ab73c42308c95b96426942a929f24344988727129e202ab71c5cd0c7d12962928529094a0392b70c6b306720ceca0496df802a08cab6ec5d50f755b6e1299518adb3029c05f56b3809a0bcc11154ed80a6099c04f4fb383460742162c2c51f660b041618ffe9f670b147ef82cd29d90b1616782d1058a3f627d2cfb32d663e9416994ecad670b24b594fb3a11a3ecc16390a6adaf1f2c30888450ffd5b563bd8388ada71bfc99c56d18c325752b67d32b10015b363bd8835136145d63bb83a922e914563c588268a271454289858b27095b2e1af878b05521bfc40f562181be58842f485ed0a4e169c0e646df8d121b7ab64c7d7103d5b1e25a8484ad8b0f2439c4ee18c2a1d9477056c38baa05cc91087230f064bdc798836d04ee55941cd56c18b9a212497847018e020a92b5fc84d08c94a1e94388f69c6f1734424892c82fb05f41cc46d38da61b346ab4e359c6e20ec71a56198032007c07246fb8bf61bea4d1c5d11345510e2d7944286c31e1c1b04e3f8b7238faa39c5b12c31515e0d594729ab71c04a2b4a3f87160f2451f8d5b05514e2e30c938aa6db14c49b641bf8ef606faa4cc15d293152760ba949c82ef16c40bb53e78f164f9ab5ec7e71e915aee2e388510eca3cc29c3c595270d5ae65af883517155ade359838eace309b41a14e93ace2311a71ace35106a3a4ab5ac6b30e695ace1658faaad634edc14156ad8f8a1fb2407c7c5101d5a76719882d1c6138de71b882d1c6959f62518526ace73104b38c82d187d59b61d3898aaccb4edc19b82829cfb181c3018e7ca4971e0c1b987b90f761a3c2cc85d10736492c7b856298036008423980e50a4d253e299894ea34f469c25a91b0ac4f1a54103871cac4b1524b144db5881a36d2a00c55f2801588e30387ec8ac7158c2b08366a91f0c941938ce091570534a4743138626235c4554f778ce21f6c7bb55f78f161094412534982be48342fe934899e70ecc1d58cf2878f0f1c4da52bba57615b2a2fc4a30b5524e649c81c6a8631814b38415582aa064a9d9c59727652d56a978b54920310646c343c792020f1a8d2c6930eb12f360d4898896ab2d548d2862b179950567ae80b3054946965aa91a5181d486e015868101a91fee3a196a924361fea616c479185915ce021857288032f8418c8bce87fb0ff420054038b2a149a9e5c957118d4bf63ba92fc96ab54bc5aa862b03b24e5603b8c2296ab078403b8b5497f3517c5fc439f83f2) (q (ReplayFast.packedGroup 6 0x5b1c0cd93e30b9e2f44a348c6d2b5620a496e8d47074e338419d97a8a5bb16642cb92dd084a59d41ce87d52d694f8e9f1819aad8f20a4b6397bb00f15b1e0cd882907564f845e7565b8b2e207aae7d79d033556a6a358734939b1bc44e68992a4eb1f2c0cd8611105224b42cb927524b14cce999819aa42b11648a34e99a8161b723e7c4d70aad066ea9787ce82e305c40cd41998b52485404b803703311f3e74c87cf1ac235944168d66ab3b059cb3647cf9ac21f3c6a88e99106a596a8c2d18506ce0ddc007959ca96b573c1b952bd814e5c7a3e7c829257a1d9cafe92bf2e721f3a95ece992f4d2c16ad48b0517294a5e04992bd0102064c0b694b49d333a64b638d512e2a358463597bf252e3a62b63ce991ac220a441e8d630efe5b1cb6e97ad83ce2f3ab63c83d0ece358a74cce991ac924d60f38bd0897324d43ca84b8a8c700b4b634e99af5a20a43bf8d6110763544be097c318d6518c21397370d4e291c5248d570d163a6497057c39aa21dfc41487bf1d3231aabe0cd612a5e5efe0ed8bceaf7b006c011817f28b55eee21284649eb71dfc2e886d30f7d3bb67ad8f2b060e3bb2bdcc33b2b555edebae8f1caf6b432481b82ff22055ece31395772afe17d49de57b18d62148c39a4a0b93d2076c50557af808612323c4c2312aee1e2492c57ad9ac620dc6b041d383a607442d485fd28c521d66708bcf1ab201ac297963110e95eae23c8f78af53075c59847578eae063ab0ad6151ac95e9e6b18d611062359abd2d2891ac95cfe309863cacb7079c5e9561783b22f3ab0ac8391ac5432e25488ff219551d602484b500e251d436455e5839202b4252c4a501d554ce6c48da1107a20ec41a8da91b564efc6d652418bfe1f2c92055318d3e1b144b5928f060207b2a87c24d0d4212d433f953103d9192e098864aa80f012c350824d04494ffe12086a1009a54ca9e9c26d1ee14f16039938f90fe25543625389a7c2155a9c2c6a111f91d562b28754a70700f4af25365807e4f72998c02909fe5b1a5b3c4ff02162d9a560c15f158123360d188cca653210c9e253258b96151ca0393d2a4af17449c4524d8ba21e0c9f4414f829e3c7a91dd35d0b550dee3c185d525ee0dec3dd4de78e4e4d926f2d73f29fd177629d8727270620442ee94ee8bc320c42dc85370bb6543c498893712b626e431885dd2c2d176e2dc87750bc2176c4d84de38e9e1dd499247cd8c264ca21acc7cd06b1376ea7d872712b624c448693852c29375e2e892e09ba71dfc9c74dcda47649526e3c3b1233536e63bf939099f31b5cbcb4c8790a618f25f8c5cd10aa18fa1c6c77f07192d1e42a933094df18542ff49ad85963da24a1c835080650c2491c767065e4afcb9c93ff0f711d7e3b387cb10864afa03cc75f1b8201e40d18c8703b2248a03cc0791bca49345f8875f1b8229bc53881d9190e5d340f18b468f27057c92b407980f2376c3c98b4712862fc43af8dc114de29c40f08c87278206d203cc0791b72250c4728bf092871d7c6e080791b72079c27d8dda8f271d7c6e080791b72078c0f48bf111ca376a03cc7931bc6250c3af8dc114de29c44d68c8703c207646ed8bf102a601e40c949ad8ebe37040d1898d17e2079c94d8dda92871e4c6f1875f1b822d1c0f181dd17e2263464347938f26248ea978bf08f271d7c6e087931246375c3a78a95135a250c0f38ddb0c26078c5a3924f1b8e28046e649238ebe37042ad934b190d1e4e3af8dc1107620bc41c8ddb1bce38dc6f1475faa5e2fc46b88c870ebe076c6ed475faf4a2d1c6b88c872a5e2fc431588830c26493c6f18dc70b821d7c6f28853285651ac31e8dcd1bae2b546e9852f0c1201dc23c855919f21afc03589230f2605da3afd7a5168e184c9278dc71106378c6b88c870ebe379c67a96e5109a36e46eb946b0ab2182c3a78dcd1ba62804274935f12751d7e4418de30c5635c4643965b00ee373227cc5d10efe4fcc3df87690ebe1b4c27c57a59ae2321ca9781d717e15e8e2e887beacb720b44158ddb1106378a6b8d52f17e249746ed965b1ae229bc53897a1ac7e4c326b8d52f17e249746ed8d712cb55e7e2e8931a9ae3109c6f3925d1bb629bc5388d71105a5d346f24d71834649746ed841f084e379c98e8dd71b9a36e43e48d7107e25d146e98979036a17a409d8d3f26c6371aba2c6050a665d1299bd33703355e7641493e0af3720f45aa5799881e1c9c3e48812af2f174427157958a3e1cda626cc4d081a103c62f4c4d989a106468156cf8c325b3aa4fd49f29455e4e0fc81f507295e464188d26ad8f19e4b63578f835e1f5c21683dcae3f041c05d49758d4a1bac180971e914b4a3c94588a50c9225d22d0c5a10b2a169c2cd944504ee131c36e578da24a43ac17f905091fb23f41114edf805a3b7abc5c6890e315e268f2912d060243ca95bc60b0e9e4adabc3cb8f105a2e02bc2c097246d5e0e71788371c614e6e0b8939aaf03498c37b83bb054d1f3e3e7871caeff214c232577d82de0732bbdcda906422e1abbccadb144a156c5694325864a276abbbce19193601dc717577598b234c42ad8d2eaee72e1c587855b17115dc6585807716ad320603b8b7098e319941b343fd87fa5dc464083f518e15dc61f983fb18e549be93780c0aedf03ec07a8ed6ab87189cae14a158346285c50a92389dd7) (ReplayFast.packedGroup 6 0x28845668ab70342033430581c720aa229c45786cb137a15b43f19510830b11fc393840f0f92004c01180210036058c2c2858d02ca059c5108a0f0f061f7483081851d751f7650e8603299254a455285d128b511fe7be847f02ce29a223fca690ef65e644db88ef2cda1decbcc89b5115a199c1de80210552196423f87dd146e2b3419d846b155220a49fc87192c1229123eec66b100e0ef433387dd0ef65e644dd8963081e1f242dd96eb0c0228cc4168ada946711c4239974529f626c454f8a330a5e174436b84da94d329b4a64840f0f9229cc416974514d15526820904706fa40ba15cd5db0571540687e90f90a1640b2a37c43b08c12a9600980230042006c50c8a290a6e51ba550c47115425404552546f905a26c29afc92b1457220c54b492b92565524515952f2b9d24ae5158a032a9224ac31195c500f124aeaa4946f144a2ad455687c703421874274892b038626d447b93e110922b7a495c47101ce2aea282c60d0ab211e42d8935f125624ec28287e10ad15526aa48ac6ad1b07744eb56158f921f1c57255cf8cfa281aadbc5cd0c52157c30981a3125a19f442494e0aa9351bca86c1e1144952c60f48b7ca8df28ac4c68a02a82705bca86540181d249229f1c4711576540456d4a2b94564cce0ec8a249457500433583bd0cce28ac3ef87dd2dd6184c9f14a2ba8020ef4333866b03b2504c51587dd2dd6184c99954138cfa4f8aa00ce3727c7079c563533383ce2b3296ec7d7230b188c30981a9280141c63e88ff2a0c3171c3c1945a952b22b454a4ff38c5206bca0049538e9e181c41b85b912a505662e481589c13198400d8e089c73212c9cc44698cc2006c3c1817b08460e742348e09867608ca6d9c47101cd36c63c1862902f6516a6bfc6f7258535e62f690709aef369c1fa8e029aeb35d471a8e8887ef0fdc7044d75aa9238e441b8e2c94bf3fcc3cd901494b3255c4694a558f061e2c42f4a51a48634da524c115096e01d2517c5032009086e16b9382801349740048da11676079410d49ed90a211aa4e1c03301811d5e2d8875728e521be79e84f182023bba1a5d5892ed100260048da11492086c2e0834b0846109c1f88079075613c44148dad14be29846f1893f2932367a278d42b1b5a0a2c6cf434b94be29846ba421baa5e2f82004d2891b5654bc0d1821b0696002423588290696002421384f10ef636b2004c33b06720022278c41f084e21bc6bf87c509e121be21387c71b5a13c630383f11362365c2978533291a366a240c481106220dc6d944819b6220b46d7447f90a21d9cafe95df08d65ce43dc944d06764614236d2e910dd0d2e2118078869306243b1428b9056378a144ca550a6e296210dc5bb0b5e4c745ee42199e12091483640098012297c278400986f224fc1178a470cb2004c5178213083e2944a9789ed004619acbb2934b14b600241f2928914c5002652b83a700420a8452889c308e211b48b68349069635dc836907d2142086c10c828b0512120423f80089aef0e9c33386592b6e5324390919489e354bc2788d75ae9a36aa278c41f084e58fc27887c50f8e35fa278c42709e235d44168dac9aeb36b44158da11493220c6d444f1834624fc98e841f084e0fc45238a4907ca2f5c6728d751afe35e40b383a70e1618343bd93590b6a26d44db89bb1bc622b447789631afa1fa41c388830e960d1c6bd837506e64f240a68ead1aee13c40124a49927e292406b8025029a06d277dc5af1361353e6a79061031a3bea6a7c189030e3d3a524c379127e08bc0d1841f148e49240ba935d037617a491993391d5a260433282c52eca117c879917b06fa466a523cd3d148e353c52497a09a9f3384a9783f1084e107c6a792dd074e2f3a6a7c19b1786353c0b3966d11de26dc9dc97a4a5bb109c6b3841f07e2338410b819b06f21dec97c89b711de0e0c1c48163123a0a8496e957524914b7610b90c10786435269cc27928260a0a498c1e717851606bd68d508a23066c2998511126224dc4ad89b92962160ca18880d0f9234e2288c4e90a6618140cd946f0a221c9c2c0858b290e34e293ac9b9126e2d922bdcd65220e15ea8dbc3a3074a2f42883c61112f115ee6b28c6b0cfa18ac2bd47fb8f961fea2bdc19b1ac601dc6ac43598ec20d620acc1590af5010e02191b698db184c67a4b2d8336220c6b18d5900ee21d692e8c6a8b9f54bc2e78d548e1316cc3a787088b9f173c6a88bcf26e2078c59745cf9aaa497463585cf10ea4dc40eb8b2c90eb173c315819b11064dc403b97a88b9f18ac0cd8bc9110601dc5e8419b8336173c3088875105218ec6aa45cf8b9e359c636882b1ac921d62e78d6718da20cc6a8882b10ea066c41493e10c262f3c597897903ae31aa43ac8290336184c31e942b27c212a463687911abe359456a910710e931b69998d62966313a44a697168b9f4ccc93a85cf2c2a35422e7c19b28d231ac2e78b2f2b9e075c5e745cfa666066c4149461285635646aa8d5f08f231b45e785cf25be17ac59886e10e860cec04893bb275e3dd2598c19b10525184a1592dd25be17ac2e78b312666468c883833b01224eec9d78280a5bb5ebc9b9819298db4ccc0cd882928c23554a158d5f1ab211e459897b919c21b84883806b2d192cc60cd9469266620a4b638c6d27c6173c5e892dd03ae51ac59852dda666))) (q (ReplayFast.packedGroup 6 0x574a0dfc1e7142d06160c281bf1449144e453806b13a50c564f389ca837f202c30981bf152e2b4c5a3880a837f056453f880b11ca07645014185862a05640df896114fa144c0c289fa8a270c540df896113ae078c28949618a2606fc56995b713b606140f18a028a272b4c515880a837f2b4c55a8513155a202c2e68db12b6e46149b893510f8614bc03c8a61037e2a8a405c315158d144e18a8ad302b22b7c28995b714f9144e5048ad2862b2b4c18a85131016282456f480b82b22a0c4058a77084e212ca5497369017504c2c5c1e713e1144e5228ad3062a2ab455a85131052201c31497472ba6278a289ca610a661814393880b0f8a160ca188ddb07e21054a4280c50a2637944ad8aa1279217442dd8db125ae27ba2c1c5330c0a160c2c5863112c2495218aca2503b60c52539c1db13f1202e30284e929de5d2c405895b0b0618c2538c1e913b529160ac8a7e946317442704a098efe52a46a049e393c620d441d8ae493c72a6c4168a9c8cdf078454c41858042006c074960e82b306140ac8ad288db1dd42dc87c9106257aa0acd52f08da531c23680c902b1177655f874f15c9176e55d874f15b511fe0f28a2088db11b43098979144911b651281590042006ca97846d084e3ecc23f8461067603a223fc15908da3a5c2d4842708fe52a4412447f830a196433086db02b211b42138e97077a008c3358f7d06ce10f42388013003620a423f80992906155429c85db23d245fc1df91ce8bb704ac548447f82b211b49fe85db084e0ef4011866b1efa0d9c3338021055211fa2edc6670cb21c6223fc1592c1211fa288d7911a6511fe9ce910a88db05647be847f030a196428883bd004619ac1b38ab52512215cb0a93a10ee215fc235846507e20024563846d0672176a23fd34b02b23df428883bd004619ac1b38021003619bca6480e90c325bac3e194c90afe3df455a8fb307e2002423f85dba07a177441885da88ff29b4567847f13ad17764f181e51411176e3ba89b10bb6180c2ee8b7c8cdf05647be81850c521e3c33386610e620ef4011866b06ce2ad433780210cb2215c3b8846b08ca2b141b9833b296a072c153871b273a154c132916f22e254041be8a708a2305640c283bd156a008400d85991d2e492490880c501d2144419d94c92bd914461f892890cce00841548f7d0026196438c960904260ae45238d43148a14445274159952e06140ac8a31152a289454b8a7303c603c475d8a0294e706140ac8a3114e52a560ee8a7393b657d45634a31952e28c45398ebb146529ce0f3903494632a542dc8a97107a056455a8b55208228c49e48aac946336cc5188a729b67256c48695b112ba22b441e860319be079c6d950418126594281ec53b13b540d60f489c69d77008400d816f28012a965528cde9b67279450393fd14111fae3a787ea954b0e5c7c145378ba6570a0acca97030a3aec29b8159159636cc55241598a6e11c40738a971d7605645638ab5030a2c9c2dc90352792079c4fb503592b62434ad881e7141207849fe89e4964f2b4c41e8ac68a6f2aec5518ebb152e056454a8e3f156a2c9c41e86030a6e18c44ad890d2b6240d49fe8adea06b2a5ca868b279d762b1a54ac18515a5056675d8185152e2ad40ac8aa315a62b1c56d8abb0a6e20f4a7f874f152a25720acc185156a11c45518ad3158e2b6c29b883d0c0e53dc4ae88ad164e1d2c0ac902f83ce280a75dca971d7640bc30996eb0f86061455a8aa315a62b7c1fc8775155a4db4530502f9d7618ac54b8185144a2b4c56f883300ee2ab275dcebb108a3e042cb94a924b13aee54b818524ba5de2704d333140535c64e381dd13c92a960f38a0494e7079c4fc4a6983ce281a51bc1e71411279e45389e6946707840f489c8946317149d04a0fab5e0dbcafd47eb8fd622b498349bd83ca2a3a495c42f065205ecb8e48a780ce019451845858ba24fa20c2c5852a5e06140f28a028fbb3df46b8458d8b5e48d22c2d35f158d11fe0788ab50cce0084330801b0012032c393873b01d208dcaa4418588fe06142c289e326be54bc4e38021003616344e4842701d23eca2c6c1db13ad161623f818515be212ca6495df0cce0ef401082a90cce1964390877f1096189ca97935f0cd6008c71c8465084a56ec9ce97bd0ba252ec2a7913923a20f0c8c0447f92562a5a0c2c92b030a2a5a234c433242106160c28a60862b54bc5014185900e54bc9af8ab50cce198420787270e76276c0c289fb08fe18a42c280c5062a05ec6d8846920c2174441489f913ea14dc6f243158e4e103c1de866b0046198400d836713de08dc3bd97991372235c18a828713d60ce42c690d3078643ba2c6c2e9228a0df48a743158cce0ef401082a9062a163488645858cce0ef401082a90cd6008c330801b29e20d9c4f782372a92161488690c50b1b0df488d4585850e0bfc17689eb0672433a23fc6610cce1cec1de8021055254bc55a801b13ca03bc066858520b240d414389eb067240f4174902f071641041e19054830b201c33086670e76008455a935f003611fc07781848b0b199c01082a90cc2006c11b843b20b243dc17f9132830b1c9c33383bd00420aa40c28189208e446c17f82ed21c238248a74185830a11fc2bc94c92be6103c3e480130046008400d858503b628a4416974514351616393840f0f92) (q (ReplayFast.packedGroup 6 0x20ac7174fdf85ea3f7a830c0f705f60cb255fc833157d416e1d891b717813f8617a8fe0a0b31b9c281870ea08f07dc2b0855f0dee4b92820c2471f2540f6178954ca06b08cc00a87388b3715742cd8591234a23fc01f84e2a05b147cb9a40358d3e19dc12e8034a01315842af93f49fe7099cab44fe184860df47efc6a50441234e3758f9d0d3e234c4ab87289f8b221cb8f4fc19f3a3ee6aaa88d09f3b0bbcaa34f95924222240614f938d425aca7c2c03f23493d1633d82411e6b1a843624f219e62562a770c0711dbf001405d4e3585ea4c02571c8b32e412ad65718ab51c6a38a251cc4b514713aee45981fc9bcb1bc439a4ddb831a29e22f3c5f70bce06da6d9c04901fa01c26d8c5f70bce06ea6c6c55d0919164e40c88588a8b16442c943d9890a0f642a24d7590ca02f2395c6a52a864f2c3954d698a16350eaa18d41918a223c0694c9f855e3ffa64ecc9d193e3f1415e8fd8993f0b4c15f9102993b3f7c88282bb22b52de61b782b892b31a7c0158259096e25625b3c6530caa1cca2a1c5431c752d1e2ae966895c71e445714ae5803600840724ae39aea2ad4418882b1c552b3e2d892aa959b3a3c55fc82f1d192ace559900b23da14048fb4ab789662d9a55acd75106a20cc4178e8695672acc8fe84ff20392ace27e8503201d2aa605780e4954f10c427b84369543005c00e80e4852f1ccc1c78296953f488c21843ed8dd60c04aa883ed05252a761e895d8953700a40858070953309ac4534a95a00242a416891de86432dfc1908da087b706bc1ed4a87a7be4efa500c74f14012a0e004933e95032a5c530832113b502ae18380aa94fb0ff46b44a7b885a5bb251cc02d2ddd253e4158a38807300e44a74a7980525582289c2390a25074e21381d294ef1e2cbb64a758cfe5cc2539c2c32db51636302858c92330b6c48c4a6d84aa1a12535c6f11a6d29a60318ede94cb20ac9c04a63807a53b252ec8511dc127de23a89f694b747cc06446fbabd203222f9c5f30df513ce05a84f28e0302d43804a5786420c6c6a84971af2625c2529c6fd2d2929162d992ba9473183494a4a37a7de57da515c55f29c128264158a3893f318249b549f7ac520322436d435046e017443649f18d5a09bcab449e78f021ab41c243618fb20d824efc449254d2566a4581fc92a7185c3ac494f8d0e4f940f548a780a6553a44bc897289e5d4244bc0310a0203e405f485b90b6225c913825d04b63c8244bc85b1e36431c12f90dc90b7216c44b8245048e3d5a44bc85b1e7609348a5485b8486092c1248f448f8714cc5bc47a1a96e30d23c7c1f7001a0084057923c8e775bdc15081ad03a118563409520832b1444697408d8ba602340ca45e18bc243f417d902c8bc30bd4179905a8bbb0b2c2ee82f505e63e722eecfc105f63e4a2d1cfb91fc20c347ca458ba19a459c186903a8aef04a4ac6812286ab222c4404289993e325c3a78c9c830b107c06f948481cf081c79a40c9851229149d1818501ce0324a978a450aee2ad41aa95c70e9e29ca1aad5c70cd61e4432c87710b7220dc2c58aa713f24f244af895924260d54535458bac624d3429981db13ed03260648ac68afb01dc5544289952e15f42bb80e7030a0a242ad8acc851315dc52280e7030a46143eb8289112e07742ad89de8afb06143c885772c1a2d540734577abde29121c3d5c1151d05662cb925881930324073ca2502b2039c1c3925d14f90e1ea9780e7144a18a40c2857713f6574c56683871efa3cbc53685990eee0eac9d08ab7036a04eca0f88291056511c56743878aee039c51286292ba62b340c2952f13f617043c88a8f1b1a0ec42c58a6d0eee059c2d1857d156e3e0c4ca88eb121a23dc567842d282e0d1c1c383fb14b915f631495d3159a11c430b857d1fe61d2c3eb87a1250e2b3a2d1c9fb14da1ddc54783b10f223634566813b283e057c55b458b909e28922bbca25035e4a6a144c83910662b92073ca2501ce05641448a7e8aeb15d41b785768513107c232841f0512168c31581850f22199c33088570e6a4f5a144c6292ba5039e5128159051229dc2c58159144a0a2453b88a7030a16e455a847102de068c073933f249229ec1f880c50c06177453c94fb0bc2257c541895927fa0804540900914c9177651290411d750a264538185156a279c2ee8289153a1dd430a8a9b0c0e4e842e28a851bb6294a30ac61520e10a262ee93a10b8a16644f3861708e2039c51b96eb0f8618a4ae988a7030a16e455a877514d2181c39d8289265e26c239dcddb12862a7a2eec9e70bba18a4ae98185156a1dd439d878f1536250c531478f914e2ad40c285b90e764f244ad890d0f1e1664997935a8e7719ac0c287910cb218a4ae987710c56279c42d88a7155e2a9c3a78a57156a199c33087270e764822408c727080620423c7c9e70f1e177654e8ab3114e2ad40c285b92792257c4ac86292ba617743d0884f14e91e3e4f388a7030a16e43148ab52ba61e3c5438a9b27921f144ad894f14a51e3e0c28775156a1e3c553894314b51e3e0c286292ba6213c31487910f1e05bc0f38a0713de27dc1d2895293cf18ac0c2879127fa278e7c285a910c24e424b0c9611a81229e0c2879102b220a441e88a714ee2b8c4e5d39112c316a47c248a7830a20c441b8159114e2a04b8a8a82914f20a4ba3480baa52) (ReplayFast.packedGroup 6 0x4f42971d2e306e554fe22b918caa7b100c2028c78a88f1a54b7e40e382de18a49ed80e3288e0092a86c21721ad54066f08d2d042e369aa7dc40307f235eaa7bc015046d06ae0919233010e524c9ae81aaa88f511c6de52e3a5c60dc2a77c5ab076e5d0a64ed511193a26d2a76c1f503e609e2a17d42f0ad923a6474883b105e3a12987c479194d0e7e3c490f28733125c298930e86af0e7c1cc83570505538e08d9484a9c30a940068212a9bf1e2c21795bea8271e2c2179412a98f1a9ca5392a0a9770abc8b05413904a504c41354a9a4b21c5493f4d4da06e3534881522b885a48aa3e9c7d3206d4df69c8842d0b524df2a4ac2171f79522eaca81fea8ef275c0f389c6a8eb2ab455593dea863197ca18545b9aae4ef2a24d3df01d5511e2fb81cca86b17443db54318cca1cd29cfc83b187d038e9ed80e3004929963938535273e2992a09c7cb10c1500611d90a2a7eb10ec23241578ba6024c2574085810a055a6cfce7b1cc61c9c6cf53ef8efe4fa6a7e95b2a7cb59342a953a18bd217e43ff435786ae524a49cc1a10f92104449c539d90965eea9c0c2871b6a44b28f8c09323e14dbe29680c8a6db02847af536b90520d7cb84535f8efe209a99ece791076388a999c8512dcd42de10a85c126dd321e3088c869f6342dc99990a505a63ec2999c2cf05a23ff285bd011216e0b348eb532f89e62a722bad28d0ae94c5eb698f5ca61352540dd4c5980ee31626f3c419019a379a983c011003217542e8809aa60319a432d871aa54b4c5c78452779ede42b412c91dca11f40148f182bf22593f8e88882ff20853ed601d81248bdb34bc2f68fb49a2334444168d089f6b343468488311a2117b641e88331a590f7e2f683de85833ed47f182c10586400a7f1cfe322bd3ed6855908f058e3ed2862d5752ace048a7c9c24705e61ff47c9508d80961a84a3b50858cee1e5447e50778b2a165c35c505fa2520bec8194fd38fa20f7a7c0c02d28e93be62f485ed016d2f165e283309d6b58fc1094eaf9e5a44a4750ce3521853a7e76d90011c6a3ef2157c2af225a0b1c7ea42af85620abc80248e1911e238274ec47308ea149406442ad855a3a7474f82af0592421274fd08d057a41da74ec2ad28920b3cb204de39bc63a747eb82c91fe13a7616982c72299378e8a38feb059646525fcd7971f0a136a567c609159d2fde5fc8bf69b6b2604b6988009a07340ca6f82c1058e3eda681d005215a0b0c8b04c9f9a0649dc63c840f1995327630e96a694df29bc75a8e9f05763aba537ca6f1d620b1c74e4a6f85620abc75042b3993a0acc53782b1193d29be1599127058e3f4a159c2c905960acc7e5478785e6430a2aec55d14dd0d8e3368787004a0d8c3a44d03a4ee322a677cefd0f75061e677818703123caa677cef9031a417a676c2a12dee02cc0e64c5d8de24a920e7d2db039d27e627489f8897f194c25f4c558b821182628c77f2f4505660ac8f809763596cabf4b93872a1acc0be41ad809e03ac07481ad267a536258cc3b72ad11706a978339066a2c8c19a8ce524ba0cd467785c1258e0ce45dd967f18b1170619c833519da184ca51833506722e4c681952f17622c644418d2f218a10ec232882910a606d40af8bbb03ae17041d58c5d1bc631525c9cd0306720cd4677884d266a220ca978d2f0dc22c64050967918a22e4c371806707563d5a681c33506722c8a67ec0771a5d33be19c833519db54bc5744b2b8cbe2caa672cd2703ca2eea671cb230a82346a0bec23104661e2c0be4c5f9b6a34c2626c77f1041312e626953e977f2efc6718ce5081633b25dfcbbf081e101c67e4bbf99de10546814bb1977e317a288cd2f0a22532cb834b1996322ec40eb8c4aa18b557c8628ce2a4b717e440d852ca48b0d743a441b7834624fc48e8161036d46de31c863d0b9a21626dac82b1a5d24e629285270e4a031449c8812991302549224c8387fe5b325aec60b0f8a20bc1d887750e9e4c247c14af395e62d7464181e503ae3262641caf303c62d7253ed2312671225e168889687fb0ff453e8c83080e104c6444c839b6a320a82dccf124b64c026a3d05b236e351a980c3ad07422fca972c61924514b5e98292bea5774edc3dc4b5d95e62d740f381d916192d765ae81db16150f6e21683daa557013c28f811d19f54a9e33f8033090933ee05780e899e333c45d9925b177933c667d8cf10756343267dc3a324b633ea6bacd7510f14a5633d82591e154a1e025823f00e149563758301052548d63299580a44f093418091eca44702a411f82b707d9484e72184791ce1482631386250e6d47ce3ad8748a3db00a4b52514fa29e36828f4ce731b41130645e81b4815b1a9c3788733103a206ca9e868d0982072c4519643015a17fca71950889831a3426085ab0db2171c47f518586de06d28bfc68f2ead45c62d588a380ae228a8b7c68f04e61b6a8a7cd89107a36a2739cd89107636aa2bfce730afe16bc2da8c36a297101c63c51459eda3dbc3f08f68a19f433c78e513383ca2d42007c00f01394436ac28728a20b0b7c87ec99f033523f602686a105e623f2867d0cf21d543de9e390f2a1c30bfc18390ee8fa74324186915c86f71f4c3ea85f50c4e05cc2ea92f71eb64edca22837aa1a73cf41269158a19f096483650c7a58e01e2862cced082e3122838ce331c62)))) (q (q (ReplayFast.packedGroup 6 0x8fc8794c19931a2d625fbce5302563a025acce532d163a02585cb0b1b06031c0668b5896172c2c64a80cb18e92d366108c2d18312b6670b80771c51173e2f595c8880b031c6d0439f8b9e54bc1cf8b4d0cfa173ca97839f169a101456c81d91b3d2b6671281d716aa38545b04405880a1844a15863b17ee2b648e68dc7195e4c3c66044058c2250ac31d8ad90809389660480771821367e0ee8c3116aa55ea618cafd00ee2bd25fbc611285618ec56c8e24973f551c7104b4d998a30d40ec8e268af72d542ec439f8b9e461c33e85cf230e0e7ca978b4d266a24b42e19645239a15eca358ad50e6e1b848f291dd1b3e35cc03b84791c8915ee5cf81d7266a24b42e196450c221f7c5fb8ac523365a442bd8db5031a44b47b7827127d242b25fbc6e101424774b888d7300ee2db25cfd335125a170cb2291cd17ee2e7c9c08ac50dc247746b98077186211e460e53818c221f7c9c0857a973f2f6c03b8be2969b4cd449685c32c8a473464386110fbe3b24766919b2d222e7c0c4818d20ce3dbc090937b014200545628271033a15ec5a690aca7d30adc8025187aa5e173c30c846b1b42510419c8db5225a37f41438d6099fb2a64879439f8b9e0e7c67e50f785d20bb417790f69dd71bdc6ad87fb87760aa21cfd6d70c22501434892cf266a220c3fd815923ba264c562839f1ae61b8c03b8d2f0496466a67ec5cf2a5e3bac3af92cf2cda308472a8cfd1b953bae9678ba5190a33f43af8cc699fb0eac8cd45cfaa5e173a517c5d527dd19061dc91cd0066140c7e091e28b9f28bc32085cf2cfe1e9638f961523c5173e99a892d1106165cb4a85cf23c61c7c3d295b31dd62b1434a8cfc9dd71c7c3d28ac52d2d345e2ab91d496bb1dfcb8793e8945f19045ae8d17145e3312712d1cd173f2e845d18479173d28bea30942b2c8a47346568e25145e478a712d46b125a165c30996c128c21c7c25e87a52b66477434a81bb0dc617f419b881f248e0b7a68bcd1716ba2d540ec957b1869345e5ae8e251c4d2d763208af316ba345c30996c12ee6078c5d34d1783b20774adb8e3715f92d76579942b16ba4cd4b22840496bb2d74a158613266a5914b6091cd00ee3baa5aecc0903ae2d5a320d1871a2e1904a158e252d3a24b42e68cd1197e33346678b5d174d5a765aa81d92af75184a15892d2c8a17348e68c1d184a11e46184e25a8c250acb228e15239a2d54abd4e1ba3c623fc8e64e15a8c250ac49696450b9a473470a8e1b08f23892202d57b2399100e30696ac87ef100c20283f71c65100e64d840319a1101620284111bd5190668b91872856184c97885cd2d3a5a7c64d8cd1199e33346468641197d5a7e03b8e2f03b230f267ed1dd01421b8c93b8cfcad2f35cc8ee4d17a30e345cb4ac46b28c24d5419c833b0e3e5a548f14d17a30e173c8f1969722c21c7ca158ac5266a220cb2287a5014247747b786e31ae65c4412f80771a2d5a5e38f8ac52cee170499a88830f4a028493b45cfa8564cd4b2291cd2d2e5a74a6684790b9e391ab4ecc23195a075c5b845cf8e16533423c85cead2f50ac56293352d2b220cb2286e1239a47745178d72a30f461cb4a94412bbe1c7ab4ad18723c65854b3fd5df288121c66ad8870acf3466c856976904aa2a647b7566d80ee3a02b0ad6151d053f0638f82ab29ca1a54896950901523f048f2566983b23312b0ad6151ac1461e21b8c9f238143fe89f918723d60e0487f565b8e163972332c6570cca1c6a3f5c7750f8a1faaabdd57b192559067f59095056e4442b14cfeb212a0b448ca56158e16394a83ac24520e9583e2118460ac1b1eac9dc5609882a4ee298acc3f0e16308a4a7c94f262a2802afdce310e163862af9ce1308f23862af5d0a920020adc89455e9936e23bc4c555e5881e10546db55db8e32575aaecc7c50f8e3832a9ec40f12854f66393853501964f62665d69f2a7a332a87bd1e521ee415aae9c21504f5573e06480df14b5571e375804b0d4a0c0411193cb0e51571641c8e82897327f425c8b6498e71e6488948d791ae23c21abc17b123a0d5a201c40307f231ca283c74b0a0d570e3bb8aa49b9b2114668481190221c9c6e64aa58c162a92ae0d77b1c5d53a6352974ea9373a74a4d52a78ed253a294ac6752add416e21e905a912f029c44b5245823e51c266fc60b19bd0a2e2d9828a91d323a4b4e4159908a05628f9c02b252929d628192a68fb31f64922477d8efa47ca539c02d14e917ce33d8a728bdf17bc2f955bf823e4b12248c653092154c63b2973a82674ab409954eda9da5ac2552c83915491c263058708a9f70934a98529788e24a5a27cc84b09f135163128d449aef53ec6bb4cdf9072337a325c2490c954ffe33d93fea89b5134197521f860e487aaddc5fb2bc956de57f855b15cd249649284e2a8bf142c395c30d0e553bde07b8ef68fdf36a472c8e690fde391293ac72724ea20429e8c35b268d16262c493d08f1b18943c6945ea6df14742d54de998860e8c6f4504388e611d49b7480da32e444418390428b13162440655af920e5a5aac6c7bb0f721e0436e558590762e22a88c05b0a4633ea4a1c72724ea54422c1c7270b06250aac0c7830f795586729883b1cb5557e15c819aaa9f01e46d082171a4d34666ca8dcb042e3462aa6c52701915526921871aaa8f11e48e653d18c3a) (q (ReplayFast.packedGroup 6 0xd4c5b842958bd22ed209ec4b1027902f6061927b2add010e021900501c218ac0ae91d52a16272c05e854323c62dc4241811b036a240401d90ad27ba473434395230962477413b868919b61684295415d8242155a05ec043200a06d405e91dd20d647340af9372817b0384280854316e2046c82b80a704ee539c8e680330cfe540c92480bd110a49b468d8cad09120784af9833913e20d2a09ec4ff0cf2548a021cf6f200a03843158043027a47740ae91d50aae047c07881b520ae012414a96af23990a564808f6f096a0a52480c1b52cee22361b795ca852b3dbc8028ec91d9a42b414a970110c70aac15b871f225a19069c58619274a17f4bc0415da00a010c09e91dd1ede29cc27f890102ba4732241c0a9014e1904896413d9ede00a4070862b0d1256f49e9912d21e602a4025813d23aa155c2a7811f01e2142482b82ff01a6223443292bd05560adc91a917f215904f634495bd225a3dbc070810b027a14f427f8b6b239a4a348568295056e345419b8d54827b3dbc085868927a643cc02595bd225a02a40f78029017a2214440926d10f604f48e6821d91fe05760ae93dc827b3dbc23784b30906218c242807100de04f4341829520ce0dbc8f340439ede4014070862b23c6273c078821d23aa153c08f8509036a415c0218a8d0a0647340af9644951b47740538f6f009200a407080bd110a2204936887b1116518c06891cd03b64a3493b8a78808703847b789cf023e415c315854f0a122a34281804323992a360538f6f009203c401480e1017a2214440887b1116034c06881e103b629e411c86e1151a0ce48cd8255049242b4acf90f2951b08e47648ecd18121754910957f262236ea10ed1e30a0208748ee8a73896e38ea10ec0e12a1614bc8f1821d14e60aac16882bf215a44b48bf96f724c659f2539c50101c2273c078802901862214932926d14e64734946868d215a4f4c3408c2d2a3108768f18501077a087471d84b31ab24734168928d215908768f1850101c2273c07880290556087406182d7110a42b4932926d0d025464539823f239a43cc34693d2939f18ac2ab91d5021614045b849cb8a0213fc8f193652399270e280850323aa132c8e647a5a3ca488c87942959ede42b493b823f0d124f4c879421da25a478c15580a905ca0a5494688d1239a221c28189c2828f062c0a340e181c213ec10e457b9b7e361c10b8d0886ab035c77c42298cf6522a10ec22901c2213c07087a5055608a40e089cf01e224fc4e594a3200a33042f486170a12037c69f964520ae579c8e680a721e62e7c2bd8033043a0d524e7d52f139e466c6cf8b4503c62fba4e7ce270f4a3df420f946d066a3064a4249018a0213fc70d4641aa3e415a2bdcdcb139e3712233c2db0c9d10163658ace845310142bd8cc5120245842338e5300ee2b64070900501e206a40dd93a50c2e3a04320924d229208a454649018af610142338cc501c2240421c8b4d01c21f5c8b084671ca601dc07887a5035206ec9d281b51c52185c87b8e81225a4ef48b090050c822a3c17391d5097a32ae28f9246969b03848b0846715b206a482b9161037604a409185e90c2e025403d93730a9e579c8e690f305e62e7a56cd6a11c4d119e8b080e10f4a401407881a9036a119c0dd93a50842107430b8cc1158a43148798d19151e19048ea90ad05ce152411d88ff1a46551c689457b880a03843d2900503523b247668339066e15ec08f811b037606d48ea8617151e385c65581d916aa308472a85d5244255fc68c90f2951f13fc28091cd2c9e478a2bdc0e1080a1e9419c81a9198a15ec1af8cc12a5e06ec2f486172c5e59148e68b4d03b2385c71084791c2115ee3d283391202331421c87d72a5e0ce421c83370af64ef4abb8a8e880b1014070492f96fe24bc7134901a38235dc56c835f199624047164ad9ad3655b456c8dd31c5935de63c8c9919960fec1af8c84880b1014a978af2880b510423587a5158a101482b8465083a3066aba8a8faa9e43ca202c465080a155c8ea810316fd101620e8da1010210123d2cec91d9a4e2c3d24405867e2a3c11785c1080a43cc10b8c848147174405144c183ee5bfc33384c0973f36546c784791b392a3e5a28b21045e4c423a2d05701ea40121cfc2ab068903861cf81a325360382100c6ff2dfd03861cf81a301c2080460c8e031c4d08061008cc081c30e7c60c81a3038203849d380df03a2169c0bd92af0a4e1d146bb4a8d9c2e2a345478e11293259145cf47458a92415c2d485a701e214247648ecd24b64ebc40f90f30a2e01342ff8b470c3259143d291cd0556401401980a706ab02ec1aa80d081c3306470a8e271ca62dfc6bb832122c20d0c07091d50a7e390c92694190e89038660c8e271c2a35dc19091610686155c070924d0e8b30d46e38e8081c3306470a8d7702f6155c76493b52736174c070947128321e341a1929f0e8a38a68a48d869aef10cc8e08d77192a57946c34e159832389c6fe8da107ea47042178e0380f2466c6cfc3a507463a044c68c349b071f2c30c8d448e8b4ed4bc481f72dfe199c45e8744983330640d193a52bbe1e92660ce651d0a1cdc8f287271b41306660c91d516fe043c8024c19a7322d6460c85570fba2b0c5638dfd1d0a30d46d092f9136e23bc996959d08d617043d24c959c0637842038da6985b) (ReplayFast.packedGroup 6 0x51c879919b06d6419c448864b22f50e4e00291cd200a010c01c869b008a254c1dc81f31ede11c425480e10c563b24766839323aa13248ee867508de415c92291e5033a44b4a7d8487a1e60164242c15f24e5067616b80af033911be00291cd0772401401481ef25790e4e00291cd200a010c01c83b91ede00a4085821d8a02030c0f7c885112a051e2b2815f2336051c83340399ede00a425490ad05a200e48b0810904a218540dec8b9110e21f47704039a15a0b447b7802909520384315803923aa13248ee927723e622e444392bd20ae4914a8d91e4807342b416886811ede00a40858501017a030c8f2888524ca59e4785400580864014002821d0ada458401c91e3037a010c00284a9043a15b480291610072478c1c984d723ba19e4297803308de038431594e5225a07bc05484850c0a1bbc82b811d28e2479417786eb0d3e3e7446988cf12de49b44b395450d82121c3bc825d0e9a191a377c0a900661f04442888111824a2c8208f9d21e6229c8f24393a2c240148ea81bd09fe044401983930186190c33c888123ba4a2cb958a8d225900e625489c30cfe29d41658a73123e0e4c24280f712fa47540549057007244b22b6c21d000a15b48f186ed8d2a190616e93828adb08740028271008612a480289c30ada475426b91dd0c820aac15f9383225a1a6492f90f323361ee4125975f1a39190653a891f12fa19fc070862b090a4a5405391e5248a415a2b6c56d05560afc9c19589225a19548ee92c320ae04f6053813c8adb29d448f897d0cfe1214ab780a9014e4794896905705ae56b210ec005200a00cc02184a901c218ac8568687043a4584681839323aa135c8ee85f304a622e445d888712aa1f04aa2905723ca0474a3843938066044427f93eb018508768028043000a08748f190ad1d923b341c982b70ada44b209ec0f902790e4e8028043000a08748f18483215a1a1c01984a901c218ac7648ecd090a13fc8ea84d709aa47742b6912d0c8247941c990570e8a3ee424943938726095c8cd43938dd63b2476681eb11624a3c9458975052643cc182826b253e55d48e08393076d19069228a9920ae43cc12088a5116207aa2b6c2d90c823402242c03324de121210ed0ad006612a44e18a7505a2247c490897d1112030c06080a9014e44b482b8039021e475201cc4d72556477494a91e4800b010c25490051ede00e48b08109043a29cc8f18005037b5394a5d4005a00a010c254803922c23dbc0848a7323c608740198a8f037a477412f86790ada22143e080bb20ae00140548071225a21fc16d95ad12aa55148f2456d84be25bc43d954500e236cc8f2804b20ae52fc87941bda00a010c01c916109523dbc10e8a8f0a5e042453991e30d2a07cc01980e11d923b1c7658ecd29ca3f048968619015202ec442888124da4a2c5468f9d0c861bb437791e5090a121c35386050b5e53fc4ad895d129a1b2c0cf81bd027615b43a587ff0bf24c14920854913b52a3e2548f6f021229cc8f1803308ee475426f84ff01862214440926d251612143218a8d29ca44b2546c0a92a260a4c87982ed0d5a09a494f905694e700cc16585031f2a29d210ed00522c2042401990ad1a0609440f5970111720014aaa40398072240401c8f6f200a00cc02184a923c619fc2818a75123e24844b98889043a0aac15f912d24be43cc53991dd049a3cd2539c68f139709cc75a4863808206d210ec107018500e67b790050066010c2548ec91d9a42b4343803923c6120c10e91d510c61e9624187a523ba47cc7e288b88f4b120c070862b0d1256f489687a5017622149329521128b09548cd47a581e203cc2a990570a3e239c3d2421d821613fca914039a15a3dbc019850314ea0b4401c892124ee08fc44490f3257a239c82b4043a00a010c8b0821d128a47349469373007e539c8568d032c66477401885f31172221c3e089cb20ae475408e939293e3029c820804d1a81273e08e809c928b25148028033043a010c8b080e10c56273ca72912d055e27c48ea855701e23f04446c88d036927c605480330222272c09e888123ba4a2c1a98f9d23c9273e802803322c2038431590ad1a06273c45c88870f82415c4e5950523a9272e08889cb0185273e0f585f3047208ec8ee90f30d123dc24a2c94523aa40148f185030cfe010c8b082cb00660874070862b0aae03c408e80c320ae2214444926510e641648f289cf06a64774a8a90f3114f099c45343538d4e0d4a4e7d00522c2478c16592b32159251680291e30a0619fc0219161059600cc10e8111017a030c8f2888524da29d425891dd0d4e3564173835384ea4c4a10ec353239a08747b7804322c20d4c8e6928d215a09446819005005204247648ecd23c60b9c30a88b9110e02ec05280a9225a591430b819c86a7401402191611ede0d4c4a291e323aa00a408480e10c56153c28489cf29ca44b415780a901762204945888b1f3a479428f905700920bb406949cf88ee40147b7802922c204248568d0304a21a1c78588b9110e21f43e080bb20ae00140548071225a5c4437b8ef123ba57bcbc54945a3aa00a408480e10c560b2c33f850301862214440888910f6222c439905923ca153c284851f20ae012405380d12336096c0ed8a7886a70d4c02189448913001454d435380863dbc070862b1a2e458480281090697))) (q (ReplayFast.packedGroup 6 0x190487782f320a9228e002843f01e21c3c134928d0a1e115c34781f311461b3c54b945b099e22dc47448b5ad9e2d32451c005087e03c43878269251a143c22b868f0d761b6470c8e130d5221ac29781b50276228ca35942b1c3e22d471148a3ae124964442450f9e9e3fac6f191972c0e43540148e350a1e030a373c0af114510fe235843e89d75cccac58233083a017c6ad852c887f25bc3878005139e13ac0648b3709521a3c0f986e7077229d421f46e78dce2c740848feb16af115c12d8d0a966f1c3c946896f000a2c749468b8d000913ae4e7896f0e1e00142848b37264a13aa5a6c8e926564ef2275c68f03e613ac23883b9087f10fca9888e8966f142494684eb89d62c7658e8edb1ed23d3c7b184570a062d5a58ecb8508ae581c58e831d166d13ae278973309d62d324e7c96f0e1e00143708327139e29d61dc84c91341273e539811315190c9e1938805a3165c22373cedb1ed23dac4e78f6314ea1b9c281867f10092e36278973302262d325c2cb1b16ae096cb034b4d9db63da478e8f4f1ec6090c22b85031a092a6e76d8f690a063d8a547cedb0222009a546cb7116be115cb034a739db63da47a78f6308ae140c70c44eb821240047ff84eb1f7925be235896e928b0b8c159819a90d722440028a670c2618dc4d085cb10d6081c0cd8de3128a115c3cb8e2e94cf221422b95611fd64654280919092df1c3c44880050e1e081c0cd8de3139e115c5af95fb12dd277e0848a72939f26b476d49c38b2a14b24becb852f0e2e324b7c1091ffd1de63bc8c4292cf07cc1b7968524e6516400a82a6928b400c16591e088931124a9f4921a7c2247e99a80a091a71c3477e87bf0b2a1ae2467cda91b4220dc6d548a79d3a229cb7188e9277a1dfc2fa86d3013a02842ea8dbc914f1b8426c863f064f5c1c3d283271109225e6988d0b107234ba44ac46b08b657ec71791d70f364652448cd79065e0dbc91f4885af06389a43fc45b2ca921ee12f824521d512062408da72ad636923e1cb7f170e20c45c547c1ab365be4a9b8e908f4b2e245bf8837170d0cae7968f6b1e3a0ba419588df11b623043c9d28b12e91de6a3e8c368e9b1d347b3825b23251d3612f825d1e9d13c608984f08e8b20b46994721a0be0bbc17690548e1f150c00246efa2b2095c8a346e98dd23c2412f90a48dd3094c1288f6684330864128823b1e39046608c91d08d8322f404c46818c5e389a324cb3b0a823682323c2f52a71190617a82fb2055185634f86a521d50fae22b83ea8be7439c78e84cb2a5e4e4a2f7d389013515b635a82368a870b14173819a89d71b9c01c44cfa60a299a244c0fd0659121e0f591c6876b413481b9055209607ac1da89de890b09848cd448385ae0cfa237c1210a3e56fcbca8343084e06b2233c1152a75034e02480ff01a50ede10286ad04da07d434486f7028a34dcaab958b06c31c341b0435386a6513ca8c439385a240121a9c03124d10d2e13b9564855f09bcb994293809e273a10ec4d706a507be90683b8837b13249464147ab2201c20a1c4d702b903861a580c18a82150a021c7c316e100e671a93cb29d100be0c68074800b401402184a9000a4734017869300723e1426594e723aa477406081ef225a02a432091610222051ca5d814323ca038419688df11b625bc94582930c861924362414784ba466a070c2ed05d2415c87982672a59030600291cd0072539c8ee8043005e3e1430b803f0d2611c425490051d923b3485680c10556340c15b8993225a479437b951f0e42415c07090f3061a4ffa070c1f700a6051491c87d11eb9030600291cd0072539c8ee867b200a00c402184cb23aa00bc7c28617007e1a4c23884a901c23b3406091610222094c2f9951b117222ec8f2888712aa1bc43e080bb1e8a1b1482b80a5015243cc34e804f0bde44b40fa873924723dda060c67b200a00c424180c1110a4994785824121e607d40298f4c818302ec2a080c0807300148e6802f0d26010c01c83b9028e45840f782af037907be37b82db09d61c820decf6f200a051c8b08109000a473401c83b9005200bc0f780bb014a02a4233912c828f00148e68039077201148028f6f005200bc34982dd04262b041328146807340147b78029000a47340178043095242b401c91611a06042412881bd215a54ac802421b8052221c43e8489017500e685690051ede00a434984a9043600e408591d50f4a132433d91dc843742b415b95bd225902f69c796f08073401424190ad005202ec442926510f647cc8ee803920ae239c94390f2807342b480289452de100be00291cd08e2010c254900523c600e426784cb007e539c4e191d523ba19d405e81f30d360ee44a9802f22c204445b8807d090900be34d821b270644b4155815f01521ba4833870f005e49f205ed1dd23c6475480290ad05a2087487980bd05ce356205ecec91d9a02f482b811b04d64a7caba968f02e60eda10ec2411e8a5224ba840bd85a200c433a80f9112e02f41208cfd23c900e68f18005239a11c402184a9200a3dbc014803903e6011434d83b912a60e4c8b08109059611bc82b821d23aa13248ee825f0cea4234243421d9ede40140218005239a478c01c839322c20b2c08483b9005208721c9c043000a473480280390772171434d80451ede00a41c982ab042609943c9814782be) (q (ReplayFast.packedGroup 6 0x1b0ca4495189a33346486744c1815e2544027803b2d1e48ac2604da7a0a63e5c16890209b2b427c8dd82d11fed363e1178231002a565a665cc2d19960b448ef830d20a5361e40f96c92da5330666090ec9a333464120824d1e1135de77e87be9aaf19ec12c959523e534d66958d35106a343a6a0cf2d1ed60c1c7774d1d86023c7268cd0a51ece08fc8754d17a38a3d8c12690e699fb345c67e90ef05fa44a268bd11f237a0c0487248258892189cb3a88250b2e55fa689d0eb20da095c86a4cfd86160c148614cd789fe471a665d0a9061a4082660cfbd05a241b2616d001061a3e5a072c7012dee02bc072805700b6149479780ea98130b94aaf4bb5a3a2428c1688ffa8b0f3ef407c902a8a03161c28084fd1ff122263178da081cb33ec07285250b4e3cba2e1c5c321de430c183902a8b87170c870830120a9170e894830d206515d68e9830d209d150e2e18574804f11ac00280271112150c8ad8c0929a23f645da8c19aac23862604d5f911d12ed62818a7522a92e7e11f8f3c959b1f842818e5e951f3f64539c0f5206d25be37e92472c4a0aa24a2c6a7071d24be00a800d013d1d762818fbc87a71d741e947fb89e64cbc3fd487f85324d72267c117151d009e00284cf004d1e1e7048a96899f22442a1425388d65c220bbc1770476091c8524177a0da094c8754091812e2bca013cacd0f0e38dc3c38acd004e001443f846b128a150c0488ad91ce61dfc442831d1c6205dc70c85431ce624bc40d81290c4e54d4a96835f03523704b098217077243b487484fd21cd05de56c831d1c32181429786fd02ee17442a493a90f7d05de70c84cf251a384c711960708f2097412d91c70fc205da497c6fd0efe374c41082a90bd645f243fc005004e2b343c3809108d624bc7398885063e2a32048ce3708d6251453985430efe25bc04882750f7e16645cf924910fd2e7e04895351b7221fa4b7ca7312de150a539c46b14e52e360ed8afa94e729cc4a24b85a2460ba48744a7394e6150a546cb7f2b0a2d7a539cb850efe1efc3dc83850ba2171cb8789af151a045c539803d0136005439c8db915e52e1636b8275251a155c546811714e51e1e0138005128a1e1c5abc46b0e1d2d361af9534966f0aac99c4acd804e001456688b7163b11ac4744acd928a1e1c3e04a578d1e4a82191d48f14ae0c8c67346d18da206d255fcb0115fe20b457c4a53953a294a53ac5790771299e29e91c2941f18a491d49dfa6ba49224e7c0af039603ba4b7c123040e56b24b3c0150549089e53b8226923f03ac9c895348f0f188c309892d0b22528c0dd85fd14a50bb6176903305d240aa176c2ed0f0d045e08b81091ff5225613d86b32df91d1e8369021214a421485543d587aa1d1c1b3488991120012013c005004e22dcafc8894916b2a5c56f8835158d228e45188a7905a079461f48a3988207947424897807a566244ac46b0a1d22166858d27107634c20deca9715b620ec5634027804e00140de8884911311ac439488588d645648a3879b08b238ba439d70929a21c3e442859d8b3a3a0441d8e8c837b21cc9f0802722b61c3c23591471fb206f472c8c2307623862439c02722b600143878fd9112206f43eace591ca620dc72d464193360e6a0dec5030a0245540de91568c6f2e2c2facb89105a2dfa2cec83d2b8911262ce85f5103d10fe3eb87d51aae525c1158430886b2d7c5c5882f17110c961928a96818720c466b4027800a1c3c0618027007a10fc43993e10c2618dc49693710b2e166404f8a63036a528c0dd804f127e0da42fe839b103e11ac21a84488c6f21cc9f0843f123d17beab88daa887f07cc2f7846b087e51ac30980c9261117be01e88730bde22dc78086368bdf006c0648e9d0a8e17ba31bc87308d6179c3098267007a25140f9820d040e0cbc0cd86371bc6545c22b8a8d141e38647178967017252ca224c64108923622439c46b087f3c0421f86d1116910fe4428a6708ae5584a8b9606804f030c002870f004e11ac21f47459a621d14693443f912210fc45b8872887f224421f874d0f7234c4693836f105a4cac9de8d3290e71d3444b486ba77a1b4499547b7805201c23b2d00105ea3ef2013c46b000a009c78088b70a1d1b461b787b8804f3c040028027128a179c368892d0c26165c09194a30402207a368c005087f116c442432f8b2a165c35c93fa804f10fc061870f000a009c368832f0eca0ee492b46d1a66a174445a88e927621dfc31fc0370f6d009e21f80c3000a1c3c0138f01128a22dc47493bd0bf21f5c3ea96ff2c99179e8388abf159a20e4748443f800a030c3878891040e22540cd4027a51a14e42a891cf23863fec8e88027096a277a193c0af1815030e38780c308d60014193843f2bf209d434781b506de179c26c937125c223a22f3d58d0b9a143e47484c98b9e4ef221fc275000a597437093712e12462c5334327aa5209d401e800503e60c9cafc843f09ae229a21fd52904ea00f434786dd013a028435480510baa5b74a22836f0bcd0c9eb2e86e1064e136431f40c388d6132421f80f10e1e00140da815f077229cc5ab8feb1bc63d3c8cb91952c0e463c01480c30cfe22244399058899f171c30b8574899311ac45186d10dae1c3c134843f01e21a3c00281f310d64dc42a484c90192143c26784571109228e23588a28c83) (ReplayFast.packedGroup 6 0xf4e00288e909920b46359957707a608ca14bc8732dc20ce41688f850f81073e0e98027052e146c1a1848305a206d4abb836906de10940e74483800a0a5c44881d30a3629d42418cd72e1e461479087b88a370a5c44880050f8221cc0e982d10d6655dc119805d036a1e2c212955285a3189c22485cf17610a5e0e98005004e30241a182d1052e1d4c4c295f70d6640d2275d2f709990a5e16881d3000a3c043a28483052e3844ab486b509a7279c266c7bf0ba2028214bc0051812009c19f86ad052e06d4013834308ca009cab180152b161ab41a184eb083a154c1548cd70caa00dc90e84cd1e610b4601381d3000a30241a182d129a2131c784933b0df2146c2698556898f2a64afb956687a700541af873885a33ddc00241d3804e0b441e981d3098e0ce419d81b500820dbc109850f8d1e1ee2263c1d305a2009c263850e8aeb18dc05c84828a1f074c1e982d10aea143c0da836f27e61ee42e885f38d1e4a8a2bac1d30992143e01383d3000a0b440e98891067e170453a86370906335cb879607036a0dbc3dc87bb1e62050c9d9807911460e9c61a44839cba394c4168e5a86070afc76d41d387a60b44002802703a60ce419d926b11225c1c23287c1084a1f54a9780792c0e0e9c7a641d387a60b44002802703a60cd4139819b11221e943ea80b91ffe3ff4a5c870b1d19074e00282d111221f042878a572e0e0f4c3ea88cf036a009c2418dc1004e335c3ae85570aa6491426a8db103a60c0c40e84251dc1143e1e982d1000a009c2878239066a09c40cd88910f821e9446788072cc615d405c87d48aeb40047de8c2d1db6571cb7b8fca8a1f0f4c00282d111221f04afb80790f4a5c1c01387d5067e233c16b85c319fa085c21390ed1f7a4b54b218503020e17cc87443d385a20014013887307a6131e13986d087a700147808885098e23a41e9887305a2009c60c8a7519ae04840da875d06de1a3c6eb92a2898f0b440138341040e0d0a260cc192e1e335a1e9c00510e60b44448850e85a30b440028c090982009c2ba8f0107a60ce419d8701230656b43a98737071e1d14251962f0d4e34640ae852687a70b440028c090982009c2ba8f010dfa07dc26383350336460ca0495ad0ea65d1c0108da716ce17bc31b8efd018e0f4c65644c785a2001460484c1004e15d478086fd067e27043a98d5b2a6a1ce4765833f0d4e1cd476484c72e59270637e80050e661d143538d128a034b34a5142d1800a302426080270aea3c0460c89c111d2140444283370336460c53b8cc11ba60f2403c82d106fa58a2168d1791fce0b4484949c18aea009c0028c0909820d0c37e8f01037a23a43bf83d3183118feb87863f18190f4e0028c0903ee0f4c13f87bf0b8e5c3c2e8937319ad0f4e9db86d707a6155c4e08cd68d8345f439c4575804e0014439857528463c04b8387d50a03344c56b814329ce140477744c78286131c2934575800a21cc60484c103363e148c195ad19821f0446784211b2a369a260c4c1099200147ce8ccb284630247808745004e07dc2ba80af06723b2c56b81b502863a743604575800a3e7466594231e021d1401383390c6e17bc6168ecb15ae050c2ba4ccb9f3a001460484c11e02009c0cd8cc11f8217bc6658fb902360cec56b87449f831dfc6c34fb9867e0394b7b80af0aae5d1c4a886d704fd3e7600284c11e02143a7cac1e5188113060028c09004e21cc7ca942306723c043e087a52e0e233cafb8079042e3ef419c8ecb15ae06d40a184c10aeb043c2ba4f95800a21cc604819b19823e143e088cf2cc65bdc6654f85ada218646da4f779e021f027b8cafb1ec7077c5d34f4d987e30d441b8c3c9e8b06040f294409a5b077c66644d38d6608cc02e95771a5a009c54c80051e8a1094baa851109a638427a2c6b316ce317c36d8e10976357dc5d846f98d6654b4abb8233084a1e2c02f88210bf21be47e34f359c221702797ce110e893c263e097072bee562c7084d2d8c3234b2324c6491b2d3bbebad91909a5b534440086f90e65317e62f97051a593b863d1931a9d9b1ac42934ecb9a261702764cad70b81380e87491230602474a56ec385272609fa549cac3152620d456e4ad795ae5edc86a4ad795ae08fcbae909495af3c2411e8f4e90772b5c561883b152533ee02c8cfa99f34e1c67c4d1d9e5a34747b54d139a26380c8c9823d21491236246848b0016194c1194ec79eca3b6c07c8eee8aeb15d48744e1b8f3650926dfcec7238a12dc7b145018a02471c2808dbe86070c0c70d4ec7896212cc7b34e739fc643526cac3091b2938b68288241204138a67d582411ff934d67cb902b20a236cc81046758cea19ec8534d11a39e428c12c8f64905f34d4688883b105e34b2181c30320560bf4819430386120c0c8614e1ba096439417f911e9c2b41f483682ff2041380e7018d129c2338448528f0904c24252708ce1104aa095c7b34e11a32609647a74e09a3b2449418390509c07092c12090949b9703d40838eee985b30b47de4dc7a0023f2c1838f969b8b08c411786530016084a68bd75f28492a6e8008fbd06023f2a3aecd1715361d748764dc182be0ee266bc50123a2335c7ff4dbf89fe3ffa54dcd17153609348eb85031ff936f68549021061e427a360c04f00761b026ddc985045e08c414d96c90ca6530a6d9c6a10cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c1954743807222242ce88070d520ba41408dd28d534324881915d1e7a21ccae3459d8072222435482e90b3907b617481ed0ec90ba643982e88d534324439859d8502065201cc88908d60cbc4448039099e1aa42ce80f103e6009c3878dd30f961d0c7ba887b0a92032422d8e2d1542066a354c02704720cca2cec4cf007203c444480272192440c8ae8a351e7a3f64054859d04720fb4aa882ab118a21f43ae84a92d52197435492591a6d16768c588ce807300e4444846a86570bb43248ae51c5a066a01cc4cf100e00e411c88890b3a1be454981091e5a3d3c1588457065521ee92c85a50b2e1f2c0f784dc899f222412940399112009c19780390667462c75c40398f86133c3e184f10aa61424086803885d321ec78e41ed86660cac46f88c119fa43bc89491d905d207b267ed51d1d412a86324833111be230474f82b11d5d00e68008fbd1f963b6c3758038899f133c79e8fd90216455a549d0011f7a3f2cae38eda8b3b167486442eba19245748ac86a5221a0baa324ca3515360ac432447659fb21d947de4a5182263b6a480c62f186922261978901004d20f634a8eb4865f0cbc8824649a1860bd4894459da2064574ae38f3c865f1674013832f06760cdca998cfd0c92194441e870e8ca31f2caf79289154d192654988e8865f16740138d83066a1c7c197859d1b060cd40cd86492bee598cb8a865124b22a842d4878506ce3e9c44480791f02155cbc28b09050e430c1be911091130cd40cd88891f9e155cbc28b3b1e8a2f82197c59d1b060cd432484490c4e009c82185c31b96233c9de832f0bd617f45284dcb8336009c6d0862f051a3f3a6c1c649004e0d04a998a9b1b96360c5ae870e9b070d04a998a9b1b961924224859d0aa6155c9df8cfd0b861be40838d1d012e360c579483da77a5ce4379871a8c93009c2ce8e03066a066caf58649107a5ce46d8962d0e3e1c743338f7719fa3e042a985570c4a1b5c13f87b9009e023c3fc923924853e06add93a49eef2cec6cb8da11b5a02e44048ff7001255ca41ed5a115361f043e181071a3a4e94944804f29a5192601385c32b425ce40cd883d0c923f3a701c3412a6623a4b848cfd1536372c2ab924d08734a2421c4dcb804e3a74701810f1b953c26b9b86510e1d17e6b5c8b7e851b4f9441e85e90bf20a32770c75b289920f638e86f527c9040e0818ee08df32d7c5c3883d16fd0cbe3bf827f2e721efc983832e8b3b4414784859d0df20ce40cd8ceb0b86047c7b3cfcf0c5e349a37cc59d1e121be2798d0a51ffa0adc8924f21a982427a784d1051e121674790833903362b5c09088891f9d3c862e1811b15ad3c267848d12914f18dc4538f949e132b5c0a18eef0c5e368454d810f16fd3b860878f969d9b30f44188c409d8f013c6edc2ed2a6528d68649103060245723dbd157280243a20bbc177219253548ac459d8b3a0b7c51a42198f6e08648644a35a1fa16760138ddb06860cf4a99811f0236380c67e8e9d0c5e16744428d33146a38b638b94a88b3b009c68c86891c4e2b0c71688e90b3a12f4a2d4e2da9522a4eaf793a5034610da366d7091526120c29f86191c861b34714c70d26ed376e2e195329baf38b48154dd39a16349c41e8d2e9a67342c69388351a65372e6e587171519372e5468b7f13b252a4b5c4d958d1e3536151958a852f0a5c6c347218e4235326add5a1032a1f0c18f8d4c8e9b1d348ac914704c23cf2377d5a1032a1f0c18f86ef21111ba637490891e7a09648ac4cd79e7a40dc8a3915522b21e6c7c04ccb84d2135c01e92f2969b2d349e340ff81fe3b1a151c6ad2ac6017c1514cc18d5a558cac5801500be0174b65828f281623a2168c2d1071d19d6187867492cf194c32a89670465252e01e8053112e252c04e4c2d84ca4e0c3299568981354943df4b9f84c234ba52cc0630e71279e3c58788935f4bdc4f3823690df18bc68847fd94b2487a07dc0fb10dd1d963b287fd1db638d480044f1935e3cf207dc4f101f640da54ac62f239d29de45288b094eb0c349c24a57aa862314507c87d1bb5270608a91d093531a9c65540ff81fe3fec079904e81ff042c07f8f968d03413c17f912288b31164340405180a226a2176c2ed2f6926be0838fd88bdb5c1c92c85ec91474d3c8514873a1a6091c1228f668fab015450747b784322e7c844475d80961eda39ccdcb1f2e03ec76d46f98b820cfa368c24923291b067148fbc8ceb20246d645758c5e043ca5c8e808a371c0439b838f2b5a3b32260c1151db5120e72e8e19106a394a1e9d0e92322092c8e742a380ba0a3a0e9c68f06723ad20e7d4a30d81009e002802703a6073c1328c0905460f4c780833b066e130447443d383a6009c0e7826d000a099460482a30f2209ac11c83d31e020cd40cd8fb1090613061138fc08907302424196b71529120e33a869f0d8625b445985751ffe3eac90d8eda87a7074c01381cf04da00141328c0905461ee478088e90efe1efc2e885c7135e1302151c873066a3e143e0822714ee361cb3182978d6a53dc15041cf83a6001401381cf052e0a8c1e983392b3e1b421e9c027000a074c0e7829705462244474877f0b9e4ef441086b32aee15c40da836f24950a8e44888730f820ce4bdd8dc4852f073c0e98005004e302414b8f0107a60ce46c78465083a0a8c150865d2dbd) (q (ReplayFast.packedGroup 6 0x66c918961f0e92128413f96412e2a009c4c9815d0d22025c68b474988d60cd4013876500711a0634090e88627009c23583390e3e11ac0f594cb07e2009c01c86f1067229f496792312e2a1edc3a4819b06760c5c39296411f9e18bc6d0831302361dbc9f68d132f1a1e6c697476f804e00e43b7846a86272b5c0928cff19ee315c062828706251ede2358339004e1c7c2358121023e009c01c81eb0e920ce40cd833b0de229f4b208ad70ede4fb46978ceb0f365e323b7c3390ecb5ce44c9474986720cec41e474784f609e435396aa87d70fac7ec47438c4e206c52946eb8efe50d2360c32507a634d417990eb1f7a04f487445c383ee48f49ab887f086507ae2e181eb08d5198e6d68da1106a3622088d0eb20a2449453b811089231c3467741eb8072009c37887330cc619845958b67092207ac2e1833525761d9c38d45c391d2009c01c8c5d25ea12422bac8e9116a38a22a2c8b5276d1246b84849108d513263f8854489235c240f5802700721bc419a84c885d73fec0838f6484a7043c2ba8ffc83d7009c01c86f104a612442e18c5d03d6013c32487810e6507ae013803904a607ac62e82e905d5170e2e1849103d6094c3c88039004e31740bb8745220a56b4a9a82ab0e6e5e5452e85230d8217445fc46c19a36349468a88ff08f20f4a2e1c253007223a497a8c5d004d124612984910b860baa355d4c51a4d170e24881eb04a6009c0bb82e90d2a00f410982db05da4bd42f74345a60a1d2490c42eba5ea1d120f5c253004e00e4378849103d6547cbca83450236170c17583391a323d9c0cd45c39a660cf416e8d18868b00e401386f103d61ccc357873709465e54248825306860cfc1758385068a144668c85c0868b0284b4785d1007e136a0f5c02700721bc40f58511004e00e43788253092207ac1758ecb067d0bae34a82dd25ea1c6a0f5c49104a600e401388e905d607ac69988e90de2346409087370e66128c2e1852683d734cc1a285f905ba07aa248c02718ba00e2129c0270072094cb8486f10922144619c84c9a46a1cca248d70927da0cfc16e8eca83d7375c07a86c0822342940f591c4820b0414088849088e71aac7ec42b1a24a0ac47fe43d39ff2439c8508db323890c961928fd885870dbc948411788e611d4aa64105820a3e5a01cc3d308d600e401394e5022e009c01c81f7058602bc3278ef10fae4ef4288870e8587045c1e9802700721bac16184c90e1d0b0e11c90430dee07dc92c8e2d24fe066ca0582c28dd70f4c01380390dee1bac442978b02ed1bae1e98117277e20140bb8dd28587537434882c30f2a0b02279c6f703ee49fcb648ef0892340dc07c915687a7045c01380390dee0b641e98a7d1a010f4e01380390dee045c16c84490c4e587c3eb8fc1282a1864387411787a611ac08b802700721bdc0fb970911d222d424844f1abde3bc2161d4dd0ce61a4416084f3058643248ae9037009a29d2161c2c30e8d04167ec81051ff50f4e01c802705b21bdc1e987c12e721c6a1e9c039004e0b641e94491ae7212420f6c4f103da2942366c01528211aae0bb90c9211236cc8ac4519821a29ca279cfd91f7a42147cb44cf8a3213ca248c8d30f71045e01c802729ca045a0a0c4d1007e1b746c695030921045e08b814087d74224192903722aa00c40f5944f2db1044608880f7209d086620e933882830504013868900721bdc0fb970911d20fac10c86d70d9e133c2a7811d0dd5133e36788e9004e1a2474e84838e1a4b5a10cc3eb028223a401384cf29ce00e416c86891a665c9410c848309ae153c08e86dd0d5614b42e1c5fb2749167622d921489071edc27f848287d7050401384cf29ce00e416c82ab0d121bdc3e78e9d0bf216743db90a322ae474c87491c303d60bd445983eb2321167624188e90a821b32267c027007223a41e9c6f7065f4e94af794bc84333f647de823b1f5505060a08117822e11aa0a0c117043209e46994117804e00e437b82d902810216042832f22ae045c7b2432f8216044479e41ed821a13c2042cfd9022e3b6a01cc32f004e00e4376846b0b3900e601c8085004e0cbc2ce81ed08d502162678743010a0ba41408744810b1d0c267859d004e0cbc34a82dd0eca0cec3a282130bde010404285c3023e353c48083d28ecb0cbc3a184cf00721ee42f7836f1a3a2a6c6a7810703262afa3a1c59d08d6009c197869505ba272a375d043260a1c3477e87ff0f7617a44e146a98d722f62324c03d18111676013832f099e1a5401c88e90efe56ca174c87305d24322267d5cd00710c968aa84ff22ad0bae16e869504261d9c020941c83db0b7434a862708924efc9de85eb0bfa552201cc88908d60c94267880703da0cbc01c803d1112009c34a81f31bb61c3c2ce811d0f9649640cd82131d3a13dc2d2927f0c9208e404a920d0dea0baca83845b1c3e386470990cb1c450c96444846b099e201c0f6832f007200f444480270d2a07cc3878ec70f9613dc2ce819b0426192411c82eb064a1dba175d0c9220645748a386eb05d601e48af837d06d6450a2cec70f03e614467168333964e2a5a195cffd1ff652e42a08e8083db00e4197802704ea0ccc2674039911200e42ce88070d520ba419580f10e8610f455081ec865700e44448281111216743a18039100e1aa4174832f03e6009c2888ceb2e0e) (ReplayFast.packedGroup 6 0x1c343dc4039810a05dc041809700722214013833d05ba344a0bbc1eb012e00e4387877f01062214013817705d22464324804f05da47a2042c039010a009a01cc027012e020c01c827d04a620146898dd284fb0b7419e4209822e1cd497f870d04f900e60f587cb0106025c01380390de2082412988051ba605dc1748695007a084c90682db07720c4ca38804f2d1e02742e997b109b508260f587cb0106025c013832b070a20146e9817705d21a5401e8213241a0b6c1dc914f041218bc56c83251ca50e1601c8027070a1164ad689930d2a441222cc32b004e00e40f5809701060e1422c877f0f220aac250804f0c9205dc239845b1a151286195812c88b34b643bf86270de21a243538cdb09421cd42e8906301be04b48f892fb08625ef43ed438582520cae0418097004e094c4028dd302ee0ba434a803d023a084c16d831385da453a129c75f03d5020e04b80830e1e009c01c81118de25ce438c40ad840e1c6a042c0390de25e2a041c083012e07ac01c8027010a0444056834105ba1c5c922827f06261be412991cf23221e6c944920e86271dfc99487b918a20e14983875b15ba3e940098a8685d71be40a1c2eb021e1302056c0830222046c0564111810a020c11c8097004e050c1a082ab05b20b7408892f5229e1be4739978d0d0238543cd85871b660cac72c4111804e020c04b814306820b7416c82ab010a07ac3e582390c4e00e42ab85530a2e0c4c2658c510222453c7398db10f3618642ff81a3241d0c4e01c80270106025c0a183410aa607ac397808501ba00462ab87170efe18fc60686eb1e3e11c43ac875b002248620a1c083012e009c01c86f1066e066c0a183130dda0cbc1b2cfcf08b25902189c143024909f69d094028287020c09080ad810a223413f408583d61f2c04b8039004e1a9c6f281430a3e02b404296a90c321ffc91281bb0346069c0d2803713ee590cb0c971915e5021601380ad00721a9c6f281430a4607ac3e586190ffe06ec0d385f7010902b60418027015a00e20a1c083004e00e43538de504ee1a2404b80ad0286025c0f5802700721bc407f81170df206cc4ec8e28836717a43fc85270b2a4b820a1c5570dae037639c86f8815b0cdc25040858c4e1dfc96c87b322e1020e0f587cb0472025c313802700721bc406e8083111a441404286a70e5e1abc91a891f10420aac08286f916e22cec3c886190d82166c3fd4085911a44140fb803903d6020c06e81432a6a56b405780851b7202b44a8827c810b025c0f580270df20f4c042878527222542056c027208e00e4ad687172a6a1bc439a85212a2207dc3ef81eb0efe4b640d983c9015a1d0c26c87f90689050e01380390de21cd4446910503ee07ac04180dd012e045c08283650df1020e06e81eb0f96025c31380270072050c88281f70aa651c42ab872f0a2e06cc37c80fb0f9e023c04183130ffe1a4480489931dd617fc1e9866b03610c4e37c87f90a323f64a5995c0836707dc96c86d70dd61fe480487428287009c01c8695132607cc06e809703d6009c01c86f105b6154ca3885570e5e0bb48a78a610dae1c3437540dd8072037401381430e8d03760d980970286453c01380390de2037439a86a70d62273416d82090502025426f84e30b8a0ee2140d50b1c86394c2988e6484132e148ab40dd8072009c0f587cb012e050c8a7872f0502148406c80dd0d2a07cc313899304120f4c2b0866b004a18640d285fe8503539417641b3804e00e437881b30e6a1a9c1898039004e1bc40d987350d4e025c0a1914f29ca0bb408e828087d74aa443c41b3812e050c8a781eb0f96009c01c86f10e5e145c28f82ed03ee06cc4108785065e0f4e19992188367009c04b914f05da00e4378832f012e0ccc01381eb0072025c8a782ed03ee1f2c31392190ac21864529414381e207ac11c802700721bc43c892d9028606cc88285110e6a1a9c13e807b012a0f4ca9a80af085a03ba1e9c69d246a4d9415583eb07a634d448b90eb1f7a41ac8744511836644140fb814303d64b643e587df0c4e009c01c86f10e5e1dac28880d90a4254d4ad696c5079e1c5c3be855d150e23fc26c4511822e0d9638693a10a4e165497341b3828607ac0138039036604a437887350d4e4b643e58627025a01ec99487b90b221fe4b088ef5039203ba0d9c0270286025c0f580390de21cbc0d9836381b2037c06e876b0e5e1a540f992d90efe1f2c3ef86f113264a3410484d90e1a2a1c1a2890706c60d9421844d9955a4f8c5518ac708f2299a0d9c1f3022e049c38682750f71050e01380390de2050c0d987350d4e0c4eb00827c8367050c0f580390e5e145c88281eb007209ec01392d9208e18643a1414383d6009c01c86f102861cd43538c510a9d050e013869503e607ac01c86f10e5e147ca7282ed14c2120a04bc31308d600e40138143067e0b7404b93ed1d95025e013846b0626050c19f809703d600e437881b305ba1c64517978b1346028428841b3804e0c4c04b8b5d03d5050e04b802708d6040e19a871e812f0c4c23581eb004e00e437897152996207404b833f05ba3b2c2e08ec90e2e1a9c0d98cdb09b2050c77787bb13ee18bc3fc8e2913aa58640814097804e00e4235831303d60cd4446819b2462587c3a484a1012e3f3c129862f16fd025e23581eb111a009c01c8313066a))) (q (ReplayFast.packedGroup 6 0x4600880970072037439c86f90f864b3c3c440dd8022025c06e8039024e099413683350e7205dc008809700722cec3e19715259e48c492c8297101a38249d98e1a82ef066c18b8011012e00e410a80270e4a1bc435992090e665c5496794cb0f9648c49d78a7d268a0fc440e96411b623cc4bac805f0e721e6c2d58b3b284a2e045a885ad0b9248dc0c9862d050e2df45b6813b062212d446c856a824f004404b80fb08d61be2008c0970072009c0db8011068608c40fa92d9064a1e243e586f10d661cd41c582332e721df400d8a86802306dc04b803903ea009c0d98011022e03fc2fc93bf0de21acc39a820902ee049a008c1b70366025c01c81f5004e00441a087170e2a3034b8784711aed00460db8097007207d401380fb0bf24efc37886b30e6a00447708227220a1a544ed8a868367025c01c81f5004e1ab434486d705621bc462e87350aae06cc08b8e2883d707d437886b31bca4f7c39941b7812e00e401381b725ea07d435686892ac6562c36e800b0036017c9f396bb0ba20a3c62e8715051a58da0dbc0970072009c0f5846b066a09940cd82e9022e03fc67c81b71e623f3cb86975885d3155c6288a5b05d20a320f5d73903ea1ab413682690dae118c88286f7147e155c08b82ed03d50d1639c87a4810707d4b9c80831dfa134a195c09701f62a32168c04316fd0ac6821803904de09b401386890d5a025c0fa945b046303ec2fc41778e1a4e820a2c1f50d5a1a2436986dc824f05dc29340978562025c01c8027024e0514118833d2a660c9416c82dd05461c3c44293bd208607d44068f5b2e72095c9e98e088463112431383392bee2ec419282310bd617f43299548828b049c1589043012e00e401381452e1223a46999739067a54cc16c82dd0e2a20341478e0904ae0a8e15190a8851f07d435682058dba17442484145824e0ac404b8039004e0ce40cd828f040a0654ad082d1028a5d246c742d19c12203413082571a8230b4af582a3a0420c1c83e428f824e0ce41589043012e00e40139739036e0b4415185ef0e8a1c6c406865d040608cc6a0800b00be017412a826104263a9c754828f214906de0fa86f7076e193c38080b3036d0a8e01c8097024e0ce419580272e72066c16894f11b620d1415192f706e248d4ab443719c221aaa1a2cea92b463ac2195d59f25e90b460938339012e00e401392350461049e1588097007211aca998721024e0c94168870e864b279c92c42d18072189c2248cc1104a28fc0138235208607d47e093bf277a0c4c6288dbb110a0dec1168e1120f20dc2093c46b012e23a4b8482b101e200e401392f52e72410c0fa86ad0dba174424887150dee4bec09342358dee0b6c34a94e0824f44140cd821324d6002c01e82350e9a049a158c039004e025c15882d1004e00e419e82dd15321bc419288852f163842192c02700720cf416e86b30466006c37887332aee1e2c9048a9903ea1f2c38b9219104215842b882a305da38446e942d18d661bc4399957706724b3c38f42b18072025c0138253220a1a5437895090d6655dc1ac955684a71acc16841b7ae721ee477e871b0ff213243df4097812e0cec0db953320860cdc0cd803904d609b41328239004e0ac46a096411e62371c3cd825309521b244b9887d2de240cc15b902084a7009c01c809704da0cec19b81b720860ac491a871f03ea094c349848f243a23fc982800b1e3e08dc27b9708856348d438f81f50dee0514152808326d653da129c097066e009c91a871f067606dc0cd803904d609b413281f504a65c243288f0884a7410c04193870dea13bc12982811f9d06de01c8097066e1acc01386f10e661c7c4c987cb2581049e66b87210562049c0db879b08ae2f1433c86c90d8612d434f8f6a824f049c7fc41119ff242848e2811122a906de8cb8feb2a3a4442093d1c92a3a4482088c03128f1025e09381112086025c01c81f5004e11ac387877f277a5ce418985eb087e1ab43df8599036d0c4eb9c945a824f025c0889043007207d401393bf0f96496471684f70d6a049c0f7d14f046e1c8400a864e824f009c01c8097022249640fa90431c5a165c3e593af2cc65c549dd89810e42368463d81db17c1044604b8039004e049c0f781110e1d07be35986f108c6109438c978b288d049e01386f100721acc04b846b0e6a1f2c31381f503de0ccc18982270e2e0b6c1e9927f0ac2208419287f914a63bac28b835f024e014c9a24313862600e2192c6f10d661cd49d08d532c5e0e2cb5488948627021488242f7abe6388a0f7c09700721acc01386f103ea4b64b9c81ef044e28fc176801b004208dc1af82a883df009cb9c86f100721acc04b87350ed61f7c0f7866b08e22984ae8947527c611e455141ef804e5ce437880390d6607d42414097963a009c01c8a5b05d211ac04b923503dd025e013803914b60ba423586630e420b6c15586f72e1208e40fa83131b7a025c32f9665012a4d9417b83b4812f07d404b8082862707d437b8717147e0bb4115843885ef0bdc8ae867522a50bde17d82f723790bb677e870d06890ba60fa86f10d662d9c595867083df23a4b8481ef220a5ce4938427d9462153a0f7c1f520863b8434a826904ce19c498281270dea07bc129d257270e57fa0f5cee10e1a4aea0bbc5950b4a53f204bc26f0245021613381228107) (q (ReplayFast.packedGroup 6 0x50e9ca8ba6824f333c03b8e5a8223269422741058c1a3942081c5b30e9e182ca1740fb92ca33c206ece251739036630992110b3218e2058c0b100ca01a460e40b196da01ac57e40ad98622b9a048c60b0e9e16cc4d340838b661faa01cc87d08cd00160088004804f25fc1114011807200440418091023609ac1a180390022020c048811b04d655a435b95671532009c04b8423035a14942fd897a812f03ac60580b10a49009e01c80110106024408d826b01fe131c013819500b2559c05695690dda239c2a9855709aa025c3c640ad82f605ccb218098812f3af475382571d6d024604b80910e1e23a43bf80272e7256ca048c097012200e4008808311ce01640fa80dd2a5a4a7c1a183250cc21adc08f80ad1a665e5c688886f0502390c06c814f2c8a36fa06ec0970122004401380832a3e00e406e80fb2e121f2c27b94bf02060d940cd4103866e0baa07dc03901ba08ac041809701220044013951f11ce01640fa87b9135e5ce43ad87f10ff2040c9df85750e2a03ea081c6f10e6607ac194878681bb00e4041809701220044013951f11ce01649e382370d6a4964b8487bf01ba03ee0cd8341023e0d9206ed709066e17e4b878142812f025c04880390022020c47380dd2a5a55d4afb8f2e81bb025c0418103004d025e0488011010600e447380972a5a0c9406e8e110329037601c80830022239c97a40978122004401380832a3e00e4473833b066a066c06e92cf012e03ec3e196411e6257ac3cd8e811d1e202479084231a5903ee9678097066a0ceca8f88e7249a5ce49c385570e3a3f3c37a85250a7103760418335007200440138059246a08da048c0390106009c34a82dd04ca3ad2041c0390022009c0418091253e080c329866108d6037407d952d020903ee01c80830022009c048846b01f6037694f86b500b2558ca9686490e1e02b61929708812300e4008808300b211acab18091015a1ba444240ad80720044041952d00b2558c94f86b508d602b43a6886b0bd902b601c80110122020c02c956308d61d3441740918072020c008952d064a0164ab1846b01061d346994083807200440138091015a099c235870f2e12020c8828ef1024e0c9a041c1f5010604746bf8b4d1d3a38b2056c0ad0122004401c8027220a3bc406e8110824f2d3491541118e1e1f045a6966281bb004401380ad220a3bc401c8d7f0122016438b81112e124dac5a680dd09e504460088039004e02b48828ef100b2503469c40dd8cc208da056c09116ae024401c801100b211acb8487cb015a496427b856c815b02442358039004e1a5400881f50de21acc9e3833306b219c2048c0390022009c0568267022211ac06e88e901221dfc9de96c90402441206ec039015a09bc013811101ba0044133846b277e22d4b9c8059135e07d488286f71dfa1efc2e8937b036904460138039015a5ce413787b904ce08e400881f501e2020c08e8095010e1bdc6bf846b0b3a0aac54b8e131c4e3bf454a87bf0b8e4f34711811108fa11ec25888a322ad0416474871b09e60b7a07dc4f1220902b6056846b03da16745af40ad804e0044056821f01f60d7c778910481f70044056821f007208ac141846b004e07d488288e90dee3bc42a288b506c102b6235802701f6041409397390cba02b2093c027007200440fa8127037a0c4a093d4bf0259041601c8011004e4efc37886b3297e0d8c39a40fb807209a43dc846b0ece23a204bc6f10795020e1339104802300e404b801101f609ac1a18011007203ec1358083012e131c07f87c081f7020c0088097007203ecab495670d661adc08281271b162ad439084492d96536429b972c824f00e400880fb2ad21ad402995632ace025c27541058072004407d95690d66559c04180972bee03fc2408c5f12fa0c7c54740ffaad21ad40299563135e133207dc08316ae009c01c80970022020c048826f00a626bc23588e923d21dfc9de8c510e425b2437986cd05510246133826f0de21acc44a873306be0244387842508c5024644a92f7249a1b341549104810700e4008809104d62a64192904300a6558c10180270dda025c19f82d901060654ad082a31c12095c4064091807200440298097004e03ec04895692ac61acc1928d5b046a1bba048c0fb007207d40138091208611acb8487cb1c5a496427b86b503dd0246008803904ce09bc07d8097004e1bc435988950e6624ac1378267112a1bc43598733259e1be408280910aad03ee01c801100a6025c01380fb2ad2080cab18661010503ee0088039004e025c06e93bf01f6410cb9c826703ea441408286f70aae3bf42c240fb812e11ac2fc40dd80a609bc4d787b904ce07d437886b3112a1c3492680130135004604b8011068a037407f904301f6004404b8039004e0d0c19f82d905ba049c9de81451e69049e2f7863714b2350207fc011012e0d1407d80390d6608cc00d9577004e1bc404b81f5024e37941a180ff0e65049e07d80390d6608cc00d9577004e1bc400881f50e6a1ccc19580ffae7228da07dc0fb01ba004401381030e1d03ee01c80dd04da4e1c013973901f6410c008809703ea049c1898c51277a5cdc32e925b0e36155419a80ff1519049e06e8011004e040c47440fb802203ec04b834481f7009c37880dd0022025cb9c871b066a1ce454640dd81f6004404b846b1519) (ReplayFast.packedGroup 6 0x46a41268f5488db101ca97943908da101c316846d080e1ddc1d584ad03ae4d4c65e44ada6a62df2236c407081b54bc31f4407aa5e15fc203846d1cfa103425686ed2a5e15fc203846d1cfa1034256944b2a5e15fc203846d1cfa103425681e50e1a13cc69744ad97e6281457e8c45095a3094307854117c6134ca438c008aab54bca1244f390ae2b12236c40709e611b421e86d288db1814a97855515de2fd44f78beb0c1e15045ea846d17cd1556a978555140e183c5f284d30df11556a97843d0b6513ce27981e50aaa17b2279d52f1732101ca9785b110ae11ac23285c1087617241d48574880f13aca94952f087a10342138e9708c216642cf83352afe13cc20381e508c217045a489dd167a183c28886ea880f11842e081a303a258fca3f8bf3140a1e845f182170c1e52ac37584070aa643d22e2c1e5171113ce2ce81e50e411036a9794252a5e103427981e50aab17145be83ab25a113cea978f7089c7138c279453790e20aa2279d6fd0db25aa42794377adfa1b542aa41718e9e282203fc07f02e109e636b86cf0f6a1ebc3d6851706ee0dcca6d85630cd621b413c86cd26f614dc3ea476586ee04dc1b940ff81fe3a54abf4511874e144224fc5d1093d1d6e3ad8af8881f3254205840f1add1d6e5a2858716711d461d983a917dd10262048c8b081235ec2098db68e9b51945c34529992a14a42058d7a8e934124818823d204d1d1e42d8d2e8c0b18143018e508e8704ac6564069984630bc60d80690d7e5eaa39acb2315f62dc425c8b6b00ee1e5403597aa8e4304ac5b840c795d2075c06346f995fe311c6218c031872309c3ba88310b721be2386cb3d0b0e2e3a37cc7c90c0a1d42377c90907dd031e5f78bdf02d245d406388f2870b181c2dd83848ddb07945a446eb9bfe44cc60046e9a8a23942369c12b16e2079472946c98256396a360c12b1be1171e2e385ed0c59171e57f85c718711abe0f28b0e8d5b075c61e44b996e22dac35f806b09711a4e0ed8c3c8d1351446174681906e3d343d2867583ae333a206d45503be17b457f43899bc23254a80838888131024642840d1add1026204914a8cc71f947c54529882a3252251c5270a52128c1c7431f863e3682328cecd186908ee11d865121a241d211dc6511e2608ec79346519e964344848464980f22bec59d8b890b0e2e2a18fc31f16fd18fe61b8ba500ee3082316d6671991183e20f8133036917be0ed8cce8bdb076ca2945c995fe171e0ef8baa8b8b076cb3745b3906e16722bac82d0b6617145d4857517c5171641681df172e4e8c2ba841505162e8a2d9caed0aea2b9a2d8cbad03be2c022cec12b1845166e3ba87c510561d3c6038f828b0f567420a9421277115d60b495e9253115860108015001a00742b04571960e01dc5a1456d95ca296a2b0d2ad10cd15764d68f3c8aab0b7c173829b0e31151635f8dec8a7314e4668400f802e003a2a1c76708f657f41bb976113d914e64188ccc8a4b14946674537807a00ec1bb4525905a3342061d703106e030a291c52f09b514862a7812c8a33224c2b983728a2f07e49744511880e5432282c36f2b7113ce32a95d689e33b9c7fa8261202d13ae0fc865b03e619b43b8837289c7197c25fc4bf29b5127e3c0849e887f10fc61144d98c565c9c3bc44d3882a101c60244cd885a07aa264c843277e4bac3dc44c79fea1e6480f44c1aebe466a0f5c96103d65e3a1b0d6fb06c10a5e14b8c3c89731824ba943458a620d12250c2411b6509a61348d94893703dc4f84491822e5272192c531064906f61d581bc846f0eb411b409190560242081c82b0205120e307854283a70cec0e9432385560c8a240c029257911f602b89ce88f7214497a447384ce225a231c24d211911660658a6488af09348f64247848e23f2227c7d9276e1ef2224c99f28660b1221fc533185510e619c833b148d00460089160832f20a4008417382de054c1bd88ab0326065cb1d817287a708cc1ca43cb97f61d3c60043c7882a58321bdc16f08d105ce0b983c6836749240d98fb286e30dc40f3837a86e30dc460943c7923a573c95c43b78f8a20b4b2f8090876b16bc707439b874e45ca1afc1a106bd0e5e0ed8c9a870b063c786863086f707945b1437183d22bfa1b2cc3903c62e0a1b1c7770756507a1b0d18319da16a46c3435988120684063835909350d7e206849a86b324f4b79434588f216c424b84b8864b11e4304832486573bdc7734325892e2662189c4e90a621412176c82b1cb50bae3c1817307350ba60eb8ccc85633334667882b19a10a8e3a7860b1f060e5ca484297987e20ac620428f9cd620ac73641058c160412146d63b2a821902137c26f188505de0bb8b70832b065461f414f829e30f2141c70b1959027e029809e8033068c00c801b275500660d193ab0d9a002c00c804f13bd09be5d58077184d08de0c08965074e370a118cd0d16aa313a113c7c92a79087e9ae92108227044cbb78d6a8227044c080810d1d9d082603587568407080c08681131db9080e7ed81071e7d07b60f6810d02263b62100d77116c107be3e483c683db3cec0838fd683d756b4a4241bd8eee4c7a0dbc0651ea106ce0bd84328287050c61e41ad83b233420cacba70ab630f20bbcb8700ee2c3a0a2c177028a2e9a0bbc1d903ba2bea0a7c1d9199905160ec81e3161d)))) (q (q (ReplayFast.packedGroup 6 0x2c4032842319890196065806910a211ac33e80b11b4254bc19a810901fe05245868ba5190a01941d38217093d02c603480b10293032c4288465083e4ccc23583350ece57f42a1847b0a2e141438b871529b6197c3358204816303fc256406981fe032c22c84f30c3201a40a482150c465a447d68c8710a618ec19a85c10b22165c2cc84c3014202c47c492890dc508569448cc6829318648be961b2dd22b2c6638ac913be3df4a3d9715267e2a0c6ee8e5502923a241f8877b27b252ac7334069819618642798459063e188cb488fad190e586c42996050c760cd42e085910b2e166426180a12c8a01a410a83b30fba09e218fc43d063d13ce2799289019513ce07f8ccd0c56134e21e8742892b4a24587445981964a2407f8b0e880f57bc06540ff8196070407f84070cfa2144235846508b257bc21d96c303be510222cc0cb038203fc203885108ca11ac33e95ef08765b0c5c68b7e880f032c203845903be3a04b0d86ac88b32e1c203c40708b254bc03b81d718451166640840783be18ac203440da6064e920dec1bd16fd03fe0e080cb259e211c2358109066a1e24206862b190e586c308867d02b218eca02918b2b7e028416e874909e203d405680ff0ae22d22206c0cb0ebe070420381df03ae1032203c43d06ef1c845c340c181820dda126d61915ca5122065c40701963df4667824d0196101c5c492c703ae30fa203c0cb049a0f744418f7d080e20a4158874d27c2075c14b4407849a032c7be83dd0c26220c9638495174e134c66884f3066a170466683b318f632b422c8cb72c56101a279c0cb1efa093444183dd2c7e12542698cd108c20fc4666861326b626d436584f32c5632b46528a010ace32fa279cc7b195a116465b44d381963df45878495892a075c1268883170e18ac6404495849a032c96388830c563df40a144078dc2028413c43dd884a5afa1c4c1a907b90dde721853f1ca50cae9b39358863f04ac72942e998821d8c617424d81963df40bcd52f01d751047b881db0d5d032e03c80cb0c2625e40bc824d0cea03aa126c0cb1106188c0758179049a20a4b9f892d266a042456289210b22165c2cc84c3074e09e60328f5703ae1b8a126c0cb01d605e444182e901d605e41d581b5027651440eb815f197d08560c09335049a04220bcc0eb0196220c10a81790196220c315952f0285098eb189472842b220ca9796e5109a4cd40848ac51242591437081b780d230f20bcc82927c20a5a0bbc74f148903ae06588830c5603aca978afb02f21d340bb4179909a4cd40848b3b080e2daa07fc32b16d503ae27d80cb819601e2073c4bd06ed032e0758e8301d6032c073821503020e2431485792c7e13cc269852902f200240db80ff0b82042413c8d2681ff1dec30f810502ce060411c83a7063e161c4c5821700ca20a40cb87e50fc623b447888f51ce2394c36588c90ab216d42b482630b1e11dc90986bb092a174429180fe836f03ac5bf41798302484462a846502f208e41d38829013206dc3ad44d3ae8e20a426944f381d6032c7424279840e09e4b7e865d097a575a07fc5d101fe436c86f8f1b0aa61314b9c87192a125a3c277449fa1c6559c7af446d82ce5daa1c4c0eb198a03aca1b8215869203ae07583890b8903ae1c480cb01ce08544c6857901d62f945038c471d26181461984150c1e1dec2d78e07133a396a10ac389042a333a1c4c2150196039c2bc846d095a26341c481e508da20b407380cb042a12b42bc898d0712134c2dd963f0ef6181c5be8b4f08164be4a4389b50d961924070852f2a52315408485c119c6081c13c92e326ea5bf42b1849e89a7107c3078c550b0e29821c4c7c50ef620b430387a109a60e2420594870b5e30ba269ca030c1d12b6357952f174d11b623681e501962e2a236c0e708da26340658c4088db08540658b152a5e56921c4c77b17ae2fec2698efa842b077c0dec1db037903aea978afe8197039c42593992a5e0854a1c80e7042a1d4c42593992a5e0e2463c8ba5019611b465140cb9442287c63c8b0d10961dfc2e8858509f25ecc62b80eb196a0e9c10b80cb20510e261a481d706921d4c42593992a5e2ce41c48b6908db0424203c239074e01ac10b80a11e362614abb95751dd90e2659c89d513ae212c3bf85d10b0a13e4bd98b2101d62ddc1d38217019a40a21a4d52f1869093611c83a700ca4db210ac0e7042a0794073884b27320934587432b82122b141d3806b26d909360ed8215909654bc9cc8f70837b54bc57d41098b8211aa07ec9ab065603f40848f9e81cf592407387c101ce20a49cc85552a5e5104073952f0d01039ea978407049a039c7448ddd1d0e30dc6d1858709e634a2073c24d080e54bc23684ad01ce36dc6ef8dd51bc22fbc20783490515039e256857f186a0eac0b3852901ce3a2c6d28e012682506c4db86bb11de262c0de90b71a55039e1d5852901ce1f14145935b25fa36744db86bb0b0e23bc69185c1037a081cae940e78a52059c1d594291cea51447c1813b132a23ac0de8389042a0cd410380e704f512b642b9746849b101ca94952f049a2b2c6ee8c370aaa109c74b860f08c216642cf8dff1b460cd42e0957f0a21093620384eb2a5254bc23684271d2e58fc7d9846128fe16642cf85a702f20cd42e0957f01322b1ca5585532c6e1b84140875121b6) (q (ReplayFast.packedGroup 6 0xc7c2d7856503363554597840b1ab2108e9e48d5c88175ba40ab4407863e077c635961d179d04fe2118079063e16bc301819b0ef604fc6a5840b290e14cc6ac413f863e16bc301819b027e18c44ad890d25f2352a09fc335063e180c2ac861b033614bc6aa8d4b1aba4be424e89b5027e101c635413f8f921dec09f44239a9601e42118b2e827f05a40d0813f1271108e18f86030b5e1dec0cd840b290e15040f2842288b354bc5e34423aa5e2f22203c43929190fbe582831e866b0cd409d819b063e4d8c6ac4335866a358c18f85af0c06066c6ac853d08f21634318874b12be249c1f78c6b080e2f3c2ea9318880f076c18f43ef863e180c0cd85af1ab214f4318895b121a1f74a3d8d650673582469e4335863e18ac21e819b0256356218fcd61063e2cb46a8431f863e0caea979616863f21d46b0429dac7e24fc0bd88ab264d09e63b384c883df10440f79340842b181cb2b4205927e52620ded6491abd061ea668e5082ef05dc7c882d3204905de16782cd1f3505267d18fc904ae3f42084c2d322d103fe0588fce8197061c77f82bd1a9d031e8fe82d323a901968c196d30a29015602a8065067227b402a80cb018e019419c843d08d620a45fb40cb80ca214caef40c780ca032c0328339018e583c0a4810901fe3332084c06500aa0ce44f640ff8c5610f4a9781db01dd031e07f8055018e201c08440c782920154032833902ee031c235928910a233520bbc14900aa54bc06381db00ca0ce44f68c4482930194065806506720524b07862b087a54bc0bb81db0e8505de3c8862b01dd052606380ff00aa04260328339251251ba063c055018e019207fd5ef00a903be2ce8c3c819720a4aef40c7908e577a034ce611cfe4d8c726405580ca0ce402a846b2aba109c0d181bb0c26215cae781b5083e01a49e08295127e108cb1f8161123a035c91985990b4e16a414e80c7183e4a9c38c40c78246573c86290790aee34fc3de87370d5101a632d81f30cd2576a02ac06900aa220c06580c71d05032e2bc8054818f031c02a8065067211ac42584612a5e01a41f88829036a220c7428c352c7e39c40a687c5020a04ec83185b5198a37f46d08ac71ca6068464e8e65120e04a4091852f0a92018c9098e430ad624ec4a0890d12520caa063c06900aa220c741806500aa54bc19c8f7f00d211ac4258829110630d406380cb01cf368403c85871a4d032e60f820701cd031e4418e8480d301a4a9785ef187d01a6032833908c206d409d906300aa11ac42588292a5e58fc2bc814d07e2031c0ed8cd10f8a32fc6568c7b144a4d8cba28ca500d232da063cc410f8a280c5f08c23185e5d149b18c2b183601a648392d280ab019419c846b036a20a4230906307e201a402a80c726e2213437d861322fa06ec0b085f70bf61e9c21d899701de03fc6698cd518fa329c65780cb197103fe370882902123a3c3e480ff1b5e392c72f89431cdd042609180590e8d03fe3118829009e04a431a8e8f13661dcc9ac89b9126e1fba077ce0b1c1a37cc6be8def1bee032eaec8942818f0154a978ccd0d263a0202ac06900ca0ce483181b508d601549aa9371109a1bec309917d02c2031c103899709c5031e032805526e24d5430981bb0bf60ce4235884d0df606d4831917d02c21e9c315806908c20fc409d8829019633443ba80c701de323c63f8ca9044e32ea077c763197d032e03b80c70eea3972063ca911ca2049c082817680ab01a4032833908c206d409d906308d620a421e88570c4e109440c88172a5e58fc0a6815f018e015410384e280ab175cbde813b0196241c09190790f460154977852c818f418c06380cb040e0254a3381228197032c3a140c7818e56ba065c6c9019601dc03c863f19e61ba2065c0cb176e076c3448bec81974d340ed843e818f03242a48e9c8183048c096851d01dd01a6032833909f64c8a032c06900ca20a4ae680ca816303040708b7e80d3032c94480cb00ca20a407f96912b961db43b08335266a1b84b0d80a1125a16642cb85952c7e18448be973f080e02c4063856d115658ec0128069045a018496286b88163032c07f961b0162019441493352d220cd40508b872e7e18ac3ef82ab087a201c0ac883f2b7e26fc377873881ff02c4032882901964d240de87c302923df4a3d80ff02121194a9780790276085c1f886510afe11b40b383a7113a079447596d51d1106f60659715029302c42aa40ff81965c54ad08064818f019441493f48163019441480cb01fe4d24058961b266a042456296450142052494483b30dc209e458740b18196019407f80c7251202c207fc0651052032c0e080ff0c56586c9a4973f266a0424562852f2c8a1b840508149076609e439a8b7c81ff031c03287c303ae54bc32840c780ca20a406597150f96483495f874b0ec21db4063961b2e7e4cd40848159158a06dc29786e101fe06f49ef95e313c906f606597150f96019441492bf0e96031c9068ac5266a1b84084973f0a5e03fcb0d89fe818f01940659715018e2c3c155843d0fbe065c1f7890f1226201ca978ba703ca2102063c1bd0196019441494cb07e24b3cb8a8ac5274a54bc0cf80c6836f1844643863b0aa1052605086e1036e2bea07fc18101420ecc13c84b916f9031e0ef80c6816314e46624069a60a5282032c0cb01fe01a433e885108ca) (ReplayFast.packedGroup 6 0x267c09f40ad85c20ab409f409b8ca6529a033c01303ee503a011c0130ba6024c99b4021859a420a00dc013253606d40a892388027592418d80e10026055c41c8ad28027045c06480ad004251ac9f080130036184c383809b0cb2198418d86d901c219ac033877108e248147c791f9096a03f44e94021815a0c6c064866700425174afa854713ee3a7493080d8804302b432c80c909562a8c05680e1087a019c18d8859155a20a496e802101c229fc1f1866b06361964033877108e22aec08b86bc804302b431580670636004c011802100362b84557807724ba28a2070c157022e2a5c32c80670cce1c64335831b0ee2008402a813f20ba0a948f0913f0576406a056c0ad152e055c3338661037a1ccc18d80ad00ce218432c8719158e066c2dc80e12e5e19ac3b880c908e2156c55d8117155a28948fc920709fa18c48ff895d0a3e22b49be8cdf14fd06f6821831b00ce03240de80df2ef106f65388ac683370c6c56940e180ce180c3038abc815b2b1c05680550cce1964033871b0026008415283ef056502b602a86670cb2019c38d8157015a0c6c070885720ba066a08bc0670636176c56940e180aa199c32c80670e36055c056813f08e219ac011905d033606f408b8e9d049a56b440c82b3067e07ac17194cf04ca09c413994df09be0d9c070918122720e0487c41bd80aa0084333865900ce1c6c18f8557015a0154333865900ce1c6c009815720ba066c18d84710cc2117c171821322de4e0ca41908124220caa0cdc055027e199c010901d23c60aec152914082af019c56d40ad80ce2b1c56d831b106e2b4a033c0ad2512019c2b640ada992202c30c928900ce0ccc0648013037a055c0df92df015a066c302928900ce0ccc18d8a27142e284c5168a1b143238fc3e483f90bbd06fe18d86fb10bd06f6944806706661bec50180ad033606fa07ec1e313e9019e03384070666032400993fd01fa02b40cd8a17143a286c0f389e502ae596450c419b86362d5433740fd8f960324312855f08ea18642ff93fd00ce101c009801b05720e1c50a40ad86362b2c2be8a2080cf101c199862b01924ff442293e128d6280c30887cb1002199c32c871d05560e6c009801b0136202c330831b0db21f7c23880210552066c57280ad05ba0d0c11c80fd00ce3dbc7bd8f891e2619e40f1841a80cf03f403381bc81fb0c6c1bd8200815b199c32c871d0026006c04d831b01fa0b7c7a580ad2c4e144c18a4407908e015433386590e3a53421cdc6110e0d0cce5568333105203245638abb0c221c1c55184790cb2198418d86d915a620a406484710026006ca3593e113b6026c50180671ef21e6c7a9433390520c6c33386590c560ccc569805510621c74a688ade863754bc18d4335866a114422a9194866b456c226914c86370c6c1cd8a97205e2b1a18dc3350cce196402a871d00260c6c1f7c33b04260b8a1cdc3350192152c37d88492dc50ce62db94ac866b0e6c19c952f066a27cc4e3925d03d227ea1cdc3392a5e0cd46b889f286730ce430996c10672184c06486250736068c33e94a314550e6e19a913103c60dee0ec89c886730cd4a97833928ee274219cc33503c626f219ac8832a5e280c56381e513b50cae84589c908fe279218dc0550cce008418d831f854a0aca18dd5e100aa199c32c871a85c7199c01082a502e50ace15982e3027d0b968c69097056a444a15cc2b9139207a451042b994665a3210ac453032d06f654281dd1431066e5308a8100aa04fc18d89da82e70b9415c813f863e04fc205952f179d04fe0de952f063e04fc0b98d5103ce07844f589e917a22e54266932126965d345e18d471782357cae18d6482e704fcb1f81bd2a5e05ccb8a83392e2a085421e831f0c56066c095833482e759246b2813f037a05cc0de84ea82e7357cb1f952f063e066c0b9832b066a16343a78a4b295e0ce219aca43295e0cd2195c31f178e29040ed94af18cd05cea97832b02e50ce6a1d831e866b0c7c5e481db18d10cae18f8475019227ac69f8a0c82e7101cb1f94af18d504fe07881bd2a5e04fc18f862b149e29345e981db03ce31bc0b98d512e9a352421c95ec837b54bc09f8d67063e160471c81bd07dd0856505831e837b212c23597bb1c720c7c0cd833b19c206f4ac58bcf03b6318c1cd8c60837b0c7c62897bf19c2066c5ca8c6318c2319c1d3821700d6127a0b9c13f149e2934599829d18dd04fe0de81b502b605cc195884f2a5e04fc6a8831f0b5e066c0f381e913d627a45e08aeb07fe1dec49f97a502c2085448e80d7179214bc299849117950caea97832b027e3544ac7831e82e754bc195813f1aa20c7cac797a5027e35440b983f9066a0c7c1f192b7126905ce09f8d51063e24c409f8d51063e05cc0f48b2882e70cac632813f100e05ca19ac32b027e3544403831f03ce07a419a8c65147a28ec5e18b2906f64f0439143358f9254bc18f813f1aa207a40f3832b0b5e180c40389eb13d22e54575963f053a2f042348bc91906169c9ae85330a5e56d45e5432b827e0cac6a8413f866a0ce409f831f03b6116209fc4231e8604fa211c339080f5efc18f4339827e3df4635413f833601e4203895b121a0ce409f95ef1ac9102e0f28b2e880f0c7c20381e5165e0c7c20381db027e16bc18f819b18d635640c28422880f04fc19a8407179e))) (q (ReplayFast.packedGroup 6 0x1284413954f15b21c941c188d7062112ee6fe842b13c63a12250c13f040e1e441b1919d212e435c2508fec87f7389c1fd8da088bb10ac7428e2703b24c8466243a39c4e12ec71383a300f22b0c0099668885754bc61a880707ea04fc7138ac303b2078cb1f8cc516fe068c00981b5127e06ec0b080d708b23be21face2708ba3a0c1f383f50556001442e842b00f2389cb51871f2c2a456c1a0833d253a30d41d1919488bb0fd422e8e27198a4a4caf8445d9c4e2b0cb89839b097630d21face2705565a8c6d08ac31bfa0a1c1f084c3198a18a40d183f50c320e6c1a08eb3262e440a1fac4c3198a389c6fe83e11b420fd415596a31586132403c8d9f0556389cb518da11bfa0fd41f08e83032e117448a88ad27f2394a264c19700260d048a99161085e2172261ce2703b20d2225dc1e316fd12e620d87bc895b076465244ab98020f94621449f9ede3cdc15d8ee6892346543cc91d6881b01540da815b06de084c34a840c88ff03bc23f812b287e3a0223fd427195911e6947879288eb065c8f141ef834207ba238c4d9187511b637e80d8853b1e0c1bd839c8027004c14e420580260812234c0132955113e009844e851b004c14644598026170a0b0c01302c110e600986408847004c4ef435780260d5a071c01301c506ae00981aa8837004c77e440b8026524a203c01312450fbe0098906876f004c9ae439b80265d321ccc0130fb504ce00981328113004c0444393802652ba1c3c01329d90e0600992ca86f7004c4cd436380264eda1a2c01329f106c600981b0862b004ca4c42ed80264c32151c01327810a3e00993de84c7004c982420980264cb20e1c01317b106e600988bc830f004c93f4171802625c2088c0132471040e009899081b3004c338402580260092048c01300d654bc02a813f012230a45588e611cae20dc06c8cb31efa37443bb83ab2c7e4d2c9868e51083e37d41f282a281b301ac72b952f03b630a2048ce5b00d6394c048806b01b2040c009882b00aa04fc21e963f269639441db83e515561b0420f930c820720ac26940d983b60246a978c2281071b2c131406ba4ba4dc444193550c4618aca978055010618740358ca51c82392460d8e451c7601dc0b285590b6a1dd430484e9105220ac4968e470b224e2c6f684110f9206842f181c3129222bc4da850c80d7020c30e925d26aa4dc4b2286131106188ca97805501223a3c61e8e59199a39dc2df860909d211e42ac80d91f5a214c56a85911a5e4e2c0358e0509761f240d0930a81b339642988e7700aa04fc38f8e8d030e1c2c06c925113f10246041925d26e24d54315952f00aa04fc60b80910206156410481050e9e06e4297853126a25cfc72e8c23195a20a43ba816502e24a04088420980aa04fc315935524ba024408180831d22396c09383450e4e36aa0dcc055027e18ac9aa925d0122040c0418497020a1d3c0dc8e5d195a0bb43e28de71b2d06e62748acf08f21c2c9b441039cf2394473d882b0205024630993550c4654bc02a813f1f5a321c4298ad52d121644297938b036a06ec09d85fd2bba35e4348836f0e0a5e044c98449024202446928c2f00d60ecc18a4091a6e2220c370808300aa04fc1bd89f91cba37c46b98727050e44f2041c0830122497465b4091910602440418e4f26aa398c734952f185618ac03b8165051e2b5469083b32c620822041c8830122020c30993550c5654bc02a813f0a96582ca359351190e20a40a181711d1a3a3c06c8e59199a39dc1f281b91c0a04ec47c9473285a01e20b8c055027e049c1f281031ca239746568df10e9e1f1447c937f00f1040e03b8cbf129e3342048d3710c5638f47228e3b2c1651ac652882900ed020e9aa93712c8a220ca9780830122152c7318e6d1a4230ac7278e6908f22b548c781031cd50246041935526e25914441952f00aa04fc9a88c872e7e166438f8829030e02449d387cd0fba398c6158e6b02760d8a048c055027e4d5444193712c8a321c38f81872e7e20a4315952f0286049c1b3833b08c20fc40b88e511cba0244081c189020505c603b870b197e05c4668436798b2346a041d35526e25914441862b2a5e08e437083670a96582ca3580831052050a1b3ce631c9e39a423c86bf2389020e9b8888304721b849aa96450c56015409f8c872e7e1c7c41483672c16061c35f81270106596c8eb41879d1a396473b84790e16471a041c71f0d7e049c8eb81050106061a1b3ce631cda393c7348e6b0c121c2c1b3437b9b2236a467586bf0732365a1b3c3b30b350cce74686bf1c8d05c6305817086574be43d593f8863f0da41eb424985a6426c83982491e210b3e167831f1eb208f4791431f84aa08fc86f431b86360b3c77282551fe10c6e7688fa104923ea218acf071e9e0b3476c42e38a8a38120dbcbb5036e0b3c1698fae855b4534156916485c345948ac82d31fb90b4640c8b6685734b9499142ad84964332141c2cf05a63ea2126d40902e5087e009821e84031acc6f241bf837e0ad49f441bfa15a0aec7db41bd837a42b47db82d3217d06f60de839323c506f616782cd203906de85a82cd2019066e1418cce82af12d422b4151ace630d208bc26d1a9903f629281db2ce5010e02182d10a6a14ec72940439cca010c2a08e4e81c324b44e181b681b33a341f281a91c0903260fb81f320c6) (q (ReplayFast.packedGroup 6 0x4b0a19bc2ab24d50c46155926285d31c5409f42dd85ba04fa16dc2db027d0b5e16b813e85b30b6409f429b853604fa103c207027d084e155821285cf0aac19e42df85560cfa150c2ab05410ac61558340854f0aac38f42a585560a9a14cc2ab05490a5e173813e844f1c5c09f4211842204fa0e3c2df027d06b619b813e833f0a6409f418981da039c0938189105222dc92e8ccd193620cc66841899052062471993e103b231020c4c18916be10d4419867d170d062641488b726e250aca3585e70c2620a431e852f253606d46bc813b0e0a059c4198e591c8a39dc4fc8e6882cf38647098e1f13f2388a093c0ed01ce049c2e681672a5e184c9b8867d26a2152c0d68e331c32384c7188e1f24ba18343e2929b294606d40cf83f70276062449d94730af2388a0d6c1670b9a4d442a5852f0cfa4dc40d68c41187e306c61587c5038e125c6f38be0835b089c92e81ac844f059c0ec81c78b9a4d442a593710c264974a518ca5196e32b4646822718f50626486858882cf2d7c0a7d52f24ba0512099cb5f03b20592093c0ed01ce049c099952f16be2bec0ec9107161d04ce09380e701da184492781331c5e3a3c7228e590c3e053c666929b2bde06d40cf8e0502761f240ec8c3d2e822a242a58e771cd215643048b30829f2b441cd413382664a245aa8dcd19361dd46568611249e32945118381052a1e9c65b927518f504ce5aa8611249e18f4a35925d0a5e329464d8cad196e334424b8775102231ea093c0ed01ce04cc746925d024d04ce42c8133029e059c5aa925d19a1053e717952f24ba053a0b3c18916aa059a0c4c77528c22d540c4925d194a326c65683b10b790626a15925d197d04ce42c8b5f17162e1ca97877515f60ec45c3977328561f3460a8b7c81db039c035888301da04cc3a680e711062e1c5b8807702cb4974587413381da039c441813310524f8414b925d03ae0ac2099c0ed01ce04cc0b28167aa5e49745d341659106059402a871f0c2604fc92e8ccf0336334465687c502ce528c64683e52d0606240af8a11197d059e306859b2c95059692e8ccc826703b40eb92c901ce03b409981d702ca54bc6204165836a04ecb24815305d210645f0413391063a3474781331c0a239435641339106075c61e888300aa04fc86387c5119626d445693f91cb103b60738853266a586c0b380ed0266075c60d413381ce03b40b396052c361a8c07380ed02ce075c0768165190e14bc4298055026604fa0b2d61b184503b60b38fad0b22214c99a96052c36220c03580550c462e2c57d8b8716fa2dac3ba81650ab24e2c5b88b4f0c121f240d0841101da24ec27a947281db188442980ed121a25340e3881309ce031439280e082cf01ac24a8c870a5e214c99a96050c26015409f8979195a32fc652813381724e946bc85072bb9039e073807902ce242c6fe8da102ce039c03c8311273a3a143ee8cc5082206840a48e830266015409f89051ca50c460b38b59026720a4073807902923a0c0b38055027e065c1f297491bf904160cb919a81cf059c0828cc501ce2dfc0a48e8300aa04fc0da8e530e3e585405c8fff07ca37f420f8132820b54bc61a943701cf039c0b3805502923a0c09f83c707ca37f4b0a871f06223314a978c351b42104c0828e810f820eac210919e820b0c446628da108260414073882902ce01540a4813f078e585438f963f2a5e30d41bc876908d60cec693954f04260e9c86f909b1b1e0ad488c410582ce0f1c02a813f02923a0cb1f83e51bfa4e8c38f961501ce1f8c0828e532a5e30d48fa91eb242610843e08c8923660e9c693410580aa04fc3ac83b90d2e42f4166901a81cf059ca978c3500aa04fc0a48e83078e0f946fe93a32c2a04147298311198a0de421e812b1d021d4c74287c52532039c4da86cb115a1fa43a58167067654bc61a8e710b6a01540a4871f1d060414729813f036a0b1409d83b90ad6322490943c782ce052402a961506223314729819702923a0c0b38055087a04ac38f8e8108ea212c742966108050c460b381491d06015421e8da11ca61c7cb0a8311032e11d4160812b1d0a212c740431182ce05247418055027e2b0c1f28dfd2c7e107c17642c1832e0f1c201420980aa101cafe847b041248d474c41498c32059c02a813f12f23314188814907ea0fec68182c1032d0fee0a4861902ce25e4662831100aa0fecb4095d51b690fee30c8979198a0c44ae542c182ce015409f82c51a061bdc38e940b0d224bb416087952e723a021fad4e51121052630c816712f233141888055027e0e0c6fe8149050e36821d1c1972259052630c8979198a0c449d295dd0292059ca978055027e46144cf833b28810e0e0d48ef325220db47e9414982ce01542068173246a349c30c8979198a0c44729813f087a2b0ca978c3506923a04b1e812b076605240cb82cd20f50d26b9c876704c64afa188ce5302ce20a4428966c82cf059c2618310868f415c40c904a86234a24662416786923a0c71383a308ba01e40b38311077a0764662834707ea04fc10381a31c4e078c98e8b7f1ce2394c0da83370276519c0918063012a1d5c72143478746389c1f181d9198a078c5bf893f2a9e08bc86a43119c4e59a41fa813f08563a146fe8da10fae06a422e807907f60e8c561842d2f1e0f6ca52828505360d1c1ae84bb0efe) (ReplayFast.packedGroup 6 0xa76bc9829c880b145c25c4401877a103a1ffc3790a510cce1998d3087f353ac05643f388be164a1f2c2f309350d6e0fb835a8433086402a4299853201521f0c99f038d0396072805487bf015422c422b80d65202044c0c90111086e115894a8217042c10d42c58a2e125214bc2c5052d08de2f583de81f703ec82d8cf1046e3042110d26704410f768a283dd0cc63e3a1eec7e30fce3e32007d22f001e526a1ecc1c30fb10e6e0a6815b00cd0e2613b811b06850d7e02583cd1c690d6e353846c86b30ec4282433990ca12020a0c68d028102fe08780be865712c4019867909fe0f62192d5591e150a3e0b480e6840b039c9058e1883d7039c0ed80c483bb2ee470b4093812617542a4849d2c4a4a5c26e41a196ca0c9449987e1080906563e88388830b07cc176416983ce031209cc33b078d03be9e88139086503361b7836b268d03160778055181e065430980e7040a061462080c5174e4c8403c8be101de24fc0b48c3f03422ffc3e381950c26039c30b8c2f0b5e0154607939f184618042f480cd13fe06d409d93632132058460d8c3d01ae3be469f8c2b2792257436588ad288615ac3f6874b08ee140c6448bbb130a52520d0c1950bd603bc0628ba7030a31044ff842d0a36068449f81610369068607781950c26039c02a835a832b03144bc8ba682d303149448ba681df03145d3925d018a2e9c07789ff0736061462080c5174e03bcb8a8169181d03be0628ba724ba30fc0778185188203145d38195085a2ffc5f08287181e10040d180cd0c4e039c0cb800510c220540f48afb18460a9c98a873d1d82456c8938c1b05ce136459b82a1080e025436b8655001a254ca41419581de303c06680c5174e0614620932103d601e45ff82a7262a0fcc8dd40ef819a03145d38185188210f4a34819701dd03360628ba7030a31040668195187e0f941f38bff181e107c0f54195819a03145d3818518825c5460783e1099a2ffa0b4cafb03d2039a066c0c5174e03349448c3e819b015460780c5174e061462089ff07c62ffcbc7842d033e58fc10f40c5819a303c65080cd181e03140e081851882184cb608194819b070406681690c56220c0a140ef854e4c54077884b08e905a60628c3f030a310407381dd17fe1f1c02a83e52c9206d4617813b213230f44258004819b07745ff80c5187e01541f2816915f6068403c882917c20d7c48186e52de60334615946b032d077621e80c5030a31043a98c6d1e9a03ba0d0c0c5030a31049ce81dd1e9a10f4077416983be039c0d0816900f207760c283dd188105a60c28c4103be039c0d08055018a30fc3098cf517fe0d645f040c5830a3104062875f187a303c0b4872503ba2bec147979b01cd0a3e0c28c410ebe30f430c88452dae4eb4b8d946b0e9630bc60d8c2b13fa308a0eec0c5034307746074169830a31040628c0f03c2056407340c5830a3104967807902d248c45ff81a129960fc45f0884713fe4fdca6886910ec2031407393351836321c0ac852f0e4a0a3c9c68c2a818b591c0c28c41108e53449fb86910ebe30f45f092cf00f248c45ff805509765c2c92c86f50b4a0314b7988a911de45d424c40c5818a03342968c2a830b0614607832b174e201c19c862b0a610ce60c28c0f065632845d3432b84120cac5ff83f9109e01e45f08185181e20d44ff839b187e58244dd89630f8a0ffc49f8c2306725d1460d8c2b036a58940b043f9830a0d6e1028c0e865758fc0c28c0f041220d40d189ff0656073421185a702f601e497c89bb12c64c7461781e929fe2bec29795b5087d0cae6118209030a303c41a83f90f920cac615974517c10cae1048185181e037c10242c1a96e037c21f4209a4ba039a102c1e915f506164038185187e27fc102885104110816076862b087a3b340774185900e03b44168055184606143ee8ba717c210641028bff03422412102c185121601e20c2cc23100e03b44168055030a14d41958bfe830b201c076882d0c5610f407787df00aa4c5461186070f8a27fc102843f0a7a306c2e89625030a2e9c94c89b5115a15e4b1f93f90fd212bc5ff874b00fa0584012835b06e9061640380ed040a10fc3ef8055262a308c315818517c22ffc1f282c0840b201c3bd80ed105a18ac21e80ef0c0e1f144ff8417174e08145f08c2f082a3bea20bc77b105a181c3e28417136216bc2bc8c2e8a6b201c0768afb1ec6308c02a8afb01721f7c1539315083e2f8420a90068a6307740c442ab8c321d9c914412b9c3204ac717413fad2604fa126c2ab0499149615589768a470aac980406585560192224c2ab0891133615584cc84f30aac13c451da8ce04fa28dc561027d015602a813e83d70aac0f5436185560d82289c2ab16b51446155851a8a1b0aac4b345078556361a282c2ab1f810866155821889f30aacac344f585563712279c2ab1b1d039615580e488b3116409f432f85560cba275c2ab2c2913a6155866489cf0aac32744e3855648d226cc2ab19d9134e1558d3689930aac39d44c3855629aa25dc2ab132512861559382892b0aaca5a447b983e04fa22ec2ab14f510ae15596d288270aacb7b441185561c02200c2ab0801101e1558f5c88070aac4c043fb855658b21fbc2ab2c790fd61559588878f0aac75643b18556460a1d5c2ab28110d0615595ac867f0aac4c1433d8556))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c02a404388be01540fb8043099258fc1db4043808e214402a82a7008e214403280430a6a0ceca9780cb08be01540cd846d04de04243558e9b00f90426208811b0242128c0bb8511036e071424c850b061e31da03ec221049214346a6404780ca010c22f822b00aa032ca97833b0a6a0bf494482c10fe61fdcaf781b503765a2409a807d213a011a03ec5170701011e03e800b008d01f6370802103d61b8a023c047052a01f4084831b2d0e0c0c355410980fa145c08f83ef00b21cdc1fb8517004224941819279177e34bc1728f21175e04243cc82b522690c6e25480f12c5e1cdc1fb970b234a00843398303189634bc1728baf0f323ba48598a69028d0c0e0108e1102f305e412b82b5097105e618182bb02f2098476843038972098478142fd8086117c032822b00aa032c16782c182e657bcb4482a080cb010c29a833b2a5e032c22f80552996212c17e841106060194b4386e1067a134cb178177298e066c1378499038a0c3c63d4065a996019402a82a71f61019602a83030822532c313833b2a5e0b042018b3708560a840328283016613cc5a3819b2d0a0c6a160c0550606532c19d952f282e0a9c0cd82c1036a0a0c1b6831a85830cec02a96e109e60e44160419b83364c540ed84ea863712543cc85291a5d0c0e26684c885fb117ca6580cb00aa0a9c0b940ff98a62e841d98cae81cb0d8c13f40438936010a03fc1b90baa01fa047d5a70b8d010e02180cb00aa03fc072808f080503fe02a8043054e4a2407f4179882e3faa07fc05500860a9c3fb805507f606ec0da81a7010303ac04081b881cb155c07f408f80860154af782a68087015416f80cb08be05cc208804301ca0c6c0da85530aae4f9424e8413067a57bca5186550dfe185c2a0856f011e138436b8857099a05e4075408f815e07dc04783b712a10b0641393d7085509be8579007059a46ea0bcc55727ca020455440e580aa032c0b9831b08be0eac3c78178808701540658173082206dc07283410a2221340589379008503960658055036e05cc18d80e50a7d08861418fb104ae09847688e1105a63c420cad195057e3faa065c0cb2cee214c42887f30812146c22f822104ca09c4139833b00aa218c5609289032a4694b28826f284a0b0418182fd22220f14bb1916c86072e6cbb1917685fb1e6489590f11eda472c143818d14722bb405c9002858346fc1ec918c8443032c02a967710a621443f9840904e209cc19d851b08be088494481952ca209bca1282c1057644d4639912e85833f341e181b506d23fa2110c0cb2cee214c42887f30812099413882730676146c22f882904420b04138827306764a240ca965104de50940da83bf06d244243cc910e8583032cb3b8853081209c419d851b08be0b02110c05504423cac15d8ed88443015434a84bb0472088416090c1222e446c1859551118a21f452491150aae12a47e481070eb90b061e09289032a59445844221830208841e0819504df4a245844221887a3f24083837681971024132827104e608e428d845f00aa09bc065836f04420b0415e82d31f92063476a42c1858246340c68f6085830b0486a91931e9e444417e950f1b82463a160c18d06063cb2110c31f044211dc8ca422180aa0b04110818d1f150c7e8cf818d1ee5088602a843d058206341108f3305fa3c8a160d11905763fc2110c18d1f0e3c8c3cc837f0d420882137c1b50812099422f85450a36117c18f805506de0b04204826504e2146c22f836904de2134a65884b09d6442c87f8bfd1c0237fc3a781551bf109be22f851b00aa0b0413794cf24ba10041ff8db684df117c28d8055081209941b4836f058209c441484c710a62154b288d3b262a09bc88583cb21fd131e204833b00aa146c22f82c104e220a4b28863f10a2131a160c2c109bb18640da96392ca50b0631584090676146c0f9845f00aa218c2a4947f1f664cfc23482c1262a154c80684dd23a1152602a81b508be146ca4f840904e20cec1b4862b2ca2131e98a8dfa8813146c0f9845f00aa0b7c206952f0a6a131c431853905da194ca67949f036a0da42048549262a442c5ff44098812327c0be83948a93076c0cd910b191914d6426806a8a37117c02a851b067614d41e3451b88be015416f82712ca2150c0da83690a02104c28d45438c26150c94d454586d20e521dbd2170f1e0eda2a1d4a3034e0a822a0c5970ba25bd229fc52f008648bc058453b99c6039a29cc863042514d60d481bb036a0da4966424ba32a092c87645318b2a166403045298496095c839451b9f6603aa24dc62b093514168eb8f6909cf09848ca44dd857644e2263c1b509831a54020821285070a0cb1440219e625d9c01044b9a0f63f241669110895f1a4425d449b909a03b218dc6130c46528c18d8172893340648ef82cd2175125685e901b059a478223bc18d1ed10c6e0dd85f7063511b67608ea3059a3aaa22cc411153a0c6a21fc43f202a3fbc3cb9016887f131c3ca8a5e88330b4c76b428385063fc4166909a882f3f2415a8fa8882b06fc7ea43bb89825d7c8c9879523310c6e208842b07760a82167c6f7065d09261248ad6804300847e8417782ee369a084d07f21620c1c18090232aea41ba008c01102123f92124c31b059e0922207c8350b05101e05784e687b31e648dc43538cda0f6215bc2b706a5) (q (ReplayFast.packedGroup 6 0x22541ae8362803f5bfc0df400d80f6003437e872d038d003603d8279001a007c081808701ca037c0e340878016021c9a2827f098605ca081c2790026007e00f8523049903960e7800d80f607dc19e83ab07620054006842d07b6538c081835d01c901ee13c8179052e13a428984d30a460e1c6f2827b00f6021c06f8102837f07743bf81ad037e1d7c0bc95092f1612f4b9c82d106ae5bf20eec20703e6082c1d881ce82074d14217817b0205073e0d192b10845071e0d6809b04f214940b94149909a05220d2d67b0a4105c60b882cb058e478a0b8d01d059240120b3c2891926324464b858d193102e625a86a101721b1a0a1c0c501ce07ac0f38c9a81bb0774649407d8cbe0e6202fc6130c46528c0dd85f70bfa017403b88630c46184ca5181bb0bee17f402e8077040e184ca51925d037617dc02e80c902220374091805b00b2015c0a1812d0c4617f403b81b5249e0da4370885b00be01f44148635046216ac40b8440828703c431582c081bb03c431582c100ba032430981bb0222013c0948623294617dc2fe807701ba0acc34a81b506d20dbc92784832a5e298c38282950f4e04ec92e80f102860ba40b3807d00bd059e297862310b218d402888170882059a0a1c62b013e1c6206ec0f10c560b0430994a324ba06ec2fe805d0192044431185f700ee45f40e781b506d2069402f80dd08622a7c1bd8439051a016409140dd8c56208c22088292eed01de0e38eeb052d017630981bb0bfa4974a51963f00ba07cc0fb807702e5027eb6b818880ef196c334871903ea07e4078862b0a2e1fcc03e818880bf18ac100405d8c2606b4a5181b501e218ac02f82dd05ae0dbc10883690312184c0dd9303022217f414a925d249e54bc3158e371aa61b840a1805d00fa20a41f98b9307fa03ec8c6919d00ee0ad203ec92d0b2e4fc43cf405d8c26493c71b86e103764c0cb2496450bee4974a97862329ae54b404f805d29de049431a80dd00fa0ccc1ee81710fc61f948d98249173d05c637083bb1ae634bc130960680fb01f48ed91d71ffa47141dd8acc80fb01f489b91af2356114c3f38e1c80fb03140c683dd1dc601f206ec613249e1b84a97862b02e246c47c491dd089a063406e41718c26493ca97862b06660ad41ee80770909050e38180d9030e129c35c822d0862209a02fc613249e5924b228295037604443d381ad0bfa49748be94a32a5e18ac0a186530caa195c339809b055205cc66c82270d220dcca6d81711052094c71b85150716017c08d8121057e0adc15a80771a250ad615a8230856f43ec8d69013217247bc8fd913d047a13fc15b4253a36e216431a958082e318ac27b82008287184c14a81bb02221e9c0d685fd24ba528c078862b028624b431e85950b32048408f806102e22a9c4128188840303c40c4417184a608040b941438c26493c0dd81ad034a49748be94a301e254bc315882902e20b0c04f812126a217340c4884502865ddcbba8d1303b232341f18cce857f4d442e6861324ba493ca97862b057e344c03b82c5089a03741d98e2e858b43748d490451fde468c27f850b061a364a161c613249e528c8be925d037606940d6817101e218ac1618845031105c637087af0dba38dc32e865f086e05c4a6d42c38c2606ec08881ad294603c4315805f058338dc0c4405f9052184c0dd85f724ba493ca9786230c56216415f82c100b2017c02e81250c6a16ac3c5957e858318ac56b8f0f00ef35cc19986e305c601dc1f18e2e857f08c41b38bbd03b2316a15ac3330dc6156cb1042a583e607dc056426f908a59aa120c655054907a68da82d31fe904d60f481e7026908ae16192e484434a9412c82411e3906561108195057e0b4c88841959f920af40ca4221a2323fc415d9194817312d44b68973123621f4a3180b90eb905260a482210ca609bc32a822b2b52207a137c2210caa09bc010817308d6088402a820d05bd09be55c8b3700a9088611081f303ee00840b94221844211aa131c249240e1e6490142498f361e5c9004221844200840b98ab900aa0ec428342218442207c115c5fd2535088602a84a1125a51a4309863d253614e443195bf0222099429841bf87f205e637e86f1015905de0ec80c48293165c496413583c254bc57386070f8a04d41f18af1109e4e8c5778b7d0b5e52dc6414135aa5e04d457788f71376258c04081e115ce068c98e8b7d29fe16bc3e289b5115a588c365860715ea13f42764135915654bc0f08ae702f649244e2813515ee58fc2344135aa5e2bb42078af48103201c04085f901c318ac40381888103032caf080808197020444185f48103201c3e1862b031101f670e8d1f075a054c613406b8d1e0b12010c05500421bdc19782a6804300841f0918500420f840648055054e1a542718263257e21444149691251254bc21e847e8043010c02a81b500420dbcae582a680430a540da804300aa0a9c1c19289274a069caee869106da12ec010892d02b201ac0708c0b27e210ecbbf402180aa0a9c02193a52bba1a4494484e307f601f406580812a5e0cec09a802106921b6a09ac0e70d5618bc7e7812102f1020602a804301960a9c9d281b5034e4a241fd81490c5e3f3c04085568213063406240cb837e105484382cd074501f6021800480cb11840218464808f0c645af40438196010c0b9804710a2) (ReplayFast.packedGroup 6 0xbe8eb802f1ed2456c01390532082231444782f3009a03c47ff8129052e029c1f2803d019e14240e291bb0e6e026c40c847523c650ac2a681010292116c022402f80c6048c013c0f1005e456c044811d1ed20acc04980c1195626a481683410a3e4cec34e91d7237643b412f844700960bc401340c1a3be02240498009005e0acc08e8f6922b60a9406080e7036a08840578d8905ea43b402c81b902124652060c08901260024414802f056604748ad80f11d823b14315854b0c6618d409384cf018246ec17c84471b1103060578817102a11f42ff85ab0392016c0604093811200bc14b915b01e211d48f1942b0c56153422d83b9238e06240a482f6811300bc085808908860ee414b4089821600bc03780090126217c43086190f96200c04485730369024e037800923a2024c07382211c2614f470c4093805e01bc00491d1054a039c1108092821700bc03791d1054a042c9b880091052039c110812b0127081406f8093028508860f3820faa5e0312085d1c700de00248e8810b0502037c08dd52f0285042e017806f001220a48e8915b054a03c43158443024e38dc422810b1c2639047228e4708aa156c3848ca5002601e2085c02f096612c47b491d70dc209d414b406fae7e11d2022c2791c4500be08d811f23a23ffc037802f008a11d4a3096e302161b848e3906b23ad042e23a96e30c7a1844a30828904fe1a5c346848d23c2475c1109252808b00bc03790a71ffe047c8e8811b1ed2011402191d705ce12dc12c91f3021622e2022c02f00de429c022811b1ed23ffc014811f23a203c4b9990ed009608fc107828d09521d7475d8878851b1b843d7919523c2119cac18a6c84ff11d414494610915083e19e82e72d0e010c5f88474805f01bc853804502363da47ff8029023e47440788239035a0d0420991df005e239c876919500961a942338877251e0a44aa591bb06fa0f248bc402fa3be08e48e891d7096e1a7c33d86c512e621f4017919480df01140578fff023e474408d8f6924be0b5c876833d0096195414f806f238e0cdc13f80c480df0a7c01480f1096601bc43c891b2662475c1398538808b3ffc89380a902e6047c8e8811b1ed23b04762820f095212cc25b91c723ae011434d826904e617cc10990ed23be1b441f6420f9ffe449c054817302363da4014811f23a203c47608ec5041e0a348e384df09fe09a4876829f009635d4037428d851a05ca14fc18d2329083e0b980f1041e0a6694691c6841f3ffc89380a902e6474427f9523036a1a0c1b791e081d34a341dc80e9041d0a36b2483b88513268423a4287895212d424791c684ff07cc9e18155252e0da428c427b848a097c876973323ad09e6af991c684c3184466e84af04dd094e004846a84930b3c1f0416782ce2d54a9785d8845b4cf471042278a1e084a10cc3c918e22cda100c37106ca38aa0fcc1f922820b4c7ea41f985760af480e41f59b0a2f740f38d9c83d73eec86c850321bd0786343817083bb2294440848083ab3e348fb9203203a440413180b88337098490141858ffa124a0bfc6a712de1b8200ec01d0e1d05c601883248187030cb94405d835a0154673805d1f6633a40f08c4881d3165c9ea40e181c22e42072c0e501d104fe21c803b04fd04062a6848e802305c400840d984e61ee200ec01d11d102d67cc810d207102ce0f280c4810f58fc176401d9052173c62640098042010c14b813f00aa002427c8655003a061414c952f29b10076004813f030a010c01082a500aa10f429a952f052e0fd401e840d09f2194c32a867301b2118414c850d0432005400e80b5015e02cc497817f025206ec2548db12c5e135426285e5033616ac40b88570e621e4404382e1055a433481d91670d421b1c581954281b30154176841f078d021e04382cb05923ff47de80691f2d00260ea91850011021e043810d058e43b48eb8f9320a5021e7cd8fbf202201a60808f92801304fc0ea8267008611840c2802100aa01a41d88413010e002406c85dd0fa60b4c2d140d98bc2162a043c055030a01a415080b30376075401084dd0a86104c1d8952f027e0fd406c8095011e066c29f808723a1036602a81850542150c20983b1166e010c09f843d0d9a04a4414854f09de16542d287bd08fd01a60c2804308c204fca9783c906ea053420f805500420a942a18069081603aa034c13f03aa061402184612a5e0f3c10694a30c0201542a183c906ea04ec98e802125ca107421083d1083e099c1fa83f1054a20a414f82b9279e101406c85ad0ba241dc36687250a2203c42978069031253d44ad890d101e50f2034c18900d218c4488895d0ef61b2c6e48dcf28e637620eac04300420a5a09fc04300aa00840ee8de3031a04fc0ea41ddaca2031209fc18d03ba04fc1638ee483bb0b2420c41d58aba3b6a0e3d52f021106fe02a8413083a0cfa0c2c04300420aca0bcd52f0122309209fcf47031a4532081c3ef0a9d0396312936e81b73fcc94f8122819b226424040b98cf202e2043c5e927c901ee59f828716a5007e02583cd280d003671b800d03e6082c103839304f2007c1d881dd01b6035c06f8025030a2064066838d0f720a9c2a782810d9e45fc89d9163042a57ea00fc20703e61dfc21681af08ba0f6cbc781d506d61bf42cc844e801b00340d68179027e07dc00f88fb07b6))) (q (ReplayFast.packedGroup 6 0x3f84b47827722b50226945928f007e009c89380ad00ba239c13b90ed073e25d203ec04f0eca01f2038d1d1214e1aec33d869f006222ec4aa86c30d8a124403891e08063429c06a80311ffd01f6033817280e312a42588573238d00e68e8803f214e018c015807122b601f404488e721da465456b81fd0096429c0158039117102268e891d70cf6256203ec07122b600fc392802702e602bc2098411094a465408480272c3a0ac2038c317052d01760218475008b18ac0a480ec807f414c85380271ffe0a5c0b98045007e01747b480f300e2010c23a91e32536220c0a48d790e9901c601382b1068659c411c90ed2a860ce445f405d852e00fc013827700e100fe14b90a7004e475c01f823904b201c47b4403f807e471c8eb90a70cf63ffc018805d1ed203cc02484b5028d017614b802700ba09ac038c34300df009c021892108e9017685391d70cf63ffc0188092807f429c8eb867b1ffe00c414b919504ae00fc7b480f3009201bc832807d00e212a402e857323c101f6853919504ae3ffc018808880df095c018818b00dd01768eb919504ae29b450788b8807f429c013803f09964d0c049404583ee414c7ff80a70e4a009c8e880f90a1601147b4805d23ae0cac8e3803f232a095c08090ed04d6003e0078b1e80bb01147b490531ffe474407c80a7069643b4080823d2329011682991d10a163ffc07c80a70e4a01148eb805d20a63ffc8e880f9004e471c55b84ff245e2dba02ed1d11d823b14346805d047208fc6a690ec80bb414c7608ec50202045c87640458cf61a7c12c84b7017900be021805c804f009c0178f69018201f48eb8fff008a429c0189053232a0634037c08914f101762a18474805f03040228173004e414c7ff80a7005e03c409091d100ba09ac19d81ad21da465408091df0762144426680d12376206403740d1861207142228c7480bb00bc09091d1018201140b9802720a63ffc05380f101a243b408091df0216491c1c7805d28d611d2085c02f01e2009c8298fff014e030409091d101a243b408091df02161cdc037805d805e030401390530086206417391bb06120172085c6b1052a149a068c02f02424744060802720a62a64ab491df0d6e142c2958d20818301f48eb8045214e095c8ca407d808a429c0688f6900fa09548ca407d80fa00bc06090ed04da009c02281730a1a19cc7ff90a720a6029c0788170818303447b4807d0d16478402290a7047e030401390531ffe011485380d11ed208fc43c810a81a3047406891de823b009c829802f069643b409091d100fa1a3413b91c71ffe01140b9809b128a047418491bb05a211d491696e30dc1047627f8d9681a301f434691c71ffe00bc09091d109fe0d2c876802720a60c346cb407d808a05cc0fb802f1d823b1408b90ed00fa08e40d682771ed2465406891df0dfa2514353835b049a0ec40c392472c4a0d4c36c40d1804e414c52b8ffe80fb009c8298ec51d8200bc08b90ed008a05cc0688f69024216848e8807d23be14ac186850b1b3501f60fb86fd0d4e4a8c1ad807d12dd034601390531d8a3b04017811721da01148538fff047e03448ef9543118a21f4085c29f14f1034602290a71d8a3b04017811721da08fc0b98fff004e414c4a292a3254238dc25484752de24a1443c91e1018322cc34240b9809a0c346a140459d823b14022868f04d202e487640459ffe01147b48029004e414c024963120ca0104060802f01e2475c06880b921da0994109810b050e01c2085c0a707d5034608e810b024e009c82980451ed201240608fff014e03c434d8b67238e12d4b78887710f2222c48d80d1266247442a58475038a20648dd41278a12042c08ed1df008a3da47ff802720a603c408e90ed01720c3434d868f238e055c8eb411da3be0304017802720a6099492f9127060e33aa085d63120ca0104017809b0e6e02e487682650d66084c02a836902fa206402f8474817301147b480c11ffe00bc013905301720b5c0ee912681733ffc0228f690052009c82980492c62419402080c1005e03c4109836f04e647841b491950922475c8bc80b90d4219dc1be873f238e089400f88bf095225a43aa8892808b0114060802f04e233aa022c0f1004e414c7ff80a7018200bc09091d1008a43b408091df04e20bfc184912723760b5c1d8851108420b9a080c04d061a35a2022c02f024247441388fff004e414c078925f008a2a6489391d723be061428583370656471a074c0e9238d03060da802f02020154085912701823da409091d104723ffc01390531d8a0474022814106d243b48e3919505fe13fc6c083ad07420ebc5ed8d6d05d6366208ec02f0202042c89380c11ed204848e8802720a6475c0c291df1532092a080c02f01823da409091d104723ffc013810120a5042e01780c11ed204848e882391ffe009c82982d702030fd419b91d7027a471a060c4e723ae08e402280858da243b2022c68f1d823b146a6402f808a43b40178239010901160178045052d00be013905322b600bc8ef82fb0182475c675825d232903068ad80c121da0214067c243232903067608ec504d20a5a049d2b521d902265718878810b009c829802f23be456c17d954301e24a3c46d8335066101160138084805f0a5c01790ed05661acc99d8ff32cf500be14b8027024600bc013821d0251) (q (ReplayFast.packedGroup 6 0x2bcc5e687232d1201fa00fc2ab0865006e2229194801f000c0138b5e8007000c030915a800700c47b4800320a600048ef800f255611bc1388172801f3ffc08791d0800703d47ff4001803647440008029001e04547b44001800600040158027005e099400f402f80060004013915b005e0bec17782f9008e414c89381bf2375000e87680030052456c17a802f804e2cea014d15b00360462001c001004e00cc001801f80ba0e7a001c033001e3da400d91d1005e00ac13991d7096e007c829945f0202190c0018462803f006c8e8800f1ed200ac13991d7096e46540198001005e3ffc0148457244e007c185912706fa01ba019c00f1ed2006c4e0400f800200ac01380388003006c8e88fff021e003c01580271d823b140198f69007a0004876826708e64bcc94f85d3043655fa000c02b00663da401e800f003647440178027000209c4b4797410a7500067ff802f22b60bd419688df11ba2304432864700023b7a019cfff00364744017802b00c600a401990ed006a456c1af84a909660a6201ac02b05ae00fc8934033801e3ffc00d802f00561c94013803322b60b5c13288e7253e449c58b95750d6e0c1404b91bb02f600d42178727164900d600d91d123ae00ac762832b01d100ce02a8027062e0cd45af400f9ffe006c8e8802f00561c940139053014e142c07c80b921da003c7b480490156449c16b915b05f6122447080d2801f07cc01e8267001d006e00d8f69038e465200dc01b22b600ac0138033087a01541fa91d7006a414c026847300d243b2026c00927c211d201ac02b006600f40f9804f02224a6c00484748067006c1598033009a00d4876404d80563ffc01e801b22b600bc0138ec11d8a099c029847325e6332c2e984a90996475c8e386792a8a2554471906120a6019c0b68b18806b006c7ff915b05ea009c19a810d166900ce142802b0036456c1fa91d70d3e00cc133919521da0134829806d23c200d44b5928f207a3f84037d1bb22f20f24209406d805600f414283f523ae465413390ed009a414c0278067004e0dbc1b593471551013617a869f005e00ac0fd8ebf1d86410402688bf1186231c947928312aa255c46d803523c20dbc832836b22f20df409881f106a219143268741048e551439587290f361e7424b81ef00da251c44d88d513760b54ad880f7066101b60c1816a8067006c8ad803300c304347ff4033805e009c19a8b1a803700ac013801b05ae00cc7b4803984e201bc1cf40338056006c92f81f31d823b1403180330086218c23a892d0c2616542cc819d00c2044494d40338056006c01c82d68037449c00d8f69006200cc013834300bb00bc01580270086103423a91e301960524592403f805e0fb40548ffe806700ac00d8f69005e09cc13291950c2a43b40c6804b0602088c462887d00620314036807502aa00b42548893238d00c60838ffe803700ac1388fff004e01bc1cf803d005e07cc7608ec5036a0dbc8f0803120a60a4c027968f068a174c26b84c50036064424893a50b5611d49cb8d2e806302a4015849301ea23444438032805f00ac0138239005e414c018803f00de0e7c7ff82d7014e449c24988d1110e01748e880f5006702ec0199517238d017624988d1110e029c28580f901760004055403f806200ac01f805d05ae449a02ec02b005e414c01f8f69019a3ffa01fc2390a721a3c2824031a2b608e40188f69232a097412191d72aca43b2018d15b04b64652017c239005e3da4018827b22b500c60178f690062239c04240318a0a00be11c802b004e3b0476280311ffe00ac017803f0472009c037839f05ae449c05491d1007a013c04e90ed24aa2344443824b23ae13448e3803309fe02fa01fc027047200f4b47804f013a174c7608ec522b60acc033816d1632033c876402f847200ac0138ec11d8a00bc018d29f043655d2017c02b0472009c027803d013a135c12591d68057429c01f802b047200bc7b4829700de01f2017c25904a208fc038402b852e00fc0b98031005600bc01cc027056100c6352869f007100ae7ff803f214e00ac8eb88e721da00c445f88b32a5500c68ca803f02e602bc02e8f69214e552c148837906fa46ec8bc8987026e06340c980c4805701747b490a71aae015402e8f69214e47cc45c887d006200fc0b980af0056009c04490ed24ba302a044cfff004e012c083813300d900c635d81731ffe01747b48031007e1c94013808921da041c3ae84a90aad022623a879110c2217c3e580af004e3b046058cfb28261244a7991e10fea351202ec03f00ba0e248eb869f232a429c01382b1045202243cd91e28113429c33d803f232a01740278031004e07fc458928f0e260d0c13590ed08f20a4489391bb15521b9c0e480892c624192044c0af009e009c7608ec50076019c097813722f20df4b91834d23c20ef429b86330fea21843d887a901c901f60138342806300fc85391950062093c12b823d00e3456c01cd1d711ce43b2018c1b5232a00fc01c8f69009e429c013803b00e2475c03e88b1006202b402e8277013a0e7c2688486806300e47b4803b007e013c157806721da04bc09b917906fa02248ad8fdf117e00c494195788113013c01d8067004e09dc0a5809880fb01c48eb80391ed200ec01f804f251e0224157806721da00ec8ca803f004e01f41b691790296) (ReplayFast.packedGroup 6 0xf82014c0a9020a039c0b48049015a02ac22588cd02a621a40148047169d012605680ab019e08240f38135018a2dd44c688cd16fa4cfc0b793b513c20de40d18029074a2d2ca2880490b7a04ec5bd804b011a03b4234410583820592056c0ad015208849908188815b02b4a978105018902ae10780ab030207640838068821702148d04107a4ba2c4a082c1e724ba2d12080c22101cd03fe2e5804a81fb003c58740b3829e02a2014c0fd005254bc06281d9016503f65c08221016503de07b81e0801300240b340fb801207d2013c009004d000e004800281f3002475240f38012050a06ec00901b903be00480fa81db002407740e9801204aa072c0090461038e00483b481c300240d940d580120c8a069c00915b103460048b0a819f002421a40cd801215ea065c0092bf5031e00483fc8187002454f40c18012295205fc00916a902f60048d088177002417340b980120ac205bc0091a0902ce0048b60815b00245a040ab80122d8a054c00916bd029e0048e1e813b00244304099801238c204bc0091a15024e0048c4e81230024683408f8012343a045c00917d102260048bb2810b002442e4081801210ca03fc0091b1101f60048c9a80f7002421840758012370a039c0091c5d01c60048e2280df10fc169826280db04ec036936316fa30cc1518cc280db2dcc61382a3196101a6004820080cf00940d8819f016d01960d78429131d01860048e1880bf065c8e6405d85660f8402ac6950e3101368a9881922c1010e15383e700850016004885d0009012e026952f018a12b4025404da4ba54bc147804b8012384a024c777074a4cfc1f8874f05162a2c2998e5c808f1ddc1d28aa52961011600488610009010e3858000807f5af479e40398012017a01ac1b5005b24fc00c4021801237aa00ec009003a4a2408d401d842a54bc0048021005a007460c80090e4a387c718870f006a15e42e8822d0342384a01ac0090e1e23a441d882902861dfc49f81b512f250c404d81610f7e035c1ad8ef88043002407380210e1d00b600488e90e1e20a49de80090059007600488e90e1e20a400e93bd005b17aca9789790285007600480e70e1e0074010ca8d03be326c4c680b2803b54bc00488e9003a206c0738829018a0084194839680430024474801d1036008400488e90e5e1cb400e870f107620a421881c325b64e9a010c009003a10b40a180090e1e20a49de872f0e5a20ec2ea81c325c1006e00495928033035c0b04009806a015400d8253067614e434c81d300320024022802d00425b4403287b9007d00d6022801b04a60cec00c8009005a0084b68806500721d14a978151083a015414183a700f1006600d8035067600840048055003206d40de804106de089a01ac0450042002400880548033011401680092e8e0114016801b00ca107401c833b00120084b68952f00aa06f4019833709ea00640908ab3012205e472a81db01fd006600d833b00aa00240228021037a0cdc0e98019000900c6296827c80370024032801b004201140169747006200d402a8039037a25f406181d72a5e11c201fc0390f8100c60108030806b008412980350086011c0168753003601540de8637007e161436b87b9033205440f280ec808f00b442880212da100fe0588557036d00d602a82df04a5006e004801b00aa0b7c235401b80ca00e40048253008a00d40da801b06de03643e0401b808a082c106825304e20024002802d2946254c00d403d893e3b9c48c82d31f1900e60a48421005900d60168021045500ce0f481048037015400d82de805f08dca51402d804254bc01a80e700aa00bc4148039007a0cec03281b5005a00fc01996730e8a0e9c03c8f7d01f900fe0cb80550f825c14212803f00f100b602a8283005a065201fc3a7075212aa019c35902e62de4019403d80ca00bca97803501ce229c01781972a5e00d402a8427011d00e6ad5802f80aa00e402a8043005e06f4016802f0762104c188853f27ca031c80740398012004201ac009006300c423540338f725d8c035403180863c02017c1f9211d00b609c805480571f2c422826102b1009e1f883d707f9007e1a783e8803301540f4801909e20b4c0cd8f8c8033006402a401b80aa08e41398265004207a400cc01900360b4c7c691f7240644040ea802d096a012c1b7807320d221dc325836b2311006e805901d202e3b9c7e1867f096a00b402586a12789006602a801905a6063477340199f1a07540c5836f20d1003ea978176800754bc07d40018036003c3098003004e3b04762802b000209bc5af805510a611648f195d5224e020403d40018002003c001802716c6052407040018036006400780030002477c01387df005e478c00f874c805f206400488588057006c00c800123be10f401587df005e20e42c991e2805f00640018027170d00ae001800f0c56062400786130006009c1378b8880534974588401f82922d7a00dc0032376009c00d806516bd0066013800f0006220c00c91bb00362d7a00cc019001e220c71b843709f6003a00cd25d001f11d40048027001e00648ad82210641006600091df08ea003c00d91bb1032009c760871110ba217c39b9195003e2954014843702f65e7c01580c5031a186400c8f68805705ecb1d93db0baa48843918a99011609dc13880e3026e04fa014c4290fa2)))) (q (q (ReplayFast.packedGroup 6 0x4a2400e81b50b9e0a5449f8009274e037c0ba808501c2262402380092512068c94d8295274e169c06f85270376185c04680850a5a2d9c00c815d000a54242e780e1131206d4025816f02ea007449f81c101e20104033803d07ce009c0c680328033068c94d801d2291005e0d1929b2c06000a004c017019206d4004802d0251005e0d1929b251200740da8085003207ccb3b82a3002e0b5c012836f0176213c06c8273008a00cc1f3806f1bd1005e0da81a3037607cc49f801680334a2400c81f7003605ca00cc019006a038200cd28903464a6c00e8085007e00240da85cf052a24fc4c4801928ae3ed40334009834606ec30b929b251200740da85cf052a24fc017804b010a00ec090811f01c24924a2b89890012011e01f815b00cd00fe15381bc801301041dc80670012520a01dc02f009606d449f80030192025400c8052805f068c94d955a804f00740368c38804b1364264817b0101008e0f98160803f006c0b04013ac7e06d40a6893f004a24742d3808707e20a5406b9233014a004c92e819705b20b6c1ef80030252014c11c80950a9e541c1a38819009a401485680f700bd006e32d86690e31002e8d38f5e801309cc05d400780120a5a001c003036a054c01d8007009e0324b47816101ae01440794007836a014400381b502a6057c00d80030076018c03b8051027603240d18423039a5364497859902c616a40bd812909ae14bc00f809d01de002c8a8401f8f7a1da41b780468037014400e401786aa058200ad03f1fca42448b580f52af9002e00e80d30016005406281e7070a023a00ac31d018a0e1404c400b81a6007407d85af29fe257c450818f0189000e005800300a603240da81ed005a00a2005c1b500a2001e0a980f28007014c02880c9036a000c0a6815302b6001c00580eb005e0fbc06480af1de2549c0118369052d002e0038015036a000c029807700a2032400b839b00b2002c14b836f02a61154013801b04b6090c7928f1d0fce3c8a005c053080e0b6c0054007800e002c14b4007803e005c02981b5019200541cd893f0052035414d81530b9e01940778db100a20dbc108841b0146001a00fc01f00a606d403b803e802b06d40298077002a00fe02c929f0736197402e4015838e00fc02881b502a6000c02985cf002a3cf478b801707920194226839b1e72033449f837d00520794045403f80a206d40a6815302b6057c0018053019203ac1f7802f2a4e071c79e8f171dae113401380dd10b608f4b1a8f051e8208d42818f46805f014c03b82b3002e12f494f801f838e005200bc1b507c20da40174015836a054c0018053002e14741b4836f10c601dc02880c9002a3cf478b8f491e7211341be873f003e0f0c79480af07360b6c0118f47127e00fc0344015836a115401382431e323c94769873f021a00a402a8379002a01ea02acf1d1e3201e400f80130786008c0578f14804f054c67280bd011200a40ed8093002b072c00a402380f6030c21c401788260acc26083e0800f06d40ad814d00a6032400381030aad001e0da8153025a00a405881ed0212001a00ac93f123a0582005c00300a601dc1f08ef107920dcc004c691008d000e00482b300060f82004c1b502b6014c06480af0736087c00540038d2a01dc0da836f00120054001815300a20154a8486f326be021496d921101e500560da805300ee5cf4005839b05660f8425e836907a5002600a800903da00a4029807700a203240da801d02c2021c1cd81a705660f840dd8055097a17ac378823326be009c085401583da0054014400983da00a40048015927e002a004d63f019204440dd85eb03da00a41768315025a1104029807700a206d41cd82b307c2593c1b4801501b64314ab194bf0d6e1ad4b4c84e1104e1f040044015888201dc0288082801754bc0118441001636c4029805700b2005403b805100b6024400b8083803a02740414091803a11041ce829d0182020e072915121c609147af405b80a200740118441036a36c4029805700b2016c1ce80c106d208ec04b405b8006005e028801d00a6016400b8077036a54a40af836907c20f5402d8085047603e202dc051003a014c02b805b00b21dfc9af8c4d0b561ed42e881a509ca02c4041402380a601642808395004600a406382028047014c064800b002e0fbc096801500a2153c01180f280ef06d40a9928900a203ac0da807706de054c94480f1013d01de9d280910bfa17c42fb86192bde01da029c123022600a2028d29b0bee02440d486130c4617f403b929b012206a42fb952f24ba188c06481b510c60da40888051007202a401481ed02260c9c02d8057015616ac0618203072a031a028d29b012254bc02885cb00720282028d29b0122014401c802880a3184c31c929b0bee188c0648863022201440278053036a06a41b4952f24ba03c4050854701e2030c220839501a2031c05a40a9836a218c94d8091019204440d483690bee54bc92e8623007200a40f6811300b6015c02c80ab015216aa055c5cd27e203ba054c0c3004e080a048c1a9034e06d422488630982084c12082b2805703c4079862b00560622041c04b016e02f4048808301c618149b0409f81e618ac04f402786d20e54013408d852a34fa024c7af013a44741c04029841e00a49448181016603aa014c02901fa02a2023c297113e) (q (ReplayFast.packedGroup 4 0x4840184007a512068c94d8001249216a40018017000a173c40f82d9013a16643de81b502b6068c0dd86172c6a000c00b81ad00024c8403c893f045e068cbbe929b01ce03140f3807f00c2025c10b83a703d5001600180170002068c0e8842d249216a42cc93210376185c9448819013650c4005950902e6491c1ad87bf097d000e00081a303a210b492485a70b325df499081bb0c2e4a6c944801d036a0a5404685270a5a012cbd788190e5e1cb4001815d001600fc00481ad000a05cc0fb81c3000d002e00081b503e601040e7836105ad00260d1929b0002074414a92490b4e14b440c85270376185c944808d0006057439781b52f5e012c21685992efa4c8400e803f035a00140b992db000f03bc0bf800a800b012c9f786df01de002a001c0010346074414a92490b4e14b440c81bb0c2e06d4944808d2f5e4a6c00e8003019206ac1b0800d040e11ec0098007002a11440744001a512001400080d7036a24fc0048011803e05ca004c1b5127e0e6a002c00101ae06d449f80228003068c94d9289010a001400e81b50b9e0a5449f924928ae03840bd8989001201041b48067039e0a9c065801106de497c0009101231246d405d80d900d601bc1be80748013068c2e780e11312515c94d9289010a06d400e8295127e011a002c1a32536) (ReplayFast.packedGroup 3 0xa4062814503ae01f2002c0b900070004a97802a800306d449f800101ae008c00081b5127e0e6c49f92890002035c00881b48003000499081a30376185c94d9289003a06d414a924928ae07442cc85a70b52000c00b8005054e02ec003803f02e60274b9a8219254e0dcc2b787af0012136c14081b6800f000c00b8005017649242d48599036a068c94d928906de002c13987bd013900160018017036a00140f9804105ae073a002c003002e06b400281a3251206ec0da893f000e0d54008400583464a6c94485cf000249242d48005103e027400180170b4e1664bbe81b5052a24fc02480370012049426d90788013))) (q (ReplayFast.packedGroup 2 0x152c0144001800200a2004c00f000b001400480290006333c03e8cad008600e2004c20f03c601f2003c0090c5654bc00381888007002c001802900720022005d52f000f03c40034005820201f2001c0050016137400294e514de36c430c86952e16490c00181a32a5e001a005c249052d0026a9780f2800f) (q (ReplayFast.packedGroup 1 0x3140f28208800754bc0798009000e38dc001800500e6026400580bf001a184ca518020801b20a430992f10c7a50ac07f800d00e2029c1898060801b) (ReplayFast.packedGroup 0 0x50002000a002c0032a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39625 : (runProg 6 (evenMask 217) (s39625,get4 s39625 0) p39625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h87 h90 h92 h94 h102 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3208 u94 94),(R (R Z7006 u70 70) u94 94),(R u1 Z3 1)⟩,⟨Z906,(R (R Z4107 u56 56) u120 120),Z7844,Z906⟩,⟨Z1580,Z5009,Z1580,Z1580⟩,⟨Z2329,Z5745,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3372,Z7417,Z176⟩,⟨(R Z1040 u92 92),Z4548,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1749,Z5247,Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R (R Z5863 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3591,Z7563,(R u16 Z361 16)⟩,⟨Z1161,Z4750,Z1161,Z1161⟩,⟨Z1959,(R (R Z5369 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z6779,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z3818,Z7719,Z565⟩,⟨Z1371,Z4895,Z1371,Z1371⟩,⟨(R u43 Z2212 43),(R (R Z5543 u87 87) u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3033 107),Z6871,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3260,(R Z7073 u94 94),(R u65 Z30 65)⟩,⟨Z958,Z4236,Z958,Z958⟩,⟨Z1602,(R Z5031 u102 102),Z1602,Z1602⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5774,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z192,Z3434,(R Z7454 u94 94),Z192⟩,⟨(R Z1089 u87 87),Z4600,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1819 107),Z5276,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R (R Z6068 u70 70) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z398,Z3641,(R Z7598 u94 94),Z398⟩,⟨Z1209,Z4794,Z1209,Z1209⟩,⟨Z2038,(R (R Z5399 u56 56) u120 120),Z2038,Z2038⟩,⟨(R Z2785 u102 102),Z6801,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u45 Z634 45),Z3866,(R Z7747 u92 92),(R u45 Z634 45)⟩,⟨Z1418,(R Z4929 u102 102),Z1418,Z1418⟩,⟨(R u107 Z2235 107),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3075,(R Z6932 u70 70),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3288 u56 56),Z7125,(R u65 Z69 65)⟩,⟨Z993,Z4336,Z993,Z993⟩,⟨(R u16 Z1628 16),(R (R Z5053 u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2490 49),(R (R Z5803 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3501,(R Z7491 u92 92),(R Z272 u14 14)⟩,⟨Z1106,(R (R Z4693 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1866,Z5300,Z1866,Z1866⟩,⟨(R Z2649 u56 56),(R Z6586 u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3712,Z7629,(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1251 u87 87) u120 120),Z4839,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2064,Z5444,Z2064,Z2064⟩,⟨(R u49 Z2908 49),Z6822,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z724,Z3892,(R Z7775 u94 94),Z724⟩,⟨Z1468,Z4954,Z1468,Z1468⟩,⟨(R u43 Z2252 43),(R (R Z5668 u56 56) u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3104 u92 92),(R Z6956 u70 70),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z139,(R Z3316 u120 120),(R (R Z7248 u92 92) u94 94),Z139⟩,⟨Z1009,(R (R (R Z4408 u56 56) u87 87) u120 120),Z1009,Z1009⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5208 u87 87),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2513 113),(R Z5837 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z341,Z3550,(R Z7528 u92 92),Z341⟩,⟨(R Z1143 u94 94),Z4724,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,(R (R Z5323 u56 56) u120 120),Z1887,Z1887⟩,⟨(R Z2679 u120 120),(R Z6725 u70 70),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u90 Z505 90),Z3761,(R Z7659 u94 94),(R u90 Z505 90)⟩,⟨Z1293,Z4865,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5499 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2979 90),(R Z6848 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u16 Z787 16),Z4046,(R Z7792 u94 94),(R u16 Z787 16)⟩,⟨Z1521,(R (R (R Z4975 u56 56) u87 87) u120 120),Z1521,Z1521⟩,⟨(R u45 Z2309 45),Z5701,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3169,(R Z6979 u70 70),Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3220,(R Z7016 u70 70),(R u1 Z18 1)⟩,⟨Z921,Z4120,Z7852,Z921⟩,⟨Z1584,(R Z5013 u102 102),Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R (R Z5749 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z180,Z3380,(R Z7425 u94 94),Z180⟩,⟨Z1050,Z4566,Z1050,Z1050⟩,⟨Z1756,Z5258,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z5867,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z3599,Z7583,Z365⟩,⟨Z1165,Z4773,Z1165,Z1165⟩,⟨Z1996,Z5377,Z1996,Z1996⟩,⟨Z2751,(R Z6784 u94 94),Z2751,Z2751⟩⟩,⟨⟨(R u16 Z577 16),Z3842,Z7729,(R u16 Z577 16)⟩,⟨Z1385,(R (R Z4899 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u43 Z2217 43),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3042 107),Z6877,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3264,(R Z7085 u92 92),(R u1 Z36 1)⟩,⟨Z970,Z4246,Z970,Z970⟩,⟨Z1610,(R Z5035 u102 102),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5780,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3463,(R Z7458 u94 94),(R u1 Z200 1)⟩,⟨(R Z1094 u87 87),(R Z4632 u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1837,Z5283,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6316 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3656,(R Z7602 u94 94),(R (R Z403 u70 70) u80 80)⟩,⟨Z1222,Z4802,Z1222,Z1222⟩,⟨Z2046,Z5409,Z2046,Z2046⟩,⟨(R Z2809 u56 56),Z6806,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3875,(R Z7754 u92 92),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1422,Z4934,Z1422,Z1422⟩,⟨(R u107 Z2240 107),(R (R (R Z5581 u56 56) u87 87) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3079,(R (R Z6936 u70 70) u92 92),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3296,(R Z7136 u92 92),(R u1 Z89 1)⟩,⟨Z997,(R (R Z4356 u56 56) u120 120),Z997,Z997⟩,⟨Z1634,(R Z5194 u87 87),Z1634,Z1634⟩,⟨(R u49 Z2495 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z309,Z3512,(R Z7503 u94 94),Z309⟩,⟨Z1110,Z4698,Z1110,Z1110⟩,⟨Z1875,Z5305,Z1875,Z1875⟩,⟨(R Z2653 u56 56),(R Z6598 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),Z3719,(R Z7644 u92 92),(R u78 Z486 78)⟩,⟨Z1266,Z4846,Z1266,Z1266⟩,⟨Z2082,Z5453,Z2082,Z2082⟩,⟨Z2942,Z6827,Z2942,Z2942⟩⟩,⟨⟨Z764,Z3984,(R Z7779 u94 94),Z764⟩,⟨Z1503,(R Z4958 u102 102),Z1503,Z1503⟩,⟨(R u107 Z2272 107),Z5678,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3121 45),(R (R Z6961 u70 70) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z160,Z3320,Z7289,Z160⟩,⟨Z1019,(R Z4484 u102 102),Z1019,Z1019⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5214 u102 102),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z5847 u56 56) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3557,(R Z7533 u94 94),(R Z349 u87 87)⟩,⟨Z1149,Z4735,Z1149,Z1149⟩,⟨(R u45 Z1892 45),(R Z5335 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),Z6735,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3773,Z7684,(R u43 Z531 43)⟩,⟨(R u90 Z1341 90),Z4871,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2176,(R Z5521 u87 87),Z2176,Z2176⟩,⟨(R u90 Z2987 90),(R Z6852 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u16 Z797 16),Z4062,Z7803,(R u16 Z797 16)⟩,⟨(R (R Z1540 u14 14) u26 26),Z4992,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2315 109),Z5705,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3179,(R Z6984 u70 70),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3236,(R Z7027 u70 70),(R u65 Z22 65)⟩,⟨(R u90 Z927 90),Z4208,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1588,Z5018,Z1588,Z1588⟩,⟨(R u109 Z2358 109),Z5756,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z184,Z3412,Z7433,Z184⟩,⟨Z1064,(R (R Z4573 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1781,Z5268,Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z369,Z3608,(R (R Z7588 u92 92) u94 94),Z369⟩,⟨Z1170,Z4781,Z1170,Z1170⟩,⟨Z2018,Z5381,Z2018,Z2018⟩,⟨Z2759,Z6789,Z2759,Z2759⟩⟩,⟨⟨Z593,Z3848,(R (R Z7735 u92 92) u94 94),Z593⟩,⟨Z1401,Z4903,Z1401,Z1401⟩,⟨(R u107 Z2226 107),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,(R Z6886 u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3270,Z7094,(R u1 Z41 1)⟩,⟨(R Z984 u87 87),Z4280,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1619 u87 87),Z5044,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2456,(R (R Z5784 u56 56) u120 120),Z2456,Z2456⟩⟩,⟨⟨(R u65 Z233 65),Z3488,Z7465,(R u65 Z233 65)⟩,⟨Z1098,(R Z4646 u102 102),Z1098,Z1098⟩,⟨Z1849,(R Z5290 u102 102),Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R Z6416 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3680,Z7608,(R u1 Z414 1)⟩,⟨(R Z1226 u56 56),Z4810,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2050,(R (R Z5413 u56 56) u120 120),Z2050,Z2050⟩,⟨(R Z2834 u120 120),Z6812,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z3880,(R Z7762 u92 92),(R u109 Z663 109)⟩,⟨Z1432,Z4940,Z1432,Z1432⟩,⟨(R u43 Z2244 43),(R Z5585 u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3090,(R Z6941 u70 70),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3303,(R Z7140 u94 94),(R u65 Z116 65)⟩,⟨Z1001,(R Z4380 u87 87),Z1001,Z1001⟩,⟨(R u16 Z1639 16),Z5199,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2505 49),(R (R (R Z5824 u56 56) u102 102) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z322,Z3524,Z7511,Z322⟩,⟨Z1114,(R (R Z4710 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1879,(R (R Z5309 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2664,(R Z6716 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z496 78),Z3735,(R Z7651 u92 92),(R u78 Z496 78)⟩,⟨(R Z1278 u26 26),Z4856,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z2098 u102 102) u120 120),(R (R Z5469 u56 56) u120 120),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z2960,(R Z6840 u92 92),Z2960,Z2960⟩⟩,⟨⟨(R Z774 u80 80),Z4012,(R Z7783 u94 94),(R Z774 u80 80)⟩,⟨Z1507,Z4963,Z1507,Z1507⟩,⟨(R u107 Z2276 107),(R Z5686 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3141 109),(R Z6966 u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z164,Z3326,Z7406,Z164⟩,⟨Z1027,(R (R Z4500 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5223 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,Z3577,(R Z7537 u94 94),Z353⟩,⟨Z1153,Z4740,Z1153,Z1153⟩,⟨(R u109 Z1931 109),Z5353,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z6740,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3797,(R Z7693 u92 92),(R u107 Z547 107)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R Z4879 u56 56) u102 102) u120 120),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2195,(R (R (R Z5528 u56 56) u87 87) u120 120),Z2195,Z2195⟩,⟨Z2993,Z6857,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4080,Z7825,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,(R (R Z4998 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R (R (R Z5728 u56 56) u102 102) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3189,(R (R Z6997 u70 70) u92 92),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3246,(R Z7031 u70 70),(R u65 Z26 65)⟩,⟨Z944,Z4220,Z944,Z944⟩,⟨Z1592,Z5024,Z1592,Z1592⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R (R Z5764 u56 56) u102 102) u120 120),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z188,Z3418,(R Z7448 u92 92),Z188⟩,⟨Z1076,Z4580,Z1076,Z1076⟩,⟨(R u43 Z1792 43),Z5272,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),Z6008,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3632,(R Z7593 u92 92),(R u16 Z373 16)⟩,⟨Z1203,Z4787,Z1203,Z1203⟩,⟨Z2026,(R Z5392 u102 102),Z2026,Z2026⟩,⟨(R (R Z2781 u102 102) u120 120),Z6795,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R Z615 u92 92),Z3860,(R (R Z7739 u92 92) u94 94),(R Z615 u92 92)⟩,⟨(R Z1409 u92 92),Z4925,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2230 107),(R (R Z5563 u87 87) u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,(R Z6893 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3277,Z7110,(R u1 Z45 1)⟩,⟨Z989,(R (R Z4300 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1623 u87 87),Z5049,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2483 u80 80),Z5788,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z263,Z3495,Z7480,Z263⟩,⟨Z1102,(R (R Z4678 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1858,Z5295,Z1858,Z1858⟩,⟨Z2626,(R Z6553 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z455,Z3690,Z7619,Z455⟩,⟨Z1241,(R Z4821 u87 87),Z1241,Z1241⟩,⟨Z2056,(R Z5420 u87 87),Z2056,Z2056⟩,⟨(R (R Z2838 u87 87) u120 120),Z6818,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3884,(R Z7771 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1437 u26 26),Z4947,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2248 43),(R (R Z5659 u56 56) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3100 u92 92),(R Z6947 u70 70),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3312 u120 120),Z7149,(R u65 Z126 65)⟩,⟨Z1005,(R Z4396 u87 87),Z1005,Z1005⟩,⟨(R u16 Z1644 16),(R (R Z5204 u56 56) u120 120),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2509 113),(R (R (R Z5832 u56 56) u102 102) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z330,Z3542,(R Z7524 u92 92),Z330⟩,⟨Z1125,(R (R Z4715 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1883,(R Z5313 u87 87),Z1883,Z1883⟩,⟨(R Z2675 u120 120),(R (R Z6721 u70 70) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u90 Z501 90),Z3756,(R Z7655 u94 94),(R u90 Z501 90)⟩,⟨(R u90 Z1284 90),Z4861,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5484 u56 56) u102 102) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2972 u26 26),(R Z6844 u92 92),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4034 u56 56) u120 120),(R Z7788 u94 94),(R u16 Z783 16)⟩,⟨(R Z1514 u94 94),(R Z4969 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2297 45),Z5696,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3150 109),(R (R Z6973 u70 70) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z172,Z3352,Z7412,Z172⟩,⟨(R Z1036 u92 92),Z4520,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1742,(R Z5230 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R (R Z5858 u56 56) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z357,Z3582,Z7553,Z357⟩,⟨Z1157,Z4746,Z1157,Z1157⟩,⟨Z1949,(R (R Z5359 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u113 Z2718 113),Z6751,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3813,(R Z7701 u94 94),(R u107 Z556 107)⟩,⟨Z1360,(R (R Z4885 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2204,(R Z5536 u87 87),Z2204,Z2204⟩,⟨(R u43 Z3011 43),Z6864,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4100,Z7832,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1576,(R Z5004 u102 102),Z1576,Z1576⟩,⟨(R u109 Z2325 109),Z5738,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3201,(R (R Z7002 u70 70) u94 94),Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3209 u94 94),(R (R Z7007 u70 70) u94 94),(R u1 Z4 1)⟩,⟨(R Z907 u26 26),(R (R Z4108 u56 56) u120 120),Z7845,(R Z907 u26 26)⟩,⟨Z1581,Z5010,Z1581,Z1581⟩,⟨(R u45 Z2330 45),Z5746,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z177,Z3373,Z7418,Z177⟩,⟨(R Z1041 u92 92),Z4552,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1753,Z5248,Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R (R Z5864 u56 56) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3595,(R Z7569 u94 94),(R u16 Z362 16)⟩,⟨Z1162,Z4768,Z1162,Z1162⟩,⟨Z1962,Z5372,Z1962,Z1962⟩,⟨Z2731,Z6780,Z2731,Z2731⟩⟩,⟨⟨Z568,Z3823,Z7725,Z568⟩,⟨Z1381,Z4896,Z1381,Z1381⟩,⟨(R u43 Z2213 43),(R Z5544 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),Z6872,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3261,Z7074,(R u65 Z32 65)⟩,⟨Z959,(R (R Z4238 u56 56) u120 120),Z959,Z959⟩,⟨Z1604,(R (R (R Z5032 u56 56) u102 102) u120 120),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5775 u56 56) u120 120),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z193,Z3439,(R Z7455 u94 94),Z193⟩,⟨(R Z1090 u87 87),(R (R Z4608 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),Z5280,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2587 49),(R Z6086 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3652,(R Z7599 u94 94),(R (R Z400 u70 70) u80 80)⟩,⟨Z1213,(R (R Z4795 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2041,Z5403,Z2041,Z2041⟩,⟨(R (R Z2786 u102 102) u120 120),Z6802,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3868,(R Z7749 u92 92),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1419,Z4931,Z1419,Z1419⟩,⟨(R u107 Z2236 107),(R Z5578 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3076,(R Z6933 u70 70),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3291,(R (R Z7128 u92 92) u94 94),(R u65 Z70 65)⟩,⟨Z994,(R Z4340 u102 102),Z994,Z994⟩,⟨Z1630,Z5054,Z1630,Z1630⟩,⟨(R u49 Z2491 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3503,(R Z7492 u94 94),(R Z273 u14 14)⟩,⟨Z1107,(R (R Z4694 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1869,Z5301,Z1869,Z1869⟩,⟨(R Z2650 u56 56),(R Z6587 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z483 u26 26),Z3713,(R Z7634 u94 94),(R Z483 u26 26)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z4841 u102 102),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2067,(R Z5446 u102 102),Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z6823,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z729 16),(R Z3918 u87 87),(R Z7776 u94 94),(R u16 Z729 16)⟩,⟨Z1471,Z4955,Z1471,Z1471⟩,⟨(R u107 Z2269 107),Z5669,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,(R Z6958 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3317,(R Z7253 u92 92),Z141⟩,⟨Z1014,(R Z4416 u87 87),Z1014,Z1014⟩,⟨(R (R Z1673 u92 92) u94 94),Z5210,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2514 113),(R (R Z5839 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z344,Z3551,(R Z7530 u92 92),Z344⟩,⟨(R (R Z1145 u70 70) u94 94),Z4728,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1888,(R Z5328 u87 87),Z1888,Z1888⟩,⟨(R Z2680 u120 120),(R Z6726 u70 70),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z512,Z3762,Z7674,Z512⟩,⟨Z1296,Z4866,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5503 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2983,(R Z6849 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u16 Z794 16),Z4048,(R Z7793 u94 94),(R u16 Z794 16)⟩,⟨Z1523,(R Z4976 u87 87),Z1523,Z1523⟩,⟨(R u45 Z2312 45),(R (R Z5702 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3171,(R Z6980 u70 70),Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3232,(R Z7021 u70 70),(R u65 Z19 65)⟩,⟨(R u90 Z923 90),Z4194,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1585,Z5014,Z1585,Z1585⟩,⟨(R u45 Z2335 45),Z5750,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z181,Z3382,Z7429,Z181⟩,⟨Z1051,Z4568,Z1051,Z1051⟩,⟨(R Z1778 u102 102),Z5263,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2550 113),Z5868,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z3601,Z7584,Z366⟩,⟨Z1166,Z4774,Z1166,Z1166⟩,⟨Z2006,(R (R Z5378 u56 56) u120 120),Z2006,Z2006⟩,⟨Z2754,Z6786,Z2754,Z2754⟩⟩,⟨⟨Z579,Z3843,Z7732,Z579⟩,⟨Z1397,(R (R Z4900 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u43 Z2222 43),(R Z5548 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),Z6879,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3265,(R Z7086 u94 94),(R u1 Z38 1)⟩,⟨Z971,Z4248,Z971,Z971⟩,⟨Z1611,(R (R Z5038 u56 56) u120 120),Z1611,Z1611⟩,⟨Z2435,Z5781,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z206 1),Z3464,(R Z7459 u94 94),(R u1 Z206 1)⟩,⟨Z1095,(R (R (R Z4634 u56 56) u102 102) u120 120),Z1095,Z1095⟩,⟨Z1840,(R Z5287 u102 102),Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z6334,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3671,(R Z7603 u94 94),(R Z404 u80 80)⟩,⟨(R Z1223 u56 56),Z4803,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2047,Z5410,Z2047,Z2047⟩,⟨(R Z2810 u56 56),(R Z6808 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 Z657 109),Z3876,(R Z7759 u92 92),(R u109 Z657 109)⟩,⟨Z1423,Z4935,Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R (R (R Z5582 u56 56) u87 87) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3080,(R (R Z6937 u70 70) u94 94),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3297,(R Z7137 u94 94),(R u1 Z91 1)⟩,⟨Z998,Z4360,Z998,Z998⟩,⟨Z1636,Z5196,Z1636,Z1636⟩,⟨(R u49 Z2496 49),Z5814,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z310,Z3517,Z7507,Z310⟩,⟨Z1111,Z4700,Z1111,Z1111⟩,⟨Z1876,Z5306,Z1876,Z1876⟩,⟨(R Z2654 u56 56),(R Z6599 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u90 Z488 90),Z3722,(R Z7647 u92 92),(R u90 Z488 90)⟩,⟨Z1267,Z4848,Z1267,Z1267⟩,⟨Z2084,(R (R Z5460 u56 56) u120 120),Z2084,Z2084⟩,⟨Z2946,Z6828,Z2946,Z2946⟩⟩,⟨⟨Z767,Z3988,(R Z7780 u94 94),Z767⟩,⟨Z1504,Z4959,Z1504,Z1504⟩,⟨(R u107 Z2273 107),(R Z5682 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3134 109),(R (R Z6962 u70 70) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z161,Z3322,Z7399,Z161⟩,⟨Z1021,Z4492,Z1021,Z1021⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R Z5218 u56 56) u120 120),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2518 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3572,(R Z7534 u94 94),(R Z350 u87 87)⟩,⟨Z1150,Z4736,Z1150,Z1150⟩,⟨(R u45 Z1898 45),(R (R (R Z5336 u56 56) u87 87) u120 120),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2694 49),Z6736,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z533,Z3793,Z7687,Z533⟩,⟨(R u90 Z1342 90),(R (R Z4872 u56 56) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2177,(R Z5522 u87 87),Z2177,Z2177⟩,⟨(R u90 Z2988 90),(R Z6853 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4064,Z7813,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1541 u26 26),(R Z4994 u102 102),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2316 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3181,(R (R (R Z6992 u70 70) u92 92) u94 94),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,(R Z7028 u70 70),(R u65 Z23 65)⟩,⟨Z932,Z4212,Z932,Z932⟩,⟨Z1589,Z5019,Z1589,Z1589⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5757 u56 56) u120 120),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z185,Z3413,(R Z7435 u94 94),Z185⟩,⟨Z1065,(R (R Z4574 u56 56) u120 120),Z1065,Z1065⟩,⟨(R Z1782 u102 102),(R Z5269 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2554 113),Z5872,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3613,(R Z7589 u92 92),(R u16 Z370 16)⟩,⟨Z1172,Z4782,Z1172,Z1172⟩,⟨Z2020,Z5385,Z2020,Z2020⟩,⟨(R Z2760 u56 56),Z6792,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3854,(R (R Z7736 u92 92) u94 94),(R (R Z612 u80 80) u92 92)⟩,⟨Z1403,Z4921,Z1403,Z1403⟩,⟨(R u107 Z2227 107),(R (R Z5559 u87 87) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3053,(R Z6887 u70 70),Z3053,Z3053⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3271,(R Z7098 u94 94),(R u1 Z42 1)⟩,⟨(R Z985 u87 87),(R Z4284 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1620 u87 87),Z5045,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2475,(R (R Z5785 u56 56) u120 120),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z237 65),Z3489,Z7466,(R u65 Z237 65)⟩,⟨Z1099,(R Z4648 u102 102),Z1099,Z1099⟩,⟨Z1850,(R Z5291 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6458 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,Z7609,(R u65 Z434 65)⟩,⟨(R Z1227 u56 56),Z4812,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2051,(R (R Z5414 u56 56) u120 120),Z2051,Z2051⟩,⟨(R (R Z2835 u87 87) u120 120),Z6814,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z664 109),Z3881,(R Z7764 u92 92),(R u109 Z664 109)⟩,⟨Z1433,Z4942,Z1433,Z1433⟩,⟨(R u43 Z2245 43),(R Z5586 u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3092,(R Z6942 u70 70),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3306,(R Z7141 u94 94),(R u65 Z117 65)⟩,⟨Z1002,(R Z4384 u87 87),Z1002,Z1002⟩,⟨(R u16 Z1641 16),(R Z5200 u102 102),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2506 113),(R (R (R Z5828 u56 56) u102 102) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z323,Z3525,Z7519,Z323⟩,⟨Z1115,(R (R Z4712 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1880,Z5310,Z1880,Z1880⟩,⟨Z2668,(R Z6717 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3737,(R Z7652 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1279 u26 26),Z4858,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R Z2099 u102 102) u120 120),Z5472,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R Z2968 u26 26),(R Z6841 u92 92),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z775 u80 80),Z4016,(R Z7784 u94 94),(R Z775 u80 80)⟩,⟨Z1509,Z4965,Z1509,Z1509⟩,⟨(R u107 Z2277 107),(R (R Z5689 u56 56) u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3143 109),(R Z6967 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z165,Z3328,Z7407,Z165⟩,⟨Z1028,Z4508,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5224 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z5854,Z2522,Z2522⟩⟩,⟨⟨Z354,Z3578,(R Z7538 u94 94),Z354⟩,⟨Z1154,Z4741,Z1154,Z1154⟩,⟨(R Z1939 u102 102),(R Z5355 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2712 113),Z6742,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3799,(R Z7695 u92 92),(R u107 Z548 107)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z4881 u102 102),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2201,(R Z5532 u87 87),Z2201,Z2201⟩,⟨Z2999,Z6859,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4084,Z7826,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1573,Z4999,Z1573,Z1573⟩,⟨(R u109 Z2322 109),(R Z5729 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,(R (R Z6999 u70 70) u92 92),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3252,(R Z7032 u70 70),(R u65 Z27 65)⟩,⟨Z945,(R Z4224 u102 102),Z945,Z945⟩,⟨Z1593,(R (R Z5025 u56 56) u120 120),Z1593,Z1593⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5765 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z189,Z3427,(R Z7449 u92 92),Z189⟩,⟨Z1077,Z4584,Z1077,Z1077⟩,⟨(R u43 Z1793 43),(R (R Z5273 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2558 113),(R Z6044 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,Z3633,(R Z7594 u92 92),Z385⟩,⟨Z1204,Z4789,Z1204,Z1204⟩,⟨Z2028,(R (R (R Z5393 u56 56) u102 102) u120 120),Z2028,Z2028⟩,⟨(R Z2782 u120 120),(R Z6796 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3861,(R (R Z7740 u92 92) u94 94),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),Z4926,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2232 107),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3070,(R Z6897 u70 70),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3280,Z7114,(R u65 Z63 65)⟩,⟨Z990,Z4326,Z990,Z990⟩,⟨(R Z1624 u87 87),Z5050,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2484 u80 80),(R (R (R Z5792 u56 56) u102 102) u120 120),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z268 u14 14),Z3496,Z7483,(R Z268 u14 14)⟩,⟨Z1103,(R (R Z4680 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1859,Z5296,Z1859,Z1859⟩,⟨Z2628,(R Z6560 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z459,Z3707,Z7622,Z459⟩,⟨Z1244,(R (R (R Z4822 u56 56) u87 87) u120 120),Z1244,Z1244⟩,⟨Z2058,(R Z5421 u87 87),Z2058,Z2058⟩,⟨(R Z2839 u87 87),(R Z6819 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z3885,(R Z7772 u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1439 u26 26),(R (R Z4948 u56 56) u120 120),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2249 43),(R Z5664 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3101 u92 92),(R (R Z6949 u70 70) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3313,Z7167,(R u65 Z127 65)⟩,⟨Z1006,(R Z4400 u87 87),Z1006,Z1006⟩,⟨(R u16 Z1645 16),Z5205,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2510 113),(R (R (R Z5833 u56 56) u102 102) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z3545,(R Z7525 u92 92),Z331⟩,⟨Z1128,(R (R Z4716 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1884,Z5316,Z1884,Z1884⟩,⟨(R Z2676 u120 120),(R (R Z6722 u70 70) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3758,(R Z7656 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1286 90),Z4862,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5485 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2973,(R Z6845 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4036 u56 56) u120 120),(R Z7789 u94 94),(R u16 Z784 16)⟩,⟨(R Z1515 u94 94),(R (R Z4971 u87 87) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z5698 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R Z6974 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z173,Z3353,(R Z7413 u92 92),Z173⟩,⟨(R Z1037 u92 92),Z4532,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1745,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1745,Z1745⟩,⟨(R u49 Z2526 49),(R (R Z5859 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3585,Z7558,(R u16 Z358 16)⟩,⟨Z1158,(R (R Z4747 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1953,Z5360,Z1953,Z1953⟩,⟨(R u113 Z2719 113),(R Z6755 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3814,(R Z7704 u94 94),(R u107 Z557 107)⟩,⟨Z1361,Z4888,Z1361,Z1361⟩,⟨Z2205,(R Z5537 u87 87),Z2205,Z2205⟩,⟨(R u43 Z3018 43),Z6868,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z883,Z4104,Z7834,Z883⟩,⟨Z1577,Z5006,Z1577,Z1577⟩,⟨(R u109 Z2326 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3205,(R (R Z7003 u70 70) u94 94),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3210 u94 94),(R (R Z7008 u70 70) u94 94),(R u1 Z8 1)⟩,⟨(R Z908 u26 26),Z4112,Z7848,(R Z908 u26 26)⟩,⟨Z1582,Z5011,Z1582,Z1582⟩,⟨(R u45 Z2331 45),(R (R Z5747 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z3375,Z7419,Z178⟩,⟨Z1042,Z4556,Z1042,Z1042⟩,⟨Z1754,Z5253,Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z363,Z3596,Z7574,Z363⟩,⟨Z1163,Z4769,Z1163,Z1163⟩,⟨Z1964,(R Z5374 u102 102),Z1964,Z1964⟩,⟨Z2734,Z6781,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z571 16),Z3825,Z7726,(R u16 Z571 16)⟩,⟨Z1382,Z4897,Z1382,Z1382⟩,⟨(R u43 Z2214 43),(R Z5545 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),Z6873,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3262,Z7078,(R u65 Z34 65)⟩,⟨Z960,(R (R Z4240 u56 56) u120 120),Z960,Z960⟩,⟨Z1605,(R Z5033 u102 102),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5776,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z194,Z3460,(R Z7456 u94 94),Z194⟩,⟨(R Z1091 u87 87),Z4616,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),(R (R Z5281 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z6088 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3653,(R Z7600 u94 94),(R (R Z401 u70 70) u80 80)⟩,⟨Z1215,Z4798,Z1215,Z1215⟩,⟨Z2043,(R (R Z5404 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2787,Z6804,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3873,(R Z7752 u92 92),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1420,Z4932,Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R Z5579 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3077,(R Z6934 u70 70),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3293,(R Z7132 u92 92),(R u65 Z71 65)⟩,⟨Z995,Z4352,Z995,Z995⟩,⟨(R u16 Z1631 16),Z5055,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2492 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z300,Z3505,Z7498,Z300⟩,⟨Z1108,(R (R Z4695 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1870,(R (R Z5303 u56 56) u120 120),Z1870,Z1870⟩,⟨(R Z2651 u56 56),(R Z6588 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3715,Z7640,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1253 u120 120),Z4844,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2072 u56 56),(R (R Z5450 u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2934 113),Z6824,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z732 16),Z3974,(R Z7777 u94 94),(R u16 Z732 16)⟩,⟨Z1477,Z4956,Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z5675,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3108 45),(R Z6959 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z158,Z3318,(R Z7261 u94 94),Z158⟩,⟨Z1016,Z4472,Z1016,Z1016⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5211,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2515 113),(R (R Z5843 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3553,(R Z7531 u94 94),(R Z347 u87 87)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4732,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1889,(R Z5329 u87 87),Z1889,Z1889⟩,⟨Z2681,(R Z6727 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u43 Z519 43),Z3763,Z7678,(R u43 Z519 43)⟩,⟨Z1299,Z4867,Z1299,Z1299⟩,⟨Z2155,(R (R Z5504 u56 56) u120 120),Z2155,Z2155⟩,⟨Z2984,(R Z6850 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u16 Z795 16),Z4056,(R Z7795 u94 94),(R u16 Z795 16)⟩,⟨Z1528,(R Z4977 u87 87),Z1528,Z1528⟩,⟨(R u109 Z2313 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3173,(R Z6981 u70 70),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3234,(R Z7023 u70 70),(R u65 Z20 65)⟩,⟨(R u90 Z924 90),Z4196,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1586,Z5016,Z1586,Z1586⟩,⟨(R u45 Z2337 45),Z5751,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3384,Z7430,Z182⟩,⟨Z1057,Z4570,Z1057,Z1057⟩,⟨(R Z1779 u102 102),(R (R Z5264 u56 56) u120 120),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2551 113),(R (R Z5869 u56 56) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3602,Z7585,(R u16 Z367 16)⟩,⟨Z1167,Z4779,Z1167,Z1167⟩,⟨Z2015,Z5379,Z2015,Z2015⟩,⟨(R Z2756 u56 56),Z6787,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u16 Z582 16),Z3845,(R (R Z7733 u92 92) u94 94),(R u16 Z582 16)⟩,⟨Z1398,Z4901,Z1398,Z1398⟩,⟨(R u43 Z2224 43),(R Z5549 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),Z6880,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3267,Z7091,(R u1 Z39 1)⟩,⟨Z982,Z4252,Z982,Z982⟩,⟨Z1614,Z5042,Z1614,Z1614⟩,⟨(R u16 Z2451 16),Z5782,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z231 65),Z3465,(R Z7460 u94 94),(R u65 Z231 65)⟩,⟨Z1096,(R (R (R Z4636 u56 56) u102 102) u120 120),Z1096,Z1096⟩,⟨Z1841,(R (R (R Z5288 u56 56) u102 102) u120 120),Z1841,Z1841⟩,⟨(R u113 Z2605 113),Z6336,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3675,(R Z7604 u94 94),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1224 u56 56),(R Z4805 u102 102),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2048,Z5411,Z2048,Z2048⟩,⟨Z2827,(R Z6809 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u109 Z659 109),Z3878,(R Z7760 u92 92),(R u109 Z659 109)⟩,⟨Z1430,Z4936,Z1430,Z1430⟩,⟨Z2242,(R (R (R Z5583 u56 56) u87 87) u120 120),Z2242,Z2242⟩,⟨Z3083,(R Z6939 u70 70),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3300,(R Z7138 u94 94),(R u1 Z100 1)⟩,⟨Z999,Z4366,Z999,Z999⟩,⟨(R u16 Z1637 16),Z5197,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2499 49),Z5816,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z320,Z3519,Z7508,Z320⟩,⟨Z1112,Z4704,Z1112,Z1112⟩,⟨Z1877,(R (R Z5307 u56 56) u120 120),Z1877,Z1877⟩,⟨Z2662,(R Z6600 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3724,(R Z7648 u92 92),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1275 u26 26),Z4854,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2093,Z5461,Z2093,Z2093⟩,⟨Z2949,Z6833,Z2949,Z2949⟩⟩,⟨⟨(R Z772 u80 80),Z4009,(R Z7781 u94 94),(R Z772 u80 80)⟩,⟨Z1505,Z4961,Z1505,Z1505⟩,⟨(R u107 Z2274 107),(R (R (R Z5683 u56 56) u102 102) u120 120),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3137 109),(R Z6963 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z162,Z3324,(R Z7402 u94 94),Z162⟩,⟨Z1022,Z4496,Z1022,Z1022⟩,⟨Z1678,Z5219,Z1678,Z1678⟩,⟨(R u113 Z2519 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3574,(R Z7535 u94 94),(R Z351 u87 87)⟩,⟨Z1151,(R Z4737 u87 87),Z1151,Z1151⟩,⟨(R u45 Z1899 45),(R Z5339 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2699 49),(R Z6738 u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3794,(R (R Z7688 u92 92) u94 94),(R u107 Z542 107)⟩,⟨(R u90 Z1343 90),Z4873,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2178,(R (R Z5524 u87 87) u102 102),Z2178,Z2178⟩,⟨(R u90 Z2990 90),(R Z6854 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4068 u87 87),Z7822,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1542 u14 14) u26 26),Z4996,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2317 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3182,(R (R Z6993 u70 70) u92 92),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3241,(R Z7029 u70 70),(R u65 Z24 65)⟩,⟨Z936,Z4214,Z936,Z936⟩,⟨Z1590,Z5020,Z1590,Z1590⟩,⟨(R u109 Z2361 109),Z5758,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z186,Z3415,(R (R Z7444 u92 92) u94 94),Z186⟩,⟨Z1067,(R (R Z4575 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1784,Z5270,Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z5990 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3615,(R Z7591 u92 92),(R u16 Z371 16)⟩,⟨Z1174,Z4783,Z1174,Z1174⟩,⟨Z2021,(R (R Z5386 u56 56) u120 120),Z2021,Z2021⟩,⟨Z2769,Z6793,Z2769,Z2769⟩⟩,⟨⟨(R Z613 u80 80),Z3858,(R (R Z7737 u92 92) u94 94),(R Z613 u80 80)⟩,⟨(R Z1407 u92 92),Z4922,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2228 107),(R (R Z5561 u87 87) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3063,(R Z6889 u70 70),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3274,Z7104,(R u1 Z43 1)⟩,⟨Z986,Z4294,Z986,Z986⟩,⟨Z1621,(R (R Z5047 u56 56) u120 120),Z1621,Z1621⟩,⟨Z2478,Z5786,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z239 65),Z3491,Z7475,(R u65 Z239 65)⟩,⟨Z1100,(R (R Z4660 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1853,Z5293,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6460 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3683,Z7610,(R u65 Z437 65)⟩,⟨Z1238,(R Z4816 u87 87),Z1238,Z1238⟩,⟨Z2053,Z5417,Z2053,Z2053⟩,⟨(R (R Z2836 u87 87) u120 120),Z6815,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z3882,(R Z7765 u92 92),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1434 u26 26),(R Z4944 u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2246 43),Z5653,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3095,(R Z6944 u70 70),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3309,(R Z7142 u94 94),(R u65 Z118 65)⟩,⟨Z1003,(R Z4388 u87 87),Z1003,Z1003⟩,⟨(R u16 Z1642 16),Z5202,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2507 113),(R Z5829 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z326,Z3527,(R (R Z7522 u92 92) u94 94),Z326⟩,⟨Z1120,(R (R Z4713 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1881,Z5311,Z1881,Z1881⟩,⟨Z2669,(R Z6718 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z498 78),Z3739,(R Z7653 u94 94),(R u78 Z498 78)⟩,⟨(R u90 Z1281 90),Z4859,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2100 u120 120),(R (R Z5477 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2970 u26 26),(R Z6842 u92 92),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z776,Z4030,(R Z7786 u94 94),Z776⟩,⟨Z1510,(R Z4967 u87 87),Z1510,Z1510⟩,⟨(R u107 Z2278 107),Z5693,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3145 109),(R Z6970 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z166,Z3339,Z7410,Z166⟩,⟨Z1031,Z4512,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5225 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z5856,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3579,Z7540,(R u16 Z355 16)⟩,⟨Z1155,(R Z4743 u102 102),Z1155,Z1155⟩,⟨Z1944,Z5357,Z1944,Z1944⟩,⟨(R u113 Z2713 113),Z6745,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3800,(R Z7696 u92 92),(R u107 Z551 107)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z4882 u102 102),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2202,(R (R Z5534 u87 87) u102 102),Z2202,Z2202⟩,⟨(R u43 Z3005 43),Z6860,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4088,Z7828,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1574,Z5001,Z1574,Z1574⟩,⟨(R u109 Z2323 109),(R Z5731 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3196,(R (R Z7000 u70 70) u92 92),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3255,(R Z7033 u70 70),(R u65 Z28 65)⟩,⟨Z953,Z4232,Z953,Z953⟩,⟨Z1599,Z5026,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5766 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z190,Z3432,(R Z7452 u92 92),Z190⟩,⟨Z1078,Z4588,Z1078,Z1078⟩,⟨(R u107 Z1815 107),Z5274,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z6052 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z386,Z3635,(R Z7596 u92 92),Z386⟩,⟨Z1206,(R Z4791 u102 102),Z1206,Z1206⟩,⟨Z2029,(R Z5394 u102 102),Z2029,Z2029⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6797 u94 94),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3863,(R Z7743 u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1411 u92 92),Z4927,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2233 107),(R Z5572 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3072,(R Z6898 u70 70),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3283,Z7115,(R u65 Z64 65)⟩,⟨Z991,Z4328,Z991,Z991⟩,⟨Z1625,(R (R Z5051 u56 56) u120 120),Z1625,Z1625⟩,⟨(R Z2485 u80 80),(R (R Z5798 u56 56) u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z269 u14 14),Z3498,Z7484,(R Z269 u14 14)⟩,⟨Z1104,Z4688,Z1104,Z1104⟩,⟨Z1862,Z5298,Z1862,Z1862⟩,⟨Z2636,(R Z6582 u94 94),Z2636,Z2636⟩⟩,⟨⟨Z463,Z3708,Z7624,Z463⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z4823 u87 87),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2060,(R (R (R Z5427 u56 56) u87 87) u120 120),Z2060,Z2060⟩,⟨Z2893,(R Z6820 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z3886,(R Z7773 u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1466,Z4949,Z1466,Z1466⟩,⟨(R u43 Z2250 43),Z5666,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3102 u92 92),(R (R Z6950 u70 70) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3314 u120 120),Z7170,(R u65 Z128 65)⟩,⟨Z1007,(R Z4404 u87 87),Z1007,Z1007⟩,⟨Z1647,Z5206,Z1647,Z1647⟩,⟨(R u113 Z2511 113),(R (R (R Z5834 u56 56) u102 102) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z333,Z3546,(R Z7526 u92 92),Z333⟩,⟨Z1134,(R (R Z4718 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1885,Z5317,Z1885,Z1885⟩,⟨(R Z2677 u120 120),(R Z6723 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u78 Z503 78),Z3759,(R Z7657 u94 94),(R u78 Z503 78)⟩,⟨(R u90 Z1287 90),Z4863,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5490 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2975,(R Z6846 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z785 16),Z4040,(R Z7790 u94 94),(R u16 Z785 16)⟩,⟨(R Z1516 u94 94),(R Z4973 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),Z5699,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3153,(R Z6977 u70 70),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z174,Z3357,(R Z7414 u94 94),Z174⟩,⟨Z1038,Z4536,Z1038,Z1038⟩,⟨Z1746,(R Z5232 u87 87),Z1746,Z1746⟩,⟨(R u49 Z2527 49),Z5860,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z359,Z3586,Z7561,Z359⟩,⟨Z1159,Z4748,Z1159,Z1159⟩,⟨Z1955,Z5362,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z6758,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3816,Z7708,(R u107 Z558 107)⟩,⟨Z1362,(R (R Z4890 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2206,(R Z5539 u87 87),Z2206,Z2206⟩,⟨(R u107 Z3028 107),Z6869,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4105 u56 56) u120 120),Z7839,(R Z904 u26 26)⟩,⟨Z1578,Z5007,Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3206 u94 94),(R (R Z7004 u70 70) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R Z7012 u70 70),(R u1 Z9 1)⟩,⟨(R u90 Z920 90),Z4116,Z7851,(R u90 Z920 90)⟩,⟨Z1583,Z5012,Z1583,Z1583⟩,⟨(R u45 Z2332 45),(R (R Z5748 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z179,Z3378,Z7422,Z179⟩,⟨Z1044,(R Z4560 u102 102),Z1044,Z1044⟩,⟨Z1755,(R (R Z5254 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z5866,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3598,(R Z7579 u94 94),(R u16 Z364 16)⟩,⟨Z1164,Z4772,Z1164,Z1164⟩,⟨Z1969,Z5376,Z1969,Z1969⟩,⟨Z2742,(R Z6783 u92 92),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z576 16),Z3830,Z7728,(R u16 Z576 16)⟩,⟨Z1383,(R (R Z4898 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u43 Z2216 43),(R Z5546 u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),Z6874,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,Z3263,Z7081,Z35⟩,⟨Z962,Z4244,Z962,Z962⟩,⟨Z1608,(R Z5034 u102 102),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5779 u56 56) u120 120),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,(R Z7457 u94 94),(R u1 Z195 1)⟩,⟨Z1093,(R Z4628 u102 102),Z1093,Z1093⟩,⟨(R u107 Z1830 107),Z5282,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R Z6314 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3654,(R Z7601 u94 94),(R Z402 u70 70)⟩,⟨Z1218,(R Z4799 u87 87),Z1218,Z1218⟩,⟨Z2044,(R (R Z5408 u56 56) u120 120),Z2044,Z2044⟩,⟨Z2807,Z6805,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3874,(R Z7753 u92 92),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1421,(R (R Z4933 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R Z5580 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3078,(R Z6935 u70 70),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z88,Z3294,(R Z7134 u92 92),Z88⟩,⟨Z996,(R (R Z4354 u56 56) u120 120),Z996,Z996⟩,⟨(R u16 Z1633 16),Z5056,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2494 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z308,Z3506,(R Z7502 u92 92),Z308⟩,⟨Z1109,(R (R Z4696 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1873,Z5304,Z1873,Z1873⟩,⟨Z2652,(R Z6597 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3716,(R (R Z7643 u92 92) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1254,(R (R Z4845 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2080,Z5451,Z2080,Z2080⟩,⟨(R u113 Z2937 113),Z6825,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z750,Z3976,(R Z7778 u94 94),Z750⟩,⟨Z1490,Z4957,Z1490,Z1490⟩,⟨(R u107 Z2271 107),(R (R Z5676 u56 56) u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3115 45),(R Z6960 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z159,Z3319,(R Z7264 u94 94),Z159⟩,⟨Z1018,Z4476,Z1018,Z1018⟩,⟨(R (R Z1675 u80 80) u94 94),Z5213,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2516 113),Z5844,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z348,Z3555,(R Z7532 u94 94),Z348⟩,⟨(R (R Z1147 u70 70) u94 94),Z4734,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1890,(R Z5330 u87 87),Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R Z6730 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3769,Z7682,(R u43 Z522 43)⟩,⟨Z1306,(R Z4868 u102 102),Z1306,Z1306⟩,⟨Z2175,(R (R Z5505 u56 56) u120 120),Z2175,Z2175⟩,⟨(R u90 Z2985 90),(R Z6851 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u16 Z796 16),Z4060,(R Z7796 u94 94),(R u16 Z796 16)⟩,⟨Z1534,Z4991,Z1534,Z1534⟩,⟨(R u109 Z2314 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3176,(R (R Z6983 u70 70) u94 94),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3235,(R Z7026 u70 70),(R u65 Z21 65)⟩,⟨(R u90 Z926 90),Z4206,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1587,(R (R Z5017 u56 56) u120 120),Z1587,Z1587⟩,⟨(R u109 Z2356 109),Z5755,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z183,Z3388,Z7432,Z183⟩,⟨Z1063,Z4572,Z1063,Z1063⟩,⟨(R Z1780 u102 102),Z5266,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2552 113),(R (R Z5870 u56 56) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3604,Z7586,(R u16 Z368 16)⟩,⟨Z1168,(R (R Z4780 u56 56) u120 120),Z1168,Z1168⟩,⟨Z2017,Z5380,Z2017,Z2017⟩,⟨(R Z2757 u56 56),Z6788,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z589,Z3847,(R (R Z7734 u92 92) u94 94),Z589⟩,⟨Z1400,Z4902,Z1400,Z1400⟩,⟨(R u43 Z2225 43),(R Z5554 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3047,Z6883,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3268,Z7092,(R u1 Z40 1)⟩,⟨(R Z983 u87 87),(R Z4260 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1617,(R (R Z5043 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u16 Z2455 16),(R (R Z5783 u56 56) u120 120),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3467,Z7464,(R u65 Z232 65)⟩,⟨Z1097,(R Z4644 u102 102),Z1097,Z1097⟩,⟨Z1847,(R Z5289 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6404,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,Z3677,Z7607,Z406⟩,⟨(R Z1225 u56 56),(R (R Z4809 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2049,(R (R Z5412 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2830,Z6810,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z660 109),Z3879,(R Z7761 u92 92),(R u109 Z660 109)⟩,⟨Z1431,(R Z4938 u87 87),Z1431,Z1431⟩,⟨(R u43 Z2243 43),(R Z5584 u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3089,(R Z6940 u70 70),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3302,(R Z7139 u94 94),(R u65 Z115 65)⟩,⟨Z1000,Z4368,Z1000,Z1000⟩,⟨Z1638,Z5198,Z1638,Z1638⟩,⟨(R u49 Z2502 49),(R (R (R Z5819 u56 56) u102 102) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z321,Z3521,Z7509,Z321⟩,⟨Z1113,Z4708,Z1113,Z1113⟩,⟨Z1878,(R (R Z5308 u56 56) u120 120),Z1878,Z1878⟩,⟨Z2663,(R Z6713 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z492 78),Z3733,(R Z7649 u92 92),(R u78 Z492 78)⟩,⟨(R Z1276 u26 26),(R (R Z4855 u56 56) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R (R Z2096 u102 102) u120 120),Z5463,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z2958,(R (R Z6839 u92 92) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z773 u80 80),Z4011,(R Z7782 u94 94),(R Z773 u80 80)⟩,⟨Z1506,(R (R Z4962 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u107 Z2275 107),(R Z5685 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3139 109),(R Z6965 u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z163,Z3325,Z7403,Z163⟩,⟨Z1025,(R (R Z4498 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5221,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),Z5850,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3575,(R Z7536 u94 94),(R Z352 u87 87)⟩,⟨Z1152,Z4739,Z1152,Z1152⟩,⟨(R u109 Z1930 109),Z5352,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),(R Z6739 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3795,(R Z7692 u92 92),(R u107 Z545 107)⟩,⟨(R u90 Z1353 90),(R Z4876 u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2179,(R Z5527 u87 87),Z2179,Z2179⟩,⟨(R u90 Z2991 90),(R Z6855 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4076,Z7824,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1545 u14 14) u26 26),Z4997,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2319 109),Z5722,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3184,(R (R Z6996 u70 70) u92 92),Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3244,(R Z7030 u70 70),(R u65 Z25 65)⟩,⟨Z941,Z4216,Z941,Z941⟩,⟨Z1591,Z5023,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5763 u102 102),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z187,Z3417,(R Z7445 u92 92),Z187⟩,⟨Z1068,(R (R Z4576 u56 56) u120 120),Z1068,Z1068⟩,⟨(R u43 Z1789 43),Z5271,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6006,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z3620,(R Z7592 u92 92),Z372⟩,⟨Z1201,(R Z4785 u87 87),Z1201,Z1201⟩,⟨Z2025,Z5387,Z2025,Z2025⟩,⟨Z2778,Z6794,Z2778,Z2778⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3859,(R (R Z7738 u92 92) u94 94),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1408 u92 92),(R Z4923 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2229 107),(R (R (R (R Z5562 u56 56) u87 87) u102 102) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3065,(R (R Z6892 u70 70) u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3276,(R Z7109 u94 94),(R u1 Z44 1)⟩,⟨(R Z988 u87 87),Z4296,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1622 u87 87),Z5048,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2482,Z5787,Z2482,Z2482⟩⟩,⟨⟨(R Z244 u70 70),Z3493,Z7479,(R Z244 u70 70)⟩,⟨Z1101,Z4676,Z1101,Z1101⟩,⟨Z1856,(R (R Z5294 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z6534 u92 92) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3684,Z7617,(R u65 Z440 65)⟩,⟨Z1239,(R (R Z4818 u87 87) u102 102),Z1239,Z1239⟩,⟨Z2054,(R Z5419 u87 87),Z2054,Z2054⟩,⟨(R (R Z2837 u87 87) u120 120),Z6817,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z3883,(R Z7768 u92 92),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R Z1435 u26 26),Z4946,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2247 43),Z5658,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3099,(R Z6945 u70 70),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3311 u120 120),(R Z7144 u94 94),(R u65 Z125 65)⟩,⟨Z1004,(R (R Z4392 u87 87) u102 102),Z1004,Z1004⟩,⟨Z1643,Z5203,Z1643,Z1643⟩,⟨(R u113 Z2508 113),(R Z5831 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3540,(R Z7523 u92 92),Z328⟩,⟨Z1122,(R (R Z4714 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1882,Z5312,Z1882,Z1882⟩,⟨Z2674,(R Z6719 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u90 Z499 90),Z3741,(R Z7654 u94 94),(R u90 Z499 90)⟩,⟨(R u90 Z1283 90),(R Z4860 u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z5482 u102 102),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R Z2971 u26 26),(R Z6843 u92 92),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 Z782 16),Z4032,(R Z7787 u94 94),(R u16 Z782 16)⟩,⟨(R Z1513 u94 94),(R Z4968 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2294,(R (R Z5694 u56 56) u120 120),Z2294,Z2294⟩,⟨(R u109 Z3147 109),(R (R Z6972 u70 70) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z167,Z3351,Z7411,Z167⟩,⟨Z1034,Z4516,Z1034,Z1034⟩,⟨Z1731,(R Z5228 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R (R Z5857 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z356,Z3581,Z7543,Z356⟩,⟨Z1156,Z4744,Z1156,Z1156⟩,⟨Z1946,Z5358,Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6747,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3811,(R Z7700 u94 94),(R u107 Z554 107)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z4884,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2203,(R Z5535 u87 87),Z2203,Z2203⟩,⟨(R u43 Z3009 43),Z6863,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4092 u102 102),Z7829,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1575,Z5003,Z1575,Z1575⟩,⟨(R u109 Z2324 109),Z5735,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3198,(R (R Z7001 u70 70) u94 94),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3258,(R Z7036 u70 70),(R u65 Z29 65)⟩,⟨Z957,Z4234,Z957,Z957⟩,⟨Z1601,(R Z5030 u102 102),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5770 u56 56) u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z191,Z3433,(R Z7453 u94 94),Z191⟩,⟨Z1088,(R Z4592 u102 102),Z1088,Z1088⟩,⟨(R u107 Z1818 107),Z5275,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z6056 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z389,Z3639,(R Z7597 u94 94),Z389⟩,⟨Z1207,Z4792,Z1207,Z1207⟩,⟨Z2032,(R Z5395 u102 102),Z2032,Z2032⟩,⟨(R (R Z2784 u102 102) u120 120),Z6800,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z618,Z3864,(R Z7744 u92 92),Z618⟩,⟨Z1412,Z4928,Z1412,Z1412⟩,⟨(R u107 Z2234 107),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3073,(R Z6900 u70 70),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3287,Z7117,(R u65 Z65 65)⟩,⟨Z992,Z4332,Z992,Z992⟩,⟨Z1626,(R (R Z5052 u56 56) u120 120),Z1626,Z1626⟩,⟨(R Z2486 u80 80),Z5802,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z270,Z3500,Z7485,Z270⟩,⟨Z1105,Z4692,Z1105,Z1105⟩,⟨Z1863,(R (R Z5299 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2648,(R Z6585 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z474,Z3710,Z7628,Z474⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z4825 u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2062,Z5443,Z2062,Z2062⟩,⟨(R u49 Z2902 49),Z6821,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z3888,(R Z7774 u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1467,Z4951,Z1467,Z1467⟩,⟨(R u43 Z2251 43),Z5667,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3103 u92 92),(R Z6955 u70 70),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3315 u120 120),(R Z7217 u92 92),(R u65 Z130 65)⟩,⟨Z1008,(R (R (R Z4406 u56 56) u87 87) u120 120),Z1008,Z1008⟩,⟨Z1660,Z5207,Z1660,Z1660⟩,⟨(R u113 Z2512 113),(R Z5835 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z335,Z3547,(R Z7527 u92 92),Z335⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z4720 u56 56) u120 120),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1886,(R Z5319 u102 102),Z1886,Z1886⟩,⟨Z2678,(R Z6724 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3760,(R Z7658 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1290 90),(R (R Z4864 u56 56) u120 120),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5495 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2976 90),(R Z6847 u92 92),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u16 Z786 16),Z4044,(R Z7791 u94 94),(R u16 Z786 16)⟩,⟨(R Z1517 u94 94),(R Z4974 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2307 45),Z5700,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3158,(R Z6978 u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z175,Z3359,Z7415,Z175⟩,⟨(R Z1039 u92 92),(R (R Z4540 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1748,(R Z5233 u87 87),Z1748,Z1748⟩,⟨(R u49 Z2528 49),Z5862,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,Z3589,Z7562,Z360⟩,⟨Z1160,Z4749,Z1160,Z1160⟩,⟨Z1956,Z5368,Z1956,Z1956⟩,⟨(R u113 Z2725 113),Z6760,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,Z3817,Z7718,Z559⟩,⟨Z1365,(R (R Z4894 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u43 Z2211 43),(R Z5541 u87 87),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3031 107),Z6870,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4106 u56 56) u120 120),Z7842,(R Z905 u26 26)⟩,⟨Z1579,(R (R Z5008 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u109 Z2328 109),Z5744,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3207 u94 94),(R (R Z7005 u70 70) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39625 ok39625)

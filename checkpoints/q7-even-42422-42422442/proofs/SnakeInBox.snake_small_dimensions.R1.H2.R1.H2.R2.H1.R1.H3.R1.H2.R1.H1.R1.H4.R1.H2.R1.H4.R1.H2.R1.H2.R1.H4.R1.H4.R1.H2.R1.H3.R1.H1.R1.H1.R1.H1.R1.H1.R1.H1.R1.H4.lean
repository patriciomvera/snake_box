import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006115321614434320) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 846773496096096264) (lf 92919941079177) (lf 92919941079177)) (lf 114912858316945) (lf 134705544077493)) (node (node (lf 7379454317793767399558) (lf 138549069316126) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11289920813158069854226) (lf 11409817642) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 794717) (lf 3227913)) (node (node (lf 114909770817673) (lf 2080894) (lf 114909770817673) (lf 114909770817673)) (node (lf 94300641436780481776877592) (lf 134153170223166) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 130857454854310) (lf 3408193)) (node (node (lf 105014166282383) (lf 136352327729216) (lf 105014166282383) (lf 105014166282383)) (lf 114912455598217) (lf 132507192058063) (lf 3408249))) (node (node (node (lf 1409392645) (lf 7600815246673852039192) (lf 1409392645) (lf 1409392645)) (node (lf 163834346430474) (lf 846773496364531724) (lf 163834346430474) (lf 163834346430474)) (lf 8855446076609906966672) (lf 1693419988264583272)) (node (node (lf 9731940491) (lf 9150503881753393463326) (lf 9731940491) (lf 9731940491)) (node (lf 64324987297813) (lf 15973220462) (lf 64324987297813) (lf 64324987297813)) (lf 1585320401457348688) (lf 3473689)) (node (node (lf 3556974613) (lf 139651802185806) (lf 3556974613) (lf 3556974613)) (lf 140200686117047) (lf 136905372803241) (lf 3440973)) (node (node (lf 1008911880453079192) (lf 139651802185806) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 100344827939109294114947140) (lf 62129722695761) (lf 3441023))) (node (node (node (lf 1105927) (lf 9371756720948718764056) (lf 1105927) (lf 1105927)) (node (lf 15906250893) (lf 9529917454) (lf 15906250893) (lf 15906250893)) (lf 12618104422855913029654) (lf 14020088513050675347548)) (node (node (lf 927820697673220230) (lf 8265006128515753967656) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638441930803) (lf 12617826342) (lf 34638441930803) (lf 34638441930803)) (lf 1990887) (lf 3260709)) (node (node (lf 1677910023) (lf 9371765743541136310324) (lf 1677910023) (lf 1677910023)) (lf 106115691421857) (lf 16846266603) (lf 3473751)) (node (node (lf 1324087979945549830) (lf 8855337980866691924032) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 100948774286038799349235726) (lf 132506789224625) (lf 9150341744470226436112))) (node (node (node (lf 40134926082057) (lf 9371846792941266337816) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369155863667154960) (lf 97866467393556) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1007699) (lf 17114808510)) (node (node (lf 10035389090457605734408) (lf 138550545711156) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737953558553) (lf 134153036005432) (lf 35737953558553) (lf 35737953558553)) (lf 15638241445) (lf 3309873)) (node (node (lf 253979) (lf 9371900851529957670964) (lf 253979) (lf 253979)) (lf 1026937276696404100) (lf 139104396091621) (lf 3211625)) (node (node (lf 26940786663433) (lf 1540191) (lf 26940786663433) (lf 26940786663433)) (lf 44535523123217) (lf 68727597867061) (lf 7600869285471334072336)))) (node (node (node (node (lf 1106053) (lf 9150539902853831098384) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 9127264264) (lf 128104447402121) (lf 128104447402121)) (lf 123709085573265) (lf 9150688575524852891828)) (node (node (lf 2885787659) (lf 100066161770526) (lf 2885787659) (lf 2885787659)) (node (lf 100067639189650) (lf 12617777208) (lf 100067639189650) (lf 100067639189650)) (lf 761933) (lf 3195149)) (node (node (lf 7674638247921714299016) (lf 131954281152576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139101174472885) (lf 62129453998121) (lf 3547567)) (node (node (lf 104464276209806) (lf 136352864600136) (lf 104464276209806) (lf 104464276209806)) (lf 128107132035209) (lf 1144046262788374758) (lf 3506553))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (node (lf 11879669925) (lf 1071933684510556172) (lf 11879669925) (lf 11879669925)) (lf 679955) (lf 16712114409)) (node (node (lf 13758505101) (lf 1376296) (lf 13758505101) (lf 13758505101)) (node (lf 134702859460787) (lf 97867541135396) (lf 134702859460787) (lf 134702859460787)) (lf 193520556818512) (lf 3391773)) (node (node (lf 5704687637) (lf 139652204838996) (lf 5704687637) (lf 5704687637)) (lf 139650863194294) (lf 9150666052579048063144) (lf 3440975)) (node (node (lf 1315079681179164676) (lf 138552693194836) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 114912724033677) (lf 13577312605488510992464) (lf 83572547584016))) (node (node (node (lf 2617434119) (lf 9371765728147973521432) (lf 2617434119) (lf 2617434119)) (node (lf 1062946280492531852) (lf 10738630676) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 1745049) (lf 1139548161054703836)) (node (node (lf 9346855575561) (lf 8855446054063609479208) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 103365904629808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852597349) (lf 3211559)) (node (node (lf 3691241495) (lf 113261777895476) (lf 3691241495) (lf 3691241495)) (lf 106115624304800) (lf 16040943787) (lf 3375457)) (node (node (lf 100616656707719) (lf 9150666030031676768320) (lf 100616656707719) (lf 100616656707719)) (lf 131405666967695) (lf 1085498367919390896) (lf 105562780467216))) (node (node (node (lf 79791760605869320014209028) (lf 8855446045267516456984) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11879653521) (lf 1098981673104474132) (lf 11879653521) (lf 11879653521)) (lf 1007643) (lf 3187075)) (node (node (lf 114908697059469) (lf 131953610063926) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279136281) (lf 13153894456) (lf 66524279136281) (lf 66524279136281)) (lf 16443547845) (lf 3227955)) (node (node (lf 10671579275) (lf 105565330604086) (lf 10671579275) (lf 10671579275)) (lf 57729259987013) (lf 16175177933) (lf 3178861)) (node (node (lf 57727112241161) (lf 630578718380752904) (lf 57727112241161) (lf 57727112241161)) (lf 53331750395977) (lf 68727329169461) (lf 9150404794865009737744)))) (node (node (node (node (lf 1204359) (lf 6641539518842936737816) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 846754804666581004) (lf 128104984289417) (lf 128104984289417)) (lf 123709085556881) (lf 8121147495)) (node (node (lf 11476770955) (lf 116558836432926) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1310776) (lf 1482805) (lf 1482805)) (lf 14832804045) (lf 3293455)) (node (node (lf 3422724115) (lf 136352864600136) (lf 3422724115) (lf 3422724115)) (lf 1564735) (lf 108807751488355205487591464) (lf 3293509)) (node (node (lf 123705863954577) (lf 131955086458956) (lf 123705863954577) (lf 123705863954577)) (lf 13893214411) (lf 1144045712696983758) (lf 3375485))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (node (lf 11476967565) (lf 114358605185036) (lf 11476967565) (lf 11476967565)) (lf 12544200348022960848916) (lf 8523833459)) (node (node (lf 43432789794823) (lf 131952670539816) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702859460757) (lf 12617809956) (lf 134702859460757) (lf 134702859460757)) (lf 876645) (lf 3408159)) (node (node (lf 117110136283269) (lf 139653010145376) (lf 117110136283269) (lf 117110136283269)) (lf 1581121) (lf 9150666052578913616040) (lf 3391829)) (node (node (lf 1315106070263537668) (lf 139653010145376) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 8117504253868195217548) (lf 132507192107241) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 113259898847256) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 7231871355800711905300) (lf 1450033) (lf 1450033)) (lf 2040009) (lf 9335178535360133824700)) (node (node (lf 44531361898505) (lf 1474612) (lf 44531361898505) (lf 44531361898505)) (node (lf 12752183474) (lf 12617908272) (lf 12752183474) (lf 12752183474)) (lf 7315693637) (lf 3162411)) (node (node (lf 1261021641035644936) (lf 138550545711156) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1613893) (lf 68727060930661) (lf 3490145)) (node (node (lf 126455112851590) (lf 9298276015816687157320) (lf 126455112851590) (lf 126455112851590)) (lf 130855776895118) (lf 16443662515) (lf 116557896908816))) (node (node (node (lf 92918464454789) (lf 8855193846986918133790) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686353) (lf 134150351650836) (lf 16174686353) (lf 16174686353)) (lf 1810587) (lf 3293443)) (node (node (lf 114909770817679) (lf 1638472) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339638497305) (lf 12752224318) (lf 31339638497305) (lf 31339638497305)) (lf 7449944167) (lf 3424567)) (node (node (lf 156136825372692) (lf 123157516910646) (lf 156136825372692) (lf 156136825372692)) (lf 44535120437257) (lf 1957999) (lf 3342701)) (node (node (lf 31338833158153) (lf 639585917635510280) (lf 31338833158153) (lf 31338833158153)) (lf 53331750395921) (lf 139104664576181) (lf 113259361976336)))) (node (node (node (node (lf 872488965) (lf 92369177608216) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957384) (lf 10738565132) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 132506252353681) (lf 8523800679)) (node (node (lf 1140957195) (lf 138549069316126) (lf 1140957195) (lf 1140957195)) (node (lf 64324987412501) (lf 1044949473497514064) (lf 64324987412501) (lf 64324987412501)) (lf 778319) (lf 3277077)) (node (node (lf 1220629) (lf 136353133035596) (lf 1220629) (lf 1220629)) (lf 69823216672799) (lf 136904835915945) (lf 3424585)) (node (node (lf 123708011454617) (lf 123159127523406) (lf 123708011454617) (lf 123708011454617)) (lf 59928820162629) (lf 62129856946225) (lf 3506557))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (node (lf 11879620749) (lf 6494001589552452780046) (lf 11879620749) (lf 11879620749)) (lf 778263) (lf 16980599019)) (node (node (lf 87420906365063) (lf 109962437656616) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675319574676) (lf 134151425392676) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1892581) (lf 3522847)) (node (node (lf 954862087049461892) (lf 139654889193596) (lf 954862087049461892) (lf 954862087049461892)) (lf 175926223028272) (lf 7315742795) (lf 3539285)) (node (node (lf 99517145063557) (lf 138555109113976) (lf 99517145063557) (lf 99517145063557)) (lf 8707854109071898083468) (lf 132507192074417) (lf 92368640737296))) (node (node (node (lf 22541666164743) (lf 136349643374616) (lf 22541666164743) (lf 22541666164743)) (node (lf 62126769446929) (lf 846773496901402644) (lf 62126769446929) (lf 62126769446929)) (lf 1007709) (lf 14093884496544902398014)) (node (node (lf 44533509398541) (lf 116560312827956) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953558581) (lf 11945836594) (lf 35737953558581) (lf 35737953558581)) (lf 6778560549) (lf 3326251)) (node (node (lf 1261038683667202056) (lf 9371846808334429126708) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 117111747322053) (lf 13429788193594314358860) (lf 3195235)) (node (node (lf 31338833174565) (lf 9372026969911710318676) (lf 31338833174565) (lf 31338833174565)) (lf 62127843434573) (lf 68727597867123) (lf 139647641436176))) (node (node (node (lf 6198790635083801870468) (lf 109961766567966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607889) (lf 11007164452) (lf 132504104607889) (lf 132504104607889)) (lf 137453719077018) (lf 3514795)) (node (node (lf 97317584773261) (lf 1835104) (lf 97317584773261) (lf 97317584773261)) (node (lf 66524816023577) (lf 15839232108) (lf 66524816023577) (lf 66524816023577)) (lf 6912794663) (lf 3162431)) (node (node (lf 10551960965571011592206) (lf 9298167919530025418806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12101424440460528091144) (lf 13503521126143666995278) (lf 3457393)) (node (node (lf 57728186064937) (lf 87970057486344) (lf 57728186064937) (lf 57728186064937)) (lf 62128917192721) (lf 136905641074869) (lf 138548129792016))))) (node (node (node (node (node (lf 90117) (lf 8855301925681393827856) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 846774595607740424) (lf 128104447402149) (lf 128104447402149)) (lf 132505178595529) (lf 9298276040563618513108)) (node (node (lf 7379454317793767399556) (lf 139648580960286) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1378164161628233746) (lf 103365905481776) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 6241820749) (lf 3293449)) (node (node (lf 114910844559497) (lf 112163071557696) (lf 114910844559497) (lf 114910844559497)) (node (lf 94300641405253634983526424) (lf 114362363281476) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1908841) (lf 3440961)) (node (node (lf 87971601793166) (lf 116561655005256) (lf 87971601793166) (lf 87971601793166)) (lf 128106595131529) (lf 140203907735759) (lf 3424633))) (node (node (node (lf 2483134469) (lf 8264898033328603856920) (lf 2483134469) (lf 2483134469)) (node (lf 163834346430474) (lf 96766418878476) (lf 163834346430474) (lf 163834346430474)) (lf 8855446076609906933904) (lf 1693419988264583224)) (node (node (lf 112709673787531) (lf 9371954882630858309662) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716797751741530132) (lf 16375873652) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1585320401457348688) (lf 3490073)) (node (node (lf 5704458261) (lf 131955623329876) (lf 5704458261) (lf 5704458261)) (lf 140200686117023) (lf 132506789159081) (lf 3457357)) (node (node (lf 1008911880453079184) (lf 123159530176596) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 100344237589254090412032012) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (node (lf 15906152589) (lf 12617629710) (lf 15906152589) (lf 15906152589)) (lf 1843413) (lf 1711436586065756252)) (node (node (lf 927828394321764490) (lf 8855301938875533361192) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339772796967) (lf 11408965674) (lf 31339772796967) (lf 31339772796967)) (lf 1990891) (lf 3309861)) (node (node (lf 3691192343) (lf 105565196386356) (lf 3691192343) (lf 3691192343)) (lf 106115691323553) (lf 15906726059) (lf 3359067)) (node (node (lf 1324114369164148775) (lf 8855355995265201438784) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 100949364644900102929465358) (lf 1085498367919587536) (lf 98965710602256))) (node (node (node (lf 79790579942186610048679940) (lf 7600977376260437671960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11216124835161333628944) (lf 103364025581588) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 679963) (lf 17114710206)) (node (node (lf 79724190736521) (lf 139650057355316) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 1540152) (lf 66524816023607) (lf 66524816023607)) (lf 16443613413) (lf 3326257)) (node (node (lf 221203) (lf 9150666023434607001652) (lf 221203) (lf 221203)) (lf 1026937276964839556) (lf 16175177957) (lf 3228009)) (node (node (lf 57727649128487) (lf 5460866824533992112136) (lf 57727649128487) (lf 57727649128487)) (lf 62128917192783) (lf 66528306045013) (lf 9150395787665754980368)))) (node (node (node (node (lf 1138821) (lf 8855446040869469945872) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 12617580552) (lf 97318121808009) (lf 97318121808009)) (lf 132505178595473) (lf 9298276040562678857908)) (node (node (lf 2885804043) (lf 109961766567966) (lf 2885804043) (lf 2885804043)) (node (lf 133053122248883) (lf 114359947362360) (lf 133053122248883) (lf 133053122248883)) (lf 1024093) (lf 3244301)) (node (node (lf 7674638256168252850316) (lf 112163608428616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16980123837) (lf 66527500509225) (lf 3178821)) (node (node (lf 88521357598865) (lf 138551887888456) (lf 88521357598865) (lf 88521357598865)) (lf 1044949476249731208) (lf 1080995317913796814) (lf 3539321))) (node (node (node (lf 9463472261) (lf 1245208) (lf 9463472261) (lf 9463472261)) (node (lf 12685025451) (lf 9395699724) (lf 12685025451) (lf 12685025451)) (lf 1744981) (lf 16712106216)) (node (node (lf 918813498284261508) (lf 105564391079976) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 103365099323428) (lf 99517816152213) (lf 99517816152213)) (lf 15101206689) (lf 3440925)) (node (node (lf 83418980840614172431630340) (lf 131956428636256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1144019871287656606) (lf 8855486620552901755048) (lf 3457359)) (node (node (lf 1315106070263562277) (lf 139652204838996) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 130306155323533) (lf 13577312605488510992432) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 105563317338136) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877965000844) (lf 846766899831537684) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 1843401) (lf 1139548161054703804)) (node (node (lf 26939175854093) (lf 9150666016837537234984) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104703966975552176150) (lf 11811618864) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047258181) (lf 3227943)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (lf 869299194305052832) (lf 15772246187) (lf 3408225)) (node (node (lf 127005875314855) (lf 9298239982621621616704) (lf 127005875314855) (lf 127005875314855)) (lf 130855844045002) (lf 1085498367650955440) (lf 109960827043856))) (node (node (node (lf 84122371432583) (lf 9372026936926361485336) (lf 84122371432583) (lf 84122371432583)) (node (lf 16174686377) (lf 12617678868) (lf 16174686377) (lf 16174686377)) (lf 104576584825608356753915930) (lf 3227907)) (node (node (lf 88520417992841) (lf 136351656640566) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737953542185) (lf 13959299128) (lf 35737953542185) (lf 35737953542185)) (lf 16443547813) (lf 3309875)) (node (node (lf 1812111373) (lf 109963377180726) (lf 1812111373) (lf 1812111373)) (lf 40136939708425) (lf 16980484325) (lf 3195245)) (node (node (lf 31339370061861) (lf 846753704886501384) (lf 31339370061861) (lf 31339370061861)) (lf 62127843418185) (lf 139104933028083) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 6715326495137909162008) (lf 1204363) (lf 1204363)) (node (lf 792726454291169416) (lf 6124985642184786214924) (lf 792726454291169416) (lf 792726454291169416)) (lf 132505178579089) (lf 8121147447)) (node (node (lf 11476787339) (lf 123155906297886) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 104466222415934) (lf 31339638579237) (lf 31339638579237)) (lf 16980353237) (lf 3457297)) (node (node (lf 82814444134824463330082835) (lf 139651399532616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738356211743) (lf 108807751488355205353373736) (lf 3342661)) (node (node (lf 123708011454623) (lf 136353133035596) (lf 123708011454623) (lf 123708011454623)) (lf 15772262603) (lf 1974385) (lf 3391869))) (node (node (node (lf 10000375941) (lf 131951596797976) (lf 10000375941) (lf 10000375941)) (node (lf 15906201765) (lf 666610813934665742) (lf 15906201765) (lf 15906201765)) (lf 12544308438262509879316) (lf 8523833451)) (node (node (lf 9961376916589078724614) (lf 136350717116456) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322458773) (lf 114360215797796) (lf 134702322458773) (lf 134702322458773)) (lf 876647) (lf 3440927)) (node (node (lf 810731505810817156) (lf 136355548954736) (lf 810731505810817156) (lf 810731505810817156)) (lf 35738356228145) (lf 1925227) (lf 3424597)) (node (node (lf 12148088997) (lf 136355548954736) (lf 12148088997) (lf 12148088997)) (lf 8707800064226900869260) (lf 132507192107217) (lf 8855148803294062952464))) (node (node (node (lf 91268995678343) (lf 116558433779736) (lf 91268995678343) (lf 91268995678343)) (node (lf 35737416572945) (lf 8707610881700160389140) (lf 35737416572945) (lf 35737416572945)) (lf 1646745) (lf 1139544861982818492)) (node (node (lf 44533509398543) (lf 109963242962996) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282380454) (lf 107763951239216) (lf 12282380454) (lf 12282380454)) (lf 7315693605) (lf 3195179)) (node (node (lf 1261038683667218452) (lf 139650057355316) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 46734412161093) (lf 68727060930637) (lf 3514795)) (node (node (lf 126456052375686) (lf 9150539935839179931724) (lf 126456052375686) (lf 126456052375686)) (lf 1712209) (lf 16846315699) (lf 123154966773776))) (node (node (node (lf 92919001325701) (lf 98966650126366) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751733905) (lf 747687708834709540) (lf 106114751733905) (lf 106114751733905)) (lf 2056395) (lf 3326211)) (node (node (lf 114910844559503) (lf 1671244) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279119897) (lf 13154877508) (lf 66524279119897) (lf 66524279119897)) (lf 7047274535) (lf 3178809)) (node (node (lf 156136825372684) (lf 136351656640566) (lf 156136825372684) (lf 156136825372684)) (lf 57729259970569) (lf 69826572574799) (lf 3162479)) (node (node (lf 57728185999397) (lf 6124985639985762959368) (lf 57728185999397) (lf 57728185999397)) (lf 62128917192777) (lf 139104933028069) (lf 123154966773776)))) (node (node (node (node (lf 1409359877) (lf 92369177608216) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915941000) (lf 6494001588452941152268) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8855446076609906966728) (lf 8523800631)) (node (node (lf 1140957189) (lf 139648580960286) (lf 1140957189) (lf 1140957189)) (node (lf 31339638464533) (lf 1099005863165591656) (lf 31339638464533) (lf 31339638464533)) (lf 1040479) (lf 3375385)) (node (node (lf 1677893651) (lf 139651667968076) (lf 1677893651) (lf 1677893651)) (lf 1432213955031851062) (lf 136905372803301) (lf 3457353)) (node (node (lf 123708011454609) (lf 131955220676686) (lf 123708011454609) (lf 123708011454609)) (lf 44535388872717) (lf 62129856913489) (lf 3359103))) (node (node (node (lf 13221666949) (lf 6715425574329711493144) (lf 13221666949) (lf 13221666949)) (node (lf 15906250917) (lf 747675607227482126) (lf 15906250917) (lf 15906250917)) (lf 974919) (lf 17114816755)) (node (node (lf 113809185431687) (lf 131952670539816) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098977826827436180) (lf 103365233541158) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1925349) (lf 3178789)) (node (node (lf 954862087250813060) (lf 100067638165556) (lf 954862087250813060) (lf 954862087250813060)) (lf 1441187619047669808) (lf 7315742763) (lf 3359063)) (node (node (lf 15369412773) (lf 139654620758136) (lf 15369412773) (lf 15369412773)) (lf 1695823) (lf 132507191877809) (lf 7084306408210998558736))) (node (node (node (lf 22541666230281) (lf 138548666662936) (lf 22541666230281) (lf 22541666230281)) (node (lf 1369129474381381648) (lf 7231916391796985692180) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 761883) (lf 14093884496544365527102)) (node (node (lf 44533509398537) (lf 123157382692916) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772813337) (lf 12617924658) (lf 31339772813337) (lf 31339772813337)) (lf 15906709733) (lf 3178801)) (node (node (lf 88520954912905) (lf 7600977391653600460852) (lf 88520954912905) (lf 88520954912905)) (lf 1026937276964864197) (lf 139104396091627) (lf 3309923)) (node (node (lf 22542605918217) (lf 9372026976508780085344) (lf 22542605918217) (lf 22542605918217)) (lf 44535523155985) (lf 66528306159701) (lf 98965710602256))) (node (node (node (lf 7379382255801213173892) (lf 123155906297886) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1080969475564830864) (lf 91270202982438) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 6510321749) (lf 3547567)) (node (node (lf 114909770817677) (lf 1966192) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279021593) (lf 15973449838) (lf 66524279021593) (lf 66524279021593)) (lf 16040927463) (lf 3244351)) (node (node (lf 10551960982613777399830) (lf 116561118134336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12101532530700077023240) (lf 140203907735787) (lf 3482023)) (node (node (lf 57727649128457) (lf 10738532360) (lf 57727649128457) (lf 57727649128457)) (lf 114912858317001) (lf 139104664461525) (lf 139647641436176))))) (node (node (node (node (node (lf 90119) (lf 7527172381168909221904) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 103363220275208) (lf 97318121824393) (lf 97318121824393)) (lf 114912858284177) (lf 9298276040563618513076)) (node (node (lf 1138699) (lf 6715425577628246376478) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 11812470832) (lf 100617462112403) (lf 100617462112403)) (lf 8389369941) (lf 3326217)) (node (node (lf 114910844690577) (lf 113262583201856) (lf 114910844690577) (lf 114910844690577)) (lf 94300641436780481776779288) (lf 66528037642313) (lf 3506497)) (node (node (lf 104464343359642) (lf 123158724870216) (lf 104464343359642) (lf 104464343359642)) (lf 15638077641) (lf 140203773485263) (lf 3449251))) (node (node (node (lf 4630618117) (lf 8855193843688383250456) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 846774595876175884) (lf 15771984011) (lf 15771984011)) (lf 8855446076609772716176) (lf 1693419988264484920)) (node (node (lf 9731940485) (lf 98967321215016) (lf 9731940485) (lf 9731940485)) (node (lf 11363716797751741415444) (lf 846768000416923684) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 193520556818524) (lf 3522841)) (node (node (lf 46732801155093) (lf 136353669906516) (lf 46732801155093) (lf 46732801155093)) (lf 140200551833759) (lf 136904835670185) (lf 3539277)) (node (node (lf 1008911880453030032) (lf 131955623329876) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 100344827939109294114947084) (lf 62129722499121) (lf 3539327))) (node (node (node (lf 2617319431) (lf 8264961083723387158552) (lf 2617319431) (lf 2617319431)) (node (lf 846773498378748044) (lf 87970862792724) (lf 846773498378748044) (lf 846773498378748044)) (lf 1745097) (lf 1711436586065690716)) (node (node (lf 927828394321764486) (lf 8855337967672552390696) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638441930791) (lf 12617859114) (lf 34638441930791) (lf 34638441930791)) (lf 133056612319460) (lf 3326245)) (node (node (lf 2080563219) (lf 109963242962996) (lf 2080563219) (lf 2080563219)) (lf 869299194305052832) (lf 16846282987) (lf 3391835)) (node (node (lf 1324114368224616454) (lf 8855365002464456196160) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 100949364644900102929432590) (lf 1085498367919587504) (lf 100065222246416))) (node (node (node (lf 79791760605864921497911300) (lf 9150503878454858579992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11216124835161333628944) (lf 1071938082557067284) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1007691) (lf 140204511707326)) (node (node (lf 88520417992845) (lf 1490998) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339772715033) (lf 1062953972912341048) (lf 31339772715033) (lf 31339772715033)) (lf 15906676933) (lf 3162419)) (node (node (lf 221195) (lf 9298239976024551850036) (lf 221195) (lf 221195)) (lf 5302198343) (lf 139104396091597) (lf 3309929)) (node (node (lf 31338833174537) (lf 6124949611188743929864) (lf 31338833174537) (lf 31338833174537)) (lf 53331750412305) (lf 66528305913909) (lf 9297969740255699828752)))) (node (node (node (node (lf 1204357) (lf 9298275985030361579536) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 114358336749576) (lf 128104984289445) (lf 128104984289445)) (lf 132505178579145) (lf 8121147507)) (node (node (lf 5033287691) (lf 112160789856286) (lf 5033287691) (lf 5033287691)) (node (lf 133052988022930) (lf 127554087092280) (lf 133052988022930) (lf 133052988022930)) (lf 15101305037) (lf 3293453)) (node (node (lf 7674638256168252850312) (lf 123158724870216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16980091061) (lf 108807751488355205487820840) (lf 3195205)) (node (node (lf 106113677910169) (lf 139651399532616) (lf 106113677910169) (lf 106113677910169)) (lf 5302231115) (lf 1144046262788374734) (lf 3187075))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (node (lf 11879669901) (lf 936852085981970444) (lf 11879669901) (lf 11879669901)) (lf 64327135043605) (lf 2056315)) (node (node (lf 1171471) (lf 109962437656616) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 11006312484) (lf 134702322573477) (lf 134702322573477)) (lf 123709823778976) (lf 3522845)) (node (node (lf 99516071190675) (lf 136354475212896) (lf 99516071190675) (lf 99516071190675)) (lf 139650863194270) (lf 9150634525732254580904) (lf 3539279)) (node (node (lf 1315106069458231300) (lf 136354475212896) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 130305886822541) (lf 13577312605488242360368) (lf 8264825971336519286800))) (node (node (node (lf 9597689991) (lf 109961363914776) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877562298508) (lf 90169885884436) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 2040033) (lf 1139548161054572732)) (node (node (lf 44531361898509) (lf 9298239969427482083368) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 936852088397889584) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047258149) (lf 3309863)) (node (node (lf 31337759301641) (lf 131953475846196) (lf 31337759301641) (lf 31337759301641)) (lf 106115624206496) (lf 1941613) (lf 3440993)) (node (node (lf 100066833784966) (lf 8855365006862502707272) (lf 100066833784966) (lf 100066833784966)) (lf 114363102478478) (lf 1085497268139327664) (lf 112159850332176))) (node (node (node (lf 92918464454791) (lf 92369580261406) (lf 92918464454791) (lf 92918464454791)) (node (lf 12953460881) (lf 114359142055956) (lf 12953460881) (lf 12953460881)) (lf 1810635) (lf 3252619)) (node (node (lf 114908697059465) (lf 139650191573046) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953542169) (lf 15570108472) (lf 35737953542169) (lf 35737953542169)) (lf 15369543845) (lf 3522869)) (node (node (lf 156132396138508) (lf 112162400469046) (lf 156132396138508) (lf 156132396138508)) (lf 57729259986953) (lf 16980484301) (lf 3244397)) (node (node (lf 26940786647049) (lf 6124958618387998687240) (lf 26940786647049) (lf 26940786647049)) (lf 44535388905489) (lf 136905641320629) (lf 109960827043856)))) (node (node (node (node (lf 80273610948740) (lf 86871619387416) (lf 80273610948740) (lf 80273610948740)) (node (lf 1044931881915957412) (lf 6493920523659648335884) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 132506252353737) (lf 8523800691)) (node (node (lf 13624500363) (lf 131951999451166) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 1540256) (lf 31339638579221) (lf 31339638579221)) (lf 16980353229) (lf 3522833)) (node (node (lf 12013707411) (lf 113263388508236) (lf 12013707411) (lf 12013707411)) (lf 69823350956087) (lf 136905372803303) (lf 3375433)) (node (node (lf 106113677861009) (lf 138552156323916) (lf 106113677861009) (lf 106113677861009)) (lf 1679437) (lf 62129856946281) (lf 3416479))) (node (node (node (lf 11074117765) (lf 136349643374616) (lf 11074117765) (lf 11074117765)) (node (lf 15906201741) (lf 10738581518) (lf 15906201741) (lf 15906201741)) (lf 134704470204565) (lf 17114833147)) (node (node (lf 9961593089371192508422) (lf 139649252048936) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 846776247694688404) (lf 129753378816036) (lf 846776247694688404) (lf 846776247694688404)) (lf 942183) (lf 3473695)) (node (node (lf 954846693886673028) (lf 139654083887216) (lf 954846693886673028) (lf 954846693886673028)) (lf 1441187619047669808) (lf 7449976939) (lf 3473749)) (node (node (lf 11342749829) (lf 138554572243056) (lf 11342749829) (lf 11342749829)) (lf 8707854109071898132620) (lf 132507192107185) (lf 9150296708473952649232))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 8781397857995132813332) (lf 62126769446953) (lf 62126769446953)) (lf 2039961) (lf 2089087)) (node (node (lf 26939175837705) (lf 112162266251316) (lf 26939175837705) (lf 26939175837705)) (node (lf 12752183462) (lf 9003056039848619868208) (lf 12752183462) (lf 12752183462)) (lf 7852564549) (lf 3244331)) (node (node (lf 10330428896601853558792) (lf 8855301945472603127860) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11953940561512800755716) (lf 13429788193594314408036) (lf 3539297)) (node (node (lf 1384489) (lf 9150666041026793046100) (lf 1384489) (lf 1384489)) (lf 44535523156041) (lf 137455330025650) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 100066161770526) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607913) (lf 90170691354660) (lf 132504104607913) (lf 132504104607913)) (lf 1663131) (lf 3350935)) (node (node (lf 97316510998665) (lf 1687630) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737953443865) (lf 13960183888) (lf 35737953443865) (lf 35737953443865)) (lf 7449927719) (lf 3227961)) (node (node (lf 156136825323532) (lf 138550679928886) (lf 156136825323532) (lf 156136825323532)) (lf 57729796874249) (lf 69826438291535) (lf 3285391)) (node (node (lf 57727112224777) (lf 666607515399782408) (lf 57727112224777) (lf 57727112224777)) (lf 53331750363153) (lf 139104933028021) (lf 131951059927056)))) (node (node (node (node (lf 2483101701) (lf 7379454317788934766616) (lf 2483101701) (lf 2483101701)) (node (lf 19998793738) (lf 747674507715854348) (lf 19998793738) (lf 19998793738)) (lf 8265082710607389065360) (lf 2039929)) (node (node (lf 5167521805) (lf 8855301933377975222302) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864357) (lf 15570567272) (lf 64325255864357) (lf 64325255864357)) (lf 778271) (lf 3408153)) (node (node (lf 5704425491) (lf 131955220676686) (lf 5704425491) (lf 5704425491)) (lf 1432213954964668446) (lf 132506789388457) (lf 3375437)) (node (node (lf 864779649745617040) (lf 136353267253326) (lf 864779649745617040) (lf 864779649745617040)) (lf 59928820162573) (lf 62129856913457) (lf 3383707))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (node (lf 12685025421) (lf 792711603501269006) (lf 12685025421) (lf 12685025421)) (lf 581655) (lf 17114816747)) (node (node (lf 113810124972175) (lf 136350717116456) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675319459988) (lf 11140530214) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1990885) (lf 3195173)) (node (node (lf 1677910035) (lf 7527091336166825705524) (lf 1677910035) (lf 1677910035)) (lf 175926222979120) (lf 7449960491) (lf 3408215)) (node (node (lf 1026919682362613892) (lf 139654889193596) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 61028331806735) (lf 132507057856721) (lf 8264898028930557345808))) (node (node (node (lf 40133852274697) (lf 139648178307096) (lf 40133852274697) (lf 40133852274697)) (node (lf 1369155863667154984) (lf 8707655917696434176020) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 778267) (lf 14093884494345342271550)) (node (node (lf 10035389073414974177288) (lf 131953475846196) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136309) (lf 107764756545592) (lf 66524279136309) (lf 66524279136309)) (lf 16443580645) (lf 3211569)) (node (node (lf 87971199090824) (lf 9371864822732938641460) (lf 87971199090824) (lf 87971199090824)) (lf 954875284611965060) (lf 16175177963) (lf 3342691)) (node (node (lf 57727112241189) (lf 9298276037806919712880) (lf 57727112241189) (lf 57727112241189)) (lf 53331750412361) (lf 68727329415253) (lf 7379508356586416799760))) (node (node (node (lf 7379454313395251101828) (lf 131951999451166) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466419) (lf 1044926383753330726) (lf 1466419) (lf 1466419)) (lf 6510321741) (lf 3178761)) (node (node (lf 114910844559501) (lf 2031736) (lf 114910844559501) (lf 114910844559501)) (node (lf 94298575369917379513745432) (lf 16376103028) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 15638257831) (lf 3350935)) (node (node (lf 10551960982613777399822) (lf 123158187999296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12101532530700077006856) (lf 132507192090831) (lf 3252619)) (node (node (lf 57728185999369) (lf 846766899026231304) (lf 57728185999369) (lf 57728185999369)) (lf 123709085573325) (lf 139104664461493) (lf 7379562399781945344016))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855355968876922372112) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104984289447) (lf 1044909887320424456) (lf 128104984289447) (lf 128104984289447)) (lf 132506252353743) (lf 9298276040563618382004)) (node (node (lf 1006739467) (lf 98966650126366) (lf 1006739467) (lf 1006739467)) (node (lf 133602945179827) (lf 11946688562) (lf 133602945179827) (lf 133602945179827)) (lf 761941) (lf 3178765)) (node (node (lf 6493974569610265067656) (lf 123158187999296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953559221) (lf 66528037642281) (lf 3522881)) (node (node (lf 104464343359630) (lf 131954818023496) (lf 104464343359630) (lf 104464343359630)) (lf 14027399305) (lf 140203773452495) (lf 3473785))) (node (node (node (lf 2483200005) (lf 98966247473176) (lf 2483200005) (lf 2483200005)) (node (lf 15704875146) (lf 103363488710668) (lf 15704875146) (lf 15704875146)) (lf 696403) (lf 1693419988130267192)) (node (node (lf 112709673787525) (lf 100066832859176) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915996995733) (lf 846773497975144484) (lf 103915996995733) (lf 103915996995733)) (lf 1585320401457348688) (lf 3375389)) (node (node (lf 5704425477) (lf 138552693194836) (lf 5704425477) (lf 5704425477)) (lf 105565935550622) (lf 9150666052579048063176) (lf 3359055)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 130306155323589) (lf 62129454063665) (lf 6198790635077291409424))) (node (node (node (lf 2617368583) (lf 9297978751853001097240) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965000868) (lf 103364831641620) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 2040021) (lf 14020088513050675347548)) (node (node (lf 1187857) (lf 8855364989270316662824) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 846774598292095024) (lf 34638307680295) (lf 34638307680295)) (lf 7315726437) (lf 3162407)) (node (node (lf 2080563207) (lf 112162266251316) (lf 2080563207) (lf 2080563207)) (lf 106115624304816) (lf 16040943819) (lf 3318163)) (node (node (lf 10847144912192706764806) (lf 8855446067257749012544) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 100949364644899552838074382) (lf 8892402629997261095088) (lf 1179664))) (node (node (node (lf 79791760605869320014209030) (lf 9371864807339775852568) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12953460905) (lf 9932570644) (lf 12953460905) (lf 12953460905)) (lf 614427) (lf 3162371)) (node (node (lf 97316511015053) (lf 123157516910646) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524279136297) (lf 12751192120) (lf 66524279136297) (lf 66524279136297)) (lf 15906676901) (lf 3195187)) (node (node (lf 10671579283) (lf 9372026952319524274228) (lf 10671579283) (lf 10671579283)) (lf 1646665) (lf 16980517101) (lf 3342697)) (node (node (lf 57728185999399) (lf 6493884492663606050824) (lf 57728185999399) (lf 57728185999399)) (lf 62127843434513) (lf 68727329300565) (lf 100065222246416)))) (node (node (node (node (lf 1138823) (lf 86871619387416) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 5460875833932270125068) (lf 128104447385737) (lf 128104447385737)) (lf 132506252353741) (lf 8523817079)) (node (node (lf 9597722763) (lf 113260301500446) (lf 9597722763) (lf 9597722763)) (node (lf 133053122240658) (lf 134151156957240) (lf 133053122240658) (lf 133053122240658)) (lf 16980386013) (lf 3162383)) (node (node (lf 7674638256168252833928) (lf 131954818023496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 138551351550132) (lf 108807456308923179341512744) (lf 3227973)) (node (node (lf 106113677910161) (lf 123158993305676) (lf 106113677910161) (lf 106113677910161)) (lf 7181295691) (lf 1144046262788341966) (lf 3219847))) (node (node (node (lf 11074084997) (lf 113259898847256) (lf 11074084997) (lf 11074084997)) (node (lf 15906250923) (lf 12617613324) (lf 15906250923) (lf 15906250923)) (lf 12544308438262509879364) (lf 8523849851)) (node (node (lf 43432789811215) (lf 123156577386536) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996881045) (lf 1098981674178215972) (lf 103915996881045) (lf 103915996881045)) (lf 843877) (lf 3359007)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 139650796011678) (lf 9150666052579047833768) (lf 3375445)) (node (node (lf 10773348927599102173188) (lf 138553498501216) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8707854109071898132676) (lf 13577312604388730732592) (lf 86871082516496))) (node (node (node (lf 11208302727) (lf 112160387203096) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877964951692) (lf 747678905762365460) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 1843353) (lf 1139548160517701820)) (node (node (lf 26939175854089) (lf 100067638165556) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841255) (lf 1062952877964492848) (lf 105015642841255) (lf 105015642841255)) (lf 7852630117) (lf 3326247)) (node (node (lf 31337759285257) (lf 136351522422836) (lf 31337759285257) (lf 31337759285257)) (lf 106115489988768) (lf 68727060930667) (lf 3473761)) (node (node (lf 126456052383911) (lf 9150539933640156676168) (lf 126456052383911) (lf 126456052383911)) (lf 130855844044942) (lf 7852679219) (lf 113259361976336))) (node (node (node (lf 84122371432581) (lf 8264898036627138740254) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174817457) (lf 129752305074196) (lf 16174817457) (lf 16174817457)) (lf 2056413) (lf 3260675)) (node (node (lf 97317584773263) (lf 1572928) (lf 97317584773263) (lf 97317584773263)) (node (lf 66524816023605) (lf 16375513144) (lf 66524816023605) (lf 66524816023605)) (lf 1892455) (lf 3359031)) (node (node (lf 1279072873453092876) (lf 113261912113206) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 57729796874309) (lf 9298240007368016167116) (lf 3309933)) (node (node (lf 57727649128485) (lf 6493893499862860808200) (lf 57727649128485) (lf 57727649128485)) (lf 62128917192781) (lf 139104664576213) (lf 112159850332176)))) (node (node (node (node (lf 1089541) (lf 8264852997332330070040) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 8781316788803793485836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 132505178546321) (lf 7986896951)) (node (node (lf 1155085) (lf 136350046027806) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 12751994942) (lf 29140480991253) (lf 29140480991253)) (lf 794719) (lf 3391763)) (node (node (lf 97866870849683) (lf 131955086458956) (lf 97866870849683) (lf 97866870849683)) (lf 69823350956063) (lf 132506789404841) (lf 3408201)) (node (node (lf 123705863905425) (lf 139651667968076) (lf 123705863905425) (lf 123705863905425)) (lf 42336231399437) (lf 62129856946257) (lf 3441021))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (node (lf 12685025445) (lf 90169483231246) (lf 12685025445) (lf 12685025445)) (lf 1098999269653250196) (lf 16980599027)) (node (node (lf 87420906365067) (lf 100066832859176) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098981675319574692) (lf 130852890460196) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1594336947366314084) (lf 3490079)) (node (node (lf 954862087250813074) (lf 139654620758136) (lf 954862087250813074) (lf 954862087250813074)) (lf 175926223028280) (lf 8255283307) (lf 3490133)) (node (node (lf 15369314469) (lf 139654083887216) (lf 15369314469) (lf 15369314469)) (lf 8707854107422429315212) (lf 132507192074449) (lf 92368640737296))) (node (node (node (lf 13745036271623) (lf 131951596797976) (lf 13745036271623) (lf 13745036271623)) (node (lf 62125695639569) (lf 792714902036152340) (lf 62125695639569) (lf 62125695639569)) (lf 1117015867118911640) (lf 14093884496544902529118)) (node (node (lf 44531361882121) (lf 113261777895476) (lf 44531361882121) (lf 44531361882121)) (node (lf 104465887019174) (lf 134152230699056) (lf 104465887019174) (lf 104465887019174)) (lf 7852564517) (lf 3309867)) (node (node (lf 1261038683667218440) (lf 7527172400960118521908) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 11953940565910847266820) (lf 13429734148749317144652) (lf 3162467)) (node (node (lf 26940786663461) (lf 9298239993616737894484) (lf 26940786663461) (lf 26940786663461)) (lf 53331750412365) (lf 2007157) (lf 136349106503696))) (node (node (node (lf 110512261243017) (lf 1294366) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030800529) (lf 1044925284241702948) (lf 132503030800529) (lf 132503030800529)) (lf 2056347) (lf 3482023)) (node (node (lf 114908697043081) (lf 1736788) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023593) (lf 15570796648) (lf 66524816023593) (lf 66524816023593)) (lf 7986798631) (lf 3277113)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (lf 12101532530700077023300) (lf 13503584177088541573222) (lf 3342703)) (node (node (lf 31339370061833) (lf 8781316786604770230280) (lf 31339370061833) (lf 31339370061833)) (lf 62127843385361) (lf 136905641205941) (lf 136349106503696)))) (node (node (node (node (lf 4630585349) (lf 7527028270378879615000) (lf 4630585349) (lf 4630585349)) (node (lf 19999309867) (lf 792710503989641228) (lf 19999309867) (lf 19999309867)) (lf 8855378520966094717072) (lf 66528306077753)) (node (node (lf 9887797105876965343236) (lf 8265042151815214858270) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 15839002732) (lf 64325255864341) (lf 64325255864341)) (lf 1843297) (lf 3424537)) (node (node (lf 1677893637) (lf 136353267253326) (lf 1677893637) (lf 1677893637)) (lf 106115691372703) (lf 136905372803273) (lf 3391821)) (node (node (lf 1008894837821472912) (lf 138552290541646) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 59928551661581) (lf 62129856716849) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 8264952076524132401176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906349233) (lf 1071934784022183950) (lf 15906349233) (lf 15906349233)) (lf 974871) (lf 2072701)) (node (node (lf 711647915559436422) (lf 139649252048936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1499191) (lf 882808892198256678) (lf 1499191) (lf 1499191)) (lf 1925351) (lf 3227941)) (node (node (lf 2080579607) (lf 7600878312461798129716) (lf 2080579607) (lf 2080579607)) (lf 106115691421873) (lf 16040960235) (lf 3424599)) (node (node (lf 1368103) (lf 8265042170506912530496) (lf 1368103) (lf 1368103)) (lf 100949364644900102929465414) (lf 132507057856689) (lf 8855193839290336739344))) (node (node (node (lf 40134926016521) (lf 8855301930079440338968) (lf 40134926016521) (lf 40134926016521)) (node (lf 1369155862660448272) (lf 96766955749396) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 680011) (lf 17114808558)) (node (node (lf 10035389090457605750792) (lf 136351522422836) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737953558569) (lf 129754989428792) (lf 35737953558569) (lf 35737953558569)) (lf 15638241477) (lf 3244337)) (node (node (lf 1269787) (lf 8855392017465150701620) (lf 1269787) (lf 1269787)) (lf 1026932878649892996) (lf 16980484331) (lf 3178857)) (node (node (lf 31339370061863) (lf 1540179) (lf 31339370061863) (lf 31339370061863)) (lf 62127843434569) (lf 68727597867093) (lf 7527082309176361648144))) (node (node (node (lf 7379454317793297612932) (lf 136350046027806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1378164161762459699) (lf 11141382182) (lf 1378164161762459699) (lf 1378164161762459699)) (lf 8389402717) (lf 3211529)) (node (node (lf 97317584773257) (lf 2064508) (lf 97317584773257) (lf 97317584773257)) (node (lf 94300641436780481776877608) (lf 107764890763326) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 16040911015) (lf 3375425)) (node (node (lf 10551960982613777367054) (lf 131954281152576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 128107132035269) (lf 140203907735783) (lf 3375481)) (node (node (lf 97318121824421) (lf 846767998537875464) (lf 97318121824421) (lf 97318121824421)) (lf 132505178595533) (lf 139104664330421) (lf 7527136352371890192400))))))
set_option maxRecDepth 524288 in
private def p21122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e3ce849b0f361962374c77d0dd1316e5c9862498b317d43154c578322106262ac2e718a7184c3124c51864a1982053c0a7002910c62138430989f02740b94c4d98660cf2625c1231751312621f8624988f1aa43804c4586ca0dea5d0c4871741310e0948ba0988304a40b84671800e1d1c3384c3f890205845f6c49d17d930f609f815298770bdc5484c3980b6055a585c49d06322c2a61bc427023210ca39bc7530e6d1a5638486948e4f1e743934c3588d211640b84c3382a62f9c3814c31884e04a42f2848708652f16383833c9627125c5f78bc516251de63bd8778985f12542b28648985b050c5f54c0b892e302a615c15f02e130a63a887530e0a0cf2613c403079d302e6058bee984b048c0b84b91893a2e42611c48b02422fdc5eb81528d6f126c35b4c218916109c09185df0866304e6098622976b126c5da4c1f8c5e307260cc4270246306260ec5e11739306e2498650972b2c342f28b949787125c23f862f17852fe65fc86208d6f1adc0bd4c198bbe10ca60bc3c90185305606583389827144c3c0406b80de01ac00a4c1184f20d3a5cec49708fe2e72607c42706a610ba377c79d0ddd30363c086228e771e7439d844098172f1419d4bb788d22eda383c7090e0d1cae3bd872a9813159420983b496132c242338172980f18d43304c0580ba055a5b7c5ff16dd300e091815298030c241a745a98ae616a25e1c6591786129220cc41909592ffe282862497fb0fcc2504bfb89fa14aa5fcc43b06f5156e28d855b09892fde090817097eb10f40a84bf380ba05422adc55b0c7219225f8c3f509452fbe24084a497db129409f875502f61ae638486b88de31e143784beb890212940a98be98e9a2f9e3c2869e974b1e745d24b91972205ea357c6ff0e0a1e743a986af0ea205ec22d84a497670c545d98bb8971f2e3c3cd4be58646061423b8660979b2f343574be38792162a5f0c63d0c7613125efc63b0ba91e4620083910761129e23f84970dfe1d243c88339094e16943224bdd82e6025c0834bdb8ea61d425ecc17117af1aa434e4b8982c204fc5c4817a81072c640a94081810200240414bd5891e19325cdc51b17352d9627d84db16c92f462b885ac8be717b42fb84c48bd717ac2f9863517a12f4e0918ba1884e2e825e8c65f179f15ec2bf84c49797126c5e54bcd8f3a1d225d2c49b17492f2e25287490f3a2e96357879b174905a60b480b703052ea62138ba897932c345e3c337178b1d443a9870497871d245e0c79d0f352efe28f85cc977b03240b74bbb892a15943274bb98936186c18a8658976f126c30d83190cb12ed632c8bb38f361e7437f833697632c8432147938f2a1e4a5d7c7970e6610ca5d6c7370ea61e6432147318e621c5e3ca87168e671e143994bab890e109c2198b2916192ea62198153174f1cc43ca869c974b05ec21f865897471cc43ca86b0974310cc39987850d5605c25cfc4fb0cbd2e7632184a516432c843c94b9b8a2a131431e857b0cbd2e662f585f309892e5e59181708d531e543544b958c462e4e3a887530f112e4619b86af171f1e7437f4b8d8c5e190a5c5c1610ad62e260b886af0f3a1a9a5c3c16903092e1601481ac97070be40ab4b81809e07425bfc7890d471d4c3514b7d89b614a25bdc25b0ee31dc435e4b71858a13d45b84b798a7a2dca5bbc4fd040e2d3a5bac4fb0b112dce045822096e307640e14b6f89261932388c7470e212db659d86ba8ca716543294b6b897e130c0e98011051d2da635e877104b92d9e007801303a613041474b658b6214aa21ac03b08691d8e3be876296c701440e946898f1e1a225b0c6d50cda2032333c667000d2d7e065825a8d8f1b1c3c68b5d8db6096a5adc77d0ed91b965a482628d4b1e34372467b8cf61a92329c53509e2155425b87690f1a1d5a325c64b08de194a5acc4fb0a552d5e27d852896ab155412e8b538ee21daa111c53b04452d461cf88d4969f01440e84b418d121dc63c786dc8cd319a45a046758cea1dc259dc78d0d8d088e044839f1676088a365c03d09da06f2336c66d0d951d7625b86750eb92d3629d821e969709745a4c6c70f1a1b6a5a3c6c90da71e3c3694b45807a13b41af46e7807a13b41b046d18f1a1b421dcc78f0dcd0ece1dc846d07651a363a3868c96871df43874b418da2088259fc76d0d7f1df435f402789a6009c0d84b3d8ba20a3259dc55716731b443c68768901b011c0e240c58f3a1aba061c0c3001e0312404c5d1055a18223f1c7e3101217a44064b37808a2cd627981c49667086410984e10a4d2cc62e884dd0c05150e0498543044d1c6e27f853f0b2119e6255865f08e60f2a33bc7870f1219dc33c871b0d460dec21e8154965f1dec38d453189d20d82297c531097214ba596c5490b152c5e58b818902d20052595c4f3038d10d621a84e906c52ca63a585138f2a1cc2288c513095e1442593c7330f0a1aaa592c48102de128c591c6a916431e543a54b1f871a0e8a21cc43f0872196258ec39107f60f3258dc391075d174e2e9828c8b1f1524113458d8b1e12fc2c64b198d5e1e7434d46b78cb21adc3a987a2962f059c0c44b1589ba149a589c2ef066d15ae24e8161161d157e2af856b09892c461748622961f0c4c5854b0d892e11ec2524b0b829205ea584c47d07e20e8a583c49707f212a2582c0330155) (ReplayFast.packedGroup 6 0x56209bc13b001a04da151c4330e721bb41514d3587e202743b94d3382461dea698c5df0c452ea60a185e9175117ce33085f30cc534be27e81d28ce305943384beb815e29025dec13f02c2048c2438beb08661cbc39c80c50d5a2ef40bc4c7b8bae31ea696c17b174610ca695c12105e61dea003c09d01320d5438980069a53024c00a4d2789b6192a692c4db0c55348e28182510b5d34861e484229a3f18bc3984b978246121c5cb4d1d8246346e2438d1982c22e5e5cb8bee97530b6c5d44b9585e62e5268bc3090bea0d1c689cd130c95345616d815298730bec61c4bb7976e1d22689c5bf0c55344613a83469a1f0c441a34d0d8eaa1a5406f4d0b88f6128a684cbcd1619341e27d8be09a0b01742828b7e9a07183c3114d018e821c441aa46418c5e183c32086210b2a195a67fc177033d33f63a68be70e921bbc0a1815302ae046402a82b9043209f40df82ca95a70c845f086608943016c2504a5f8e261b122c3cad3085a297a2c2c5870b0a1312396c65f0cc215c4188872d07892c2e0b08b0a99f705840bd4cf9825229aa396c72d0d7205f267bc6970f411a9e35380c50e4e335666a817886fb10b41be46058982181267acb2318d533ce3c48cf197b631aa677c2dd0c45181e3a586a90f26181a676c16102e133ae1c6846a99d3159420985cc99cf00dc1ae4ce58a4231623cec3650f39338e23d83e906a6322a670c5210c55337e1b084e5076933762858c549987330c3284b1b87fe2c6a5fcc05f0a162fe266dcbcd0945336603a815c8c17186c30544ed89da0d8a598c2b516620af266bc72b0e9d335621e83c099a70c443304cd1862215c433243a387461a725f4cbe909510e8e04e83a2999f050c1748c02999b0c940c24ccb89f6162a609cc130865332601b835e97d72fac2194cc78e320de25fac37d06f610b45fa4cc5890a04942f48432993b175c21b835106fa32741bc4cc388e60eda280c1cb0a0133061928664997f02b40c44cbd8ce21b8265bc60f196d30de2eb8c36997718bc32b4cb985e6054c21f8622996f15cc32b4cb586a20eba659c473076a0ebc01b836087471224354871f02de119c1d14cb1974e0562657cc310bca304a2eac2870ba932b62328656976f03145e08bb7161532ae29a84c70a1e155c3ab8760995318bc653c60f0cad2dfe64d8b7f18a53296016807a994713043014ca199362dfc5884c9f8aa2190264ec43d0c3e055a32cc60f0cb1314e1748c529937050c17481569933183c5e14c9786ca0f0264ac50d0e7f1cfc3b04c938a0a2fe2648c13f02c205e2647c47b0bbe2c34594842e8e47120463581610e9203140bc43a186a610c41d087230e69323623d85e51905322e21885130e96128a34fc48306a61a7c218460b8c5e1962303cc350c8512f630584bd0c0d32262ef8485181b10cc5d48513087e30323b8c1ad0ee20992643c4670781321623d85df1907128c594843299031cec3974c7f89fe074a63ec437168a0af263dc54d0c951e16244812318060d4c3c24c798ce21d02624c4df06bd310e2ca83be97e32f9c3a38c4918052fae5d3815097a7072416a4b858a0a0df259bc747166e2e141a885d7086d2e265c984a8970b14143134b378e321d1c282837708761892592c6350cbd1e761c683be8f2b0aac10182d28f1f1aa43b5478d86222f0a3c1c783013d1e165d384308f0719ac34544a185ca12822adc5150ab51df62438c428ef7125c5f546af892e1aba3bbc49d17111dd62438bd28ee7125c592476b89162fda3b3c49717e11d6e26c8b848eb3122c5c6470983d22cda0bec49d02f912a624b84a8878312641e04433884e10ca217c427085d196624d865882f312740bc417f893a05fa32dc49b0cb5195e24d8656878f12641e343c589320f121dfc499077d0f0e24c83c28ddb1c24376466b8efa19aa340c77d0d011bd63be86f48e7f1e3c39f470d8f1e1c3235ec78f0d791d5e3c7876a8e471dec39146938ef61a4a34bc7850d2d1d1e3c287828e7b1e5439e41138f2a044a38fc7950e3d11ae3ce846a8dfb1bf43bb47458dfa1d9a389c6fd0e251a463a386908d071d1c34146f78eea1bda34cc7750d3112de3c684b68ccf1e3433347438f1a1dca37cc78d0df11a3e3c6868e896f1d5c25b47418eb612da39fc759096d11ae3a1846a8e7b1d1423544418e82110234bc73f088119ce39e844082271a5c08940078ce6001a337c66f000d19ae335800697fb125c5fe4c77829205ee24e817a8947125c251465d89361972588c61316212c3e24e8b0e98eb066c20c480989d62022639c4ff165931c61908c068be718f431d857f173617cc31544a18286125c0ab8be9094117ee1c883b48bdf17ec2f78bce98db18d46284c5f853e0a845554c2d85ca050c5d447318bd21cc25adc49705ca30b2387cb5b0e1d2ebe2f48c6c8e63109c24587308ea71cdc3cc471786ca2c7c1bc87170e3d1d46270852a8e63190c0948bae8d3f1cc41bb44a5892e12943a8874d0ea61e143c4869f18bd2fbe24b8bee98df02dc05c80149833122c60c4c5f85f601842858c5e98db122c6214c6b892e1292634cbd902b1319e0ab8b7f0c49311624e813f02f52e3e1ee8c44866b2e3c19a4c658c7218dc2624c6388e211dc32847198f0a1c62630cbe902b11ab638486ac98af123c62b4c5f9892055a62ec6250efe)) (q (ReplayFast.packedGroup 6 0x6cc15e4dad9b5a0ada73bc08f017d072608a828c812b0254113406d80da07241094c7d8bfe31f273ac21b042613f458a4b7f80b6141c5bf4e7383663522624c37f189139c6738884105d22502738c2f305ba2122737c4e7037939b6137834e9cbb39741694e6b809a01e2734c3210cc1130e25d84c30c05393e10a8e4f0435399e27184e5086d39962f08e529cc7175c6414e6187ae366a378c4eb03790ae617486130e8e1bc458882c90bae09f415c4e5f8c6a193a31cc2470c7235ca72ec1c90029396e4b5805d0fcd396613783469caf0c841a3455d8aba131272ac1f903fa037a729cc6b0e9a1d1c5f38cb899df184c677495f8bbe17844af4e5189c635d263ec44518f9393e02781d29b0f12ec6c34e4d8bca10ca725c31312ed3926004800b017d1e9e12a82590f4d391e0628bc1062e391632c84691889390e17c86249c83145c28e8be09c7f06cc1094e3d897612fc29649e39426278c0f08a14885b2bbc533842d15d101a6026802b00f9019e033800100d10a3e15e82b50ba20a3a71dc405079938e62048475879a11d40c14e37890635426c6c1ef1b19370e0f18dc29b3f184c6cf4c4f8912313a68ac1431a29368e1838da2990711ec6414aaf83da374a214c29f155d044e21481129c6b0c247144e338c5e2ee26d3c4fb1b4d322e23d8c8a9c63064c5f24e2f8ae6119432d4d1b8252346a5e5c62f062e2f2a716c3dd06ca0efa715c2bd056a17443014adf975e11a43984add95be289c1cf8adc9c5317d43254bad8bd22eb2713c26d1c4b0c1c1a74e2388ee193a710c43f02f5387e185826d069d34b62438d2c9c3b159c186864a9a5b04a40b08d2c972b06cc133821a971704a42438b8a8adf183c5ca45419b7215bc2a0865e87430d942448353024610c434f872f0e4e0e8270dc4fb0a8a13125f6c45908d22fb26e0c0471b81386602780788b9f173c1414e178d061b0a70ac38d0c5e1e8a709c38900f91ba6374827e9c230b3c15d422389a2088a707c53b0441319e09f8c66839f13fc0e741cd80a20732706c5350aad382e091882a9c131b4c1304e07809e381627e81d09c07032402180629bab1b7c35f8dd488370e5420d4b6d96da37b2700c481176d37fe19682d09bfb01146f54dfb8a7636f26fcc2051bef013c27f81d0969b1aec3688b4c838f01140e34df5875635ea6f9c53d04413636266859d09e236340d54df18b3a37be278850e9bdb011c6f5c4f5038937a629e8dc49bcf14f46ec4b35808e2cd26f2c0930b1d378e0b0848102dd37863a48d0a9bbf18bc3cd4ddd8d021b7a6edc7450d9d37660458dc59b8a096a6ebc4ff169d375601181a8955f0a6c5574dd3803a06b26e8c4d31b96373e59f85569b9b13c46e64dc78112371a6e6c4cd1b1a372a5f1c53f09fe16cc5f14dcb804606b26e4c3811689371e29e825f1b8b1b4c1104dc3808e370a5a0c25f1682027a6e1c4f31b83097c5a481c49b7f12bc25985568e270194342c7130d0936f604482209b7700ac0718d969b7314fc2b74db78b020f2a6dac38309be00c41b04cd787ba128a329c4c70ca52f3621e84a3179a05ea3d1c3e30ae61e8c32b843b0946335c1df47a38f462f6c251435f8062137c1c1835e9b671394274864a9b6300b403f4daf879a162a6d6c2bd022a0a3a082c105152936ae0058013026936a6004801102690b1e16388e49b4f16c45be4da5849e35c62a48d709a7709bc69d4da384ce0d1a1a5c26d069536860c681849b3f0b9c5b14d9d84da0d1a69dc30b068d0a962f282a498b734ec35846ed8d5205b2152cc3102521ce437682a496c7141c62d8c6a82eb13fc5b1416d82da116c0ba4d9b88fa128a6ccc0371b2f023c0554b098e961c7c35484811611365620e8d938b9a0f242e2473f8e7e143a6c8c5270976162a5dbcbb718d52e261888c3e8d6b0fcc5c48bfe88bf1ad439586b3093a02bc1b2869708be0f02232c465077d31be6c18c6f030d363e04780c097d32fa46014d8d8a1e362e3a286c4807f00fc00a4d099a1231da6c4cb1117262fba05dc0bb0799361e26186089aab183c6aa4d858c362f0a6c1c167030936062f48baa9aff297c1aa411782ce045a63dc4950ada193a1d2c48707e2027425187730e96119c38f8513074a31ec21940078136001a6bec50f00ca1d9634187649af70f242104d7982861dea6bbc02b015535d61238d73849e35c604882269adf04a45244d6d8ace193a621c05d02b10e861f5838d18860e826b0c48d1ac135ae19186609a73153469c4d47891a351a6b4c1231491312e24381431895359e2a686449acb05846224d638e8e18926b0c411095932061b28c80975304945d44bad975a10ca6afc6bf0d1535762b3824e8633239418c88769ab7159c1234083827e020c6224d5988b231aa6abc47b0865349e26e8d268f371e6c2514d5588f6304a6a9c14302a535461a984308ea71d4c5c647e58bca1f926a7c74717ce189421f8152975312145d44d4d811608726a5c40709593526133824e9a8f103c2564d45885a2bfa369c6d30db9350e1fc84a299db120467646af8626052435783369a33120468c42db85b6308a6a0c1210ef534fe2fe864a9a7b19d42ab4d1582423452659c44b091e103c2b28cb317752c6e2b28b1a9a771aa40b94d398ae2171269bcbe718051e6e3cd874896532ca4618413b80b6) (q (ReplayFast.packedGroup 6 0x3782649c0931d6d321e75c8754974b0c5c5d2417f87ca05fa62ec125190530ee0628bc10cb619742348e209813092c7378244975b11fc5d64bed8c5e19125efc65d087638ba5e8c39107a112861fc84a08f2b0adc31584e108a20b4c3ca8bfa979b13a41d7417f8e4e0314057817f02fa10f4643445b97da04fc3078e4508b52e161a98b84894b12944784b9f84b223ea4ebc2f713ad0d761ae874897231afc6e547fd97221ff41fc89c097230fd41f988028ca315b43284b8388f63932590cb210c892d8e73d874c966f14146b183f30e9a3afc59b4b298e1a1d8258ac2fb16c52a8e19088288ebb017464945d98bb21d724ecc5df0c410fee1c883fb0795037e02e80de92cb0f9423e84a30e9203143938964934b0c843314965871a02bc66a40f981f603e42e6490d892a30223bfc3dd198e335a34cc48119ea378a33fcb29161919be5ef8bce8bdf048c2194461812e05b221bc12319d9106604b81068813046421b43c1861a39e2085c10b11dd0dde21b8445168905e623d81250bca394a0a3cbb5028b3b6419b412b8c6a334a085c10b089e30ec66c81191a3223e2085ceb31d86042c2048161121a3b54095850518b904ae76a84191066058423080830246110c4ec410b881230ec48680c702162a4417182ef05f225944188505153a05840ea848117de0fcc3a4874d179a03143a3871902f60ddc1bd843f028e007c310806309aa19f433f8b3b0d7a06bc53c8203038229fa085c17905f220c4486840902f20be44b282f917de1d24767885705f205845f78749018a05ec0a28147087a02b43aa87070e9a1c643a585130d5212041778d1902e6042c0108087082619bc427869919be04aa0bcc40902f23a444188161027e2e420bccbef0eaa1c1c19b896517de1d54383874d17ce1d2c3548749018a12040b0813f17060f040bc4457973e3a6458a86488813243422b85050b263b0c31a83670c3a17bc24784ad153a197c2048b9f1b2117be22b8ec30c6a24342f782f9106214140b0848117de0fcc3a4874b0e9a1d543a780c50d521c6438387790efe2f340be837b015a0154766477f86220ccc5e886648bdf243422b850502c2317476a8ec288af3b0c22b8c070622110c20c816110660be404181231349115e22b8ebc893b0be4414445791f62fbc3aa87070e961aa43a480c509023b0c31a8161121a1874330865f062205f40568a91021616dc54e861f08ae17bc5514461827e127430783171c8e11843bf869b08c611a467986249ac70fcc2544d5184321e541094cf3970619641b68cf699e31bf4367445786ce115a085c1730672025c0854cdf87d23a7a61dcc3b11510f0605680550781317662e83368e0b33c43824c5d9722358c38146b78c1e1adc312845919e51ade3078c5c88c30be409f849d0c1e391c18b86b70efe1a6c62284610c4a2e0c6a886b297bb3a14427490d9d6a113c48646ff93f629e40ed8a7e87832f7419e410f8dfe1c145e08bdb19bd041e083810f015a0f4c1e04ed98e021aa461a490d9d6a114c4864ed78ad62392189c31311c9392e18b8e4a921b2a444868eb505ee346408c8cd91159106624784189dab0c446038d4a9da70c3454a4c79824e31e2768c1e11bf93b3e062816102f92a0e1998a829d9b12045ee83389d97141c12a85ac983717fc60d4c7d892631f25eec25117b93b2631a8c2e8de7015476442fd8de60bf21bcc36507aa0de2764c11902b93b1e08c8cec9d8b17846774033806604d2761c2a911dd3aee3c48bdb1d5d1a7e1f5869e988f0ce462381729d3b04fc0a488469bff00740d74d5993163a744ca4cdf9ab2196260accdf076101ce0398a8f825e0572154c8ff0552195418b8a97066205dc19646af88260eca154c2a91d7623e2154c6af1d563ad4224833102ee2a3c4d58a950bbe2a8c1548dfe951f346408c847f1d5e1d2c35484490eaa1c1c3c98749018a2a3c17b88f70bbe190c31688a919b2334c60a87c69d8318b41dc4a8f9d563abc3aa870708920cdc544831105a20aa454785df11ed1abe35788e49d7f04646a74ebd95220be442a4ebb889e3ad275cc707067130560b0848b02e630540be410b84a2042a75bc051017d10be1a9842f0f3919e633c8583080e11b41e54eb595223ace17c882a8f3b0f543ce445b8e92116c35b4eb1819e0cf2663ccc70e99116e22d8c6a9d5f11fc6354bc5978a1e2a756c2f91879358e21f8d629d570cc4754c30f15293a9e20b85cc8d4f02bc1c686a702e53a9609188269d470c5c471473582c21df2357c2e30d5d10be39a842e917322e42838986885f120c2174ea18bfa17c42624e9f89060d4c217861f06ed275e283862692cb0c5c41c495f93ae257c4b24d5186da1a5a34fc4830a0a354434f851308761e045ff4e9d86a626a26a5c317120119e62c186791a953a6e30982e30c453a6626d85269d2f06cc6ae4e95857a138c71543b98bbe190a141c6c907720a0a722c0c517823912749c6351ad91cd639587349d230c5c4d84e8f821e0f240834e8d8976158c11382488c0b12e430249d792be17944eb4e8b89fe0862744c04d017d13b6133834e86bb2f0432e435b87020dfc10d803d09d900c61ae835b168a00c426f821a9d0f16cc32f4e8586a6214a741c05d13f53a066d9835a9cff00e40de4c6780b6319a73ec3890a5d39ee08c82b89cf3) (ReplayFast.packedGroup 6 0x11342258d47126e247c22189111232126c30d837912491a5e22688ea87ab0f54035831f11ca110c30982e9184223da241c31f11ca038c1ea806b031e0c8c18884830c17112c478448382861104091848312420e846b0891a8907109c24d861b0c161e7c3d085130d2e38dc1b28d611229110622188f687ab01ac086818f06461dec498893901c6315c490844b088624d46b0891312520e8448d437987aa0d94213848306a619cc39d84410e3e1c5439583788ef704340c7832311f223fc0718c5711ea163447d8573154101ae035882a821b01ac415877b021a2cbe5f7874d17ce3454468477b821a0c8c188847b061223fc6c2890088f7063c54a43dd82860ba45f78b630ef5043618f88e480d70c7c4728455187a0f740c7845308ea05a41888c0508f623c4642861b11fa1e6c685862f0e9a23fc3a3830919ba01ac4548273165e02e40864c858646063c61e845307ba1154602847511e224dc685874d0e8e337445a827319b204646428c01127130f622a8475063e0c8c472890111fa23442f282dd025235546024475889223da1eecc0508a611d447883dd11e911d61e9818f017a11d2602c44f11f101ae0c7845307a60c44251874911e22f040358449182219740ae88f711f615cc08c8ce311ea10044794bdf842634bc10d4b2f99b201cc09680148f130b8454843c387c615cc1e1427784ee14842e644578c6a115a232c36507be15cc2328ca68f0f017428283f717fe1e1c3c48b2f0d4630122f8c5f11d852c6e58d8a7096472c8c0b643e797821c9c2b983e717bd1cfe17c8c888833178c2ed873e86f30de402a8418824b0bb40928c3c9deb0c943314ef385f22f2a587c48718491226244809d02c2316c5874ef185c2312a627c1610ee9060e009818296372c8c6274a7d892a2c6a539ca7d03e629ca776c5f51dd90a36260828d05a13bbe13c818f06993bb6689834e9dd706546084cd3803e334a774c32105a927fe55289fe9a0f198c6838660979705845e541cd839a061a5c1c125170505565d381549dcf063c66643db89120f6a611c161027e308a772c6bf0eb5020e0b0808298930ea46244ee389be3322770c5a10c3e0dd40fe85109bb713cc2878ddb1019071e3a18578822304440e34cc789e6011c6634bfb840e2fea2e7c1110b9d3b7e2798cc69dbb00641cd8cd2832f065c0854edb80ba0be41fb850506761c0c38c8be7180b0dec6024c898246322276cc2ed1a813b56346809e94bf0c5c61d435789b20d5c52f875a9d9f01440604eb39d6638da766c30b1ad933066668477198110661b2838d08322c7a1e1c3c31a153b0e31b85d49d7f065466c4cad995a38b275ec12308613ae618b8c3e86bb0d745f74eb7808605040a84eb58bbe2eaa759c72f0e4e1e72749c18f0689399624581211cc917be24385ee993b003c0554ad9890e048c0b74717993a04640ac81510c3e0532353c1610e2d01ae0c5816915b201aa1edc161013a0f6c3534e6387a6398a622c1611a1e3112661c4950ada330a6ffc3a91b31358e1e4858c856713ac1594cd38996334a691c4f50a7a358a5b9cb3b0da220342598b72998f07146ed850c98c3183c32e449189220d641d74bc798c231aa4eecbc717dd2756064815092c7153469147e5998e26e2189c31310ed1f8e3f187e50fa1135e26b8dfe92bf257c4ee89630bd227523f2c5df0fc9319e28382fb18cd043e08783388a5314ac22885289d0b0b945714d3f95c62ac40ec8ac098bf2bf430f8af6867f0cfc1a18a94954b07c40f28aa495c3298c62f8ae08ac3158469f4c41890e310273fc4d31b952e4e3078b929573159c55c4e7b8e0a0ce2737c30d1d25366e3178bb2855f092c15782489967186c18a814687870f0c3a44bcd82860ba40a94bb385c22eca327c40f0aca123c327864b196611cc5e6477f86ca1dfa549c5f71a4910ee1eb8d9b08761d22541ca9315062a22726c25d0dbe19b46f64b6196c22dca723c4fd169d0d8626f83609c8b14ec5b94e3987320dc41aa43858b820e142974e2f8dfa15e2714c56907652db61c18d2a835f2db40d74e21801e002c03e4079801e002c03c4de18b3238326c8c5971c19071e16181c68d9f1b3c36c8d63838a00141104777862e1dda6a9c2e11aa534ae26f852c951f31bc0358a8e9a330c8c6034cb1809a363a56cc0ed02ce060a530ccb11c6d0a5e530829b052e2b62530ca670526298225aca0b06e62bca140c451089a1092009c011002603020e3cb3b0d4a071c25a8280972714145fe8b930c412f960c68be499eb00bc27081bc8ba31744145410d82d2060c086816700d50ace1598e7e99e7010c00c80c900c91c36265870906aa1c343644ceb8126089a1bdc43d06f5053621e814d06f527361f289cc87871c9c5e083c299bf0c7c1a441ef83de372a66bc087013d01fe027820100fd2f5631a8bd4859b186c1664cd582421dda55cc30d1c5129c623e83f1094510ee24c847d19d50f165388aef05362ae206fc3f501bd0f0e1e283c3087632b2071c0bd01c5334e1b98354937f031c3fe89bf07ee271a5e5c12301052dae09f8d2a8a9711fc25140e3832238e2034c0e300d102562a5809496cf0b3c5b38b6b044d1c5e23f8bca88bf0f8422f42db82860b6a1ecc3d50e2d0e861ec83a0939b0fe41fa89cc964311fc5904cc78bd2269a0bfc3e502fe)))) (q (q (ReplayFast.packedGroup 6 0x20b4302885902422fbc0aa874b0e9a1d543f286a90f261c645f3869519da05b43228d15112e025c2a6855312e60c8c4c98ee7031211141da87f7015a26241e98bf301be01742d1837a905b11dc316882d183a225c68d89248fc7178475d8cee885310a453646058bc218b45ce45d3934a160c280c32108ee3b9c16881890026174a0a9c2f302a510a622884228393072446842d78f86096446e41c98c6a0cc418781c91a8e0b5c31d842905162bc41928d76885318d4198830f05ae11542148adb15c6139e14a8a6a8853111c09b42d791fa18d4198830f1afd072619881c90c6a3aa20e4ce031b420c4431a8331061e18ec31e84770852357c0c482d719d60b5416881cb039211345f081a509ce03bc072824a85af0c446d0863b1bfe0b5c1888da11abe11dc0c484291c060cc423786050886069407880ef1c821f8c28085c71cce2f823f1c63b08de2f3c73385cc8c0b355431a8331061e302216bcd5f066218d41878d550622368470182d70c0a064423b81890cc60b442e98443002612f41e48afd15ea17842f487e30896273a302c477031218f40d280f101de02f43318ad115ea162c2d384fb15ed0b5e6d08d5f062211dc0c4842903aa380c31a8331061e18ec31e846f0cc637946b681a5018e03bc07280eb017a162c0e5860509f60b5c10b81c912be0ddc1ca8a0b15a22b145358a2f003602245a04d6d8c6a0cc4187844312bf12f44af8afc9abf0cc470181a1089a355431a830f0886302625e8afd0bc21f92214ce030c6a0cc4187842902ee35b46ef8a6a8853357c2148c091adb0cc470181a1088604da604c3310c6a0c3c53544299b420c4431a8331061e11dc0c48c090c7635b40e4844d0851302618884771b420624701863506620c3c31e81a519d603bc0728d6d0ba600346044d5f9c0604846af880e885318d416a82d1169e174c25c8605001a06f42144d5f862211dc6d081891abe0b52701cd550c6a0cc41878e0308aa112425e8afc9c0711542f485e1124b11244924dff83920b426efc1211055368647282d90c6a0cc41878ae29aff0bbc5714d7788aa11340d04d6d85ae357e6eb866289cf139c27184289aab18d447f4d478c6a3aaa67cc13719f1009e2698dcf004d34de0c080f1034534be0658dc099eb1344678c5990a6a0e7c2ab4b3583c62cd266ec4ff03a2336e007858e836306c466accd50d752e061008b80838713d40e14cd58da2383a594cb290a1d32fe091885a995b1a0c370825a992b03ac7354c89899a0774279850e990b0e546bb470d86e61c32640c5b50a7e162a61ec043019e0192570c2051c0d29a627a8ded19e215e2525c4b9097616223f1c7e307ee257a214cae10852292c14e8a68833b0d0c0778181033a113c0d14b478a7a37f45a382209643006406b8064826b045409a44a9964212a23bbc1230eed30b604780e907923b3a612c5bb1af52e162438cd48e1b007c38643eb87d62e1226cc02909b1308e00c8e029843122c5f6477b82ee1dea5b1c323030d0d5e01483568b9f134471c434183e20d0214cc2990b9d2cfe0748dfe80ff00bc03f435b8c7e0aa215cc143057100c61ad80309663123c6b64b05831a0d3237ec4810df92ba65ed8d4295af048c42044d989b235fc3ad4329865201ac19749d989a606b249cc9391abe39fa49cc023073a033404f45878b0e2b5a499c4d31ba51e86347868682df0b1412e8b490385049e04380b10f05026e243809b024e05ba394c1b31661189e2ef8626895b123c256844f0339119639487a108c9248e30981430e7524860918baa8f3b34dc381471f8f3a1c9c38f491f8996325223ec47d1c2924762b98cac92330c4467d491585c234ca488c1231aa51e3e3c7874a915b1204612482d864636823cfc57113491e6e17c8ae28923104c0548e28881b10342b484908ef7127c0d0472b86463bba38fc7491cc11bf666d8cfa8cbb0c1c7394607841e33d22aec18f1c3d155629a84d30aaa2cfc6e944d788e2388a06ec17301ba057c65f447f85e6308a1f3c5630ab90f7637e86d886f31a34348809f000202ca1a0c29d09ad05565f781210c0d04361a3834f01d60604744406b863e0c8c188806b021a05540c9818d0682060447c847f11ca2404415861b0f8e23ec47f83dd07f22c1c2408b2f11fa1d243cd85f517820f9c316865d11ea19342b8846d07a105560aa837888ff11fc3e388e5120223ec1fc861b1bbd1c561858a9484eb14144ec4155863e239408688fb00d61f1c227844d089620ac47e8d0511e1043618f810d0326112c6a3844311ca23c447988f706a6055413a8031089e20ac22688fd05d22ba20aac10d1152055434bc44f1055055603587c7021a064c22588f100be110c47b8d4711e60c7c472814305ca048c0aa8e3689372c1412243a5874a206402e88ac874b016c02f882c821b23e41bc834306820634035831f06460c443e388e5120220ac30d8bc311fe0f7447e844711ee048c08683a5115223cc2908ce10aca398c2e643dd87ba2cba241c2dd15c50de647c83791529043622388f709020e9447985650c96175c616810c86f30de41eac30b11fd0de618f88e50646240430d878c821b1154415406b821a23e4035818f063e0c8c071848307aa1a5c0a18379126a24cc48e849b0c36111c491844b1ac2109c091890f122e320471b437984f2) (ReplayFast.packedGroup 6 0x2a007cbdd1099002e1858279069e063c1a385670c960cbc17f823109d60c14113800f00162c9463f857f1d4204040de884b0b6e0862182c57b16490bfe185856704f235746b980fb0af617220b5c5c909f61732050c0fb01f213ec2e4402180421fcc18582790ace357412380a101f6163c2e44095833623e2010c2790fe60c2c01085610be202542b3830502d6192c2eb83470622063c0cd82fe860b102c2e685c909f615f4262416b8fe6025401085671c6a0c2c32585d704f20d1c18885f10ac2063c638816b1776104c6748e1b0b9105ae182816b08f226720b5c86513a605ac45044799cc21d2c28989a70bde2162182c82b124226ac22d889085ff20c44d1889302d717bc5d18d64812b00842ff8e1c80431fcc18582790ace192c275802101f203ec05285c9037a13ec290809509263194766409589d606f4101880905a5008613c87f30ace0404185864b018e092c04a86cb05661bc42488009001600340b580f1082e2cf4010858f0b89008615f830b0ace092c19885930b6e089c25f8e3d03a21874223802105fe0c1423c84d7010e279c0f28a1a89af28e40f289ee88f328f40438a1e860b0c1423c8087144d11e64f881e114750c160fb81df13ca021c4f642ff914a11e413284d70dbe19b437a8305000a0bfc04381c114390bfe4f88a3b1da228fa010c02105fe135c52b890b1429135e13286df0dba19b43ab895f12fa25ea17fc9e305fe135c4fa81e1149d135e0fb81df13e50bfe4858a5680430bfc01084790f3d00863cf84d704c21b743448021144d135e14a81f714050bfe452847904ca2d2417f4479924a2b2217fc2650dbe1b7437a868912da0bfc182c121060905ae13c884a8203040430385cc812b0afc3f9830b04f2159c1258095121a075432584eb0bae135c63883310b26031c42580f1082e102c5a288af0b8a080c28b852118ca11e424981371b0e202411380851286099436f86dd0cda1a243ab896d12f625f40b5879f0efa1f924bec97d14a6294467a8a5492fb070c0e0804513ed25ee09b897b141e284c6f68a1692f71e7c14a8a2492db257c0108a1d145237f44f4495f9466293c6f68a648043008456e809e9287288c564890b826e242c492ca59052a2b1a485c1370f3e296c5a88a5c915f15242db8e8b0b21212e0848de50b9120b62398db718c91fce1858c1082fb12040b08c5b02f91f9609088528f3f3a9446c479780d60d321e2c1371ad10a865b5882a853f14fc2d88b74852f022466a8e7e83930a5c0e48a4c853b0f14150829d053e2932150ca6705422ab21b0c03706c112e625c8ca2867f0cfc1a4476b8ed629cc53d478385ca23aa3b5c76b151a076453b476b83ba079c53a46fd827e1bf2395c267115d1bce1fc8d0d160d1b4e2eb8b928d5733046eb81868ca3125432846a384ce22a234dc0df1cd109ce06f866080df0654037815c8373002413981b917bd191e5f7874f0ef20bdc12a8ecb19a2302a31dc1490df90fae37983ea80b305b40b88159003205940b1805b00b21e0a15ccbe7057204645e64605826e04d415b45e1825231045938e36818301341e480ed01810ab615686f08ba71654706450189a200941aa44998b2a32aa060c093018111fe26681f50359118e04481db168d11760738d8e885310a448b83f3121510a61f483f10f950ec624a83b0881b033c72286d304bd0efe06487b686f718ec5e7866285b70ba457142c780521dc20e4caad052a2aa20aac1cb05a9037e0e488ef02aa037c47d4155858e11340aa88f8858f05546aa88d109160b1c0a5812106f60bcc23f842911261cac1df82db0ba625c21dfc2c702960dec23f848b02420bcc214889306460efc2c18662877f0b1c245812102960dec179847f08521fcc449847313320efc4c2850112e22f345d4869d13461aa40b6809d081a263a1dfc46708c6117402e83e106ca056434d872712460efc3cf8970885311bc7188c75089619e43d8888b111e017424c83e106ca31a40ac846308ce1a6c491872711121e7c1df42c7980a21543f28161175e1aaa0aacd5511a2055430288fc82ab111c0aa428b88aa20520aac8d11aaa055447b8121091611cc316846f0bd233145d48c5d189e1ce439983d30d5a1e5c0b68647012e15341ce83b5111a174c4b641558c5a3074245847308de05542f481290866320c5d787390e660f4c0b086ad0f2e05b432380970a9a0e741da888d17ca213a0aac9a708aa214a06fc8d101be113447c81551aaa346c06f816108aa122c22884471306214c3c78bfc82ab055447c844d01bd055606f815508aa35540e4862d109604845d6844712f5055631d84770bc20c8c3318155199a2d8c54b828b02ea2a1c1638a7e82ab355431680df17ca063c0aa85e90646198c24f859308ee111c09b88530fa204841fc842914da0f240c441558916190c0aa879915d21eaa2f0c0df08aa355406f862d102a04845d684471121037e6aa848b039218b406f89811286178432187990e6e30c44bd8443183a25f206fc8d11aaa122c31680df0d46113c4d685e10c861e6439b8c310892268a351c0df091618b41bd85e10c861e643cb86a30e6e1d1c618876b0fca048465c47e590aa38c440a476b86f611fc42a86ab8886214a1bdc859135a38c444b81610ed61aac3998cc50886269a06fc48b0c6a11dc239862d08de)) (q (ReplayFast.packedGroup 6 0xc0e244895c85a70c3457842bf8622057c0c242b19082219c2f08860854f0d4c579425591160d4c4464237892a1e42011c44d004508ae61b82b48047115447f80230a2a0cc40d281011d562404115892b161a1d2c3a687930e322f9c3ac85d70c56140c22888330fea261c02e83f517e908ae19881a5152a2a4415f822b10622c343a587930eb217742f3830308a21e9c0408a8513f608dc53c81f1103508ae54a82bf090e10ac0918a49086636a415882a70bba179c31582d3060638120d8c12915ad008e2e885150202175401184a911d1008e19881a5152a3aac148810106720f142ee85e7060622dc12a8a85046e08fc115823d14f22a7c5408a190112008c0d84303952a0a440ea81b3152229e40d586bb0d821a9437b830302462924153827f150d0ce63178d9b1c660c543d28bc10e0e129c19c82590f5917564bb8331034a1e2442e451588aa11342c1851511fd1746432885a8a2b174447d44a98c5e12a418a85148ba320ac3178487024623e4586874b0d52144c3c988ad02da3af46108467012e0d442a685530f4623cc2e888f48b070404480451b931a338c4cb412582c20492219c75308650b6609482d88923050c170878485b30b6465943c5890e0f1428d879908d2124228dc4870eea0f1442388490f322e3228acd8517920b8443544a993b62ecc43444918c8625e44908846878b2f6c39b8b0d0bde2112189c325037a062c02986aa861f0c3463d4125824a2f5c62042df864a198423b8ccd05be0622080c10111f90bfe5428333152d0bae2438c03174e3af216fc0ef034906f619282d4830700ac71080aa82031154226810082cf10ac452410189520b7c08081bd0662031c0d281670b220f120b3c0c70662037c32f8583034a0c4c19384910c56146c337828902ce060a080c2df095204042f685150bae2ef441542df89520bfc16f81bd885604dc1988177034235a406f865f0b0615c4228882702521cd45228a470bae0bac1878ce11d9206f441142df85fe09cc16f8325078b0cc40d08815064f10ac1e242df85fe12a419382df092309cc18885eb06620c3c24885d5107a22bc16c88468bab20fc16c8844892310ac09b8a6302522f2441f43278246114406f865f0b0615c424382df0bae10cc5d0872f0e72119c393867b1aa625bc4b88e2d12d50c4e2158137066206841898813102204a416c8a448627048c52282ed05c2221217fc4a902020c4c28a85f50bae11446278831106e313c243842b1d5e1d2c3d5851309220bfa189c33102ee068418941018952040419385150bae17d42f945158c56145428d8b9b17c217522f9c8150bde144c44988990e963aba193c331064e17ca080c4a90bda0c9408045ed895217b455c84a88bdb23fc16f85d70bee17b42438bcf0cbe18b447c8bb11d5d0b7e3158ce10a36341c18888f917920b7c42182f5116d0b7e17082df103512a622a84a8921733b443b48d990e62204457c1291b0112a6226882b095222bc47c8123066206942158a491a3a36a422887b1194a3a0c4454313864e0c4c54b48af866206942c888ae90cb26bc4328974895311342544853933e262c75989948953214c41584a9115f048c47c8bef0e9a2f9c6a988e4895320ac25488f3064a301c47c88ff090e2fbc3a585131d7a0d443c986a902460c9461a88ad02da19140af80970a9a33340c480f1076512a60918325180e121c457892b17de1d2c35485131d7a26d4254839b02d922be1ca8123064a301c21588f917de0fbc3a58c8b0d5212a42288d5890a7214c41548a582521e7a450c81b0a122132429c44d10a521960a1891490a7219443d8bef0e961aa442948659a3a113447c44a9986a05b41cf84a890a720ac21b8876905b0c3474b40b9872a36ea039cca91a723082029c18b19b201d40b48073025a31bc72e8015059e02e4029412f83f63152037c12f00dd20860ca8e26903f002464e481d84de1a6c178c3071cad04ee178813a8fe701ac1a3446d88da11cc32647e5833e2a521a5c323031e0c1c1a5472d815e0d941f0872c8efb0ffc53e8db310590e4e0908bf282d705ac2e4836107220e4a38fc31f06891c1618f834686c317341d7836107690dee1bd86608d232b441a18af08b23333423b8c5081f303e46a14393872616422e8c401076515f63078b148ab712542f885f508f1145e24a830b0ada397a248c4130ad212440548271177e17343738db510960922275c2ef0679139e49486a7124d11e62ad862a88b330e421f8b1486770c1c72c433585f62b8a053c3090669028e05180a6814b0c5417080a483eb0b840fa42838c6207841418dfc83eb0c5419b81f517650cd668b85f51c6a18ac1a382d508a22a4c5fd40a5814a0cec0fac4590e0904062f9827281f3096464340a597720b8419a40a1860e35d2010ca0b156207d457b400b80160c2c775400b84f20c2c0058d5b0ace092c052864b0042387c0c780fb0142172469d80f90de23a842bd832e81f309e4185800b1ab6159c1258e1f0142192c27580e518ca3b3424980f9031e175c01083310b26031c0ea81b30406174409b84790202135e2738ada897f01142798d7c820323644398101104d11e65618acb14822af41328b730db5102e05a83058d221b8217fc84f10a6303c42641bd903a208438f881e820304fc2f7872f068e031448c400b8042) (q (ReplayFast.packedGroup 6 0x1e2c23c8e43061a0d441b789911986025c5cf80e0847b072417a860f034e160c17c87db0f0e25320e4c1c9047a0a8c22188f705a6112c426423d8896069c4a241c983920a8c62b844311ee08f411f82d3854a175c70e423f8896110c47b848705ea1eac4278bdd013a0fb411f840710a20d941c683d9163e1c7439087250e4e1c643998707192e3a7c758423f9606339c518423d83920a8c221830d0c9d07261518c57088623dc17a81a7039208fc1a987db107a048c17c83a283930a8c62b844311ee0bd430781a7047a07243ed883d1292017409182f91c860f8433b423f834e251a0e4c5030546315c22188f7034e159420785cd04a207243ed4191889e0bd41698191047e2254151848f0896003c22b880f05f22bb4282888a847f220c0c8c23f0546123c22582d3001e0b8431a8c5108ae0bd422581911ac2110c47b8339153a1414478433990ae23a44c3849113210b8611f819101c6112c22182d311ee0bd44db885d131a268417c83a107be265c2088a8a85a708fc1518c5710ed08fe170844f047e110c47b82a30c6a069c17a87ab0f621f6c17c8c510fce312c2eb833884fb0b4c151423f87360a8c17a823f180e31b41888815089622541ff888a847f0bd41db8b9f088623dc1518635091e09f42eb8bd50c9208fc565427d85ea0a9413e88428393072441e439b8546123c0d38e6f11a10b8622787d9034e238c1cd82e10ba5175630283c08ba7110c47b81c910710e6e151844311ee112c70e85d70ff60bd442e812305f217bc39c867b07350a9624382a505e90b8617089348ba33bcc17a45cf85ea048c7564583834e209a2bac4531115156e580833315dd0a8e15188fe854b048c17c8c0c854711042278499105509f630982e3178a188a0e4c2f505f2048c2438c4d067a10fc09e81410e021c0c60986a90a262f9c5f885e302da11e40ac8373000d069e17a82ef088623dc24381290bca0a9415181a704fa113c148813703910e6e1cd885c8a3724f41ed893e85db319417645158b3a390a1d1c05d07da0e8c0ac450189ea15e2254c4c70ba50a56043893881e703cc6124111852a0442253c32105a111fe00e847e893b0e7c28044998e7e0bd223cc4871d79118600f85ce83df13340f7445f96260bd221cc0371891003e30e800e886703cc60b442b87ee1d72086c093021904460f2811087ff096476d43c589e212621dbc2e309390e6e621898c86c33a8c43942d785ae0cf21aec5a315ed0ce61868bd4866f15c461343278146042217ac00f11f90bb6186855f18350b8612c87d8859b319432842c9827e3b62141c09d161229c20abc1431db22342052cbef0e9a2f9c3a48bc10dde186c18a82e10286029416c82cd17720d74164815702360a0a15fc12105da0afc0a2c14505e90c0e0908c2a85eb2ed419b843f18650b661708d78801f003c158c44711ed08f62b2864f0896103c24683910bf608f41b042778ace2cc41358638846f0ff465a422b84560ada007c00f11f906c604b8d5c828f255c3ef845f12b5049668d895082030274623400f88aa003a02ccb8b0605008e0d18a82801f008c0a3810108560cc411b844d03420164092845110aa2c343a58513001e156c09b8d6f10790496092805905b1049602c82f502c206c431583b70a3e2ae4158405985ea113409280591d722ae44a54059824611344d8805904ed0bd640a8331089a06841938ce515220bd44364237889a08dc2c1839b067221521cdc4870eed08de0a38815028e08dc2268123090e0e6c228888b10da018417a8bc6846f048c0808023028e226c2c9848703aa11342f9845111262c343a4874b0e9a1c9c35485130f261c64218889911160d442ee8bed19c605c40b6854d111a119c04b83b30d5e0ffc3d8888f00ba38b429a823687370cc40d0842b102e21bc09182f5148a36a4228889f1b6201844fc43398d4e20da175c31710f50afe18a8970828f11540a34237971e15d448f877e828f11340118101057e051c415400f890e10ac0078431025208da16cc84305b208de55c883c8363175c2fa81b11741051e243842b024623e41758bab161a175c3a586a90a263af41a883390ace2ae409b8a6f115a05b40af8097073e08dc0a38946867312542b2839b185d0bae47c8059024609de228851a80b30bac0918487072a156c2b283390bae17bc641873907a619ec356895302da0bb40ac805901ae22fc13b87fa8673159467084510246121c45f898d05ea01840ac869d17ce1aa4289874d02da3af43b3809706a21abc3fd42eb85d6048c4bb8339132d0bae2b282eb12ed0ede6178637092a11e2175c49502463bc40a1891105c2175c175869d185e0d44354839b88e611841db43398286244417082eb17d21a741cd86ec857f20ac0808023120223e447f8921090e2c343a585131d7a13541a886a902461d345f387930e922f043178c21115a05b42a6839f02be059404b8025046e39ec21c865b02a233c406a8ed50edd08de1988311030a23cc35781a480471134011414785da048c0a38337087e1e72011c02311f503e65db88e480471154415802311f2347443b40239056008c47c84870662069409180f90f8d008e0808023120223e42438b0d0e96144c75e83510d52048c61a817102da119c04b87a308a223d4478823719c623ca07ccd430e961aa407c82bf02e1) (ReplayFast.packedGroup 6 0xfe007805912620afc46d402391ca003c0718bef0e9a2f9c17a8c9b00aa36243a380230a060be43a486ef0c26050c16c811f023600fc14887550e0e0cf4128812f115206cc10b81bf05960a6437586a50d061aec36d81a900ae097c35a85a70b46167461e8ab3156a2adc5f18a3680af2fbc3a586a90902003c06a80570ce205ca01fc14701c500c60ab800e804f2fbc3a68be7001e07d468a88e28047184c1718624801f00c40718bef0e92031408782f5001e10fc3078cfb02562402007c117105601cc013803101c62fbc3a480c5021e15ac007802302022392013c02700b20cc40d181171da600c64158073007e01d401380e317de1d2c3548481121604640c8844908a6043c0b08173012e045c3a687470f261d2406282f5001e06cc01882691c7e086c0e5806d11ee39d474c852702d20aec12484bb09be198c330828519d631cc2c3842d0c5a062c19983b91ab22bfa036c07504363904036831105a20a1c0ad406d8a0605840bd843f0c42175c0b48660807f043c17a802700b20cc40d182a88063045c03981b306620164415802701c62fbc3a586a90902242c08c81910892114c087816102e6025c17a800f065a139c0ac80310552068c03a82691c7e39d410d81cb0a4e137c2c383331a8a156a018c1b30662112413582ff034601d40368e3f05a2086c0e58287050a14741f384c50492212c1128413006200fa0cbccbd04bd01ce0d38117032e01cc071830d0c6a2fbc3a6874705ea22a447d89d70c8e175c1f7865111e5069e08782f5004e0cc419681a702b3352c57340738322045c0cb85f1061a159c0ac863500e6197a0acc1970c7e043c071802705ea0cc419681a702c22fbc3a482f512020c5c5d28a5f0d6e0564572419785ea065c0d3c2f71151065e0718bef10561d343a382f5115223fc22988f10892142c31388f68323038c5f78749018a3b5c087418b8722100405d832682d33b1c7084023822e20ac0718bef0e9a1d1c3a586a905ea009c02c8331036609ac416830d1ab6025c6f1811907820ad42eb86210a06085410d8b6700ea008a0adce410a3a2f3c332411791a2043c071845f06220c5c1398900821f009c43b410184d201d471f81cb0366086c2f8830d0abe35d425d84530a4d01ce2b08bce804f20ac080802701c5014e03982f4804f0bd40cb811705ee0b8c01387c71152014c4724027821e065c08b815b11fe0bd424082f711520ccc18880c705222fbc3aa86950e961aa43a48bc10c1e016418681b302d2195c2b8802711f60fe465b8af511ea062c2298424831715b41fd864b01bb1b4c47840278902164c2b3826b1aba2a9c6ba8acf012e14cc2aa816d004e0fc406e416988d218b458d830f11e5056e5f7874b0f260bd4240862f077211d2087c2f5022e0bdc0cb8c99115223fc0d9830d05ea2fbc3a48bc10cb211a43a586a90902043c0b9825103622e7a08bc19702b6277418883150f8e23940c58169022e2a3a0adc2f517de1d343a38d030bae183c3128503032e1d54383874b0f261d245e081a70322094412988a903660f04186821b02b62a220d3c2f511fe0cf46548c2104a234e45cf419785ea065c17788d0832f234417a860f195e11d20c8cc2917dd05663188652822f04b41428116820320ac071890102b204043e3831303222342080c15905ea1f1c08088e483232fbc3a5851305ea30c423a415982b231b45f7874b0f260bd424088ff089223dc7608c5082b305645f7874d0e8e0bd44728e9b0bae06440cb8e1d173d065e17a82e30256302a0c8c2f517de1d343a388e505c6184c47f8d3108e9056606f8c51028e2344095845e828f0bd447288d10fc623fa080c2e303162a42071c8f900b3040417a80e3066201640cb882a8203110c07188f7090e05840918bd90b9d01660718059062e110c47b85d10d2d0166071817705460cc42568059034e05643e14059828e038c0bb82a312020cc4256805904b2110c47b84870202056618684ab1529040607181610546069c6038311020223520a3c0e302ee0a8c1988901095a18d40b081a708960ff4187863511ae1cb44694059854601640a386350cbe1f542b880e302ee0a8c19884ad0c6a110c3e8848f034e112c33c840f1d0e15fc2bd86490bae3a843ee87e1085e1f7a0a3c7fb00b301640a380e302ee0a8c19884ad0c6a197c0ac8191054618d40718177066212b432f8159039217c41868bd50bfa1614225841e83930c3c1514191834e23720acc2a30c6a123c22586791d0e15fc2bd840f0c923a84151863501c605840d3815907b6235a0acc95b0e5a255a0a3c93501c605dc1518331095a101c207891b07b6268202cc2a300b2123c0a38e6f11f5051e071817705460cc425681a7028e23a4203840f0a35051e071848901c605242b582f50c2605dc1518331095a069c4a6844b080e103c0a3405980b20cc407181770656392c13e405981c605dc15181a708860cc44a0896112ce12b4207805881c7064443b844f0c16056407182f5088623dc41582f9039214145f8846511e907260e488fa82b308f40e4844311ee0bd430782a3091e20ac09182f9054a175c0ac87f50a0a2ffc34f8bf10f021fbc232830d0a2615b432887f108f211cc11b4159888623dc17a882b054a175c17c8123047a072430782a30f0e01740ac8a610d3a1a8433d85130d26))))) (q (q (q (ReplayFast.packedGroup 6 0x2bda015c22d158a134c29d825315ee00ac1b3838115e607243ad8afb0d8a1d140f5402b84a62bdc01580f5045a2b1408185bb15f613c4135806900fa290c0278b611581094e2e083890205046e0ea8231158a046c0e3caf7034f07e4571411b8a7603dc1c48249084a1074034804f0b2616dc1dd8a4315822bec72283dd0a01045e5688af91b922bcc2688231158a045c1b38389038e2bdc52185a31c8a376c36a8ac10ec6143c2778b80822f03dc1188ac515a22be4212841d0776069c521811b1c8a2bdc2e286d50b0219b45c081168237164c10782490b6e013c08d8afa849300ac07b8e12847f0e6426c4185968a0614579801f0e2611820e3caf915ee131c56885a301d208c4562853b047a2b046168afb0b8a37c427884210ebe0eec0e3423d89e6143c3a286ce846f03a46ca8424844b10942c9821d881a085e1188ac483eb2ac40ab8a0a83d716546f741cb8b2617042dd8af715f60dcc6f740379562282c0e58af302ae282c49986c50e8a00dc26f84e915ee2bf47708ae2806f00dc664844506c5072e5588a0b06e20e640ab84d8839303cc6fc8a43158207745b986bb0eb506fe5a78a4281db03b403e41b183d62b8a0d3c02f009a364c107807c834708046fb41a189f6083c3a84103820610920cbc089045e2b120c8c49f084a2bd406b839d100e0fcc402417395ea2be42e6839902e5062e2728cc8830b0dd41b88af702e73b8c579416d81ca2a520b4c0ff1529059607d8a948257025c57c824f073e04aa0adc39d073e2bd41c08af282b307cc571415783e22b8a0a3c463158105165058ab10042076c26d8bfb1581050613d8d3f0d4504be57c8ac50a760754108820b040a2bdc1268ac11b7613cc5b08a42800b2cec3688d4d043a087c5218005096614f40e28afb1bae2b02095cb4515e5046e560853514d1012e27c804b0389045e59a8ac0821f0f24596407781a6033c03b40418082013c05a80cf141501de57a8a0b00ee1092085ccdb18fd041e6e38ac482031f2c03087b681c7095444840b795c62ac469f81f11bf2282a041c31f1d25015e468805700a623e40718083029602dc47f408387aa020c47e40e395be110205bc30b004502961f58e368047111c011408385e62b8a039c62f1375016600787ea80af1a5c47c4053801e23ba01fc00f12fd008e67c88f6801f0bd40078053061a00fa007c8d101c62fbc3aa87070e961aa43a487270902015c029863500b2003c0a583310046068417a82f91a820b2422f812100e613ac21e8311178e05b423382510cca015406a80970f5e041c747888e80af0164007814b0662008c0d082f500ae2fbc3a586a90106042c43981211215020e02b808305ea015c011800f05f20d844ee408397de1d54383874b0d520bd42408023001e0be4164812109d62f1c0b680d50f61015e02c802300ae003c17a82f911b6048404181451145015e74882eb1145008e0298023061a0bd401fc79b001d008e01180e300ae3bd41928571007e23445f787490e4e003c17a82f91a8201cc21e815f08ce062405680bd078e23d201fc02300b200fc198805701c62fbc3aa870705ea003c17c814b034a33340af82d700e72fbc3a586a909022fdc007405781c62fbc3aa87070e9a1d1c3a586a90e922f0417a803f001e24043078e4311f6234409084eb186a1674653403f80a6159c00782f500ae0c340718bef0e9a00fc3a38c6300e6183c7218503014a09c40808311030a062407880b701ca171c2c7824a8203003c17a8bef0e9a1d1c3078e430a060be4681874b0a261d245e084810b261964630862d0c6615c42788c1b0b8e23dc20b812308f212945e383730831029600782f501c62fbc3a6874700e6183c721805300ae0c342b3803f18c61d2c35487491782120417c814b00b20cc40d281850622302c32c825108d218b460d88f702462b645e3809701aa07ec41687b880e7014c0118c6d1201015e029802318da164c071890100ae031c00782f517de1d343a3860f1c861d54383874b0d52120417c833d11a23504090813d02822f1c0b6817103f600640b2819680af003c0a58059066206940078bef0e961aa417a848105f22774188818506062342029c8ff00b20cc417a800f05f2052c02981a11521014e01182f501c6003c17c89dd06222fbc3aa8707067a09440a5849911ee0164198874b0f26120403980530cc619842c8846f0c5a11cc23b81a5173a19140c485d70a9a379407880e5055e015c124405385ea003c17c80e317de1d54383833d00a61d343a38749178223ec480860f0a2a32a2039c2f500da003a029c05311fd015e1da837680a7014c17a8059001e052c19881a106b621da029c073001e052c011805300b20cc402b407380a60bd4071800f05f22774188827280db3994468405391fe038c48082f5001e0be45f787550e0e0cf4128874d0e8e1d2c3c987491782183c02985031c85015e1928c5105be164423b81a506f6062407281bb016e3a3201fc00f0bae17fc013c92111ed008e0118027007e038c4728bef0e9a2f9c31a830d001e0bd416c8d89122204642eb88f70ca231f201fc02701c62394148800f014a2402018c1b3061a1752013c00f05ea0be4013865501c612045f789dd0e961aa401888cf1a820b24090813d02820c745e3817102da1bec00c81650cd5009e01f802711c9) (ReplayFast.packedGroup 6 0x30f457d80db148613ec0878af480072b4457c8593000618740b48af70b9a171427984c703c6331c2868a430ebe2cec3688173042e030408b8ac51bf628ba0b9c709141505a65688af9001e147c0ef8169141607942db8af502e628bc125839d04be08866f28a4282e72bd45688af900d2290c12f839502e505a628f81df0b260b8c57d85b715ea036c13286df0d7e2d0c499846115622bcc22386e68007164c568800315ee17342e284f303c605a410b8117145e092c0608d2f1485045e0248116842f2b440f1800f048e030452181e796962cd20b4cad100062bdc0f18af9098e13cc2e68593141607740f380c71d4e104c5a28af3096a05a20f3c59300062bdc2e684f315a2078c0ee8a0b008a0f4c57c84c713be278400781e7145e035400c87c10f7a12fc132848106da1b7c251866d0d021d24595892300c5079e5688af703c62be426384f30b9a164c0f383670a1e08c43a283131589079e5688af703c62be426384f303ce290c11b8231072a0afa0f3c1e305960892088c2b3055a29ac5718adb09ae053c161811105f907765058af9098e2b440078ab1003a11fc3b886c5049e033c3a28a430a1e2cfc25a400395a22be400781dd0006282c0f284fb0b6e2db457a8af30732097c52180eb0b6e2bd427d8b6d15e6079c17c802f08a639aa0f3caf91562093c11f836700d107965688593001e172457d83891c9a290c0768069005e093a001c593008a0b8c57d85b715ea036c13286df0db61afc34086d112662ac417c83670492019451780030462383c56241dd83be2b420b4c01f097d03365a58708805300a40b4826d0199076e02282f482d300a410b802904de033600788aa805300a4560822103ba07945058d3f02d22be451781e5141600bc30e800f04a22b8c0f3822915ee2b1430381db01120a4457a839d152a09ec34882c51c1e1b5436b86f50602052c64a819f148605dc0668378844307740148a2f15822be40f28a0b1a7e088473e83030a5e08a457a8afb07062b142cb822315e507760148a2f15f209c469f8ac103ba088614c8af683bb164c0078ac10b8216e457a8afb045209bc27a8535158a022411087c9120e1b641f28e2e83b7094c01781a10712108c0768bd0805300a41368ac1001e03d450582d303b622aa0a0c00f138d00a60148239028100a61168239005216e42dd8af915822b145588af715ea14ec27981dd03560b7c5b08af304e23664521402984de2be45608ab115f6003c455890703b607741388a0b15ee1f242e0802915ea0fc4481431d89c22d6218bc31509fe375c0e783210cc211cc2a28dae862b13ec2c685890a8e0f320ecc6a303b227fc55d41d983b2076c5528aaa83b327f40ec8a04862714ec3674101874a04043d4430f89e613342868d8b1b950c36034840319610bfe31b8d271c350bbe17f82ee860713845ab42ff81b6035451642f989f6138429642f7805e386217ac01900c90bbe4f580d914190bae06780d514210b8e5a58ed085bf0dbc11f400185be1da43b68b3b0d7e1d6c4ec8abf000237aa170c4d31b9e24ca16fc4d31bc10a9606d8770828b2ac429f85b500aa076c0108145158213ec5bb82a485b314ec5b042d78cda1c220d5c1ab05a708e455842cb872a0ea43868af2835708b4562853b072a0b245058df9158207746fc8ac109e608b4562853b098e2d84521804d08ba0f2457a85a10aae1da43b68b3b0d7e1d8c4ec81ab0a1a00042418b2a8593131c1ca847f0d861b14388867519a6155c57985a107522bd2124c36716861a0424e8b2115e60dfc57a42178d4609ea0cecdd30d762cec0228a95033a2bc416281c0838713c4505839507560eb457a8af3096a166c2658b2919a500a61088ab109a614d41ca822d158a070c56084f50052290c69f8b608053134c026806904920d9c1c18af515e63644014870f06a9070e5bb82af14862bd45bc8b391b21055e5bb8a4316f21b5435f8157126503ae0758a948347032c6e1404995f22bdc1ca83a90092131c56885a3072a068c56081e309e60aec10b404995e62be457b8ad113be278457d82c91582078c2788535098e168c1e284a906d21da43b6867516761d0c25b87630dc6070c0e285770c2e18c4286825d062a012467b8658859303dc0178af915a2013c100807d06ce069c1e240ed809a03b20d0c3890341077e0ef8ae2857f2b1415dc53b1a7a1b3a12fc5a501a6370412f8b531b7d075e0eb84d31b221da43b68b3b0d7e37ac00089d8856b2ac40148af915a2134c1578ac103ae276436286751bc22bec6b88b4d15890abe027820904910aa61dd858a854b2c742c5403d9bc23b4425484d1099e2b0457b8af315fa13f4101803d06fe34ac37885f90a6106fe1d48af309a20e546f087690eda2cec3688b431da2334c5608af709fa080c1188ac51c8a06fa151c43514d503be0778a948533079c571427d873e2bcc1bf8b4484b307f457141e583ca2b8a0d0c5b70341040e0788a948057040c01541cb84722ac41168ac5093e282c01b8af503ea24cc35d86d10396391452141cb84722ac449986c50e8a1aec3688b3b09a608b45628d9901e62bcc57d81cb1a461094560836716ee07ac57b425583ee2b8a0d6c4cd09e632243af876116761af40e28001035907266f98003035905665058af3096a007c2658c3d0eca37c2081c25302b2)) (q (ReplayFast.packedGroup 6 0xa6560802904620852014c09115a22be40ea80290b2616642d28afb15ea13ec0878a4304622b4421c8af3001e2ac43ad86bd0dba2a5412d80fb019e282c64282b480532b440ea8163148608c45588069021a282a00dc01315a2003c57c800303aa2b1429d801b145e02246de82971b8a1b4455880d50db6282c12e820f06b9006e0098ac515a2003c5608af90006075400d8af709e6131c2d1802903ce0aec50580b91485006e0098247012e2b045688001001e2be400181d5041e282c1a7834702fa05cc188806b14862bec0728c1715ea169406d80ed02d1004e0008267000500060078ac115f2000c0ea800115ee13cc263801315a2168c0318a2f0346290c127824b0366026403b895515c60304132801b0dbe01d43b1885f05e61432060c00f01b22bd454a8d3702de2bc204cc00f1416035413282d70dbd018e0008af715f2004c56885a31582000c0ea80630132045c2e68af5028208c457c8ad10b46131c2798ac50a760aec1f4823c813300040098215000501de2e680c10b89018e00080130432000a014caf915a2168c00780cc80272be40008af7158213cc00181d5005228bc009820b15622b8c73f86bb04d609a41268b3b00c616542d08afb15ea03044068a4280c739fc3628675098e0c3c0a0801b0c3e02746e885590a6e2e72009cac100022bdc279800f15f2000c0ea8a0b00ee2b8c03185930b2a168457d8af504522b1416c8a4304d206cc21983c91ac6004c0de828915b60b0c4b44077805228bc0008af715f2000c0ea8ab11cfe1b141358269049a19d40758a431bca2bec2ca84a9013a006a014c00115ee2be40018029045a09ac09781ab15f6165401f40298472282c57b8ac103aa2ac403185950b422bec57a822d035603cc56280291485018e135803e8003003c57c800303aa000429085190a4a026456880630b32169457d8af500ee28bc127824b041e043c5058a4305d6006412d86dd0d12335c074c395025501de57c809915a2018c2d28af50b322bec00180010a4a14840ea8077041e282c118817d148603a4690417d95a2003c57c8ac50a760792031c0030002148401f4001801e000c0ea809915a20004517824f041e282c06a80630dbe096a031c00f01322b445608af9000228bc00181d5049e083c505817315f613ec00c80d5008a092c340824900c62ccc0a585b7152a212c0d2400181322b440078af90006075400085930b32169457d8af509f610e457984d100ee083c5058b33003e0d9c0be8a4301d2043c6bd8ac5072a14ec1aa870b0da2087a0bec01f019e32b461e407788722bcc27d8ad1001e000c0ea8ab10eb61af412386dd021e290c12d8a95018e033c0d28a0b042e01da000c00f158200041078a0b15c6011407689c915a2003c0ea825d03661b7c4aa866d05ba0702076c20f14160754291804515a2003c57c817304ba2bec36f86dd0b6e19b43ab8af5038a036c076818480032be45608ad102c6290c0ea8ab1048e01a45058dbb072a379457d800103ae10e457a406989a6003c00e81730ee22bec06d8af50b6e01a20b1c1d502c62ac4107821d1415058e00784d304ba1b7c36e86bf0cda1d5c6e9875b101a282c5798dbf072a0d7a04ccac1001e2be44ef89e10006075410682111562282c571804502fa28bc73f86bb0d8609ac134824d16761a0c04c80eb1486058c57a806915f62dc45788d371529058e06b8b2107e62002075ce7f0d861a0c346801d052a03ac57a40999cfe1aec00e81410036120404e80d70132128c17086670e9214e429b816308d505f60018ac102fa2be41068ab109a62b8c1088a0b03aa06720bec20d156208445058af903aa290c014822d158905a6405817d0f65056e03587ae82231b9476840f796e62d72076c3951b7d03ae04380c919e6027c1b38395084901a627d810e80532dcc35d89328037003c401400380522be45608ad10006006c57b85a303c603dc034802f022228bc12580eb0346290c06080ed15f60d9c0ad83c481d72b440f18a2f15f2168c57a80d91b861efc0758a4282232b4457b81e300062be42d180f700d22324263811704622bd456281690a760d9c11e406995a2078c57c85a3001e2ac412781ad04ba0d9c36f80690cda2cd452140f795a2078c57c85a3001e13cc50580f702e62bec0888a2f049603546e182208223078c0228af90b46131c279803504620444562864b15fa14ec36788cd0bb23b7a07bca0b15f2131c56885a3001e2ac40ee801d054a2bd200dc0291582000c5688af903be006c50580f7116216942cc8af503422bea07bc01b14162be4568800303be2ac412781db15ea0e2407b843903062bcc10bc3950569076e2d288c902d20d9c1c1823f15e505a62d288c500d20fa412f8a428037000c56881df15f2003c0b4801b15ea05cc57d831d06ce0dfc5798217145e03540ed86850939085e00d8af5001e077c0b98afb063a0dfc579801f09a20d9c1188ac50a76079452183c901d210841ca8355000a1c2a0f2c0cf1bb1006e02281df001e169406d88c905c6099457d86df063a1a04124836700ca006c5918bee82d32be456881df001e2ac4123816912660d9c35d86c30d7a2cec38886dd1da22bec27d8b5909be2bcc2308af5021e290c067825a82e716641714169808a2b4457c8ab1048e007449986bb0d862cec3418ed100ca) (q (ReplayFast.packedGroup 6 0xc840ba403d89fa2df426d803c808f0eac212403f973211b201ec4510a5500de2d985b109fe395c727820104860422009c00f13910026228807a800b0bbc5008a2101ae2b32001c4e31a4900060008af9001e000c002822915a200240ea820304022bdc50585a3002608c451780d504ca1b7c36e86810d123794521801915a203546798cd706ce03a2009caf9000a0004004820315ee131c001822915a2168c1008a0b03aa003c57d85c500260d3c1a380371486012c06380f104ca2bd436f83750ec607aa01bc311019e24ac3ea806b032a011c43e4013800a0004004820315ee2be400182290b8a2b442d1803e801300040018cdd00020014001822915a22be457d8599001222c40008003000a08a456880131486391c0e34013800a000c0008af900262bec1188a2f001208a45688599001e032c01b8af30d9600f4188806b12561f5443e8821008f30fc419403d8002000c0028229068e004a01bc4d10b32032c6788b5304c1004e66e822915a2003c57c8afb0b322424004caf904522b4457d8599001e17142e48e47148608c451780cb04c21b7c36e866d0eae0024505803d072a09f2004c389008d001600180051b4a004c00481d515622be40028ad109a6000c0008afb0b3200dc57b8d49012e13c429a859909a6003c12e8b550dbe1b6c36e848b0d7e1d8c3a1875712661d6c0f5857907b2378201bc1d515a2003c104834f068e282c00e8771018e033c0258a4280270014001824f0122163c002800f15f22b4457d859912122be40028ad115f6166400481d51562003c00085c50412282c5b4893280132ac457c800500060004009824f00122b4466e8afb0b3222c2004caf915a2134c66e8afb0b32003c0044013956206c456840098b8a17247238439055e290c5798a0b019e0b1a002cab1000a2be40018009045a28bc00082051416075413582691bca03ac521400984ce00041038af715f22bec2ca8535040a282c0ea8003001e09ac4e3822d145e37446e6839506ce09a40c840058002000c66e8ab115f22bec002801300122bdc2ca826f11610026000800315f22ddc5708a43141609bc116826d01d628ba002c00f002622aa001caf9000200142c9800300122b442d18af70406018a004c003000a164c57c800103fe002457d8df91bae282c0318a4315ee168457a803704b209b411c83bf145d00de0ff810504f500260ff85930b2a018c57b4003848e000c1338ab10002000c1028a0b158a2be41038af70a76003c12682690592072c483400395f22ac40008037049a09b40048afb09fe000c0e88af70356207a004c005158a2be4004800080272ac40098000806f2b1457c8ab1000a164c000824d00122bec6fc827b015203f401b8af4801316542cb8af715ea0abc0ab8a0a800b2b140078af90002002400281d5009207fc1008ad114160d3c1a3817d148606040278a2f0112035400c8dc704ca2bec36e8689013e0e7457a80f1182d013e072804e809300140048267048d00ae12e86df0db61afc36881c880371b7c35f8aae800b006c5628ad1001e00ac57b804904ba001436d4049834e2b42015c0010056018c00d8ad100562b140078af90002092c0348dd71486391436886db04ba098406980cf15ea282c2db804880d3092c56885c50b9213f41578ae314162d3c0fb817d1485006e0008009005609bc4588ae304da018c57b81fd0036282a031c4e1005100ae12380091562000413788b100272b8c0f881f300c5002600780010012075400981ff040608045688a0b02fa092c521802b185a173457a80db02da200a015c5c5007d004e0048af9158a14ec0078001156209341238207040a09ac1348af71416271c16481ca80132b140078af9000200ac0048ad10496004c6eb8a431c8a1b4436d825d04c2033c0698a0b15ea0684024c0490235004e015800904962b14571800f15a2000400988c303f207dc031caf71c0e282a009cafb006a2b4457c80010b8a17241578a0b03ee06fc20681651b2e290a004c02b0002004c27f8df91bae290c5718a0b001e01a4461800900c501a6505800f0b7216ec57b8af503fa034413887ba802700ac00780131211018e0fe8af68027003c1388ae30002018c57b85c30026282c0fe88aa80c72bec0078b770b82290c57a83cf077a2412015caf9158a14ec007800115620934123802b09fe37e40e88a0b016e01a2015cac515f22ac4123824d09a614ec00080630aae0e54571800f0056230c13d81f101ea282a034c8c305c209c41ca881e8057003c57c800104e2207c7028af70b8607cc01581cb1181018e57d87690eda1b4435f8b791486039c5bb827b15ee170c186847f1415013e02881811ced012e0c08c92808f080c27e84e10a5a115403f402989fa14a200dc02f009e0bdc229807c8027013c017838700f900262708528800708e41038b7709fa16e40e78e0500120c5c07e881f00062b4c190866109ba037c1688385057a111c22a81348007292c2c68b1d16b1000600181d515f22b04007800100262b4400d8029145e011c57b85a303ce290c0868098808f2be45688a2f001e07540238a430126093c1078a0b02e6163c57d4047801e277c4f081d5008e032c0438b5f0dbe1b6c35f866d0d021a3c73f880d009607040598ab109ee05840a4820f14162b8c00c8c230586199c0a781130ce5) (ReplayFast.packedGroup 6 0x14007800100562b04101803515ea006c63982350212200c40087fd07de2c743ff401b95622b44067800f158a376412d84b1003500d60008ad1001e00d401bcc73046a0eec042403595622b4400782450872096c5798ee50dbd00ae5688a0b1486033c02181d5003e018c568401f801e000411a82330132096c5178ab1095e2e4436f4005800a09bc002801f14160004015822f158a00d46eb8b7704762bec57b8ab10a7a090423f8a2f0d76065c3344035800a282c0008a43003200d4505803704b22bda01bc02b003e00f400040358056001413687b68057099c0024019819201fa002ca0b001e000456880350b2600640f681fb15622bdc12185b10b7a28bc57d800504662b1429e8e091b79006600c80350b262b4400f8a0b001e000401b8a431bae2bec02080d501b628bc57a82430b7a2ac411a8af7099a00ac5624041869e375c72385cb01e21eda01bc0350b262b44505800f0002033c01b8afb00ea098c36f86db0d7e1a043478041016e2bda020c0430002136c2de8af5077a019405a836706e2021c5798a2f075a332201bc0cf0086164c00780010b6616c457a80b915ed006601a859315a2282c007800103aa00dc00c8afb0082035406d8a2f15ea2cfc2de8af3046a090c57b84cb158a00ac558404180322bec01b81d5006a164c03e4019806e075401a859315a2007c505800f000216cc2d88af515ee344406d837515c6086c1a78233009e2b1451780190112099436f86dd0ec62d0c34086890a223b74033809f18be2bcc0a78395054500de0ea80350b262b4400f8a0b001e000452180cf00822bdc01b8afb0b9605641d3826300ea1b7c35f868104662ac400e81ef187a28bc1b3818a806f290c56880cf00822bdc0ea8593001e00042d98af506ea00dc5628235145e33cc34186e104c500de5218ad1019e010457b80010b662bd41ba804303aa164c007808b04c61b7c36d86810d1e33cc61e8067016a02cc08f83bb0d321c6c01b87d28083075400085b100ee2bea01acad1003e282c000804115ee07ec01a8091015a375c1a78afb0b3a232424080ab0f7e035406d8a2f15ea128c0e18243008e2cfc3a5828115620d9c57985131196363461883568157063c0ca8871104a04fc3914049816e000201acad11416010457b801f000202440248afb006a2bd41ba80db0b3a13c40fd800f04c624ac48786df0db60e2c3b186810e8637c403384b1099215e449083d711ee0d6448b40358002007c048804915f62b44505804115ee07ec05f80c701aa28bc04781c3015600d410d40bf95a200040248afb0b3a040c3ea404980920d1a048ca0b00822bdc521809115f62b4406781fb001e167413186df0d7e000403a80b7846611fc55840919416290c020801f09fe000429f8ad1019e010c57b81fb001e162c1dd804b046a02165178051810e102c5af404b95a2003c562808b016a1a3c5ae404195a2282c12a801f15a2282c0208afb00962bd406d859f00a201f6568801f00020d3c1a3804f145e150c083405195a22bec57a859f14860ef403b83cf118d012e0208afb00fa290c0288ad1001e0d3c1a380f10302012c02780bf158a28bc04280d51bd101f60208afb0002136c27e8ad1001e033c03b80910a5501de568800f0002080c5588ae3068e01d411a8b67145e2b6c5af82931ba901d6568800f1bce2b12020c4fd15a2003c000853f068e01d457a829f0b16012406d83210776290c08581d3158a022c12d8305008101d6000803d15a22f8c52180cf00022f8c26d84fd040601dc14f8ad3088e074c31484551b520a7453582bd0f3d007e50580011582007c03e85b50b7e2bec03a8af680fb007c2c98ac11416003c56881e100fa0b8c57d407d9582282c00f8ad100fa2bdc27981e1008a003c00085b315ea036c04c407d83c2003c00085b10b7a2bec03e8af480eb08bc562807500ff0904517407583d200040cb8b46803f000400f823b03b101a627d8c80803f2b04505800f15a207840348afb09ea3b4403e86c90d9a2bd435e8683003e2bdc2ce82e2803f2b440f08045001e000404c80c701aa28bc1d5801e80d32b04034807514162b440f08045001e01fc57b84f3016e2bd406d85a701730dd41328ddd00c902de0f08045001e000404c80c701aa37d451740998d8e071203fcad103c20114007800100fe2d9457a836701b632b4032c00116420194517801d04862ac203aca0b15a207840078a43019e02dc57b809900e902de5688a0b019e078400786c716690266000853f14862b4450584db1b4e2d9427d80990b1614fc58e83cd007e36e204cc0cf03c2003c048ccad00f501a6133806914162b04048809915e901f606d807c81332b4406d8ad103aa0114007800104b61b7c36d86bf0cda1b440e284af0966374c5588543158a36f4049c243145d02460348ac11416086456881d5008a003c000807f15f63b4436486cd16761af434186db0122007c1d58a2f01aa096a00fc001084a0d9c1bf8af3003e019406a8a2f04861d6c558409181e20d3a03fc53f0792332a034c26700d101f62cf811080d301a4521407b86ce0dfc61e801f15e501de1e9853f053e13ec293858b163a10146dc87d318e2301c3e283110c76056a034cac115a2282c0678069042501d657d86c71da101a60ea80010466018e00780f71589012629f84ff0b12)))) (q (q (ReplayFast.packedGroup 6 0xc7c22382d511ee0c2c49087050bae344c325862b000611445fd40bd91fe20ac0598e6511fa02cc56f82b081732fbc3a585131832253a05bc8590fc6210a059c00711a102ae02980b3015620aa059c31f031e09b41a640ab800e2cbc4724007800e014a047c28705a100f600f84bb037600d62b18d74800f01ac19d8006804f009c670400791f600d40038323180e23fa01ac007064602ac01a882b016e099c01e88fd00e2239201ec1b307f2152c3a58513003e0b445e98285050e055447e80b3183223dc05c803d011e005205cc601026201ea05bc82b015600d41fc854b0e9a2f9c24088fd08b222a201ac0ab07f2001c22388f71a161d3c3bc801f06460d1c12886630ae2368c06380350b5a1144450408f962e023c12240b3898a2f8433285490a7e091a055c00706961f1a01acbef0e9e1de4191801f0cc6009c33083470ae21514315845108de11cc23b82510a062d9427d8b59031216b42c584df079200d2038cbef0c2636242eb874d0e8e0ba4629850300e1001e24f800681331df45dd4093803e36b2048c01f051d022e00f8e788113007c1a34085803a39b203fc01d166101f600f8b6e80f7007c15e4077803e0ada03ac01d17a901c600f8cfc80d302bc0934067803e0ae2032c01f0e51018e00f822a80b3007413b4057803e1e52028c01f1d29013e00f8e2a80970c24776404397de1d345f387190e8e1d2c2898749092e0fcc2828bff029a010a003c8fb000e20ac02b804b12020144027404b80d62fbc3a78779003e012c49b87d918b238d41fc8963068d012e0358bef0e9e1de400f88fd18b238d41a38503053e153412885ab0b5e15cc02540578aba001a028c4810c1e2c540358bef0e96144c00f85f11152099c0d981550abe19746ba84bb05da23dc490822b0bae0a1401983c0809f2fbc3a68be70f8e23946828ccf11e2111447b404b87de0fe41f987cd0f9e0fec3e5404991da24dc6cf88b4800f001c128801f0fe5011e12b8818800f23ec47f8051008e20ac003848100d6013c0248da317de1d345f38481003e015c25088b30096326a02bc8eb0afa229a028c0471056001c480801f063e2fbc3a687470e961e4c3a48bc10902012402b85d71b46014202bc64111f9014645483f9063e016c37980ad0312057c2388bef0e961aa42408b97000205c457a88f701020e0420440498fae368c3078b150f6d001e0038048809f23b43ec8da3094222d2025c0550001001e03580068093009c472814317de1d345f38481003e1f1c25088a903660af408c8bf308a223c2003cbef0e9a2f9c38c80270902007c3e383f9000e06cc5e98451057a23c408c8ca500ba05445ca8bc70a060532003c3f917de1d5434a874d17ce1c643a58513088e22a447b805b08f2048c49086f301c213540a880371d6e04f400340278bae17e40134047803e11ea022c01f19bd010e213812308f21cec1b58150808301c40dc403f82c231ac3a586a9161e0ac201ecd29162d00de03083f30a122fd201ac3af085100ae21384850e7900a61fb805d0e8e1c645f38717085500862f788f6803f0c1c029401d80a6127c18380568037267c4d4857310a50066091815080270fdc282805d0cee2ffa000c0130002006c00280ef04f50006505801d15ea007c57b83750026290c00c8043000208ec558802108fe385c032401f80522bec505801300360004120801f145d00a600e8af51416004c5218019003600140078001047600a43dd8803100205141f787fe805313ec0008b651b4e14fc26d83150b1638ec58e803f0a81007650580130002290c00c801b000a003c00e81050025007e00084db045e08ec5628029028e2ac200ec7bb047607d200dc013000a282c00780010036031c00c8a43003a007c57a89bf01ae0e2c51783ad1b31007e00e8af700260004505801b000a003c1208a2f013a08ec558847f0d861c446698af3074e240a00eca0b0026006c000801d15ea035c03f401d841a2ac4505801914862ddc5608001045e2b141208a2f08c62bec1e4806880330064000401b8026001413480588027004c56880051416003c00d8af703f622aa00dc0130002136c0148a0b15a22b040f08005001e22ac009cad1000a282c0008013018e035406d8a2f15ea2a5402384530349004e00e802b15ea2b4457b85a7000a003c505837513820e2c1a88803138e006c00084510026007c4e283d713860d6447b8c8f0ada272a00fcaf515a22bdc2d3800f06ea270405e8453113a1dec54a401d80360754000801f04062b8c2a18ab115a2282c007824516f60074000875b03520d04579829b15fa0eb4151401f83aa2b445058ac1008a00d400f8ac4806b0114007800104b6026436f86db095e12cc35f86d1155e36f40498ab08057006c002810300b1006e00d8af715a2282c52180cf03aa003c0158afb0b3a098c36f86db0d7e1b440248b79158900ae0158ad11416290c067804303aa003c000803709fe000429f8ad1019e010c0ea82a9009500ae00d8af715a2282c52180cf008607540078ac109e6026200dca4303aa2b440028a0b001e00ac57d80350406006c57a859f1211006e000801b046a2ac400e8ad1019e010c0078a2f010e2d7c02886df0dba0eec340868900f6106c04f403595a2290c57d8a0b019e010c0078ac109ea0262015cad11416290c067804303aa) (ReplayFast.packedGroup 6 0x23dc017849f00961f6c22a8129009b04dc0cf8a48809700dc47b8005004e002c092800511ee009c586874b0d5200dc0b08baf08aa10dc41e40418f2612042ef8b8c806f001447b8027006e1f1a015c455005500de00f82791dd60224018c311187e20aa013c02f0f62002c44c80311136009c44380df025217a47348d5711121ce4289867b0f02345440a84551d8a225a013c02f0062226c005889904f2007c1788889004e225c2ef8d891dd62052013c02f0062226c13c82f11112115440a8123004e2d6c4364031805e002c44c82791a3e221c00f8031112e177c3078921102a06543c68344806300bc00588991a3e221c00f82791dd6022440a83111d5e048c0138bc30e9a21b421f8be708a20544030888a8057002c0cf804a803705242f28d2c800b006c47b8005005600c401b81610082013460383111a1224ec33f8972809b23dc002802b003600c401b804382c2004c5d788d0808323dc0158005003600c401b804302c231c425e8013175e1f6c2298195175e253c4a285df1d6a141408c8a9b1d7e14ba01bc02f112a221c44b8129191a0fcc2ba4031805e00dc6388c07062200c4443881502f2225a01bc03702c20104009c01312a101065d780b9107900de01788d88057006c00280df04e639a4188845511ee04dc015803182c200c2002c00510421f1a018cc3f1a12210a002c031003e006c017849f000a067c3d58b890691001601b88f702c2127c5cb8a95000a210c07f8d0f1a1100de1908d9c806323dc0178b0d0e9a2f9c00d87b1102a048c01888971d6a2f3444c8c71111100c647b802f102a24842eb8895161a1d345f387190e96144c00f848108a2222c01b826d10da0d1c0d9832100c601ec020813480030d241a380ff0001009600f8b2518b217d463884fb1a4e114429584ed006201040cf401b91ee006c012803e808726cc33f894c807f23f433f88d0804b240447d801b11fa009422988f7161a1d243a687190e8e1d2c28987c70c1e2f04393819511e214141f9891d014a09d4037819511ea23cc47f849508020e4405d8a99182a14bc051812d1d7d009647b801b004623f4148803f06ce2c343a48e010e9a2f9c3a585130d5203140b084811056048c490813f192215f456c84790bb6054475b808705ea009433e86a50cce09fc089403f91ee006c47e860f1056010c478401b88aa006c47b813700562c343a586a9086e20aa015c02f161a1d2c2898815110e048c6628899061629aa00dc4550035008e01788768037007c47b802f00362c343a480c50046226c42e87fb04da3112011c8f7005e2c343a787790e96144c00f85f508da38d42a68c590a0620ac23c803f0f62008c01584950802193417f83ca807f00bc61f8311014e0c62011c895111e0f8c2d4401b91fe23dc017801b161a1d345f3874b0a261aa43a480c50f8e109c240849704da008c44d885d02c204fc648812308f22b640a880ad186a025c02a846b02120e5c2008996804723dc3e3801b161a1d345f3874b0a261d2406283bb084e120424b862f1056048c23c802302c2324434c846b1d6e021c01283970099008e0178b0d0e96144c415847900460e54015c45101c5008e0178b0d0e96144c415847906a218bc3c98481111a10040548d670765006e47b802b00460e5401f89b5197e26f4228801a807f00bc586874b0d52109c01f889b10ba05840918c35087500fe213802f08fa18bc44a8161087500ae0178b0d0e96144c24b805f10a22684447899f1336048c23c81610c5e0fbc3b983970055008e47b802f090201a4011803e80d300bc586874b0a261aa43a480c5001e226c42e8161187e324409f812308f22b64699802500d2335c089868705821be418d4023805e2c343a585130d521d2406282910046215c44a8123124211e40b08b0b192204fc6f185dd004a01a466b81130dd21a2a011c62f161a1d2c3c986a90e922f04240857307c60f0c3d18cbb011a119c1c786190c2a01ac5cb802f102a02c43a0868d0046378c6458025013d01ae2f38c9e807f226401f885a80bf00bc58687490e961d34062851317ce2144447812308f2324434c80871d6e0094026c09f0f4202d201cc353050500be007800311dd008e08e8c78800f017c1be40038006001c0c6826f0f2d00564dc894f00e61cc2003c06b000e099c5828002800f01ac0118007000606346c18187170e00e40268093069a0734351876b005e0052049c4530a5d00e60498003031a360c011800702ba114c224852f027200e41a681cd0ed61a8a049c003031a014e00f8348808b130425c809280471154001401382522eac2f289b8800f000c0c6831f030e360c022834d051a0b541338b4e8007014c003800301be35aa001c003017a20ac055800709022fbc3a68be70166048468a89770616008c4b9856f05e623dc5e384451cb5000e05e8013016620ac090831f015612045f780030e9a2f9c1858d110ace192c2eb8e530fee04ec45e4013863e02ac41580b3017a000c240800702422fbc3a6830b017e004c133815517ce1d1c060849311fa0bcc65c8d4f178e175c2818055043606dc0da82cd06ee04cc08a82d081832fbc3a5851311ee2e0c47e401397de1d345f38121027622fc45d88bd0ade0bcc3078d4f002623dc22288b8817f1d1c3fb87fb0fea15bc179860f11ee2ffc22287ec8007)) (q (ReplayFast.packedGroup 6 0x2401e800704ce00b40258199003a20dc2288347062235943598be70ff200ac4c5402d801225440038267007a010401680091102001c133803d003a01141a38311170a1102022c01b001220da020c01b007a0024003826712a2010400e834f03262262020c01d1d3a1fe41a3831119f61acc5f3885b024200ac0a9844b13a1006e00d803d809a00260248443001100b600e81930e3d00260048049003a001c1338041036600b4042881d1cb211340cc800d098600f401b804f007736ac113849a805b001c1338049001201040d9801d1c4a0d1c0cc800d089a004600382671c4a06640d984c3014201446d4844b194a39d2006c07b00ee1814167802d1aa100260248443000e00ec0d9804904ce38940cc8045001236a41338bdf08a23292004c2671c4a06640d98091001a0044133800917bd0116024803b0087001c0d9804504ce38940cc8e4f00ca36a45ef844b194900ee024844d0075010647b80070092099c00e834f033204dc0b38a6a807701242218049003a12f447b8c090075006e00e800704ce06641a74007800e22a200cc01911ed001e0038015803a0122003c049089a01040248015000e064c19a887e800f010402480070f8e005400d816100a63964188804311f9014e48088fd007223ea00dc81d00ad00560208049033220aa003c0410092001c137844d0332014c00a833511d500560cc8e8500a5001e2268193000e0cbc1a340078326066400d805500c60184003801480c7016c1728acb00d2095c47d405580c62b8a00dc3470f52203c5518ad1003619e441a80c3105e0b9c5f540539052015441a88330a0e112c029400780b6001c034ca09010201e474484151482034c575406385f60b943f4406180c223ac17d8aca80c30b94565405f800624b200ac01511d1015e734863d08e626947748dd709fe162c25583cc80ab0b9c41a4053810204042978a06809b0004497404180820122025c01d069d012600088f8808f0cfc1a74035897606dc01a4043827e30e458c817a804b215401288148083007454a403f8632240201dc8df0bbe2bf201cc60f18cd00de225840f0ad212340b5401b808e20ca00ac2570f89001e17d8782800323fc0178877000a11240008161002a006c4688007016d006e00a8161000200dc34d801a806f253c00388588003009c0004031809226da000c031067600c400f802f093e0d24000819e806700bc18c402b827e0e4a013c44900090096013885c803701b442e8c1f1079000624f801f105630fc1888000802f23f400ac4470009001e3c78bee800b001447b8015007d0016011800502c223dc01b8025002d0016002803718e22402002c48111ee00146358037000e006c00f87550d2a1d343a387491782031c017802302c200ac47983f1013a259447a8033103e39dc69d8039062223c419b8c3a806723cc51884031d020a9c478402b8c1e2eec2b280990c5a192c47a86590bae0f9405783110c46188472a8d111151006e00a88fc800f23dc00a803f006e001447b848118d61d2c289802302c2001c5d58699086234d42eb8351012e007c66188f2800f23ec47b8005006e008c0b08025003600540038900804b31c460383110095001e08c848111fa001c45483c108a60372003c48118d61d3438c874700c20fd45fc850b000d006e47b8481000a31ac011801b1055005622a8014802f12040214015893e00bc01b8015005623dc0b3849f005e00140638015006e00ac026401588aa23dc002801702520a440638014802f005c22a849f005e00dc01288d0802f115400b8161000a014c69a80c7005e127c026849f005e0014063819f006e23dc00f85f518b238d4020834908da0a7c188832f02fe015c2288115026a00cc724803b07a2273421186fd0762218a029c4551c1623da020c5f51c6a01ec11d8c00802f00dc00280c711ee00bc24f80170082052c09180250099010601b8017005e127c22a80251021005e00b8005018e00bc020832f093e11540cf8053009901060178017006e04641978887003e17d471a807b04760d1a00bc037000a031c47b802f09020a2c0a58123093e067c63888f718d62eac524804d0e96175c02b813518b238d40538513059e0aac00b8e49005a0a7c2188a7f14f228d437f8aa109aa06ba01bc8f7006e22bc47f403791a223fc47b802300aa12040b080370086012c1378311007a0dea01bc03711ee015422a804104de0bc4480405580aa23dc2408c6b0e9a1d1c01b805f11fa23ec472861304ea018622988f080bf0154011803711ee0104480805f11f623dc002826704a21204635874b0d52058404d874f0ef21d3438c874707f223f445485df191e141c5fc86210b5e184430685530aa2153c680405f91ee0014190808f094e007c03088fb11fa3ad42ef811900bd018626186031012394202fc8fd011622a412b850701262b52020c48118d61d2c02088fc80ab115401b404b9a122392021c0f9120100de011800511ee2c3400d883d003e001424f802f018e1f92013c481176e210a00dc74d17ce1d2c3548749018a0584091813f1922275456c4015805e127c02640139c02233a002c8f7000a009c009803701be39a402580430016301c3fb87db0fce0c4400d4013800a23dc01b804b004e004c00587f70cfe1f6a009cb0d0e9605840098015175e01044a9404b806e) (q (ReplayFast.packedGroup 5 0x23bc0038003000a002c0004007800e002447c4005800e002400288f88013000c0cd8e1e800b005c0018007061609b4002808310ee0024006801d08b620aa006c00304da001c185800518e2020c44d8009000e0014638801d001900260018007061609b46874005800609b4004801d000a00440198481005e127c635874d004a019c61f8888802320e4008807111d90046240861d0061001600480070c6a01f400240098022001c0028493003a0024017888700260052004c01d000e00142498011061634646038635062219342eb8bef0e921d3406287470012058461f8c7710750056738884112ce2cdc22289588023005c011801d0541003661f8838800f00540238001012a000e00d844d11fa006c227800304ce007c3e34003803600440c98877000e0c2c00d844f068e0c44415848f1aca1ac435986b90a261d1c3d280030cb218b432685d70042340c17988d08007001c00d830b068e0c440018c71089e009c015800d105635943598be7027e123c0168935122601740148018805b112c00d402b8ace01fc02c80350c9618dc0d984430c110036008801b03261ebc015801b000e113c001802706160d1c1888d650d62144c01682f30f8606cc0108443001900b65e584408057006c22787a8804f1f1c00d844f003f20ac454805b05f628242258080803700e447c4003803e006c0018011032621d2001c01b004e000c4734027803a009a010c5d70bfe008200dc02b003e0074008802d032621fc00380110326006c01b87af10fa064c682844b10f100de0088193101d00b600e8011033e017c008801d033e00b4015800706160ba401b80390076001c185892b16fe1cac1948346807709bc2b38d3b1596192c0c085d71482033c650403980220074001819e806f004400e819f00061f4a016c011003a067c00188308057007c00e8011000e0c2c68c8c070a2e0d0c01580750bae203c016887f05d2328456580d5019e28ac520881f1ced00b616d87b4805700440038d19003a067a00fc01f02ee0074003830b00560cbc69d88e9068e099c41487c511d623b401c88b68057007c00e8011000e33fc03a85d710521f145de8440803f23f40bb801d003e0cbc41582e9007e2b9a013c19f0021007e00e8011000e301c1888cff00ea175c0a48cfb0d661d1c588882a803b009c602401b865e34ea008c715000d00264088b111109001e003844d0079001e004800704ce00f400e801b1b460c840088443003e00d40d9800d006e013c261803a8023001c00e8009003e368c00d803d0366099c221801100190076004803d0086110c01e40098012238401e800704ce012c0c980091102) (ReplayFast.packedGroup 0 0x1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21122 : (runProg 6 (evenMask 217) (s21122,get4 s21122 0) p21122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h78 h86 h87 h92 h93 h108 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4377 u23 23) u29 29) u87 87) u93 93)
  have u81 := (R (R (R (R Z4378 u23 23) u29 29) u87 87) u93 93)
  have u33 := (R (R (R (R Z4379 u23 23) u29 29) u87 87) u93 93)
  have u97 := (R (R (R (R Z4380 u23 23) u29 29) u87 87) u93 93)
  have u14 := (R (R (R (R (R Z5104 u23 23) u29 29) u78 78) u87 87) u93 93)
  have good : Claims4 f s21122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R Z6820 u30 30),Z1018,Z1018⟩,Z2079,Z2992⟩,⟨⟨Z192,(R (R Z5233 u23 23) u87 87),Z192,Z192⟩,⟨(R Z1278 u17 17),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u45 (R u14 Z2333 14) 45),Z3353⟩,⟨⟨Z397,(R (R (R (R Z5541 u23 23) u29 29) u87 87) u93 93),Z397,Z397⟩,⟨Z1436,(R (R Z7817 u64 64) u128 128),Z1436,Z1436⟩,(R (R Z2626 u99 99) u123 123),Z3615⟩,⟨⟨Z758,(R (R Z5714 u29 29) u93 93),Z758,Z758⟩,Z1876,Z2819,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4945,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R Z6973 u30 30),(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,Z2099,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u86 Z276 86),Z5289,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1327,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1327,Z1327⟩,(R (R Z2456 u44 44) u64 64),Z3436⟩,⟨⟨(R u14 Z471 14),(R (R Z5571 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1605,Z2672,Z3674⟩,⟨⟨(R Z826 u78 78),(R (R Z5737 u29 29) u93 93),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1964,Z2852,Z3883⟩⟩,⟨⟨⟨Z88,Z4990,Z88,Z88⟩,⟨(R u86 Z1137 86),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u86 Z1137 86),(R u86 Z1137 86)⟩,(R (R u43 Z2225 43) u44 44),(R Z3179 u64 64)⟩,⟨⟨(R Z349 u87 87),Z5377,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1361,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1361,Z1361⟩,(R u113 Z2512 113),Z3493⟩,⟨⟨(R u43 Z521 43),Z5597,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1654,(R u113 Z2712 113),Z3721⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z5757,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,Z2018,Z2885,Z4796⟩⟩,⟨⟨⟨Z161,Z5028,Z161,Z161⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z7247 u64 64) u128 128),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,(R u45 Z2307 45),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z379 u16 16),(R (R Z5519 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1419,(R (R Z7739 u30 30) u92 92),Z1419,Z1419⟩,(R u113 Z2552 113),Z3550⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5642,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R Z1781 u97 97),Z2771,Z3794⟩,⟨⟨Z995,(R (R (R Z6599 u30 30) u64 64) u128 128),Z995,Z995⟩,Z2056,Z2959,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4891,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1025,Z1025⟩,Z2084,Z2996⟩,⟨⟨(R u1 Z200 1),(R (R Z5247 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u45 (R u14 Z2338 14) 45),Z3373⟩,⟨⟨Z402,(R (R Z5547 u23 23) u87 87),Z402,Z402⟩,Z1558,Z2647,Z3620⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R Z5722 u29 29) u93 93),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,Z1882,(R Z2835 u87 87),Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4967 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1122 86),(R Z6998 u92 92),(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R u45 (R u43 Z2115 43) 45),(R u108 Z3092 108)⟩,⟨⟨(R u86 Z289 86),(R (R (R (R Z5329 u23 23) u29 29) u87 87) u93 93),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1340,(R (R Z7443 u64 64) u128 128),Z1340,Z1340⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3452⟩,⟨⟨(R u14 Z478 14),(R (R Z5576 u23 23) u87 87),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1620 u87 87) u93 93),Z2676,Z3683⟩,⟨⟨(R (R Z904 u17 17) u22 22),(R (R Z5741 u29 29) u93 93),(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,Z1982,(R Z2861 u64 64),(R (R Z4737 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5001,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1144 86),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u86 Z1144 86),(R u86 Z1144 86)⟩,(R u108 (R u107 Z2272 107) 108),(R Z3205 u128 128)⟩,⟨⟨Z354,Z5408,Z354,Z354⟩,⟨Z1383,(R (R Z7643 u30 30) u92 92),Z1383,Z1383⟩,(R u49 Z2524 49),Z3500⟩,⟨⟨(R u43 Z531 43),(R (R Z5601 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R Z1674 u92 92) u128 128),(R u113 Z2720 113),Z3758⟩,⟨⟨Z970,Z5783,Z970,Z970⟩,Z2032,(R Z2890 u128 128),(R (R Z4816 u23 23) u87 87)⟩⟩,⟨⟨⟨Z167,Z5047,Z167,Z167⟩,⟨(R u86 Z1239 86),(R Z7263 u30 30),(R u86 Z1239 86),(R u86 Z1239 86)⟩,(R u45 Z2311 45),Z3318⟩,⟨⟨Z383,(R (R Z5528 u23 23) u87 87),Z383,Z383⟩,⟨Z1423,(R (R (R Z7753 u64 64) u92 92) u128 128),Z1423,Z1423⟩,(R u113 Z2556 113),Z3557⟩,⟨⟨(R u109 Z659 109),(R (R Z5653 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1840,(R u86 Z2776 86),Z3810⟩,⟨⟨Z999,(R Z6721 u92 92),Z999,Z999⟩,Z2060,Z2965,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4924,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,(R Z6892 u30 30),Z1034,Z1034⟩,Z2090,(R u43 Z3007 43)⟩,⟨⟨(R u65 Z226 65),(R (R Z5262 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1307,Z1307⟩,(R u109 Z2360 109),Z3388⟩,⟨⟨(R u1 Z414 1),(R (R Z5556 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1572,Z2653,Z3639⟩,⟨⟨Z812,(R (R Z5728 u29 29) u93 93),Z812,Z812⟩,(R u109 Z1918 109),(R Z2839 u87 87),Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4974 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1127 86),(R (R Z7026 u64 64) u128 128),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R Z2177 u44 44),(R u45 Z3117 45)⟩,⟨⟨Z318,(R (R Z5336 u23 23) u87 87),Z318,Z318⟩,⟨Z1352,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1352,Z1352⟩,(R u49 Z2491 49),Z3462⟩,⟨⟨Z505,(R (R Z5580 u23 23) u87 87),Z505,Z505⟩,Z1625,Z2680,Z3708⟩,⟨⟨(R (R Z908 u17 17) u22 22),(R (R Z5746 u29 29) u93 93),(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,Z1991,Z2867,(R (R Z4773 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5005 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z7208,Z1201,Z1201⟩,(R u108 (R u107 Z2276 107) 108),Z3209⟩,⟨⟨Z360,(R (R (R (R Z5510 u23 23) u29 29) u87 87) u93 93),Z360,Z360⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,(R u49 Z2528 49),Z3517⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5606 u29 29) u93 93),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1731,Z2745,Z3762⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5814,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R (R Z2048 u99 99) u111 111),(R u113 Z2928 113),(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨Z179,Z5204,Z179,Z179⟩,⟨(R u86 Z1243 86),(R (R Z7292 u64 64) u128 128),(R u86 Z1243 86),(R u86 Z1243 86)⟩,(R u109 Z2317 109),Z3325⟩,⟨⟨Z388,(R (R (R (R Z5533 u23 23) u29 29) u87 87) u93 93),Z388,Z388⟩,⟨Z1427,(R (R (R Z7775 u30 30) u64 64) u128 128),Z1427,Z1427⟩,(R u49 Z2576 49),Z3575⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5658 u29 29) u93 93),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,Z1850,Z2787,Z3817⟩,⟨⟨Z1003,(R Z6738 u92 92),Z1003,Z1003⟩,Z2064,Z2979,(R (R Z4852 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4938 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u92 92),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z2095,(R u43 Z3016 43)⟩,⟨⟨(R u14 Z249 14),(R (R Z5266 u29 29) u93 93),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1317,(R Z7383 u16 16),Z1317,Z1317⟩,(R u45 (R u43 Z2393 43) 45),Z3417⟩,⟨⟨Z459,(R (R Z5563 u23 23) u87 87),Z459,Z459⟩,Z1591,Z2663,Z3654⟩,⟨⟨Z822,(R (R Z5733 u29 29) u93 93),Z822,Z822⟩,Z1955,Z2844,Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4978 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1133 86),Z7083,(R u86 Z1133 86),(R u86 Z1133 86)⟩,(R u43 Z2221 43),(R u109 Z3139 109)⟩,⟨⟨Z331,(R (R Z5364 u29 29) u93 93),Z331,Z331⟩,⟨(R Z1356 u92 92),(R (R Z7488 u64 64) u128 128),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2506 113),Z3467⟩,⟨⟨(R Z510 u78 78),(R (R Z5586 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u49 Z2687 49),Z3715⟩,⟨⟨Z923,(R (R Z5750 u29 29) u93 93),Z923,Z923⟩,Z1995,Z2873,(R (R Z4788 u29 29) u93 93)⟩⟩,⟨⟨⟨Z149,(R (R Z5009 u29 29) u93 93),Z149,Z149⟩,⟨Z1221,(R Z7229 u30 30),Z1221,Z1221⟩,(R u45 Z2300 45),(R Z3234 u64 64)⟩,⟨⟨Z369,(R (R Z5515 u23 23) u87 87),Z369,Z369⟩,⟨Z1414,(R (R (R Z7696 u64 64) u92 92) u128 128),Z1414,Z1414⟩,(R u49 Z2532 49),Z3525⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5624,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1768,(R Z2760 u22 22),Z3767⟩,⟨⟨Z991,Z5859,Z991,Z991⟩,Z2052,Z2947,(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨Z188,(R (R Z5226 u23 23) u87 87),Z188,Z188⟩,⟨Z1247,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1247,Z1247⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3337⟩,⟨⟨Z393,(R (R (R (R Z5537 u23 23) u29 29) u87 87) u93 93),Z393,Z393⟩,⟨Z1432,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1432,Z1432⟩,(R u49 Z2591 49),Z3606⟩,⟨⟨(R Z746 u16 16),Z5700,(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1859 u44 44),(R Z2810 u23 23),Z3829⟩,⟨⟨Z1007,(R (R Z6769 u16 16) u92 92),Z1007,Z1007⟩,Z2069,Z2988,(R (R Z4857 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,(R Z6830 u30 30),Z1019,Z1019⟩,Z2081,Z2993⟩,⟨⟨Z193,(R (R Z5234 u23 23) u87 87),Z193,Z193⟩,⟨(R (R Z1279 u17 17) u29 29),(R (R Z7334 u16 16) u30 30),(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,(R u45 Z2334 45),Z3357⟩,⟨⟨Z398,(R (R Z5543 u23 23) u87 87),Z398,Z398⟩,⟨Z1437,(R (R Z7822 u64 64) u128 128),Z1437,Z1437⟩,Z2628,Z3616⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R (R Z5719 u29 29) u93 93),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z1879,Z2821,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4947,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1067 u17 17) u22 22) u29 29),(R (R Z6981 u64 64) u128 128),(R (R (R Z1067 u17 17) u22 22) u29 29),(R (R (R Z1067 u17 17) u22 22) u29 29)⟩,Z2100,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z277,Z5306,Z277,Z277⟩,⟨(R Z1330 u30 30),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R (R Z2457 u16 16) u44 44),Z3437⟩,⟨⟨(R u14 Z472 14),(R (R Z5573 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1608,Z2673,Z3675⟩,⟨⟨(R Z827 u78 78),(R (R Z5738 u29 29) u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,Z1965,Z2853,Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4991 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1140 86),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u108 (R u107 Z2269 107) 108),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z350 u87 87),Z5378,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1362,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1362,Z1362⟩,(R u113 Z2515 113),Z3495⟩,⟨⟨(R u43 Z522 43),(R (R Z5598 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1659,(R u113 Z2714 113),Z3733⟩,⟨⟨(R (R Z958 u17 17) u23 23),Z5764,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,Z2020,(R Z2887 u128 128),(R (R Z4813 u23 23) u87 87)⟩⟩,⟨⟨⟨Z162,Z5029,Z162,Z162⟩,⟨(R Z1226 u23 23),(R (R Z7248 u30 30) u92 92),(R Z1226 u23 23),(R Z1226 u23 23)⟩,(R u45 Z2308 45),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z380,(R (R Z5520 u23 23) u87 87),Z380,Z380⟩,⟨Z1420,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z1420,Z1420⟩,(R u113 Z2553 113),Z3551⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5647,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,(R Z1782 u97 97),(R u86 Z2773 86),Z3795⟩,⟨⟨Z996,Z6714,Z996,Z996⟩,Z2057,Z2960,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4894,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1027,Z1027⟩,Z2085,Z2998⟩,⟨⟨(R u1 Z206 1),(R (R Z5259 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z7356 u16 16) u92 92),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u45 (R u14 Z2339 14) 45),Z3375⟩,⟨⟨Z403,(R (R Z5551 u23 23) u87 87),Z403,Z403⟩,(R u86 Z1560 86),Z2648,Z3632⟩,⟨⟨Z808,(R (R Z5723 u29 29) u93 93),Z808,Z808⟩,(R Z1886 u99 99),(R Z2836 u87 87),Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4968 u23 23) u29 29) u87 87) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1123 86),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z2155,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z295 u78 78),(R (R Z5330 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R (R Z7444 u30 30) u92 92),Z1341,Z1341⟩,(R u108 Z2479 108),Z3454⟩,⟨⟨Z483,(R (R Z5577 u23 23) u87 87),Z483,Z483⟩,(R Z1621 u93 93),Z2677,Z3684⟩,⟨⟨(R (R Z905 u17 17) u22 22),(R (R Z5742 u29 29) u93 93),(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,Z1985,(R Z2862 u64 64),(R (R Z4740 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5002 u29 29) u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1145 86),(R Z7193 u30 30),(R u86 Z1145 86),(R u86 Z1145 86)⟩,(R u108 (R u107 Z2273 107) 108),(R Z3206 u128 128)⟩,⟨⟨Z356,Z5412,Z356,Z356⟩,⟨Z1384,(R (R (R Z7651 u64 64) u92 92) u128 128),Z1384,Z1384⟩,(R u49 Z2525 49),Z3501⟩,⟨⟨Z565,(R (R Z5603 u29 29) u93 93),Z565,Z565⟩,(R Z1675 u128 128),(R u113 Z2726 113),Z3759⟩,⟨⟨Z971,Z5784,Z971,Z971⟩,(R (R Z2043 u99 99) u111 111),(R Z2891 u128 128),(R (R Z4817 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,Z5053,Z172,Z172⟩,⟨(R u86 Z1240 86),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u86 Z1240 86),(R u86 Z1240 86)⟩,(R u45 Z2312 45),Z3321⟩,⟨⟨Z384,(R (R Z5529 u23 23) u87 87),Z384,Z384⟩,⟨Z1424,(R (R (R Z7758 u64 64) u92 92) u128 128),Z1424,Z1424⟩,(R u113 Z2557 113),Z3560⟩,⟨⟨(R u14 Z676 14),(R (R Z5654 u29 29) u93 93),(R u14 Z676 14),(R u14 Z676 14)⟩,Z1841,(R u86 Z2778 86),Z3811⟩,⟨⟨Z1000,(R Z6722 u30 30),Z1000,Z1000⟩,Z2061,Z2973,(R (R Z4849 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4925,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1036 u92 92),Z6903,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z2091,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z232 65),(R (R Z5263 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,(R (R Z7362 u16 16) u30 30),Z1309,Z1309⟩,(R u109 Z2361 109),Z3395⟩,⟨⟨Z429,(R (R Z5558 u23 23) u87 87),Z429,Z429⟩,Z1578,Z2654,Z3641⟩,⟨⟨Z813,(R (R Z5729 u29 29) u93 93),Z813,Z813⟩,(R u109 Z1924 109),Z2840,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4975 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1128 86),(R Z7043 u92 92),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R Z2178 u44 44),(R u45 Z3119 45)⟩,⟨⟨(R Z321 u23 23),(R (R Z5337 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1353,(R (R Z7478 u64 64) u128 128),Z1353,Z1353⟩,(R u49 Z2495 49),Z3463⟩,⟨⟨(R Z506 u78 78),(R (R Z5581 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1630,Z2681,Z3710⟩,⟨⟨(R u86 Z920 86),(R (R Z5747 u29 29) u93 93),(R u86 Z920 86),(R u86 Z920 86)⟩,Z1992,Z2869,Z4780⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R Z5006 u29 29) u93 93),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1218,Z7211,Z1218,Z1218⟩,(R u108 (R u107 Z2277 107) 108),(R Z3210 u128 128)⟩,⟨⟨Z363,(R (R Z5512 u23 23) u87 87),Z363,Z363⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R Z7672 u64 64) u128 128),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,(R u49 Z2529 49),Z3519⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5607 u29 29) u93 93),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1742,Z2748,Z3763⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5825,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2049,(R u113 Z2937 113),(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨Z181,(R (R Z5222 u23 23) u87 87),Z181,Z181⟩,⟨Z1244,(R Z7293 u16 16),Z1244,Z1244⟩,(R u109 Z2325 109),Z3327⟩,⟨⟨Z389,(R (R (R (R Z5534 u23 23) u29 29) u87 87) u93 93),Z389,Z389⟩,⟨Z1429,(R (R (R Z7781 u30 30) u64 64) u128 128),Z1429,Z1429⟩,(R u49 Z2579 49),Z3581⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5660 u29 29) u93 93),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z1853,Z2795,Z3818⟩,⟨⟨Z1004,Z6750,Z1004,Z1004⟩,Z2066,Z2983,(R (R Z4854 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4941 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u92 92),Z6947,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z2096,(R u43 Z3018 43)⟩,⟨⟨(R u14 Z258 14),(R (R Z5267 u29 29) u93 93),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1321,(R Z7390 u16 16),Z1321,Z1321⟩,(R u45 (R u43 Z2394 43) 45),Z3432⟩,⟨⟨(R u14 Z460 14),(R (R Z5565 u23 23) u87 87),(R u14 Z460 14),(R u14 Z460 14)⟩,(R (R Z1594 u23 23) u29 29),Z2665,Z3656⟩,⟨⟨Z823,(R (R Z5734 u29 29) u93 93),Z823,Z823⟩,Z1956,Z2846,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4979,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1134 86),(R Z7085 u92 92),(R u86 Z1134 86),(R u86 Z1134 86)⟩,(R u43 Z2222 43),(R u109 Z3143 109)⟩,⟨⟨Z333,(R (R Z5369 u29 29) u93 93),Z333,Z333⟩,⟨(R Z1357 u92 92),(R (R Z7522 u30 30) u92 92),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2507 113),Z3488⟩,⟨⟨(R Z511 u78 78),(R (R Z5587 u29 29) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,(R (R Z1650 u16 16) u64 64),(R u49 Z2688 49),Z3716⟩,⟨⟨(R u86 Z927 86),(R (R Z5751 u29 29) u93 93),(R u86 Z927 86),(R u86 Z927 86)⟩,Z1996,Z2876,Z4789⟩⟩,⟨⟨⟨Z158,(R (R Z5010 u29 29) u93 93),Z158,Z158⟩,⟨(R (R Z1222 u22 22) u23 23),Z7231,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,(R u45 Z2301 45),(R Z3235 u64 64)⟩,⟨⟨Z372,(R (R Z5516 u23 23) u87 87),Z372,Z372⟩,⟨Z1416,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1416,Z1416⟩,(R u113 Z2549 113),Z3545⟩,⟨⟨Z602,Z5625,Z602,Z602⟩,(R Z1778 u97 97),Z2762,Z3773⟩,⟨⟨Z992,Z5865,Z992,Z992⟩,Z2053,Z2949,(R (R Z4827 u29 29) u93 93)⟩⟩,⟨⟨⟨Z189,(R (R Z5230 u23 23) u87 87),Z189,Z189⟩,⟨(R Z1252 u87 87),(R (R Z7310 u16 16) u92 92),(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u45 Z2330 45),Z3339⟩,⟨⟨Z394,(R (R (R (R Z5538 u23 23) u29 29) u87 87) u93 93),Z394,Z394⟩,⟨Z1433,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1433,Z1433⟩,(R u113 Z2602 113),Z3609⟩,⟨⟨(R Z747 u16 16),(R (R Z5711 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1862 u44 44),Z2815,Z3830⟩,⟨⟨Z1008,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1008,Z1008⟩,Z2076,Z2989,(R (R Z4858 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R (R Z6839 u30 30) u92 92),Z1021,Z1021⟩,Z2082,Z2994⟩,⟨⟨Z194,Z5235,Z194,Z194⟩,⟨Z1283,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1283,Z1283⟩,(R u45 Z2335 45),Z3359⟩,⟨⟨Z399,(R (R Z5544 u23 23) u87 87),Z399,Z399⟩,Z1438,Z2645,Z3618⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R Z5720 u29 29) u93 93),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,(R u108 Z1880 108),Z2827,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4948,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1078 86),(R Z6983 u30 30),(R u86 Z1078 86),(R u86 Z1078 86)⟩,Z2101,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u86 Z285 86),(R (R Z5327 u23 23) u87 87),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1333 u30 30),(R Z7402 u30 30),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3439⟩,⟨⟨Z475,(R (R Z5574 u23 23) u87 87),Z475,Z475⟩,Z1617,Z2674,Z3679⟩,⟨⟨(R Z829 u78 78),(R (R Z5739 u29 29) u93 93),(R Z829 u78 78),(R Z829 u78 78)⟩,Z1967,Z2856,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4997,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1142 86),(R (R Z7178 u16 16) u92 92),(R u86 Z1142 86),(R u86 Z1142 86)⟩,(R u108 (R u107 Z2270 107) 108),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z351 u87 87),Z5386,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1365,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1365,Z1365⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3496⟩,⟨⟨(R u43 Z525 43),(R (R Z5599 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z1672 u92 92),(R u113 Z2718 113),Z3735⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z5770,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z2021,(R Z2888 u128 128),(R (R Z4814 u23 23) u87 87)⟩⟩,⟨⟨⟨Z164,Z5033,Z164,Z164⟩,⟨(R Z1227 u22 22),(R Z7254 u92 92),(R Z1227 u22 22),(R Z1227 u22 22)⟩,(R u45 Z2309 45),(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z381,(R (R (R (R Z5521 u23 23) u29 29) u87 87) u93 93),Z381,Z381⟩,⟨Z1421,(R Z7744 u92 92),Z1421,Z1421⟩,(R u113 Z2554 113),Z3553⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5648,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,(R u43 Z1789 43),Z2774,Z3799⟩,⟨⟨Z997,Z6717,Z997,Z997⟩,Z2058,Z2962,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,(R (R Z6873 u64 64) u128 128),Z1028,Z1028⟩,Z2087,(R u43 Z3002 43)⟩,⟨⟨(R u1 Z207 1),(R (R Z5260 u29 29) u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z7357 u16 16) u92 92),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u109 Z2357 109),Z3378⟩,⟨⟨Z404,(R (R Z5554 u23 23) u87 87),Z404,Z404⟩,(R u86 Z1563 86),Z2650,Z3633⟩,⟨⟨Z809,(R (R Z5724 u29 29) u93 93),Z809,Z809⟩,(R u45 Z1892 45),(R Z2837 u87 87),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4970 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1124 86),(R Z7003 u30 30),(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z2175,Z3105⟩,⟨⟨Z300,(R (R Z5331 u23 23) u87 87),Z300,Z300⟩,⟨Z1342,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1342,Z1342⟩,(R (R Z2485 u111 111) u128 128),Z3458⟩,⟨⟨Z488,(R (R Z5578 u23 23) u87 87),Z488,Z488⟩,(R (R Z1622 u87 87) u93 93),Z2678,Z3688⟩,⟨⟨(R (R Z906 u17 17) u22 22),(R (R Z5744 u29 29) u93 93),(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,Z1988,(R Z2865 u64 64),Z4746⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5003 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1146 86),(R (R Z7201 u64 64) u128 128),(R u86 Z1146 86),(R u86 Z1146 86)⟩,(R u108 (R u107 Z2274 107) 108),(R Z3207 u128 128)⟩,⟨⟨Z357,Z5413,Z357,Z357⟩,⟨Z1385,(R Z7654 u30 30),Z1385,Z1385⟩,(R u49 Z2526 49),Z3505⟩,⟨⟨Z573,(R (R Z5604 u29 29) u93 93),Z573,Z573⟩,(R (R Z1676 u92 92) u128 128),Z2734,Z3760⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5798,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R (R Z2044 u99 99) u111 111),(R Z2892 u128 128),(R (R Z4818 u23 23) u87 87)⟩⟩,⟨⟨⟨Z173,(R (R Z5197 u29 29) u93 93),Z173,Z173⟩,⟨(R u86 Z1241 86),(R (R Z7282 u64 64) u128 128),(R u86 Z1241 86),(R u86 Z1241 86)⟩,(R u109 Z2315 109),Z3322⟩,⟨⟨Z386,(R (R Z5531 u23 23) u87 87),Z386,Z386⟩,⟨Z1425,(R (R (R Z7762 u64 64) u92 92) u128 128),Z1425,Z1425⟩,(R u113 Z2558 113),Z3570⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5655 u29 29) u93 93),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,Z1847,(R u86 Z2780 86),Z3813⟩,⟨⟨Z1001,Z6734,Z1001,Z1001⟩,Z2062,Z2976,(R (R Z4850 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4926 u29 29) u93 93),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1037 u92 92),Z6905,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2092,(R u43 Z3011 43)⟩,⟨⟨(R u65 Z239 65),(R (R Z5264 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1310,Z1310⟩,(R u109 Z2363 109),Z3399⟩,⟨⟨(R u65 Z440 65),(R (R Z5559 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1579,Z2659,Z3652⟩,⟨⟨Z820,(R (R Z5730 u29 29) u93 93),Z820,Z820⟩,Z1943,Z2841,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4976 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1131 86),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z2201,(R u109 Z3134 109)⟩,⟨⟨(R Z323 u23 23),(R (R Z5339 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1354 u92 92),(R (R Z7485 u64 64) u128 128),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2496 49),Z3464⟩,⟨⟨(R Z507 u78 78),(R (R Z5583 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1647 u30 30) u64 64),(R u49 Z2682 49),Z3712⟩,⟨⟨(R u86 Z921 86),(R (R Z5748 u29 29) u93 93),(R u86 Z921 86),(R u86 Z921 86)⟩,Z1993,Z2870,Z4781⟩⟩,⟨⟨⟨Z141,(R (R Z5007 u29 29) u93 93),Z141,Z141⟩,⟨Z1219,Z7212,Z1219,Z1219⟩,(R u108 (R u107 Z2278 107) 108),Z3211⟩,⟨⟨Z365,(R (R Z5513 u23 23) u87 87),Z365,Z365⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),Z7680,(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u49 Z2530 49),Z3521⟩,⟨⟨(R Z589 u44 44),Z5613,(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1754 u33 33),(R Z2756 u22 22),Z3764⟩,⟨⟨Z989,Z5857,Z989,Z989⟩,Z2050,(R (R Z2942 u105 105) u123 123),(R (R Z4822 u23 23) u87 87)⟩⟩,⟨⟨⟨Z184,(R (R Z5223 u23 23) u87 87),Z184,Z184⟩,⟨Z1245,(R (R Z7297 u16 16) u92 92),Z1245,Z1245⟩,(R u109 Z2326 109),Z3328⟩,⟨⟨Z391,(R (R (R (R Z5535 u23 23) u29 29) u87 87) u93 93),Z391,Z391⟩,⟨Z1430,(R (R (R Z7786 u30 30) u64 64) u128 128),Z1430,Z1430⟩,(R u49 Z2588 49),Z3583⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5661 u29 29) u93 93),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,Z1856,Z2804,Z3823⟩,⟨⟨Z1005,(R Z6754 u92 92),Z1005,Z1005⟩,Z2067,Z2985,(R (R Z4855 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4943,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),(R Z6949 u92 92),(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29)⟩,Z2097,Z3052⟩,⟨⟨(R u14 Z262 14),Z5273,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1322,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1322,Z1322⟩,(R u45 (R u43 Z2395 43) 45),Z3433⟩,⟨⟨(R u14 Z466 14),(R (R Z5568 u23 23) u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R Z1598 u23 23) u29 29),Z2667,Z3671⟩,⟨⟨(R Z824 u78 78),(R (R Z5735 u29 29) u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,Z1959,Z2847,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4980 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1135 86),(R Z7108 u92 92),(R u86 Z1135 86),(R u86 Z1135 86)⟩,(R u43 Z2223 43),(R u109 Z3145 109)⟩,⟨⟨Z335,(R (R Z5370 u29 29) u93 93),Z335,Z335⟩,⟨(R Z1359 u92 92),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2508 113),Z3489⟩,⟨⟨(R u43 Z516 43),Z5590,(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u49 Z2694 49),Z3718⟩,⟨⟨(R Z933 u81 81),(R (R Z5752 u29 29) u93 93),(R Z933 u81 81),(R Z933 u81 81)⟩,Z2006,Z2878,Z4794⟩⟩,⟨⟨⟨Z159,(R (R Z5011 u29 29) u93 93),Z159,Z159⟩,⟨(R (R Z1223 u22 22) u23 23),Z7234,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u45 Z2305 45),(R Z3236 u64 64)⟩,⟨⟨(R Z375 u16 16),(R (R Z5517 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1417,(R (R Z7734 u30 30) u92 92),Z1417,Z1417⟩,(R u113 Z2550 113),Z3546⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z5631,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R Z1779 u97 97),(R u86 Z2764 86),Z3774⟩,⟨⟨Z993,Z5869,Z993,Z993⟩,Z2054,Z2952,Z4829⟩⟩,⟨⟨⟨Z190,(R (R Z5231 u23 23) u87 87),Z190,Z190⟩,⟨Z1254,(R Z7315 u16 16),Z1254,Z1254⟩,(R u45 Z2331 45),Z3351⟩,⟨⟨Z395,(R (R (R (R Z5539 u23 23) u29 29) u87 87) u93 93),Z395,Z395⟩,⟨Z1434,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1434,Z1434⟩,(R u113 Z2605 113),Z3613⟩,⟨⟨(R Z748 u16 16),(R (R Z5712 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1863 u44 44),Z2816,Z3854⟩,⟨⟨Z1009,(R Z6784 u30 30),Z1009,Z1009⟩,Z2077,Z2990,Z4859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4879,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1022,(R Z6843 u92 92),Z1022,Z1022⟩,Z2083,Z2995⟩,⟨⟨(R u1 Z195 1),(R (R Z5236 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1284,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1284,Z1284⟩,(R u45 (R u14 Z2336 14) 45),Z3372⟩,⟨⟨Z400,(R (R Z5546 u23 23) u87 87),Z400,Z400⟩,(R u86 Z1556 86),Z2646,Z3619⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R (R Z5721 u29 29) u93 93),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,(R u108 Z1881 108),Z2830,Z3862⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4966 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z6992 u30 30) u92 92),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R u45 (R u43 Z2103 43) 45),(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z286,(R (R Z5328 u23 23) u87 87),Z286,Z286⟩,⟨Z1339,(R Z7425 u30 30),Z1339,Z1339⟩,(R (R Z2459 u16 16) u64 64),Z3451⟩,⟨⟨(R u14 Z477 14),(R (R Z5575 u23 23) u87 87),(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R Z1619 u87 87) u93 93),Z2675,Z3680⟩,⟨⟨Z883,(R (R Z5740 u29 29) u93 93),Z883,Z883⟩,Z1981,Z2859,Z4735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5000,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1143 86),(R (R Z7179 u16 16) u30 30),(R u86 Z1143 86),(R u86 Z1143 86)⟩,(R u108 (R u107 Z2271 107) 108),(R Z3183 u30 30)⟩,⟨⟨Z353,Z5399,Z353,Z353⟩,⟨Z1371,(R Z7634 u30 30),Z1371,Z1371⟩,(R u49 Z2523 49),Z3498⟩,⟨⟨(R u43 Z530 43),(R (R Z5600 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R Z1673 u92 92) u128 128),(R u113 Z2719 113),Z3756⟩,⟨⟨(R Z960 u17 17),Z5779,(R Z960 u17 17),(R Z960 u17 17)⟩,Z2022,Z2889,(R (R (R (R Z4815 u23 23) u29 29) u87 87) u93 93)⟩⟩,⟨⟨⟨Z166,Z5035,Z166,Z166⟩,⟨(R u86 Z1238 86),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R u45 Z2310 45),Z3317⟩,⟨⟨Z382,(R (R Z5527 u23 23) u87 87),Z382,Z382⟩,⟨Z1422,(R (R (R Z7747 u64 64) u92 92) u128 128),Z1422,Z1422⟩,(R u113 Z2555 113),Z3555⟩,⟨⟨(R u109 Z657 109),Z5649,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1837,(R u86 Z2775 86),Z3800⟩,⟨⟨Z998,Z6719,Z998,Z998⟩,Z2059,Z2963,(R (R Z4838 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4923 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z6884,Z1031,Z1031⟩,Z2089,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z221 65),(R (R Z5261 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z7360 u16 16) u92 92),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u109 Z2358 109),Z3382⟩,⟨⟨Z405,(R (R Z5555 u23 23) u87 87),Z405,Z405⟩,(R (R Z1568 u78 78) u93 93),Z2651,Z3635⟩,⟨⟨Z811,(R (R Z5727 u29 29) u93 93),Z811,Z811⟩,(R u45 Z1904 45),(R Z2838 u87 87),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4972 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1125 86),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R Z2176 u44 44),(R u45 Z3108 45)⟩,⟨⟨Z309,(R (R Z5335 u23 23) u87 87),Z309,Z309⟩,⟨Z1350,(R Z7459 u30 30),Z1350,Z1350⟩,(R u49 Z2490 49),Z3460⟩,⟨⟨Z499,(R (R Z5579 u23 23) u87 87),Z499,Z499⟩,(R (R Z1624 u87 87) u93 93),Z2679,Z3707⟩,⟨⟨(R Z907 u17 17),(R (R Z5745 u29 29) u93 93),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1990,(R Z2866 u64 64),(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5004 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1147 86),(R Z7205 u92 92),(R u86 Z1147 86),(R u86 Z1147 86)⟩,(R u108 (R u107 Z2275 107) 108),(R Z3208 u128 128)⟩,⟨⟨Z359,(R (R Z5509 u23 23) u87 87),Z359,Z359⟩,⟨Z1397,(R Z7656 u30 30),Z1397,Z1397⟩,(R u49 Z2527 49),Z3506⟩,⟨⟨Z579,(R (R Z5605 u29 29) u93 93),Z579,Z579⟩,(R (R Z1677 u92 92) u128 128),Z2736,Z3761⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5804,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R (R Z2047 u99 99) u111 111),(R u49 Z2902 49),(R (R Z4819 u23 23) u87 87)⟩⟩,⟨⟨⟨Z178,Z5203,Z178,Z178⟩,⟨(R u86 Z1242 86),(R (R Z7289 u64 64) u128 128),(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u109 Z2316 109),Z3323⟩,⟨⟨Z387,(R (R (R (R Z5532 u23 23) u29 29) u87 87) u93 93),Z387,Z387⟩,⟨Z1426,(R (R (R Z7768 u64 64) u92 92) u128 128),Z1426,Z1426⟩,Z2575,Z3572⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5656 u29 29) u93 93),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1849,Z2781,Z3816⟩,⟨⟨Z1002,Z6736,Z1002,Z1002⟩,Z2063,Z2978,(R (R Z4851 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4932,Z35,Z35⟩,⟨Z1038,Z6914,Z1038,Z1038⟩,Z2094,(R u43 Z3015 43)⟩,⟨⟨Z247,(R (R Z5265 u29 29) u93 93),Z247,Z247⟩,⟨Z1315,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1315,Z1315⟩,(R u45 (R u43 Z2383 43) 45),Z3403⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R (R Z5562 u23 23) u87 87),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,Z1582,Z2661,Z3653⟩,⟨⟨Z821,(R (R Z5731 u29 29) u93 93),Z821,Z821⟩,Z1950,Z2843,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4977 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1132 86),(R (R Z7081 u64 64) u128 128),(R u86 Z1132 86),(R u86 Z1132 86)⟩,(R Z2206 u105 105),(R u109 Z3137 109)⟩,⟨⟨Z328,(R (R Z5352 u29 29) u93 93),Z328,Z328⟩,⟨(R Z1355 u92 92),(R (R Z7487 u64 64) u128 128),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3465⟩,⟨⟨(R Z508 u78 78),(R (R Z5585 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u49 Z2686 49),Z3713⟩,⟨⟨(R u86 Z922 86),(R (R Z5749 u29 29) u93 93),(R u86 Z922 86),(R u86 Z922 86)⟩,Z1994,Z2872,(R (R Z4785 u23 23) u87 87)⟩⟩,⟨⟨⟨Z146,(R (R Z5008 u29 29) u93 93),Z146,Z146⟩,⟨Z1220,(R Z7228 u92 92),Z1220,Z1220⟩,(R u108 Z2294 108),(R Z3232 u64 64)⟩,⟨⟨Z366,(R (R Z5514 u23 23) u87 87),Z366,Z366⟩,⟨(R (R Z1412 u75 75) u123 123),(R (R Z7687 u64 64) u128 128),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,(R u49 Z2531 49),Z3524⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5617,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R Z1755 u33 33),(R Z2757 u22 22),Z3765⟩,⟨⟨Z990,Z5858,Z990,Z990⟩,Z2051,Z2946,(R (R Z4823 u23 23) u87 87)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z5224 u23 23) u29 29) u87 87) u93 93),Z187,Z187⟩,⟨Z1246,(R Z7302 u16 16),Z1246,Z1246⟩,(R u109 Z2327 109),Z3335⟩,⟨⟨Z392,(R (R (R (R Z5536 u23 23) u29 29) u87 87) u93 93),Z392,Z392⟩,⟨Z1431,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1431,Z1431⟩,(R u49 Z2590 49),Z3585⟩,⟨⟨Z724,(R (R Z5662 u29 29) u93 93),Z724,Z724⟩,(R Z1858 u44 44),(R Z2809 u23 23),Z3825⟩,⟨⟨Z1006,Z6761,Z1006,Z1006⟩,Z2068,Z2987,(R (R Z4856 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4944,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),(R Z6972 u92 92),(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29)⟩,Z2098,Z3067⟩,⟨⟨(R Z270 u22 22),Z5280,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1323,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1323,Z1323⟩,Z2435,Z3434⟩,⟨⟨(R u14 Z470 14),(R (R Z5569 u23 23) u87 87),(R u14 Z470 14),(R u14 Z470 14)⟩,Z1604,Z2671,Z3672⟩,⟨⟨(R Z825 u78 78),(R (R Z5736 u29 29) u93 93),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1962,Z2850,Z3882⟩⟩,⟨⟨⟨Z87,Z4986,Z87,Z87⟩,⟨(R u86 Z1136 86),(R Z7134 u92 92),(R u86 Z1136 86),(R u86 Z1136 86)⟩,(R u43 Z2224 43),Z3158⟩,⟨⟨(R Z347 u87 87),(R (R Z5372 u29 29) u93 93),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1360,(R Z7532 u30 30),Z1360,Z1360⟩,(R u113 Z2511 113),Z3491⟩,⟨⟨(R u43 Z519 43),Z5591,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1653,(R u113 Z2708 113),Z3719⟩,⟨⟨Z936,Z5756,Z936,Z936⟩,Z2017,Z2879,Z4795⟩⟩,⟨⟨⟨Z160,Z5017,Z160,Z160⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z7237 u64 64) u128 128),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,(R u45 Z2306 45),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z378 u16 16),(R (R Z5518 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1418,(R (R Z7737 u30 30) u92 92),Z1418,Z1418⟩,(R u113 Z2551 113),Z3547⟩,⟨⟨Z618,Z5639,Z618,Z618⟩,(R Z1780 u97 97),(R u86 Z2769 86),Z3793⟩,⟨⟨Z994,(R (R (R Z6597 u30 30) u64 64) u128 128),Z994,Z994⟩,Z2055,Z2958,Z4830⟩⟩,⟨⟨⟨Z191,(R (R Z5232 u23 23) u87 87),Z191,Z191⟩,⟨(R (R Z1276 u17 17) u29 29),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,(R u45 Z2332 45),Z3352⟩,⟨⟨Z396,(R (R (R (R Z5540 u23 23) u29 29) u87 87) u93 93),Z396,Z396⟩,⟨Z1435,(R (R Z7802 u64 64) u128 128),Z1435,Z1435⟩,(R u113 Z2614 113),Z3614⟩,⟨⟨(R Z749 u16 16),(R (R Z5713 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1875,Z2818,Z3858⟩,⟨⟨Z1016,(R Z6797 u30 30),Z1016,Z1016⟩,Z2078,Z2991,Z4860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21122 ok21122)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s20909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009268907638868) (lf 57349) (lf 57349)) (node (lf 34638441930791) (lf 950356288330924052) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608356753915930) (lf 140750239547452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140753999085758)) (node (node (lf 1243039678253408260) (lf 102266795671606) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 68723839311931) (lf 140753327775852) (lf 68723839311931) (lf 68723839311931)) (lf 7047274567) (lf 3162419)) (node (node (lf 10773348921001831055364) (lf 8855256894083166552088) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893165191) (lf 101166478721066) (lf 13893165191) (lf 13893165191)) (lf 16175194319) (lf 3342697)) (node (node (lf 33538393350181) (lf 1080966172666970156) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728707) (lf 792723698397610020) (lf 1728707) (lf 1728707)) (lf 7986798647) (lf 15033983072))) (node (node (node (lf 2617368583) (lf 113259898847256) (lf 2617368583) (lf 2617368583)) (node (lf 35737953558553) (lf 1062965521542905892) (lf 35737953558553) (lf 35737953558553)) (lf 12986944728738600517712) (lf 141303956250849)) (node (node (lf 12282175639) (lf 138550948364346) (lf 12282175639) (lf 12282175639)) (node (lf 12953575611) (lf 8560027915313891016712) (lf 12953575611) (lf 12953575611)) (lf 108807751456828358694338600) (lf 3350935)) (node (node (lf 8486322021408760414342) (lf 9150341752166807830558) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443769540) (lf 127555160834096) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13577312605488242360368) (lf 3408249)) (node (node (lf 61026049810447) (lf 1008908577555300398) (lf 61026049810447) (lf 61026049810447)) (node (lf 729111) (lf 7010555472807673069606) (lf 729111) (lf 729111)) (lf 141303956300021) (lf 1116999920173121560))) (node (node (node (lf 92919001325703) (lf 136350046027806) (lf 92919001325703) (lf 92919001325703)) (node (lf 106115288719513) (lf 1098994319367241776) (lf 106115288719513) (lf 106115288719513)) (lf 1876131) (lf 3211529)) (node (node (lf 972878684850667656) (lf 136353267253326) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691389105) (lf 17181032462) (lf 106115691389105) (lf 106115691389105)) (lf 9150666052578913616040) (lf 3359055)) (node (node (lf 57727649128457) (lf 7822320294045380313118) (lf 57727649128457) (lf 57727649128457)) (node (lf 1941701) (lf 13959299132) (lf 1941701) (lf 1941701)) (lf 7852679219) (lf 10939990040)) (node (node (lf 16107577512) (lf 9298113876334496874550) (lf 16107577512) (lf 16107577512)) (node (lf 1108004269683425430) (lf 1044928579018129450) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16980598971) (lf 107214866432044))) (node (node (node (lf 113810124955783) (lf 12885426220) (lf 113810124955783) (lf 113810124955783)) (node (lf 33539064487963) (lf 127557509644348) (lf 33539064487963) (lf 33539064487963)) (lf 7047258149) (lf 3473695)) (node (node (lf 10551960982613777367054) (lf 7379454317788934766616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 93469494558756) (lf 1613893) (lf 1613893)) (lf 68727060930667) (lf 3391835)) (node (node (lf 8560118009301034107016) (lf 9298059825442386935848) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 53331750412361) (lf 130857453863016) (lf 53331750412361) (lf 53331750412361)) (lf 16443662549) (lf 12483584058)) (node (node (lf 16443187379) (lf 9298113878533520130106) (lf 16443187379) (lf 16443187379)) (node (lf 15101272265) (lf 1062946276330930224) (lf 15101272265) (lf 15101272265)) (lf 1153060609606975724) (lf 954870335600754742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135030264486920288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 14161362986) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 140753461166140) (lf 2056395) (lf 2056395)) (lf 17249050849)) (node (node (lf 1253525) (lf 116560447045686) (lf 1253525) (lf 1253525)) (node (lf 1564735) (lf 81372987424776) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 3309875)) (node (node (lf 88858040197222780681601030) (lf 7822257240352062128152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 114360618450986) (lf 57729796874311) (lf 57729796874311)) (lf 1974385) (lf 3285391)) (node (node (lf 26941189349415) (lf 1117005965339246636) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 8707655926492527198244) (lf 64327135043605) (lf 64327135043605)) (lf 2023667) (lf 16643981379))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136281) (lf 1044951123167608870) (lf 66524279136281) (lf 66524279136281)) (lf 140752589619408) (lf 9482761497348356702400)) (node (node (lf 12282224791) (lf 123158187999296) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 765686707470549000) (lf 105015911309471) (lf 105015911309471)) (lf 132506789404873) (lf 3473729)) (node (node (lf 22542605918217) (lf 900806791724892190) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 17181311024) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 141303419363561) (lf 3506553)) (node (node (lf 26941189365801) (lf 1008922871206674478) (lf 26941189365801) (lf 26941189365801)) (node (lf 974871) (lf 140748628918310) (lf 974871) (lf 974871)) (lf 9445854497302812360920) (lf 107212987285534))) (node (node (node (lf 92369178402950) (lf 100066832859176) (lf 92369178402950) (lf 92369178402950)) (node (lf 12953526425) (lf 1044951123972915250) (lf 12953526425) (lf 12953526425)) (lf 1892515) (lf 3293455)) (node (node (lf 2080595979) (lf 136353669906516) (lf 2080595979) (lf 2080595979)) (node (lf 106115624272048) (lf 792711603769704462) (lf 106115624272048) (lf 106115624272048)) (lf 109412288176133265261412394) (lf 3490127)) (node (node (lf 128104447402149) (lf 9150666011339979096094) (lf 128104447402149) (lf 128104447402149)) (node (lf 100948774286038799349235726) (lf 16375513148) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007157) (lf 10603749406)) (node (node (lf 1466419) (lf 8265006138411358617658) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 8707718980185845383210) (lf 8120901717) (lf 8120901717)) (lf 16846315707) (lf 136352529055788))) (node (node (node (lf 113260302033030) (lf 15033172012) (lf 113260302033030) (lf 113260302033030)) (node (lf 94905178124558541550600218) (lf 17181597756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6778560549) (lf 3162407)) (node (node (lf 104464276209814) (lf 900803493190008856) (lf 104464276209814) (lf 104464276209814)) (node (lf 11953940565910645915652) (lf 127554355527716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175177963) (lf 3440993)) (node (node (lf 90068884532267569981440010) (lf 9298239969427482083368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448521) (lf 17181868148) (lf 14027448521) (lf 14027448521)) (lf 16712114405) (lf 12886237248)) (node (node (lf 12416491669) (lf 8265096218100487585864) (lf 12416491669) (lf 12416491669)) (node (lf 14564270233) (lf 8560145030894435418160) (lf 14564270233) (lf 14564270233)) (lf 140754468897004) (lf 1080971125435793466)))) (node (node (node (node (lf 1597587) (lf 86871619387416) (lf 1597587) (lf 1597587)) (node (lf 7010591510958326464662) (lf 14161576004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1153055660595642472) (lf 6510321749) (lf 6510321749)) (lf 17249018049)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 9127297032) (lf 35738356211759) (lf 35738356211759)) (lf 9076870068535266164902) (lf 3178809)) (node (node (lf 88859811120685952352403462) (lf 7822320290746845429784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 134151828045866) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913489) (lf 3506545)) (node (node (lf 26941189316623) (lf 1135039055815114796) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470204565) (lf 1044925280483246116) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943) (lf 16913031292))) (node (node (node (lf 13355835527) (lf 10603577374) (lf 13355835527) (lf 13355835527)) (node (lf 66524279021593) (lf 950357389721616432) (lf 66524279021593) (lf 66524279021593)) (lf 140752589619408) (lf 3260675)) (node (node (lf 31337759285257) (lf 113263120072776) (lf 31337759285257) (lf 31337759285257)) (node (lf 864796144299327646) (lf 1044909887320457224) (lf 864796144299327646) (lf 864796144299327646)) (lf 136904835899561) (lf 3178821)) (node (node (lf 57728185999399) (lf 837756396002197534) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695947) (lf 12348522552) (lf 1695947) (lf 1695947)) (lf 141303419347177) (lf 3375485)) (node (node (lf 62126769446959) (lf 8264979114614571089974) (lf 62126769446959) (lf 62126769446959)) (node (lf 2023641) (lf 7674638261661448142890) (lf 2023641) (lf 2023641)) (lf 9445854497302006923448) (lf 900827138461597726))) (node (node (node (lf 109962438312073) (lf 116559507521576) (lf 109962438312073) (lf 109962438312073)) (node (lf 16711622809) (lf 950363987328352312) (lf 16711622809) (lf 16711622809)) (lf 1990851) (lf 3375385)) (node (node (lf 1532059) (lf 138553498501216) (lf 1532059) (lf 1532059)) (node (lf 140750441873584) (lf 93468420816916) (lf 140750441873584) (lf 140750441873584)) (lf 15906726059) (lf 3473749)) (node (node (lf 97318121808009) (lf 9297978760649094119464) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967695) (lf 129755123646526) (lf 131405666967695) (lf 131405666967695)) (lf 13724936103172250681444) (lf 1335340)) (node (node (lf 12550856883) (lf 7822320309438543102010) (lf 12550856883) (lf 12550856883)) (node (lf 6510288921) (lf 8560090987698906873904) (lf 6510288921) (lf 6510288921)) (lf 68727329366077) (lf 116561319460910))) (node (node (node (lf 12013756563) (lf 12214255662) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 1062965523690389572) (lf 105015911211163) (lf 105015911211163)) (lf 15638241445) (lf 3309863)) (node (node (lf 303139) (lf 900803493190025240) (lf 303139) (lf 303139)) (node (lf 1026937276696404162) (lf 93469628776486) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16980517101) (lf 3539297)) (node (node (lf 128655344099490) (lf 837769590141796396) (lf 128655344099490) (lf 128655344099490)) (node (lf 132506252353743) (lf 8560036937906308562980) (lf 132506252353743) (lf 132506252353743)) (lf 16980549845) (lf 13422362691)) (node (node (lf 101167016476820) (lf 9298276022413756923988) (lf 101167016476820) (lf 101167016476820)) (node (lf 761931) (lf 1153055656837546032) (lf 761931) (lf 761931)) (lf 17249001711) (lf 954873085252239432)))) (node (node (node (node (lf 4630683653) (lf 100065759117336) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651826838) (lf 15973638254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778319) (lf 141304224751857)) (node (node (lf 3691241495) (lf 116560715481146) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 130851011411976) (lf 34638576148511) (lf 34638576148511)) (lf 62129453998121) (lf 3440955)) (node (node (lf 127005875298439) (lf 8855392002071987912728) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 11811651632) (lf 128106595147973) (lf 128106595147973)) (lf 62129722499121) (lf 3277173)) (node (node (lf 34637770743847) (lf 1135007169977434158) (lf 34637770743847) (lf 34637770743847)) (node (lf 9002984002601856041108) (lf 1153051257985663012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13872496543863466164280) (lf 900809545872900120))) (node (node (node (lf 1122313) (lf 109961766567966) (lf 1122313) (lf 1122313)) (node (lf 12953526455) (lf 950367285326413872) (lf 12953526455) (lf 12953526455)) (lf 1892581) (lf 3350935)) (node (node (lf 828746454143238280) (lf 136352864600136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702584) (lf 101164599672846) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 136904835670185) (lf 3342661)) (node (node (lf 57727649128485) (lf 7084369466302363254814) (lf 57727649128485) (lf 57727649128485)) (node (lf 1941707) (lf 130854232637496) (lf 1941707) (lf 1941707)) (lf 9445818464107210014928) (lf 3506557)) (node (node (lf 62126769446953) (lf 7822320307239519846454) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728663) (lf 1153018273038991402) (lf 1728663) (lf 1728663)) (lf 8389615723) (lf 1116999920575774750))) (node (node (node (lf 43432789794827) (lf 138549740404776) (lf 43432789794827) (lf 43432789794827)) (node (lf 1531963) (lf 1071972722139840568) (lf 1531963) (lf 1531963)) (lf 1876069) (lf 3522841)) (node (node (lf 1302559) (lf 711652306961285144) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 17181081620) (lf 614467) (lf 614467)) (lf 16846250155) (lf 3424599)) (node (node (lf 8560118009301034123428) (lf 9297996775047603634216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 936862535504150670) (lf 17181474884) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104933028083) (lf 12215148598)) (node (node (lf 16308920467) (lf 9298059835337991585850) (lf 16308920467) (lf 16308920467)) (node (lf 15101272277) (lf 855780690384879664) (lf 15101272277) (lf 15101272277)) (lf 14020088513050138345532) (lf 837769597188259894))) (node (node (node (lf 46730922074117) (lf 14227767342) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126004372998078618) (lf 1062977069569114216) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443547845) (lf 3326251)) (node (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 130853024677926) (lf 13893181639) (lf 13893181639)) (lf 62129856929839) (lf 3178857)) (node (node (lf 59926672416811) (lf 900822184887795756) (lf 59926672416811) (lf 59926672416811)) (node (lf 132506252353737) (lf 8560054952304818077732) (lf 132506252353737) (lf 132506252353737)) (lf 8121147507) (lf 14228414548)) (node (node (lf 134152767963284) (lf 950360685572194312) (lf 134152767963284) (lf 134152767963284)) (node (lf 679963) (lf 1153049060304551992) (lf 679963) (lf 679963)) (lf 16577847487) (lf 1135017068199903304))))) (node (node (node (node (node (lf 155653) (lf 1135023667417153620) (lf 155653) (lf 155653)) (node (lf 65425170178103) (lf 116008409333780) (lf 65425170178103) (lf 65425170178103)) (node (lf 1728715) (lf 140751447654460) (lf 1728715) (lf 1728715)) (lf 137455464202430)) (node (node (lf 10268876947) (lf 105565330604086) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860077) (lf 1099009165123027054) (lf 68723570860077) (lf 68723570860077)) (lf 7047274535) (lf 3195187)) (node (node (lf 10773348923200854310916) (lf 9150404799263056248856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777927) (lf 11408998442) (lf 15503777927) (lf 15503777927)) (lf 16040943823) (lf 3359083)) (node (node (lf 59926672416805) (lf 1116994970222805036) (lf 59926672416805) (lf 59926672416805)) (node (lf 1990867) (lf 7010555471708161441828) (lf 1990867) (lf 1990867)) (lf 2040055) (lf 16107044931))) (node (node (node (lf 4764852231) (lf 116558433779736) (lf 4764852231) (lf 4764852231)) (node (lf 66524816023607) (lf 950356289538883622) (lf 66524816023607) (lf 66524816023607)) (lf 1585320401457348696) (lf 141303956250817)) (node (node (lf 10671546515) (lf 109964048269376) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 6494001586253917896712) (lf 106115691372703) (lf 106115691372703)) (lf 108807751488355205487591464) (lf 3375425)) (node (node (lf 1035927981061849222) (lf 86864505962526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7969930299079227113608) (lf 129754184122416) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192107241) (lf 3424633)) (node (node (lf 61026049777679) (lf 1135009369000722478) (lf 61026049777679) (lf 61026049777679)) (node (lf 679959) (lf 8560081975002093977638) (lf 679959) (lf 679959)) (lf 141303956283625) (lf 1135014318682636312))) (node (node (node (lf 110511187370119) (lf 138549069316126) (lf 110511187370119) (lf 110511187370119)) (node (lf 136902151184567) (lf 140751649767472) (lf 136902151184567) (lf 136902151184567)) (lf 1925351) (lf 3293449)) (node (node (lf 972878684850651272) (lf 138552290541646) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 141300197744825) (lf 747675607495917582) (lf 141300197744825) (lf 141300197744825)) (lf 7315742795) (lf 3408207)) (node (node (lf 57728185999369) (lf 8855337962174994251806) (lf 57728185999369) (lf 57728185999369)) (node (lf 129756332376260) (lf 15570108476) (lf 129756332376260) (lf 129756332376260)) (lf 16846332147) (lf 10201096216)) (node (node (lf 16107700401) (lf 9298239977124063477814) (lf 16107700401) (lf 16107700401)) (node (lf 1777753) (lf 1062942977796046890) (lf 1777753) (lf 1777753)) (lf 2056435) (lf 109964249595948))) (node (node (node (lf 10604372102) (lf 13422362668) (lf 10604372102) (lf 10604372102)) (node (lf 67624059232307) (lf 129756532932668) (lf 67624059232307) (lf 67624059232307)) (lf 7852630117) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 9150341748868272947224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042054213) (lf 96768029491236) (lf 55531042054213) (lf 55531042054213)) (lf 68727060930605) (lf 3318163)) (node (node (lf 1400875) (lf 8855392010868080934952) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 17181769832) (lf 62127843434569) (lf 62127843434569)) (lf 139104933028069) (lf 12482797626)) (node (node (lf 12013838485) (lf 8855446063959214129210) (lf 12013838485) (lf 12013838485)) (node (lf 16711950553) (lf 1071953475719888944) (lf 16711950553) (lf 16711950553)) (lf 140754468946164) (lf 1008913531129298998)))) (node (node (node (node (lf 1204359) (lf 1117024662070427760) (lf 1204359) (lf 1204359)) (node (lf 93696104703966975552176150) (lf 14161412144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 140753863868476) (lf 1663131) (lf 1663131)) (lf 17249050817)) (node (node (lf 14295441557) (lf 123157516910646) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244535) (lf 90169080578056) (lf 35738356244535) (lf 35738356244535)) (lf 16040911015) (lf 3359031)) (node (node (lf 88859811120685952419553314) (lf 8264979098121896673304) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259986953) (lf 127554758180906) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 3375473)) (node (node (lf 26941189349391) (lf 1008922871206674476) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632900) (lf 8781442902787499622436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880247) (lf 16644595832))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (node (lf 35737953443865) (lf 1062965521677123622) (lf 35737953443865) (lf 35737953443865)) (lf 15101264080) (lf 3195139)) (node (node (lf 12282159239) (lf 131954281152576) (lf 12282159239) (lf 12282159239)) (node (lf 12819325111) (lf 792708305234821128) (lf 12819325111) (lf 12819325111)) (lf 132506789404841) (lf 3506497)) (node (node (lf 57727112241189) (lf 1080950779504066590) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 11945869362) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 141303419363537) (lf 3539321)) (node (node (lf 35737416622125) (lf 1135023662652096558) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038938879508502) (lf 1153025969352065062) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9445854497302812360888) (lf 819744752982736926))) (node (node (node (lf 109961364447366) (lf 102265856147496) (lf 109961364447366) (lf 109961364447366)) (node (lf 16711688377) (lf 1062965522482430002) (lf 16711688377) (lf 16711688377)) (lf 1990891) (lf 3178773)) (node (node (lf 3959676955) (lf 138552693194836) (lf 3959676955) (lf 3959676955)) (node (lf 1153027620231119024) (lf 1153018271159943182) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040960235) (lf 3375445)) (node (node (lf 97318121824393) (lf 1008898681950552104) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929465358) (lf 2097212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727597867123) (lf 13087522846)) (node (node (lf 11289920815357227327522) (lf 9150449853951027707962) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5973385241) (lf 1153051258388316202) (lf 5973385241) (lf 5973385241)) (lf 16846250171) (lf 138551552344108))) (node (node (node (lf 3422724115) (lf 16107044908) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124557991190806554) (lf 1062965523287736382) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15906709733) (lf 3211559)) (node (node (lf 104464276209806) (lf 1116976278525018136) (lf 104464276209806) (lf 104464276209806)) (node (lf 14295834821) (lf 129753378816036) (lf 14295834821) (lf 14295834821)) (lf 16980484331) (lf 3473761)) (node (node (lf 12483649698) (lf 100059182383148) (lf 12483649698) (lf 12483649698)) (node (lf 15101206735) (lf 6272640672762163413028) (lf 15101206735) (lf 15101206735)) (lf 16712114389) (lf 12885450816)) (node (node (lf 16443187365) (lf 9150539933640156676168) (lf 16443187365) (lf 16443187365)) (node (lf 16711884953) (lf 8707718983484380266544) (lf 16711884953) (lf 16711884953)) (lf 17249034487) (lf 1116999922454822970)))) (node (node (node (node (lf 106663500726406) (lf 92369177608216) (lf 106663500726406) (lf 106663500726406)) (node (lf 9076653869361651925158) (lf 14161674320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389402717) (lf 17248952545)) (node (node (lf 2080579607) (lf 105565599039546) (lf 2080579607) (lf 2080579607)) (node (lf 35738356211743) (lf 114358336749576) (lf 35738356211743) (lf 35738356211743)) (lf 1908841) (lf 3277113)) (node (node (lf 100616656707719) (lf 9150485864056349065240) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 17181261866) (lf 57729796874249) (lf 57729796874249)) (lf 62129856913457) (lf 3178869)) (node (node (lf 61026184060967) (lf 837769590141796398) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098997070630109380) (lf 1062939679261163556) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2039929) (lf 878288798956634136))) (node (node (node (lf 11208417415) (lf 100066161770526) (lf 11208417415) (lf 11208417415)) (node (lf 11511056563710617518104) (lf 950360688256548912) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 843877) (lf 3285391)) (node (node (lf 10330573011789929414664) (lf 116561655005256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 140746615652360) (lf 1581121) (lf 1581121)) (lf 136905372803273) (lf 3195205)) (node (node (lf 57727112241161) (lf 864777994169073694) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925323) (lf 104465953177656) (lf 1925323) (lf 1925323)) (lf 141303419347121) (lf 3391869)) (node (node (lf 35737416605737) (lf 9297996782744185028662) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777815) (lf 8560081977201117233194) (lf 1777815) (lf 1777815)) (lf 9445854496202495295672) (lf 954870333990141982))) (node (node (node (lf 2885804043) (lf 123156577386536) (lf 2885804043) (lf 2885804043)) (node (lf 106115288604825) (lf 950367285863284792) (lf 106115288604825) (lf 106115288604825)) (lf 1990819) (lf 3408153)) (node (node (lf 12550660251) (lf 136355548954736) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 96766955749396) (lf 1597507) (lf 1597507)) (lf 16846282987) (lf 3490133)) (node (node (lf 128104984289445) (lf 7822257249148155150376) (lf 128104984289445) (lf 128104984289445)) (node (lf 113813078204559) (lf 134153170223166) (lf 113813078204559) (lf 113813078204559)) (lf 13724918087124272316500) (lf 1597484)) (node (node (lf 12282388627) (lf 8265042167208377647162) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 828759092486406192) (lf 8120901705) (lf 8120901705)) (lf 14020088513050675347548) (lf 123158389325870))) (node (node (node (lf 7748434236364146507923) (lf 12482723886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001528610987) (lf 1098994320709419076) (lf 138001528610987) (lf 138001528610987)) (lf 16443613413) (lf 3326247)) (node (node (lf 319523) (lf 954846689523777560) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 96768163708966) (lf 5302198343) (lf 5302198343)) (lf 16980484325) (lf 3162467)) (node (node (lf 128655344099490) (lf 954863182198259756) (lf 128655344099490) (lf 128655344099490)) (node (lf 15101206729) (lf 6494019616045590200356) (lf 15101206729) (lf 15101206729)) (lf 16443547861) (lf 13423370312)) (node (node (lf 134152768077988) (lf 14161084424) (lf 134152768077988) (lf 134152768077988)) (node (lf 1007709) (lf 1153049059901898802) (lf 1007709) (lf 1007709)) (lf 17249001663) (lf 1008916280780783688)))) (node (node (node (node (lf 1105927) (lf 102264782405656) (lf 1105927) (lf 1105927)) (node (lf 9076653868811560468630) (lf 950352990869733412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778271) (lf 141304224751841)) (node (node (lf 10268893331) (lf 123157785346106) (lf 10268893331) (lf 10268893331)) (node (lf 34638576082975) (lf 17180983304) (lf 34638576082975) (lf 34638576082975)) (lf 66527500509225) (lf 3506491)) (node (node (lf 819747502366670982) (lf 9298239960631389061144) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107668906181) (lf 104465416306736) (lf 128107668906181) (lf 128107668906181)) (lf 62129454063665) (lf 3309941)) (node (node (lf 25841409253391) (lf 864793387331960878) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098995421161226388) (lf 6494019617145101828134) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13872496543863466033208) (lf 900827138058944536))) (node (node (node (lf 40134926082057) (lf 116558836432926) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639145) (lf 950373882396278832) (lf 12416639145) (lf 12416639145)) (lf 1925349) (lf 3514795)) (node (node (lf 972861642219094152) (lf 138551887888456) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047702576) (lf 127552879132686) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9150666052579048063176) (lf 3375433)) (node (node (lf 57728185999397) (lf 9150404802561591132190) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906513093) (lf 17181376568) (lf 15906513093) (lf 15906513093)) (lf 9445818464107210014896) (lf 3539325)) (node (node (lf 11216124826914795126824) (lf 9150485880549023481910) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2023623) (lf 1153022671085568042) (lf 2023623) (lf 2023623)) (lf 8389615675) (lf 1135014319085289502))) (node (node (node (lf 43432789794823) (lf 376876) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638710399027) (lf 116011630624828) (lf 34638710399027) (lf 34638710399027)) (lf 7315726437) (lf 3359007)) (node (node (lf 10551960965571011592206) (lf 7379409281792660979736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 765693304540315668) (lf 1614019) (lf 1614019)) (lf 15772246187) (lf 3490135)) (node (node (lf 8560081976655523119240) (lf 9150449844055423057960) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1071971074416656526) (lf 127557308317776) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16712114419) (lf 12214362166)) (node (node (lf 8929061901273685835922) (lf 8265069188806141919290) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368585) (lf 882802288551755824) (lf 14564368585) (lf 14564368585)) (lf 14020088509751603462204) (lf 878304194132918326))) (node (node (node (lf 1243006692703223812) (lf 16107044910) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126004372998013082) (lf 1099005866588143720) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16443547813) (lf 3359023)) (node (node (lf 1368227) (lf 7379517368183718068248) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 17181229094) (lf 15503794375) (lf 15503794375)) (lf 62129856700463) (lf 3211625)) (node (node (lf 33538124898341) (lf 927843783054671916) (lf 33538124898341) (lf 33538124898341)) (node (lf 696403) (lf 8707628904894762926116) (lf 696403) (lf 696403)) (lf 8121147495) (lf 14228676692)) (node (node (lf 1499191) (lf 116007604027400) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 1044939574134423612) (lf 1007691) (lf 1007691)) (lf 140754267586798) (lf 1135017070347386952))))) (node (node (node (node (node (lf 90119) (lf 1080987068958376032) (lf 90119) (lf 90119)) (node (lf 93694038668630720082395158) (lf 1062965520469164052) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 140753058463804) (lf 2056403) (lf 2056403)) (lf 17249050873)) (node (node (lf 1220755) (lf 109963377180726) (lf 1220755) (lf 1220755)) (node (lf 68723839311917) (lf 140753864646772) (lf 68723839311917) (lf 68723839311917)) (lf 6912794663) (lf 3227955)) (node (node (lf 125355601207458) (lf 9297978751853001097240) (lf 125355601207458) (lf 125355601207458)) (node (lf 1646665) (lf 104465013653546) (lf 1646665) (lf 1646665)) (lf 16040911055) (lf 3244397)) (node (node (lf 59927477755949) (lf 1135009369000722476) (lf 59927477755949) (lf 59927477755949)) (node (lf 1728659) (lf 7674638258362913259556) (lf 1728659) (lf 1728659)) (lf 16712130791) (lf 16107724912))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (node (lf 31339772715033) (lf 116009617293350) (lf 31339772715033) (lf 31339772715033)) (lf 1585320401457348688) (lf 141303956119745)) (node (node (lf 12282159251) (lf 113262583201856) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 747672308961034248) (lf 12953575607) (lf 12953575607)) (lf 108807751488355205353373736) (lf 3408193)) (node (node (lf 1384489) (lf 819741997224263710) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 130853695766576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141303419363565) (lf 3449251)) (node (node (lf 91277957943850287122169870) (lf 1008911876090232878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 974919) (lf 8781478932684030279718) (lf 974919) (lf 974919)) (lf 141303956283609) (lf 89620801224734))) (node (node (node (lf 110512261111943) (lf 11274649640) (lf 110512261111943) (lf 110512261111943)) (node (lf 136901614297241) (lf 116010422599730) (lf 136901614297241) (lf 136901614297241)) (lf 1990887) (lf 3326217)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 765690006005432334) (lf 141300197744817) (lf 141300197744817)) (lf 7315742763) (lf 3440975)) (node (node (lf 97318121824421) (lf 9150485867354883948574) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028331806735) (lf 15838576700) (lf 61028331806735) (lf 61028331806735)) (lf 16443662515) (lf 13087473688)) (node (node (lf 131954281685160) (lf 9298276005921082507318) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510288981) (lf 1071950177185005610) (lf 6510288981) (lf 6510288981)) (lf 2056427) (lf 123158389325868))) (node (node (node (lf 13825597574) (lf 13825065004) (lf 13825597574) (lf 13825597574)) (node (lf 34638576115755) (lf 130856044576828) (lf 34638576115755) (lf 34638576115755)) (lf 7315693637) (lf 3522847)) (node (node (lf 105014032031887) (lf 819738698689380376) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940559313576148996) (lf 101166076067876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13429734148749317144620) (lf 3375457)) (node (node (lf 32438747504683) (lf 9150539916047970631720) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 134156257230956) (lf 62128917192783) (lf 62128917192783)) (lf 139104933028053) (lf 13087752250)) (node (node (lf 16443138213) (lf 9298276008120105762874) (lf 16443138213) (lf 16443138213)) (node (lf 15101272217) (lf 1098975073886765104) (lf 15101272217) (lf 15101272217)) (lf 140754468946156) (lf 1135014320695902262)))) (node (node (node (node (lf 1335431) (lf 1135039060579942512) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407757334) (lf 1728572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056347) (lf 1153049061109858372) (lf 2056347) (lf 2056347)) (lf 17249018097)) (node (node (lf 14295441557) (lf 131953610063926) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244527) (lf 93467615510536) (lf 35738356244527) (lf 35738356244527)) (lf 16577781927) (lf 3424567)) (node (node (lf 88859811084653856798556166) (lf 9297996766251510611992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 129753781469226) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946257) (lf 3457393)) (node (node (lf 61026184060971) (lf 1135023662652096556) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762089264516544363790356) (lf 1153018272636338212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023655) (lf 16912769148))) (node (node (node (lf 10134610055) (lf 92369580261406) (lf 10134610055) (lf 10134610055)) (node (lf 66524816023593) (lf 1098994318696153126) (lf 66524816023593) (lf 66524816023593)) (lf 17181712600) (lf 3227907)) (node (node (lf 6715326495144419672198) (lf 136352327729216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325087) (lf 7010555456314998652936) (lf 12819325087) (lf 12819325087)) (lf 128108608430249) (lf 3522881)) (node (node (lf 26940786663433) (lf 1116979577059901470) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 104465550524466) (lf 1663051) (lf 1663051)) (lf 141303419363505) (lf 3187075)) (node (node (lf 62125695688749) (lf 7084387493895012302902) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777875) (lf 792726996932493354) (lf 1777875) (lf 1777875)) (lf 9445854497302812229816) (lf 878301993499017246))) (node (node (node (lf 109962438189190) (lf 105564391079976) (lf 109962438189190) (lf 109962438189190)) (node (lf 12416524441) (lf 1071972721737187378) (lf 12416524441) (lf 12416524441)) (lf 1925315) (lf 3277077)) (node (node (lf 1302683) (lf 131956428636256) (lf 1302683) (lf 1302683)) (node (lf 140750441922744) (lf 1062927584633257998) (lf 140750441922744) (lf 140750441922744)) (lf 16846266603) (lf 3391829)) (node (node (lf 128104447402121) (lf 7084369471799921393704) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 107764890763326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727597867109) (lf 11275624488)) (node (node (lf 11289920813158002606098) (lf 9298023806540972556346) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288969) (lf 1153055656434892842) (lf 6510288969) (lf 6510288969)) (lf 2072701) (lf 107214597963822))) (node (node (node (lf 10134659219) (lf 16643981356) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 140751649882174) (lf 105015911276715) (lf 105015911276715)) (lf 16443580645) (lf 3227943)) (node (node (lf 104464276177038) (lf 1134990677302935576) (lf 104464276177038) (lf 104464276177038)) (node (lf 125908377215173) (lf 134151425392676) (lf 125908377215173) (lf 125908377215173)) (lf 139104396091621) (lf 3490145)) (node (node (lf 128655344099490) (lf 102258474074156) (lf 128655344099490) (lf 128655344099490)) (node (lf 16174948559) (lf 6494001601647080685604) (lf 16174948559) (lf 16174948559)) (lf 139104664461525) (lf 13087801408)) (node (node (lf 16443187349) (lf 9298113886230101524552) (lf 16443187349) (lf 16443187349)) (node (lf 778333) (lf 1153049059767681072) (lf 778333) (lf 778333)) (lf 17249034479) (lf 1135014320964337722)))) (node (node (node (node (lf 1409359877) (lf 10200907800) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925142) (lf 15570985064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369941) (lf 17248952513)) (node (node (lf 3691192343) (lf 109963645616186) (lf 3691192343) (lf 3691192343)) (node (lf 35738356146207) (lf 127552476479496) (lf 35738356146207) (lf 35738356146207)) (lf 66528037642313) (lf 3359035)) (node (node (lf 127005875314855) (lf 9298059816646293913624) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 97868346441776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856716849) (lf 3195253)) (node (node (lf 34637904994319) (lf 864791188308672558) (lf 34637904994319) (lf 34637904994319)) (node (lf 972894631594852500) (lf 140748494700580) (lf 972894631594852500) (lf 972894631594852500)) (lf 66528306077753) (lf 107212584632344))) (node (node (node (lf 13356032135) (lf 102265185058846) (lf 13356032135) (lf 13356032135)) (node (lf 11511308769138242404392) (lf 116010288382000) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 942183) (lf 3293443)) (node (node (lf 10330573028832560988180) (lf 123158724870216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11806208975238779568176) (lf 91268994875406) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 136905372803241) (lf 3260741)) (node (node (lf 31339370061861) (lf 900806791724908574) (lf 31339370061861) (lf 31339370061861)) (node (lf 1712331) (lf 127555697705016) (lf 1712331) (lf 1712331)) (lf 141303419314353) (lf 3416479)) (node (node (lf 62125695672361) (lf 7822284278442500816950) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728711) (lf 8707655929791062081578) (lf 1728711) (lf 1728711)) (lf 2056315) (lf 1008913529518686238))) (node (node (node (lf 5033517067) (lf 131952670539816) (lf 5033517067) (lf 5033517067)) (node (lf 136902151184537) (lf 1044951124375568440) (lf 136902151184537) (lf 136902151184537)) (lf 1597603) (lf 3424537)) (node (node (lf 1269909) (lf 138554572243056) (lf 1269909) (lf 1269909)) (node (lf 565315) (lf 9932603412) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3539285)) (node (node (lf 128105521160357) (lf 8264979106917989695528) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717199) (lf 17181425726) (lf 131405532717199) (lf 131405532717199)) (lf 13724936101522781798484) (lf 548910)) (node (node (lf 16308953267) (lf 8855337977568157040698) (lf 16308953267) (lf 16308953267)) (node (lf 5973286937) (lf 8781478938181588418608) (lf 5973286937) (lf 5973286937)) (lf 14020088513050675347516) (lf 131954482479150))) (node (node (node (lf 1220629) (lf 12885426222) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 1062965524495695952) (lf 855786745484361882) (lf 855786745484361882)) (lf 15906676933) (lf 3244331)) (node (node (lf 352291) (lf 1134990677302951960) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 11140562982) (lf 6912860231) (lf 6912860231)) (lf 1135039063399416036) (lf 3260771)) (node (node (lf 26941055131685) (lf 1116992771199516716) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948553) (lf 765702100633337892) (lf 16174948553) (lf 16174948553)) (lf 9298276040563618513108) (lf 13825065027)) (node (node (lf 134152768077972) (lf 950350789967396872) (lf 134152768077972) (lf 134152768077972)) (node (lf 761883) (lf 855785088431390776) (lf 761883) (lf 761883)) (lf 17248936127) (lf 1080973874818842696)))) (node (node (node (node (lf 1006706695) (lf 105563317338136) (lf 1006706695) (lf 1006706695)) (node (lf 1515577) (lf 950356289404665892) (lf 1515577) (lf 1515577)) (lf 1843297) (lf 141304224751809)) (node (node (lf 10671562903) (lf 131953878499386) (lf 10671562903) (lf 10671562903)) (node (lf 34638307647519) (lf 6125057697579801018376) (lf 34638307647519) (lf 34638307647519)) (lf 108807751488355205487820872) (lf 3522875)) (node (node (lf 1035927981128999074) (lf 7379454321087469649950) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595131529) (lf 107763951239216) (lf 128106595131529) (lf 128106595131529)) (lf 13577312605488510992464) (lf 3252619)) (node (node (lf 61026049810471) (lf 900822184887795758) (lf 61026049810471) (lf 61026049810471)) (node (lf 729159) (lf 765703200144965670) (lf 729159) (lf 729159)) (lf 13872496543862660726840) (lf 954870333587488792))) (node (node (node (lf 9740205152082650513412) (lf 123155906297886) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416639129) (lf 1062965522348212272) (lf 12416639129) (lf 12416639129)) (lf 1990885) (lf 3547567)) (node (node (lf 972878684850667668) (lf 116562057658446) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441187619047669808) (lf 129751902421006) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 9150666052579048063144) (lf 3424585)) (node (node (lf 57727112224777) (lf 7084387480700872769566) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712325) (lf 12751192124) (lf 1712325) (lf 1712325)) (lf 8892402629997261095088) (lf 3383707)) (node (node (lf 132504104607913) (lf 9298059833138968330294) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630359) (lf 855777391849996330) (lf 1630359) (lf 1630359)) (lf 2072827) (lf 107214597963820))) (node (node (node (lf 43433863667727) (lf 12214255660) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638710399019) (lf 114354779979836) (lf 34638710399019) (lf 34638710399019)) (lf 7852597349) (lf 3408159)) (node (node (lf 10551960982613777399830) (lf 6715371531134182948888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 792714902304587796) (lf 1630403) (lf 1630403)) (lf 9224444023324234301610) (lf 3539287)) (node (node (lf 8560118005452542083208) (lf 7822320299542938452008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1071970524325265550) (lf 134154378182736) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139104664576213) (lf 13087719478)) (node (node (lf 12416606373) (lf 8855364999165921312826) (lf 12416606373) (lf 12416606373)) (node (lf 16711885013) (lf 936845484885508144) (lf 16711885013) (lf 16711885013)) (lf 141304224768237) (lf 900819991971561526))) (node (node (node (lf 10182981044251920580612) (lf 16643981358) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126002723126591642) (lf 1071986467847127148) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15369543845) (lf 3457327)) (node (node (lf 1400995) (lf 7822239225953552613400) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 96768432144426) (lf 13490512007) (lf 13490512007)) (lf 16175194347) (lf 3260777)) (node (node (lf 59926403964965) (lf 954865381221548076) (lf 59926403964965) (lf 59926403964965)) (node (lf 680003) (lf 8781415881189735350308) (lf 680003) (lf 680003)) (lf 8121147447) (lf 15033720928)) (node (node (lf 34638441930803) (lf 1062965519663857672) (lf 34638441930803) (lf 34638441930803)) (node (lf 614427) (lf 1062953972912341052) (lf 614427) (lf 614427)) (lf 140754267586750) (lf 1008922877850550356))))) (node (node (node (node (node (lf 155655) (lf 1117015865977405536) (lf 155655) (lf 155655)) (node (lf 93696104730989123407855654) (lf 14161313828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 140753326932028) (lf 1728667) (lf 1728667)) (lf 17249050865)) (node (node (lf 14295408787) (lf 113261912113206) (lf 14295408787) (lf 14295408787)) (node (lf 1423205656064114732) (lf 639585917903945736) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 16040927463) (lf 3277107)) (node (node (lf 30239724216359) (lf 7379535382582227583000) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 107763548586026) (lf 40136939708425) (lf 40136939708425)) (lf 1080995317913796814) (lf 3342701)) (node (node (lf 59927477723173) (lf 1117002666804314156) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 8560081973902582349860) (lf 1744981) (lf 1744981)) (lf 16712130743) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 131951596797976) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136297) (lf 950367284655325222) (lf 66524279136297) (lf 66524279136297)) (lf 1585320401457315920) (lf 141303419248833)) (node (node (lf 10671546503) (lf 116561118134336) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 8560036922513145774088) (lf 12953575583) (lf 12953575583)) (lf 136905372803303) (lf 3440961)) (node (node (lf 26940786663461) (lf 837756396002181150) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 134152230699056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192107185) (lf 3473785)) (node (node (lf 1450033) (lf 1117002666804314158) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 1044926379994873894) (lf 581655) (lf 581655)) (lf 141303956283577) (lf 107212987269150))) (node (node (node (lf 110512261243017) (lf 11274666024) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953526441) (lf 950367285460631602) (lf 12953526441) (lf 12953526441)) (lf 1892547) (lf 3244303)) (node (node (lf 2080595987) (lf 131955623329876) (lf 2080595987) (lf 2080595987)) (node (lf 141300197695665) (lf 1153014972625010702) (lf 141300197695665) (lf 141300197695665)) (lf 7449960491) (lf 3457359)) (node (node (lf 92919941079177) (lf 9298059819944828796958) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465414) (lf 15972810812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9224480056519836713138) (lf 10940039198)) (node (node (lf 131954281685160) (lf 7822284280641524072506) (lf 131954281685160) (lf 131954281685160)) (node (lf 5973385289) (lf 140748897353770) (lf 5973385289) (lf 5973385289)) (lf 2056379) (lf 136350381572140))) (node (node (node (lf 13825720463) (lf 14227767340) (lf 13825720463) (lf 13825720463)) (node (lf 94905178124558541550665754) (lf 134154579509308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852564549) (lf 3260709)) (node (node (lf 87421510402190) (lf 837753097467297816) (lf 87421510402190) (lf 87421510402190)) (node (lf 97926681115941660810297348) (lf 11006345252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104396091627) (lf 3408225)) (node (node (lf 90068884478223274941366282) (lf 9150666016837537234984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 17181802604) (lf 62128917192777) (lf 62128917192777)) (lf 16980582645) (lf 12885426211)) (node (node (lf 16443138197) (lf 8265096213702441074752) (lf 16443138197) (lf 16443138197)) (node (lf 16711885001) (lf 140749300006960) (lf 16711885001) (lf 16711885001)) (lf 139105000128748) (lf 900822190994817082)))) (node (node (node (node (lf 1597575) (lf 1135043458626453624) (lf 1597575) (lf 1597575)) (node (lf 105015642841255) (lf 14161526846) (lf 105015642841255) (lf 105015642841255)) (node (lf 137453047988378) (lf 1153051260938453072) (lf 137453047988378) (lf 137453047988378)) (lf 17249018081)) (node (node (lf 1745045) (lf 136351656640566) (lf 1745045) (lf 1745045)) (node (lf 35738356244511) (lf 96766150443016) (lf 35738356244511) (lf 35738356244511)) (lf 15503777959) (lf 3506487)) (node (node (lf 88859811120682653817520134) (lf 9150449835259330035736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 130853293113386) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946225) (lf 3482023)) (node (node (lf 34637904994343) (lf 1117024657037197356) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632852) (lf 936838887815741476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023607) (lf 16912449603))) (node (node (node (lf 11208351879) (lf 10603560990) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023577) (lf 1062965521945559082) (lf 66524816023577) (lf 66524816023577)) (lf 17181712592) (lf 3252619)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 8560081958509419560968) (lf 12819292319) (lf 12819292319)) (lf 136905372803301) (lf 3547567)) (node (node (lf 57727649128487) (lf 819741997224280094) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214667) (lf 17181327410) (lf 5302214667) (lf 5302214667)) (lf 132507191877809) (lf 3219847)) (node (node (lf 35737416622121) (lf 7379535399074901999670) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777863) (lf 7010555475006696325162) (lf 1777863) (lf 1777863)) (lf 9187586568371679461560) (lf 900809546275553310))) (node (node (node (lf 900812294652502150) (lf 109962437656616) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16711622825) (lf 116010825252920) (lf 16711622825) (lf 16711622825)) (lf 1925283) (lf 3293461)) (node (node (lf 1269907) (lf 136354475212896) (lf 1269907) (lf 1269907)) (node (lf 140750441922736) (lf 140747018305550) (lf 140750441922736) (lf 140750441922736)) (lf 15906726091) (lf 3424597)) (node (node (lf 101716705222821) (lf 9150404808059149271080) (lf 101716705222821) (lf 101716705222821)) (node (lf 100949364644899552838074382) (lf 127556100358206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727597867093) (lf 11274838056)) (node (node (lf 11289920815357025861650) (lf 7600959380553625829434) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120967257) (lf 801737494722134064) (lf 8120967257) (lf 8120967257)) (lf 68727732084845) (lf 109962102112302))) (node (node (node (lf 12013707411) (lf 16912449580) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1044951125180874820) (lf 105015911276699) (lf 105015911276699)) (lf 15638241477) (lf 3260711)) (node (node (lf 855771350710796430) (lf 837753097467314200) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369674949) (lf 17181212708) (lf 15369674949) (lf 15369674949)) (lf 16175177957) (lf 3514795)) (node (node (lf 15704875170) (lf 138546786975788) (lf 15704875170) (lf 15704875170)) (node (lf 123709085573321) (lf 747687702123823140) (lf 123709085573321) (lf 123709085573321)) (lf 16980549861) (lf 13423108168)) (node (node (lf 16443023509) (lf 9298276015816687157320) (lf 16443023509) (lf 16443023509)) (node (lf 761939) (lf 1153051258790969392) (lf 761939) (lf 761939)) (lf 17249034431) (lf 954873083104755784)))) (node (node (node (node (lf 4630585349) (lf 10200924184) (lf 4630585349) (lf 4630585349)) (node (lf 9076626847213796245654) (lf 15839420524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 794719) (lf 17248821441)) (node (node (lf 2080563219) (lf 113262180548666) (lf 2080563219) (lf 2080563219)) (node (lf 34638576148527) (lf 129751499767816) (lf 34638576148527) (lf 34638576148527)) (lf 66528037642281) (lf 3391803)) (node (node (lf 127004935774343) (lf 8265096191712208519192) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 101166881374256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129722695761) (lf 3228021)) (node (node (lf 61026184060943) (lf 900819985864507438) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098997070630109332) (lf 1153049058962374692) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13872496543863466164312) (lf 878301993096364056))) (node (node (node (lf 7305658333200028598407) (lf 105563719991326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11511308765289750265880) (lf 950363986791481392) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 106994141370981130044981282) (lf 3318163)) (node (node (lf 10330573028832560988168) (lf 131954818023496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806208975238779568176) (lf 96766553096206) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132506789159081) (lf 3293509)) (node (node (lf 26940786647049) (lf 6863008537417445982238) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663173) (lf 129754720993336) (lf 1663173) (lf 1663173)) (lf 141303419117745) (lf 3441021)) (node (node (lf 62126769446957) (lf 9150449851752004452406) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023635) (lf 8781442906086034505770) (lf 2023635) (lf 2023635)) (lf 8389615731) (lf 1080971123556745246))) (node (node (node (lf 1171471) (lf 136350717116456) (lf 1171471) (lf 1171471)) (node (lf 9150449853405433495704) (lf 1062965522885083192) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8929278100447367282850) (lf 3490073)) (node (node (lf 1261716) (lf 138555109113976) (lf 1261716) (lf 1261716)) (node (lf 581699) (lf 129752305074196) (lf 581699) (lf 581699)) (lf 16040943787) (lf 3359063)) (node (node (lf 128104447385737) (lf 9150422822457658785832) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071971074416656582) (lf 114362363281476) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13724936103172250566740) (lf 1597486)) (node (node (lf 16308986035) (lf 9150485882748046737466) (lf 16308986035) (lf 16308986035)) (node (lf 8120901657) (lf 1153022671488221232) (lf 8120901657) (lf 8120901657)) (lf 14020088513050675216444) (lf 136352529055790))) (node (node (node (lf 46730922074131) (lf 13422362670) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998078634) (lf 1071972723750453328) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15906676901) (lf 3309867)) (node (node (lf 417827) (lf 6863008534118911098904) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 129753513033766) (lf 5302181895) (lf 5302181895)) (lf 1957999) (lf 3309923)) (node (node (lf 33538393350187) (lf 1135007169977434156) (lf 33538393350187) (lf 33538393350187)) (node (lf 16175079633) (lf 7674611236765148987428) (lf 16175079633) (lf 16175079633)) (lf 2023543) (lf 13826023502)) (node (node (lf 134152365310100) (lf 950357387037261832) (lf 134152365310100) (lf 134152365310100)) (node (lf 680011) (lf 140749836877880) (lf 680011) (lf 680011)) (lf 16846282943) (lf 1117002671837872200)))) (node (node (node (node (lf 2617319431) (lf 109961363914776) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 116009483075620) (lf 35737953558569) (lf 35737953558569)) (lf 12986944728738600517712) (lf 141304224555201)) (node (node (lf 10268893319) (lf 136351925076026) (lf 10268893319) (lf 10268893319)) (node (lf 106115691405471) (lf 6493992579054663139336) (lf 106115691405471) (lf 106115691405471)) (lf 108807456308923179341512744) (lf 3244349)) (node (node (lf 1035920284480454790) (lf 8855193846986918133790) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035209) (lf 114361021104176) (lf 128107132035209) (lf 128107132035209)) (lf 13577312605488510795824) (lf 3375481)) (node (node (lf 34637770743823) (lf 927843783054671918) (lf 34637770743823) (lf 34637770743823)) (node (lf 974937) (lf 792724797909237798) (lf 974937) (lf 974937)) (lf 13872496542763149099064) (lf 1080971123154092056))) (node (node (node (lf 79791760605869319544422404) (lf 131951999451166) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16711622839) (lf 1071972721602969648) (lf 16711622839) (lf 16711622839)) (lf 1876163) (lf 3178761)) (node (node (lf 7969822186296669536392) (lf 131955220676686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187618913452080) (lf 130851414065166) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 9150666052579047833768) (lf 3457353)) (node (node (lf 57728186064937) (lf 7379535385880762466334) (lf 57728186064937) (lf 57728186064937)) (node (lf 1941713) (lf 13153894460) (lf 1941713) (lf 1941713)) (lf 9445818463007429755056) (lf 1335363)) (node (node (lf 12886352040) (lf 8265096208204882935862) (lf 12886352040) (lf 12886352040)) (node (lf 2023575) (lf 936842186350624810) (lf 2023575) (lf 2023575)) (lf 16980599027) (lf 102265520603180))) (node (node (node (lf 9961593105863866925062) (lf 12482723884) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33539064487979) (lf 116012436029500) (lf 33539064487979) (lf 33539064487979)) (lf 7047258181) (lf 3440927)) (node (node (lf 10551960982613777399822) (lf 7084306412609045069848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 1153049057888632852) (lf 1663171) (lf 1663171)) (lf 1941613) (lf 3359067)) (node (node (lf 8560118009301034123400) (lf 9150485872852442087464) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1712209) (lf 129757942218856) (lf 1712209) (lf 1712209)) (lf 16980549875) (lf 12482723875)) (node (node (lf 12416606357) (lf 8265096210403906191418) (lf 12416606357) (lf 12416606357)) (node (lf 14564368537) (lf 1044931877553012784) (lf 14564368537) (lf 14564368537)) (lf 141304224719085) (lf 900827140072210486))) (node (node (node (lf 1243039678052057092) (lf 16912449582) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738222026797) (lf 1099008065611399276) (lf 35738222026797) (lf 35738222026797)) (lf 7449944167) (lf 3178801)) (node (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 97867943788586) (lf 15503843527) (lf 15503843527)) (lf 16175194343) (lf 3309929)) (node (node (lf 59927477723179) (lf 1008908577555300396) (lf 59927477723179) (lf 59927477723179)) (node (lf 1745107) (lf 1153014974101405732) (lf 1745107) (lf 1745107)) (lf 7986896951) (lf 15033172035)) (node (node (lf 31339772796967) (lf 1098994316682887176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007643) (lf 1098982770468175932) (lf 1007643) (lf 1007643)) (lf 140754267521214) (lf 1080980471888609364))))))
set_option maxRecDepth 524288 in
private def p20909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33461bf8cd098cb0dfc6324d4b8de21ab415f470f835e216a386c70f0e19319e1d983bf0b590e4e0e88c6685db0bb41c94d058ade179a61fc6050b0617f25d0c37f0ae230fa5c1c58f1a0a3352556caad174204a45c1467d8e1e19f2635c41b18d5319e11e8c668e67166c109c2130e6535261478093057231a46404d4799061a92682c5c70556034c6824d459a42166a6a1c0a91a83034c0774317892a0c5a69fc331081d34f624a83149a77171c656c0d1195934e62e08cac9a6f185c11c82cc84271cd4390421184220efc1094d358b1e34c2699c08b01420f7c05e4d318c163432697c37b0a9e0e3a696c571072d34ae14082b89a5318242174c638556318a693c3e519ed349603a8d1099ef028411e8cf69a47037463482bc86a30d440334d21894a1c8263bc417079e104c63b4d1f86fe30fa68ec3e50c2e10b268dccdd0c2e0ecc21646978e6a1a5a345c73d0d153466390859a83db07b406b46d78e7a1b5c1d54ccd8b12163422b4c89852632246664d1786fe022c1ef83969a2b15242cd4d1387c210a2289c5130b39322632d82811911344606880d69937034464846ad8d5e1ab2376c6ed0502326a687c0cd19211b1e38786c69a1b16f42fe4d0b8ae2178a684c2490171341e12482d09a0b30e413d4d038c3e10b2680c2ad183d33fe304842c99fb0f4c67dc4950b390a8e06682a2883f0f341b3841e99f30e0c2074cc386fe330a67bc089017933d61bb842899e70efc14f8c1e99731a8c355873d0dde196c3768cb901b9322e64580930de20374332c6af0cc91a36392868c99e31ba4677c7250ca933b6043801298d731ac06e4c9b99360ae2675c7350e661762674c5c10bc5339e35186ab0e7a1bbc32d86ed01ba0fd42114ce587c610b2671c50106ad33861538cdf81d210342fe4cdd854e3052652cca50cb5336e1e884170196309406e4cd98b8a170c22b4cd78706170c2a346638cc6326c15d4cd58b8e0ab43014cd386fe0e5a668c2eb0725333e5928afd033a2bca666c0991901332e20984170d461b9439882bb084a14642ec4cc988d613d2663c37f0725331637786ec9987022c1cb4cc1847e16b2612cc25016932fe0498c80997b088415c4c75895e31d265dc221057932e61d08422996f156c2b48456996b06c415e4cab8c1a160c2ac85630b7a32aa659c3e30c1e10b2658c5bb0502175a657c611054e092c1664cad83a209e2655c5fb195313f427f8456994f0fac05e4ca58e7a1b92151c2a3015203a2651c3eb18e51b361e5837b0d9932863288c930169327e60b82b9193b1bb464dc6ef0d5532661f384b30b6118961f18624992f13c42f24c958b0e02a40e8823f0429324e03a80d69923022406b4c8f8116035a646c2a90152307a645c3d10845322639e86a30571020e0418012990f02a460a4c85985e175a641c7350e65320620d828f01960372312c625085931fe6178c168d9f1c9436746cd871e02d4329c6cd0e6a194a63ec5c70b06184415085fc8c370f8c30d4c7b813a02f263cc4870bf531de2eb8423185f30bc3994c758b06129c22b85c509fa17ea639c0a1017931c62ac856308ad31be37786628c37186c2164c6d8dda1bbc3944c6b857231a632d873d0d45319e050858f0429319617583948cd308bc1eb80b6891f00f4334872d0c7d1236247848d0781318e2e38c618b1e17f262fc44f088600a408f4c5d8e52195e377865682db13440b6426f84de03941584c5b8b7a178a62cc52d058a071262bc3e7097216ba35bc6e30d6d040e078810298ab0ce42074c5385f60ca2628c337081d313e24184a0989b0bf40094c4b85aa0e2417345b387b60f022d5c5ab076216ca624c4cb09e9311e39e871e8c5718ac004471788ee13d2382c7170e3a1c12342c7150e5e1bea174c2d508ce0e2417446818e5a1a0232cc0b70c7b18f432c46378aaa01fc31b871a8ceb1a1438e8674988b1ad438cc7090e311c1e017811e8c7318e4383466d8e5a19a2317c62f0cd9310e266867f899e103a2c8c6690e5a19fa08cc4570026046422b80130b22310605582188d230514343c0f9020a10ec0b7468389a205ba319c6330d0d19ae340872d0d21193e16d847d05e118de31b864e865719ac3978682800f03dc09881ff0656001c0e64c3f87b60e5a61ec0f908fa041261dc4db02e130e626b816e986f0f642154aa181ea00840cd810c92c71cf432d48f98756197c39286d891bb08b4111822f11b908c6113823111f1252600f8483021924864b489670a9e258a48fc2bd0e4f1c8c39286a68933126448e8945092e250a35fc72709831c3c35f44998932248424a891e8933126424d8948897f130421c84be8b9314dc0e24127825e049c550431b819a039a18cc31b06320f0226cc4d902dd13562e585c908ad0cae241810e864b0cac1d7832489a71354269840e986b0fa405f4c33819e004a060c3e9018130c637384a58e6a1b32251c4a50866128a617c7350dcd1b2607c80fb02b918ee31d86c8985b171c2ff4c2b86e610a2614c5c10bcd309e198834282e7135c0b94c258cb61cf43284277848a0fac06040c382d605bc06884d909b6103a05cc0c3076602e213ac277081a09d2611c46d0975308627584f308ad307e06980e8983b0f5c114859a98370a4c6094c19849a02fa60bc417078a10442114c15819a03a2609c09901b9) (ReplayFast.packedGroup 6 0x134438b4e079b620d2a702c5490dc23072701c029009134c662d860b0b7a179423980d1054230b413d8d31099603f41db8ccd1c030b7c2074dff88f615d239ac73518da305a6fec623193137ee20884209bf3329460b44b1896216aa121c2430b0e18446f882a50b6217f43008569090e33626fbccd90bf537d660b829901961b944b18d949be7103c13d84db89b605ba69cc0d11a71316e3058c5a9be318446ac46dd8dba1adc1724def896a16aa6f6c5050a06115a6f5c5bb080137a631887288d3b1a7439d4de78c1e35626f2c6650e55378e66284229bc3093405c4ddf813e01326eec5c70c050be617c83569bb7010404f80ba89db1b8435e83a489cf13b42734dd9877e02f26d1cda3071d375e01781229b9f32ac6e74dd58b2a2cda6e9cd6b01ad374624d8d649b9f13c430c85bd0bc137361f582510b59309e1b68c269b9718342c185b08b5b160c2d64dc98c0a16f46e3c5830bf5371636386ea9b7f02246df4dc39866035a6e0c299019636526c8c09f1b2136fe12880b89b7b00a40ac4d858c1236126ddcd45071d0de61bc83e10855194e329838e9b73163c15786029a2b34546694db7804a012a6dac2ad1b67171c2fe4db18d8e19826d7c3a90b3536b62c581d50a8d36ae0e88da984f209d42e5816e8d8b171c20741d388da308c2228574814b02940e940db8cbe1b1406d4c5d9b4a317460e4da789be147a6b7c5491add358e1148d629a5b0f6c6964da5812a08a405b462188e613d2218c3e30c4210c2381c0ab0e0530c6208854f182e30c41c54da3894a1b9c211463b8c761c426d0c08f0ae9367e0588a9a9b3b028c009473d8b1e1cf26cdc3d108491c561f384b90e2a0c9a0e9c1d300e5366615780e89a4334841c54d8786620d5a6a8c05705e60d2a68cc4fb06951b361e5854f082a0e3c36684a507523462673c57d07960dec2a78415183a1c7c39086d7094a0c1c1c54cb9819a035a63ac4110a9e1084618838e89a7134c283426384c61002632c5bd0bfd310631a86dc92931824631430b86161b5a329c65301651cf60898c40874b0e942cb472f87b63192392c6e10e4a1cbc170854907351cd62a78c1c8e6731b421243a5874a0c52397c4950b3d1cb64b186e508491c9635e86e1092a0c541d2859c8e4716f42fd471d9b0e17ea38ac3bb0b5d18ae00a8077007a18ac320470980560f02381c0a5002516b630685ac81b7106406d470188261cca37bc41719cd1bd620b8cb8818703f406146f38c1a31d2377c1b31aa11abe0d9870e846308b41184127825a049a213c1331291037e20d80de821303cc0844425882e109a0e6c0f70399072e07b81ca839f03dc0e7410d81e60432088c0f30221042e079810a82cf03d40b3416981ea05a2172c2d505c90b9e16a82e6869310641a4438f86f60e3a1c5c37b07150d3e20b842481c7106c07140e1883603821a6c419069d0d2e20c834c868f10641a3410188320d2a078c0f102011a76357869c8c631bbc318462d8e3a18b2315c72f0c551b8e39787148d671cbc35946d98e4a1b62370c7250e451b6e39a86da89931cf426444018e7a100234ac73d0d2919ee39e867a8d431a8438046b98d421ae2324c6e30c91190e37186428d271c24349464d8e12193236fc72d0dbd132638184c8886f1bd421b46df8de610da36ec6f7086d100636f84008db71b8420043ab8dba0eaa36cc6d9075518c636d83aa801318c4004462d8c5a00226cbc483021f03cc087441f882e107a6cac09901bb106c06e4421882e1082668c3db19a1364e066809d01d130762be8c1c9837106c60d4d6787d6359a651c24519450ba600c82e88e0f03ec38344d981fa13620b9c0fd02e50bc616d82f08a8f0e0c2a34073870a01ca082c0f90209048607d8120824703ec091416b81fa05aa08fc0fb023d047607d811c823703ec08d439b86fe0e6a1cac37f07290e661bf839882e303f40b8416f81fa05ba0edc0ff03b509de05082769aef0f846bb4d438552350a61fc5bd187d34d61528d3499af162466b416d81fa05b261dc0fd187530ae1f08c2a9b23004c041809b01750e5e1ee837f011e0e5a06dc0db07fa0d221cbc56b072d19661e88c170cb21bc266dc09319b5363e25985a89b1b159c6c5c5bd0c0a178a6c4c2af190d15b604a820c85db0dfc2b682ec98f3163463c4d878ada15746544d858b7a31826c1cd7f09ce17926c0c5fb0b7a35fc2f1855f195134b61bf808f1a59139e2738ccc9aff13b42b785e89afb0be41e04d7b8d2e19726bcc389148135de1b9842a8b5b16b42d8855b18e935d604e8d008847105c2114733879e1cca6b9c36b06851cce39985d69a6708f46994d718836024c06e465b892e196a6b7c07519a535b603a80bc988f0e8432d46c1988e1b026b5c40d0bcd1af639286bc9ad30f5405b46558caa1c9435382b89983161c2b38cc09acf161c12285b09acb089c6b1c57d0b39330e1ef8cc298c30abc630438d86f60e326b0c3e50859348e20d8d228cb7106c15e86a30d4e1cf4392865b0e4603741d4859c9abf196c39e871f0b39357607c81f29ab718146acc5830b59355e08281f28c6b0024371863487270aac1c94c8b8836322a661c571198530e607e8c389aab024c05a4c1388360a7460946d38dde1b4a6a9c73d0d8135460dc886a8d0703f43414d4f8d161a8a6a6ccef0d4d)) (q (ReplayFast.packedGroup 6 0x3b9210cc0a1043112360128062863f187c1684161863e12fa037c06f03e504766de804502c1046e08d811d006612322d9c0d5081d0bf617e85b29bcb30746f28dc09d8f185c1508ec70859257624b895c9ddf0a841644d2f879234ba084c66d02113bb606885c704f53b561d983b1042e2f6c76a4eeb85fa01141934ee981f207da56bcad7166d0b3e30b82ce9dcf10ec22585749dcb11ec0824ee38c2e0b3256bcad701622a5a770c6171c893b7e2c786009dbb17140b84edb88e611d41cd4deb883637aa4f4c3c907a627a276cc2fd065110de104820d039e121421b4ed7978e2ee40c08b7e9da305947684ed58226004a616c2a1185936f66de81609da70a6c7314ed18d2a09a26decdbd0095029606780a49d9f0a846d94d838a0216f46c185fa9d9b027466e4ecb811e32e2053c0a718293b261a083249d8f0ec46d94d0981123422120c58f054a028412080b9017a052e1f482c90432052c762c02900992f9615080d10b8e09ec044824917ca30e46ee4ec381f207c2760c5491a2d3afe0b282689c0b381462d4ebd9aaa3aee6788e349d7306c443f4eb784260e7a75ac2811a91311e065828f188e3aba759c1b9036e21126a7cd4f04113ac613f8d489d5f032c1478d229d2f0f6474b4d0d8c1234325dacb891b562ed2755c0891d55376616e8381078134861e48d209b230ecc6c84be5876237625edc0ff01f6085a56ecbdb17ca0e2456e4633804a01322ccc0cf01fe076c2288c32886f18cc21b439f8b320e7c2cf4ea38afa088c7514d219a42167a6f5c0cb1bd51eb60fc81f10a8a076a3d5c7ab0f5a004a756c09f008602ea755c0471bc13aa6044824d01793a9e0688ea5811e035a751cc931b753a862a48e2787b2023c66940a7814e01b400941bb825e06ea62ec3d718b933ce1568cf29b5705d47134c31878a30c26d2c2ab1b55358e1eb8d6288f30f5c6d2439188f20e42701c14b1c0538be1eb8e2e9a770aac69d4de787c6379a6ccc0a91b313a7e1ec83949d3b0f9468142ed87b60bb266bc1d719ad3a6e2c6858919b232a42ff45b386fe16ca200c36105e60d1a1d1c963083616ec64080cb0746100274cc2db1d2f023c1ca4e9587020b741f585830781187630e85670bd13a4e1e883cb0ff93a460448ca29ae70b6c16f8d729d1f0f646634dd38a9e3042103c2550b0618441034b7185b62a7a553c25507d637c23f9c08f0ae2374a3d0c151020904ae3d084950f3504a63f98804824f04ac094812716e204dc5534e8d881a035a745c247037a0b42138c271081d3a262e085e49d0f0e0416e8e7d8b1e39f2742c2df070203442e0840e9d070d7c709c2db05be384a54fc3df153d2e8e2de8b8785be0e04557c0cd081d04a60958aaf170e04a45d144b385b60b742594d5782a6355a740c1531cc939fe1f5838105ba161c73ec0a1078139ee05482189cf3159c1f582511ab539de1178d6e8bb718346e3439187220bc22eac5d507e6176a73ac86500ba216a63ac3cf18e9309614c8229184939ce1f983ff191539c6226816e9cdf078c06b4e6d81fe03f413e442781e6109a31bc06b002a150431b4e6b8dee0af2734c0fd02e211340094e6788760412732c4710209352e6a58c168913122408e4e63819635c2730c47102ae0412090c0290241397e262816684c7122c08e411f8052047a130c26104c507f62a08550839709940fe81ca9cbb007c087410b8cda042a72dc47f093d18be317810c9bf70f146fd4e598d4219ca2c8c48b0e0d081e1f585b0840b081c1d48204837700842418191037616440864e57807a1ae43224e5585e60d841a44e4787ba1594663431d863a11bc17845a988d611cc2d44bb3879a0d842104b91879a38f2551c24905992a7e0458394953b16f43058d0a825704ac09c812f02822a72095ca9f027a04ac5514a9f9c8e2a7a5bccb7917822e440ba8bde96f32ecc0bb818116f12ece5c3817b176513ce27985e480df07e403781da9ca7182c728c5bd0bc9393e30585bd0bca182c2de85ff1c9e149c72847f3900e12543f94e518382091c1664e4f8c160b3a726c4770209392e1b584289c3b38742ce4e498082004a723c13316d9375e2458dd69c8b0f642164e43820239061f884209a2b17fc300858d19b10fde1fb86d880c30184009415b81f603e40ad471d8bca1c742f14cfb8dc233bc68a4733879e0d9c3998cfa9c7f03cc07b820a9c7b104c210407f8c9a01fa6b7c3d7016934561eb8c1d1ade02d2612c57d07ae3704065865f184a1b8403a8d149c77064457c471d8b7a139c38e4e39999a1802718cc151c62029c0094e378b76175a71ac3d1084538ce58a8b1904be2bf26fcc3b3077a0c9a6cacdf91b29368e2088da29c63028c60a4cf38b8e33cc2fe493b812a24ea6cec0a71b3938be1e483d3122137a66f4859c9a8b153c6a24e2d80720c8a6a2cd45071538ae30b8b689c0f381c0714c25813230946ca4e298afa36ea5e1c175030606045e14e2782f605f45f04e25812630946b84e2388220e3a710c17b03022ee270fc0950169387663684209c370f5c3708cef0b3a0ea405a493b812624ea6ddc3c90a9e10546dd4e1986ee10ba70bc2930132385637b82b89b5303446d446398c721392613c4f1184d384e27883429c231ba460b4e0f8a9e166a259c3e709660c82706cc830cb9382e64185d69c13) (q (ReplayFast.packedGroup 6 0x167415e80e10a96031c0108483025e0644195c1cf065604322bdc57b074b32241d2457b811215ec11188808af716d41e78f370de21ab437486e10dca1a2c057857b050a25c42be82930132002479c8f3b041a167415e81c90a9204bc0fa824d12a516d61ef85b5043a088c05e87db0fb219a604d809f002516d61e7857b050a25c47608f3a8af70f3c79b86f10d5a1d7a1fdc2e307260b8c2bd822d014208f42c78bdb03f60e9404480b907f60a143e0866887f733dc1f480890b1e07ec1d283cf1e6e1bc435686e719061b946a9841300b20acc366854f1d1a175c2ea83fb10be138c47982bb051223bc2da48f3835621ca477c289052a180c4cf899c8d9b34cc44c457b814208f42c78bdb03f60e9469983cf1e6e1ba4370857b050a25f42a7839f01121f0411e805b01720fa44bc849b0cd3370c02088448af708f459842e38af6016433482e30d9a23fc0048ea7122d1b36049822f1d4e23bc2be8d1100ea1b346b78efd135123be7538919137d0b8e47783cf1e6e1b9c25284130cd215ec75382e311fa349469742e3879e3cdc37886ad0dca1a2c4b1800905c523be334822f079e3cdc3748cef1a4a3552334c57b00b223bc334890a91df23bc47983a511ed23ce1e78f370dca258c0048c1b1202031475248ef879e3cdc1178eb50de21ab43af8897850a217a3afcf2705721bbe14a89928da7024c2be82931ced15ee2bd8d3b0da60f5c1178f370de21ab475a885f1e2221ca369cd3b0cd308bc75a805911350bbe2b982ef0735167e2b085468af734ec0fd8059104a0f3c79b857b074b0f3c79b86f10d5a1b9c64186e50d2a258c20980cb051e0a041d2457b91de1bc435682950b3e15ec15d459f8356239a2bdc28511cd15e603a8e1a89870a045a542e391fa15f411182930132083407082bd032223ca02cc2e300b20f9405784c30012349c440854f082a32c478c87310e7208744b186d3190235b469744c380b2349c2bc8c89098622222bcc2e31132130e02c83e50856023419e8e9e874b16ec65883a3190209a406f82bb04ce17642a584c3012e014c0c581cd02f23cba171cc9b00b1074e1bb842a8013153c20a83c906f6106c2be8223052602647818d451b761c7c16a801912c61a2c36b8c1b01c238fc00440db8dde3acc42a405b847a31ca02ccf331aee30dc7178669121208bc75a8f0b1132153c20a80931aee01640e9889480b308bc366807700f2153c20a837b1d6a024c20d835f06d625cc24a83a50b3e1d7c3b1889705c61c8439486e105e6320c31880db0af615e402d8059188216e427085d292e735dc44a49098cd230dc4118d771c5e10542a788271aee206c65887310e6e207c4b186e1092a3c52480c8fd19122422334cc37120208bc6a68d3b1232024c11780d11e4a035c03a8d6f19de1a9c15f82bd050a0a4c4b941d3845e164c24a8d210b3e1ca432b8669061e074a6a6c22f118e246669286cc9203171c4808d3b1a9a10ac1d6891906623d1248ccd771c5e3cc4411891904462d0414288e49a9b35dc717882301a22464111833511ca103c1428a0c923303442a78919050a035c03a8dbb0afa239248ccf3d1031240648c8d3b01a23a8c4804b5d9a9a0afa0e9cb5d03a62d6a61bcc37067a3a5a331c02f00c5037633180dc9eb7205c0d888269eb30f3c79b4f57882a34ba7aac2eb153d3d4e09c82be9ea30f4c24a82f306f637a217ec2fd0e5d3d3e20a8cb09e9b08bc7124f4b832e037a644c223191135b60488d6c9e93327479b4f4786d610aa7a2c0d1081d3a3e1778e8e9e870f3c37b8f41812620aa17ec2fd19d93ce62be80991e713cfe79382b913821bdc68b809312093ce6104868f198a31bc79c4f3d85263c0c39382b89e2f0ae43538f170ded3cee781871f0e52258c6628f3998360fd4211499f89ee1404200899e8b6b164c31489e30bfa16d463b4f378826108a31dc29505262662290c5210c760d2a79ac2950362348a799c6131c313cc640f8363104136be1d08dae9e5f19d40b34f2d852a268a0ddc57d04460a4c04c820d0b3a0af40dd80e09e2f0e8478b4f2b844608bc4824f29851e34aa793c3cf0446385a792c1b110f1257624a895c9e4716f46c04f21841207246d44f1f8752247a78ec58f0556377278dc1b9092e08b462343a587a60e926a3c2b10bf91b466a382b68983017440b43a587161b4425284c10e420e9248fc91f0b353c66140828f1962351c15c4f178dc236ba78ac59707523202789c2e11d2d38367068dc09483299c520818514fd313616e8c4c9e1f07447874f11852a06ac15e4f0f847607d2786c0c304f93ae675c88d49e1708bc75a889c9e1332a430985fa9e0f163c2fd4f05896e14f2011c1751729002601180c701920024326807a9e0715f4111859a921723fc1118c8912153c0623584ba9cef08bc3708cef0d1a358c60e8e770cd20824106854100d63c024e4c28f1391360630385e509ce3602780c1cf0656109a77fc54f0bad33ae35283ff19d536062de86071b013bf6149865119de258c34586a701c208340c882bc93cf0c0c2484109821218fa4e4c293136126964f3828f13bd26864d28295051e26824d2c9c90536269217ec70305f93bee1178eb4897b10fc22384bc9df3110422484ba9def10fc22384ba9deb110422484bc9de7110422480fb01f212ec0ac4ef182a2) (ReplayFast.packedGroup 6 0x384106859d050e0084241862f0d3d06ee1e78f3b04460a4c79c854101321bdc15e83a50afa106c0dd8423182e10941fa83ef1836197c370868d0db21674106830908ba120409786848377088c14982bd0afa026437286e912c61a2c3708dc1183603840dd820d0b3a031c01081910366120c1954637982e18da4d5c5bb08263cdc4d4cc2f0bb1269614a88709347193435a49a188220e2a377c28f0ddd20861c2838303b518f62dd84e30c791c960238c34898313044104579879e125448683670dd215e4392499f8a920e6c1a0833d1806174460749998b8215c44c54991893e0b944c6c6b30df5262e068837f011e31441cd40a5810a0292282c08f07350da62a7859685f30cc41b482f889ab0cc428284d4930b19844b186c70dca39041a4497f81be19f60d2867d0cc125f62fd85fd09ee0a244b980df07ea0ff42108dc50201135622b84d519f125de2c782a50c0125ce33089630d8e1b94721496f86620db46714969847a022405c4497892e35924acc9c7053226d24aace9b0bf914860d6852092a73be4364495181a239b24a5c17d1605178663c8f011846178248dc27f123306dc15d49178dea0aea486c3670849242e13f8b18921318242f149059c4a35541fa8eba9203378c35548ff855634e247ec0990526038247bcc9d182d1bbe14986ee91eb06bc15e48f38476375a477c0d1141e37ca476c5bd0c0e325a44bc5710bcd1f6e14a8cb48d7f0c5435f8cfc8fb311d42398cc68a430bcc02e84fb0a411bf61b182f300ba1bf23e9c3d7045215f46f447cb853215ea221c44309e91f063e0836706c227723e0c9cf06ca275234ec0cb0b761a723afc739198a3d6234ec29b02ca0a0c27182690d3a1762227c44f09e91bf614d84fb1c0d1b4e1798d188c7b0a0c2ec45b58ac236b22bdc4131915144e2098ebc87f735ec13443ab8792383a1d4c281112d074e1e98dd0801315ec1fd83ab00121b4c1f281d30752144c11185b504fe25da2dac28f05761a8c4b18c8101223aa2289c24d051e096415980d905622cca1d4c57b00120ea4116822312a10ea60e9857b07f6032c1d58009188e18ec4a884970936270c1bc89bc83a70eac36983e50af600241d4822303a618f21d4c1a70da615ec1fd828f01960eac00485930b6a093459d8b330c2617d459c83a904fe09341f280891d56376c06b8ef30f9630ca1d4c2b918d61a9c1d083a901321b8428989c28b6b0eac36980091ac2184c2da46d38af60fec14780091e561d7c4b186a305721b3613f886e8af70eac693857a8ccb06ac43f457b8af608bc004882a8af70eac69383fb001215ec7a08eae8af70fec1d580090af608ec59d86130cca3ac40db891a8ccb25bc0d889908af73ccc2da43fb801215ec11183fb1e56326c4d9463d938606c44cc463b8526026469145b59d6625a40d989908af70fec2bd8c9b0da515ee36985b50012344403a882b01a2002404983d71aaa3284677863d12c61a2c353872b057a1f0443f43fb9a761b4a1d5c00911a20fec1d580090cca0a3c1e78009083615ec13f863b0afa02646e08f391e763abc32f89630a821b8434686e50b3a083460b84250846117409784830aaa146c1f787190db21bf4184849e8c7700244bb457b851e032c1e782b91e2e1bd42a484111e7d0eae1d580090c7615ec332c223112115ee1e780090af6171c3328f391e7607242a4808901a207d40fb827d049a1a1a332c9991d4e270460b86f10d5a3c444bb457b879e00244d980991e723cec04486f7039215240fa82bd049a15ec4ac43ab879e002420d8f2b0d9a0a3c3af865f12c61994370868d0d461b9415e82b9182e1094211827f07de25dc2be80991e723cec2ce820d0756150422e851b025e121418486858aaa1a1424f475f851e032c60d8e6312091b360048f2b0b6a1b34369875f12c61a8c3728f11182e3a9c4c6475f879e00243af80091e561b9437486f10d161b8435682bd0f833c440d881bb11211d7e21183f51ae2306c48246d380122282366c00911ea268c4cc8ea70da638444d545b5801218ea1fdc3fb011200242da822d047a02842c78bdb017221640208791014a004a2dac23d00122cec2da828f166617d459c828f019634cc004887f1196104460b86f50dca0af44b18f4a8b6b0e4c69989e1182e1bc435685b487f734ec00483fb0d9a08bc486827f11d91b361fd83cf00121b3413f800910dd1b3648680931e5a1bdc2dac9a31e2226122bdc1af13450fee00483fb045e20aa1fdc3cf00120fec004828f1e860ae21fdc90d01263cb470a42e3882a01662a78cb0801315ec1fd82e300b2326c00482231115002605785b50d9a10542a780091e3226c2366c9bf1912277a2dac9c90b6a032c1408f2918d61a9c68b86e10a9236ba2dac9b1153e345c175854913a625fc1e982851e7915ee171808905c608f4050858f17b60fec02c80b90af608b42da8041014a1e0400945b5847a02842c78bdb0d9a0acc1c989a10b6a153c20a895501960a042dd8cb10e623b4442246cd847a02e43e9894b014a39222dacd33118915ee17183931a660fec02c857b082a153c78c889a8af70acc4ef89a501960a042dd8f290d461a544d48ebf13150fee17183fb0af50e961d283cf1e6e1bc435686e90dc21b9434589630afa088c2da457b993615ea2dac29301323ce479d8c1b041a)))) (q (q (ReplayFast.packedGroup 6 0x1ab413b441f9966090a13bc88905160a046448d390576088c41188c90ef61de46e6827684872224462846d1046107c1218c89044615662b188c8848711b441184130ef61de435186a50d56258c6418cc51b8232c479b8f59107615241e183cd119202742c18d590b5a22cc4638c570486087c428446d88260f444808d38883f2314444821d19121aac6628f371eb20f44464825110450d2e0d8828d0575090e607841f116621e46be82f9052217d452840e381c6158c45340e387d61dec3bc80e304862222071cce1107631f444c8aa701c6232c1a5862511890d2e20985bb0a920d2c70685d686970a0c43340e399c220ec1038aa708da31f444c86110ef61de42c187231956156474e84f71bda231c43c88c5117a0d9402e834b01c5158e4bf88c507d61dec3bc80891b9a39e41288c7b118e232c41d84130ac622241c9889901960a3c14086f51e4a0aea2b1c25107d6022463d883b1cf2232c3bd87791b9a231c4bf88c50526326c44c8dc10b760a044b18cca84ef3c94463414d84ee328c12280a107d6160c2de86051ab6371c6b385590ac6079c2438457042e053462f497f8c1e35824aec3e5085523fe04e867d81120944653458980122322060cd771165010e04f80430181159e6038b9502fa2f1a279c77b0ef219f44648dcf10ce21e42b3889902ca16240b984f3114e06ac33e88c90c0a2e0a2b3c67d0ace232233ec4f3114e21e42c4867d11122abc4ae88ff107621e44538867035613dc44c817302ca032c4d98bd70a0225fc45e4bd790f2229c43381ab1707070c5dc49b38c0e17d40e18bae92bb21e44538aaf10ce06ac0668ce3055e070c4ae8c3918f226cc5d74aaf8ef20a3414a8899170620ea33ec4f30cfa16224d9c165113119f643c88a710ce06ac11182910b7a1dec3bc8d81038619f4068895d18f2030c2fa827d0bc607845eb495d946e17d4521467d90f2219c0d5889902e6059413f8bac89e721e42c484f70b7a1dec3bc860b1a4634c462d8d351c9e23b4279883b1132222414488c710ce05940d6855f1bda22f402e867d01c516263bd87790b1216f43058d6509d617922c4cd5f10f216f43bd8779114e162444c8aaf0c0a181c46488c7036226cc6dc883b0dee208c67b823d07d231bc43381c312ba12fc13f8bde9367357c4538589155e182430288c910f2181c46388c5111215f411183cf19421ccc35588b3198a0be44d98424955f16f439185ff076e163c55782b09abf16f43bd8779066635946c08d5e9acb16f430584f3199a1c8a6afc331117a21e446384fb0666229c2c48d5f113116262de8f1d0b1222242fd8cd50c12181441d88c5004223226afc171118e229c43c81b110ce070c0b28bb69aab1dec3bc8f2292ff01744bf4c1987720eb460c4ce789de115a36ec2d50db931162c18600960b0d041cd4ab588ce2ad255fc82310a200ec4594ab58712312c62285568cf30e246258c450aa519de3398b3d04b60994581467384b6097c58241a3820e2ad20cbc197164a38ec55f41978ce6065c0d18af28ce72adc0c98ab48c9301fc333407d80d601f20e6c5410399118602f86490ced03c623080f082cf07fc67340058ce619e4086800502cd35360548c97081a03ba69cc221191134be1108e1e9a57017404c80e09a470a9c7274d21804a019268cc0bd1bbe02e267dc0cb01b92ce61fa8b3899f3022c688413b879e387209ac1350275339e33686811cba10d40e64ce1813a18442c18ce081c7032c04c829901c5338e2de860718c12cd622d84830626145c24f4ae581a6171c66a8909987209ea388c3cf08491c2e1eb822f0b3504fe1ab835b0602018a09dcae315ca04fc57440eb819a03aa09ac13b027204d459a413b964204ec58b43f18b7a24221cec70b0e22354c662834f084a0fc41ce834699430a4465a4c978b1e180a647c5c70bf5322e18882e499130a2c6954c798b8237ca639cc8f017a027c6194c6f9922022405c804118651a1634281f4848302241204c4d81960a3c06f49738142161c1228bda869719844b986c7073a0d2a623c00d00c53106209863c8e5b1cb4731459981a2166261ac3c51c4526861e289a093d30f3c4f44c2187d23ab260dc22919f5194e04a8ce689db0f4c276458d8796194a043c2eb0e5e0f6c03a8087189a38b405945899d0a03442e08e6d076e16242c6840f18420ccc2f3856f1999303e1a78c1713650bee17d832092fb01744be4c0398d60ae459cc3ff1c161a9248cc28512312cce10f82bc8acf159c3028ce8941f183463149c180ba27024f8ccc51e6d27861e882211c2d27563288cef12c61ba44ea49df882610444f849dd998a31bc4eace3507ea35c24e7c3dd19a518be79b862e9393003c16e806306b1270e1e88f36808f011c4e14725849a1c924e1c3e91bf202fa4e0c29501c126fe14a88f4935b0a6c4d649bd8b8e034413d80c318720edc6ee48f5845a23d24dac22305260af24d9c36511791a7e13f869e93630e0470046f7812608bc757469f83560aea346c4130bb11a166ff81f08c5f305c4654481847a07c2211c8a306ce22aa1f7c4f106ea0d0a195c0ff1d850c264578cc3114d0a1e07f8ee883770cc41ad40218376088c1e7809905261bdc15e8f27074a15f43ed81b9036e0084211842507ea146c6af8c1a804315f404c86e50dd2258c34586e11b82) (q (ReplayFast.packedGroup 6 0x2a343638ae1187a2c1c17484df06221c9c0f78b1103d22c0c58085d1028616544b0895f0bd2187430c81c68e4f020454686c715c230f45838311002e2b442aacc3d160e11947728b110712312c35a8719160617442ab85550b2a150458081dd15fd020604082e995fa061458140818d8e2b843d0815108f611f45888b0700a202bc0448ad105d200641c480808ddf2b84575817f15cd1b0636086c7830e252a360cb0d02f62d1234fce5909411a665b28dd516bd19fe5b48b630b2a2cea335c98d094502064d180808cd319a43358b0d02ee2d12335c18502f22c0a334cafd164605fc58c46678b9a0022326c3c90a9e32243938f028c77025460d463384fe3afa318cd9d078118be065828101b9022e0458cb88c4f0a047a482ba8baf088c64445bf8636003c03245ad946628c40ff8a228b1316fc6d6456b8a9e368a2b1c5831b6515661ee856b049637c22a6c5830c1e36d22a5c3eb04a202fa15ac2b518d232fa290c0d10cfe3a22289c5bd1a1513e66bd824289e7032c2bd421181fe03ec10844e788be322a069c0d30b8e0ab413d427784ee14e20cecc09178e06745d443f785020d2a1a6c6610d8e197c20d82f300ba0fdc1a644bd851a1a7a24cc24f1bdd0f9614082851305096e04e831a805700ac6b086170c26070a126c009106507b60d8887c836b263c004892a805702240158d610c2e184c1f28cff12fe07b46108ddb013e02ec319831b036a096c24c882c83db0f946b0895d0c26185c01580891a4e326c67f897f01b609347558ea91de6026c19e8013153e07b224cceb30012259a12dc1b911a6002441f40db81b606d6430884d036a22aa015cd610c260f9467f897f12ba00ac64d8d2701123aac754833d1bb6026c54f824d1de6022400981ed88a2076c342416181123782078c6ef00f624dc146892e80f70a2c1488930805700ac04480d707ca02ec04f8d271ac2184c4bf8599097a01ec2a481f701f2364421f810480f7349c1f280890176027c06b8599017202bc58a8ad316422c9c547806b03d6005403d8ae30c9a04f433380f0805735dc273807512ba25fc6b0861302c20f9467f8633009a346455b800d001e027c015831b1936349c19e8a9f09e62c9c77381ed03d60784203840b078217cc2f88ccd06ba11cc0b8825b15fa39d46d58ae284b712645ef8b7917a22fa412d892689e7185c3098a0b16422c741e08499071217cc58d86ef12b1139e0448ad2888710e422144e19dce188225ec4bd1dea19a2264c99b12660a644ca42a98552325221bc437178636ac5d6443797022e4c0bc8b74829702841248cf71a120ec40a543a580ea32e211bc2370cd60732173c01508ba0c441c482e7131a1282196c5bd07e217946bf855f09ce3c2214fc0430182229c15080430182229c14f82cd048e08e4428888910f2041c1d2883b053a3b3c1d8832c874b0a7c02180c119e6229a14fc0c1114e010c5f2829f09f2231214fc0430182229c27988cb09c210dc46484c91112208c11483d70ef61de4289883b053e034c1d244f98182185c45344e19a4a010a264cd3b008510de02180c118fa229a071c9f10e71010e02188c50182229c07186251191038e43380e31076010c4628d771166030445381d3118e125430b842f06be0dac45e852110f1074e3138e1881c7030445380431a362312021c8990182229c07188c70086393c0e988cb0c22104c46488670ebe18f2021c8990182229c153883b019621e41448043104635c465283d109e618ba0e9c0c1114e1dec3bc8e4f1196104c20f883b1546208c71a88990dca258c769887881c7226406088a70ef61de40e988231aaa232c071883b083f0a9c71843a5814e035a071c0cb01c615ea0e9c0c1114e185412482cd0512010c43c40e3853621e2021c0c1114e010c766883a8087226406580e3119203044538d090112092427988cb0ef61de4433828302ca090c34c8dc30dc2010c020816b116621445de81d3054a2222196ca6d02362eaa121c5bb05063afa060c4f30181040648082ba818321e412188c702022314465832d1112030444c841f104635d441d83a50ab1107e1e882210c5e3274650432d91960cb4140841e865b090c4638101118a232c159832d119218a47ac8c630de22264356834a865b090c46388cb065a107e69d8898865b0404462834b0d56331479b83d101c6208a121c10111960cb441d841f0b0618346da887911320a341218281055e300220fc8c9065a20ec4658101019a3664444824311320ab46ba882310f204044628f590dca1a2c117857d0522025479043f985020a3415c432d8b1203642b1860d0a0221e403388bd00ba2b02063c09307ae08bc20d82930afa26d431d891f0d461a9c35583f907fa0ffc0638e770a9a152c4b1868b0c6210dc070820d09f213840cd84c8820313cc080883b001232cc4644101883e23246c488890afa088c79988c71aee22cc67e86c11e66231c0668d8909e6232c06088991a020ab42e383b307720efc07586031a7e103c215805709ee22f4196835f0201107e6c485830c1e36d444c861b083e232a2b1c5830c1a1c8c64788cb1132107c2b1860d0b061c8c4658c8f11320a0462282890ef21dec13b82af1ace20ec411809319f5158e43c81ab10cd09de37985c30bb50306444841f119215f4111824304ee33f406042778e56) (ReplayFast.packedGroup 6 0xb6c3d183c71c8e1e741e285830c0a16f44be8794896702b4259461997461e8a259c3e30e89128e3cd835f06ca12cc3cf43c78eee0d941e3879e87c7027474a43c78eee0d841af8e8309661fea056c6190b760a040568093051e32fc065862f0cba15ec34b8c8304d232cc1cb87fd082a17640bc87c4815b160c1e38619015a128c3da860f07c60e5c11f87b31bce15247a7873b0d5a192c67a87b68c970fdc3d444a387a23cdc37886ad0f5212f43d340ad815e004400780ad0946192c3d5846d0f69192e140828f019635242bd82210fc519160658d948c3336341e387bb012632044b186e5072e200c60b8cb310110f1e30c83c7174636243f243c78c3232cc3bb83c7079619146c487e30f9a3d2425e46458c3236243de464385b60b7c1a146198eee0f1c1108cb30c3211b42dd8415050209642268c890d4a320c2ec87c502e2000a30cc28b044232cc3bb83c7174620243668c9e878f190c67286430c320f1c5d18802878f1ff4749858308da3cdc3f086e501520f1c63082af1aa60f9c2068edf0fe203bc27b83611aa1190e30c86050c1a183c40187ff0ffa3a4c1408f370de21ab430dc34b0fa118661ee8e988bc3171c06889b086ef0ddc70945c98756153c390858999063d3a2b5c3df0729155e1e780750ad515561e7856a8aa3091c082452385b611441248a9f01121a12046c3df0119139e1528d3689470f8c6ec44a180ca0c6a24ec6c10ddd11ae30882a70599119615282cc878f02a46ec4369878e12541b44435849205a2214c221194103d6437860910de03d46b0861b102a21b404a82e91c8a10bc14f837b1c3221ac24a836b10ca106417987d286df088411188ea81eb217443786090b7a3c1c6308d35129210d407a87530ea23c8a07ac861038621ac015860910b606c4232846b07c210a41a8836f01ea2b2a235c92911d21bdc4bc44658b7a164c18284950bc22fb221acd8910b634d430485bd129200ac4308f0709ee10d447587c90f8e24b44c18ed30cc21c346c084610bc6263c2f2856f185606c426f8ded130e147c1b18988886b182421a4335866a103a230c55f0b1110d61f18cc0873302a418d430b812a15f46b1830b08f10236046839887230ec4216434587423202174cd7710c50b9e0d8885a83fb0abc76f415981f603e40ac41f38b0e0f020e5cd5703e5071e00b84e683430a74695416981120caa0b3c03b1ad103d673a882e81cb2e7c564819b175902062de871c80ff33c4697407d88d6148c27a405381ca00fe09f806680071b1c00184df0ddd001e02981a1068a11840b4400380fa001c001817902fe2cfc58c8b3108fa30f43d0812502a605145488b4315ea120c00f833d16820c4c59a86f90dfe19b4321810f03fe2cac0f18ad50162005401f407d800e000c0bc817f0d8e137c3778b3f1632053c61e404d8906127c72c8aa0800f1194001817902fe1b1c26f86ef1632001c092814f02a2054c0a28b3115222d0c57a80170622007c24184e70d621adc35c866d0dfe191472e84a1045200fa003c4df0d8e1bbc001817f02f22c647328ee516862d240038ad5009a2cc40ee8b2b00d62cc400c838908ca2d2c163807d02ce01fc35a407d861a17245a0404d96920e242ca807d060a0c440268a9080fb00642328167156a19e435b84e3086a1bfc24e404d969216540268051004e00a433e8d1715ea04c44b2400782fe3b945a48105087239945a181e903c62cc45958007060a0c44548808900a1001e2a0859502fe05e458c8465000e2a4403e80810a12138c0e3855116960b143898b3d0d02072a040c4a30262047c57a407d8a82119416a84c501ea1be434086df039611fc59e8b4718b22d2a003c59508ca005c0a182e50d6a1adc38c86ff0aa2138c25140038d8e2b8403e830501022c1c0018b011606061457e814f05ce07a456840038d8e2b8403e830501022c1c23281fd1dca2c445818e650ba2041458584390b2a0b9c56881e315fe15042a887130e3619b434086b7000e2bc41728003002e073454681fb02410b9e7328b0b003215520fec081160e01f418286c715c20494581818515fa05440a28a8d15e2005c00f86e30d8e2b84581818515fa054c585814515e2120c0408b0702a22a3409281fd1621059e00c8c4a81031b1c570847d01022a343d082e88103059c58086c715c230f4092807d060a020458881ef03ca2b445818aff002a02c40c2806b15fa0514578801f05cd059e3638ae1187a053c17440818d8e2b8461e808115e20514174408188c61b1c5708c3d024a01f4182801f01022b4400a80b1007e19143508b03030a2bf40a98b0b0b2a313a040c4630d8e2b8461e812500fa0c140f18b0315fe06140ff8afd02a62c2c2ca84830d3e365a03ec6c715c2020454682e90c3204940a98145029e2c2c5788b0108b6120c3938b0708fa0bc41c3807d162216540b381e316062bfc2e881ff0aae3974336871282cf11f403e8b110b2a0bc468b8ad1139e02c44898313067a2c2203ec47d05e20e1c1c881e515a22bfc00a80b100d601f40b3864a8e4f0ba43638ae10c32054c585814515e2120c0408a8d003e053c5808125002e0c4458181fd16221b8e0f781e515a22bfc058806b05cf00fc0b3863e83fb0c4422d85950ba20b9c2508ad10df6078c37181fd15fd18663638ae10c32399458546198102))) (q (ReplayFast.packedGroup 6 0x14c1a944a186fe103a234c00f00c510c61dd85f906ad0d4e1da8353081d09ce78382b084e309cc138437186e210c2233c0f109910fe61568ae486f310541bc407b852601ea03ec4cb00f90cbe16f832e879b35cc02142118a06135208cc21102310f1e3038d8286f30f246a2437787a22412197c9c900850c561e6890c85a70a6c27c42618196104c140891684ab143444640e9881e0ee4074419383262be40c68af08327064c0c48b0e832f34041df8cd4812316f430385fe811b153c14f406b8afa025436b40698b0618346474059852232ea021c5e100861d92027c5830c1a36d2021c08d009e0164021861504b2004422881db089a05c412a4059809e010c30a8259089a0a940b88b55162609745a5404f809e1e043bb80590f0a0d9438886e719061e44620875280b3013c130806b01b2010c3bb844d088e003c02c879f1a6a393c446850700d21f54091822900ba065c1608ab880b31e0406583650e221b944b18dc11c9e0a246b88d350f2d013e0218091069e0984228843f00b215d41698617009d0bde3ff854f1019013e1a78451087e15d416d800f16b230ac77b867f16c6091c0278a9b157e0c442a787fa80b3010c22684470c3e340c1d8805885a738ac02142618086024412c8451002210fc12081db01123424291860b1a0e1e8412487ac80d701ac3a5412b97aa06245d24129978a2edc0c08b7c81bf2efc5d8818116ed01ae021800f078d016628387228087010c0358d770f01010e021808d00d61db43bb83cf025204ac02c80df084a1b943a589631b821d7202cc12b079e1094372896300b232fc6e0879680b30f3c212830500b212cc18a40598dce320c1698011001e104402c837704c21eac5d187e484c308bc208837b0de21ab43748cef0dc21b9434583cf083215f41458d63012a11e469786d7193e0af471f820902820bdc130832f0c550c563f087b30f3a2e8c2368802825301ac09483e91d0d04a63a2808d079e1db43bb8043025610943728963045e32fc094412b86ca1e12094c129008604ac3db8ba3101904ae04683cf0eda1ddc1b284250de21ab46c487a9051a32d2094c08d0eda01ac33382810b760b6c63b85490a9e0c546c487b2808701ac1c082dd025604a43a2876d00d60234095837904b20b6c1fc8ce30f2216ec1408c770a92153c18a804287f31db4046874b045e3ac43a9437986f201aa095c06b02560de61bc878082570234035876d02561d721bbc6190f250c561ed8cc6825712cc12c812b0d56331460b80428257096402185d702061d2c5d1879082530fa473e410385161912046c0910f1501ae035808d011e0b6c060c571073502360468259008502363b9806b020610445d1876d06ee0304035808d0eee040c1b089e908421bc4356874b051e1e1448d8752820703043c0408d81221ddc403880b10020d946fd86e512c62e8c3dc8c4d00ba1f5a035c0c101220ddc3b687770c5201ac0468129100e1fdc4ef880f06ca040c5c8412988a210fc06080910eda0ddc314806b0aea3bdc09581291012374c3fe412b88a210fc060877701221db41bb862900d602342ba8ef705b60d9409587fb100612546fd8c0d18221ba41c48adf01121e8c1178e1a82571ddc048876d06ee0304314806b011a0d944f482810826108437386f119061ab4658854f0c3502363fa880b100a20343ff83611bf6153c2c486e680d702443bb82db00d61fd44058805101a0d842098b910dce1bc464186ad19621524046879f045e0fe43ea406b81221ddc03588070fee203c1b28b910826040e3738c830c7a1f22035c06b01223bdc5b8812b0f460a04602406b870e024477b82db045e040c2dd8281011e0e6c2a4831500d62fe218acc770251040e11788090af21fea035c31505b63034228843f1b4207840f58adf17e630145cb801900d609fc3248102862b0b6c606846708d230440f58b9681831db4048802b01821fdc3cd822f062a2e8c3d88eb10f850c56015879b0fee0f5c1a787fb0fe23bec2a78f4f0f621cdc6c486e11e061f7a060c3770eda003c0608b8700ca0c6c07583b30bde10b2060c02b01221ddc2df82df070216f420780c50e8a0bcc16d83d50e960a3c65f865f0dc21af43c58785045e3d3424a836300ea0c541cf8e9f071203021bbc76d0122154c2508377005616fe3a2878b0f223bec3a544a18c26003c21683b30941154e3b987810eee0d841e6876d0ea6109437886ad097a1d5a2a0cbc717ce05e460344e5851a18ca259c3db1d31128e06586fc88c70abc6a6434f87b23a62056cb3d0ce62cb2048c0910496024465980ad0e8a1ddc007834f0e960f1e153806501d50d3e3c083d1069e1e141b284250dca258c7698756869f160c30883d119321d5c3b98ed300ba0bcc1b0898484ab2d2c589825f165d037e04e85be815b024405680df0112095412c801108a207ec0ed80b903e207d477885a305a1037e103809181221db2056ce7f0eb90246056874500561e0425980df069e024473c87ba8123037c74a80911902258c3728c1705b62a7c14f434f9d2a02442c9874b08260a042dd828f01963204317865d12c61a5c64186e51996099c13485d91962305c2a084c502f2118c2a9870509c9037e25980ad0eee1e4c1e3841301be2ecc251834e81bf032c14786e512c6037c02e8794878f02b425987930eee) (q (ReplayFast.packedGroup 6 0x37343068583049e156c3fb84b51a8e15a46e5861f0bee1eb2406c29512d920261cb829e900b23dc14f423784ce0e8404b823701c5156e25a855a8e0b0a5438248039b1224b2400c54901c50fee14c83fa8ffb104427189a9182d1fee63f8c408d93104c36440e38826038a253c60d047e163c2538c6717b510c619884308ab708ec2c7860d093232643638dcb0ab615a416f85cb0f5a371a071c0e31c6d1fde306849889cb0abc6c943f5844615f414681b10a2d0fce1fa83f30d2a13923fac6df04c117fe333883c886314042ff8431191d0b4e06582d31da51fc60018b668bff14042ff896e8fcb304c43a47e3875a030a048c27301210ad614782b4844b089444147e18b0e028412282168fbf106c04c857d11f237023d6c7ad0f55084e2a784150756084c71b47d9811e0a7a3ebcb270b2a2c82118c0af046208944db47958f2a1c2209eca8f164204f4571477986fe1de23eacc830e11106620c8f508fa718ec35385d68adb15f42b647d18fb631a44e040dd89c606dc48c80dd07ea33aa3e6c9270cce260a38ec71d10511f2e475866711b1044e04981128f8b08c41ee4709882a3bfa2d4c003152d001e00e80068467154c11943bb875e0eec2d442ff86ae10c417f8df6817f0ee405f40838106370a335cacd02f22b122dfc3110cd6071a013c0270e1103962df80e48f87318c0b947c1987230b40b547bd83fe2912264c4c9149d00ee01d88168f7700bc03247b98ab6172a3dbc5fb191e3b723dac27102e51ece6ce831a81df367407745bf8b7e2b140c48ac28b7f062c2df47b1876e10142fd47ad8b8e171466c8e39022a0ac23d5c3af076212446fb47a9825e2a921c4ca6714b60e24501463995ce060c5a2462f838e005c72b44c580020b92002c4c5031218e40024427884e396431747a38a16396a3cfc4770f411e761008d968f371404034403b90ee00ec423405d906e21d402e88a48227032c08947979072210424a883e8f2b153c75b443d887a112c27a4793938e272c2a789cc8ef7000c5a247798fb21c423bbc19917591dce1638b4a8ebf248c0d8892a8e3715f404a871a8e9b20c40d8883e8e370a4410446c183ca197a116c1b90459196e38d86c0845b08b432d4739852a06c478f8f348e5715f4111891e84c30a3c13042778c1a09da371c6e3115905364b9814c8e4f3a14791421f8566087a317c1331669148e29285228b9713fc27e85010086115a185c3d70615031e77d80c684ef18bc13b432d8c0e0cb2035c3d700d514862e585208e3b20ac33388108e370a2c14888728ae715cc74740818c0e0202269cd3f09a5044e14780dc815702ac08982168bb714042ed4719845606bc15f471387aa1952388cc4309e91c1e14a81ab02011c160d881008dfb0f2c32a46f3852206bc59946ef8abe335a371c1ed11a51b7e43e81ab10d91b4e44f828d10f919fe1b1867e8d9b08842d5cb5d1a5d162e2c782af1cf512be1d883b319bd0efe2c782af077d0d761ae8cd4877f18042c5860286bb0ab41df8d4085bf0b7c1ae44a7847e18342d584a7095e1bcc66c8dac8d93321479b46c7801a012c36446c191020a3443846b99bda019a35ac1b110e11ac6630840d1b311a963e089e30f82274c3e0836313b51a861488a368cab088432a8d2e8d3f0eb469f458b8b7a18a210ac58b042909e6204840b04f116c624385b08c3f187c4aa4517879e104c2dd8281056e1a9435386ab19061b8466285d90b3a145c21046818bea2d1a33fc05d0da519e62748ce68cef31b4781464b88e211ec2d745638c1a158a1a9c6830045056e1ba8f04824f00c41a9806481f703e407d815b024e1d32324cb1115da05d459340df81be192c0bd86488c97192c5c74673848e3932330c3af0762124232fc5c104f9192e06f8177170919265df817517b918f631e86458c8a05ec0c08afc8c8b2b8c0bb8ae08c7b2b9c319cb0302ea2c62011ced70c66008c5f346339c4205dc5c6462f85ba0b7c1ab8042886f10dc317863302ee06145bd4633971205fc5b9462f886e2f0c0c38bb48bcb05b476e85e48c572dac5b6817716dd131e2638b9d02ea2e7a263c18102f62e6a003c4c7000d16fe0c88b9c8b33000c59b454780062c321fdc0cb07f63702233c2a10b8e23ba13dc0d104f502f61b5842e813702f404d87ac852f155414f400b83e21eb406b800b0b3102b605686770c56097457f425384a6392405c40f181e2119c2a38297053a24f22a3c9ad1271087e1ee88dd043d0dbe2df836f12e9087e115821f120512ee065828f0dea0ae2237c3e70b0618346c743dd87ba237c46e88e287bb0f744a6822912b50f7611088dd129d0cee23b87a10676193c61e815306510c662378319078212ec1ee82f083b307642a3448f803e109c1898015091d18ae33b8b2a8c3f170c2e28ca91c710d7616e804308d214041ae461b81961f2a30ccc2f0ba517fe1dd86008bf304cc5ef45158a2a143c28c8a768a2b29f428a8a748b13162453c45bf845e0dbc472458994fe165452b457983fe22322bac5d114f50e0607e83830702134423b84568aa71a4c3374523899611cc2ef84f4823f051c08f450d891623cc38345078ba227ea193c3b5075a0c9c19e83288a07101c06b44f98a4e132c28344d589aa28840bf8a1a89ab061c0bd8a2e8993280c05889fa89670eb4207405386ae) (ReplayFast.packedGroup 6 0x1b9460b829f1b1a1f1c3e480f31e460c5408340f39b1a023c5d089868183363440140818076217c03c8077005e03046c487a501e60af43558cc5182e020414f40f380ee36243d38f230ebd02061bf85bd105e02040668d3f10c9030603b802f012627747398eaf19b6320434d807512c61b9460b829f034e032c2de80a5047611842898571112e0cac1cd81f51db613ac16d81c908ae216c08c826b022a17d40c6812a807700bc1e8807910be211411580a310de363401d40a38dda3cda01dc07700f2217c051803b105d02063a88753005e0f4460b8f37084a0a7c4378365010221aa01dc86d108a0acc057802f083a216c47a86ab198a00ec30f40a3908a08ac049870f1d5d01ee2b28d8a80f301e4147880c80f30a2403b8079051a321c491407980ee362449340778146217403c80c1005e218403d82b100ee2d5443786050c0e070c58d86df00421d7a060c0c110de00bc1e88f370146034442e88610dd233bc6498d2e8183034412c819d005e028c03c886110ba08841e887271a2226f403a82891a5e0ddc677875f12461a9c02c4079819a028c42e819700ee21bc5d180c100f2216a060c5bd0146218442e802f07a21a9c3558cef198a34bc60b8075053e0dfc62880c080f3218403b886f08521d44791886a80ef2184017846d10bd017e3068b4a803b03cc07b8204802b007403b80150d160dec04a80790c6a191c344805f032203d4106405f8ce20074345805f039e1b5c10682f503a5073e34486710afe16040e7820503a704b4086419d81fe03f43df85c704f9041e1cb898e81eb08142bf81ce814703d401780a3020e25c40ce829f182e06d637289631da6216a0cec0f5020e25c405181b5005e13cc14d885a820f028c083802f07a2067414f8a9d10de3cdc37289631d4a0314609885a833b00bc60b87350dd2381443740a3820e00bc1e880f5014620bc01783d119ba348c1d9886f1e6e1cd4374863b053d028e017892512e233741538d23014621bc0b58f370b7602b437381db1d96320c2a2829f0a9e1c24588825d16a5041e083886d049611ac417410781ea041c0ce829f005e0e5c4c1861b036b2a74437419d805e305c37289631b82217a083c0f5005e25d44b88559053e305c37289631da625aa07acd3110de03d463e886c81eb00bc68880750aaa0e3a073c08f07be2a7c124843505b631ca017c869020e218401786130c1e039c01580f50b9a1f2c0da819d03a624b469d87cd05ce12ea0e9c0f50cce20ba0cec0f500560dbc0ce82070cce17f20cec02b06de0ba407a87cb07aa24b44ba893b1d6a0a4c2d880d101ae01d405a8cef0d4e07b415e40e7805603d40cb80cd1b120ba406b836f00ea039c4c1897507ca0a2c38988ea81cf03d41038f571c521b3c4b880658e6e0b8a017c10710c221a407a81d3032e0334216842f095e0eb41d9885b02d6039c19a836b00ca17dc1d4802f0339074e0e9810710c221a407a8213098624b4103822f0b8a17f6492857d1c52172403a8d11124d171607a82070a9e318c49382810b760b8c3ca8bf718161cec11d81eb0d5a21147a98b948427130c10981d3083621a407a885d10da081c2a78c5d1856194c43144c399ca21a2109c10710c221a46318213098516c607a8cb30f99130e07a8ce50f99084e083886110d2130c07a41d3820e218443481d3005603d465987ca83a700ac07a81970d62239c4728e4519660a7c475836f0c99041e434802b102a21a430b84650c4a041c436822910b9041e434862510da21a430b846510ba21a407a8ee1053e153c0e98617085a0ec41d680950afa307471482130e3e01d434580d7081610342fd85fd0f6a0a241ad820910b6041c12f8845048e2eea0e9c86900563b8430b8ec7085e0a7c1748d1b0c4a239c4c18927012611944b881d306d608a42be8981083225ea258c68116951266306849900d212c43dc44bb8502044a02dcc7d0496016a177ccc310dd0a1e2098281097500ee0548861019a0dfc04780a50f4615242828d1f19a60a1c16d8c51076232342de85b1055e171443780ed1b6e004c177802f0232086c11d81dd108a06fc3578aad10be0a04146803b15551e8e430883b0a0a0334646837f18a216f43d1886e907721842b8886f191a1e8e43484131eb21b9c6418cb110bd081e61b829e80b70fac103808900b63422218c54102ee06145e5436d86da10c22b3c5670f462e640bf8b7e8f4705ec0c38bca898f0b1c26386398c7206040c38b228c732b8c0c28aea898f18e426346b983ca1e8a2e1c16b086d16c62e185b48b0b16142d8408786be021a316cc4708d21ae214bc075011e0a5a03cc07900ee18b213cc1e704f21dcc13a413d808a3b6209bc13d026e2a2c0a08ae8871f3a9c14f42cf85420b3a09cc3cb071d04de09e8139026e2a523d1c1e319a51dce341834288cb08e423244ed892a13b437443698afa0da2023c493008d016e730805a8c5703fc6ae456d96762cbc0ff8afa8a77064c667421586fe34fa09dc367092a04ea0eac1d50429122613184890a75131e3b98b18832f065c61c80d286b708a42b64231845608c204dc45b0f45002e688800a80b7016c04d405380a60d6a247c4c70c5504ce099848e8d9b0f44366482380062d42048c6070b7a024231bcd6f0c6e11e23d6c54f01c5187e60b829e8963093c2b484b08ab7))))) (q (q (q (ReplayFast.packedGroup 6 0xfbe1d783b3006d0f9606886c4800f097400343bb872218021abc4db04e205aa199c77717b1082602b80ee8087025415e872b0d461a9c355868b0dc233bc66282090b3a3cdc22e804280ff0f4403f89c285ff2d2c5b3818715dd09de2ed84090c1a140413b835707760bfa176c2eb19a20fbc176855d0666084a1eec51107c904c6098879c80c303f403040f381e61c9a002c17900090e9e24c83a681bb0a1406e42ff85fe0dc20e5c62b039508c6713829e843f1f1410f823107b91106504844102ee05fc51e4441946a05e453142318462243a085c10b0df110fe01b801283070a0c4494181830228745108185143d06060c18181030e28f20c1ca63030628d20bec4d51412298c0be8a1e886f28ac51685d114490e8e2028403074615d45304435810a004a1f9c01707c90e8e53c840e817f0eb405f4061890e01821b7c1d109010be657f81ff1601086e2c7821a84cf073c17c8253915607f64548365114902ee69080ba8207032c14784bd0d460fcc37a40f58c1a14040fe409787a21cb2039c073002501562dd826101960a3c20983c5182e040c4d580e30dca258c34a83a319023134133826900aa025c07a403186fe094c1a7803106dd10c6760829e87ab10c41ea8beb02ee2f221eac18507a910c65fe8bbd02f22f62211c28d0c4d107e23b8c4887cb117c186847f1321094634f8f4681ff03fc07c808904a207c21f1ca3501862eb20baca0907c605dc0ba8a1e87c728d40bd8a1c879b0f0c58c8ae302da0f32040c0d1019e02021e6c17b15f9052e06a8c548287050c0f783c6828739341e685e90c3a0414732843908760f8c1628c29024300bc0b885990a8e1dec001882316be1a6412e8957028604c42d48af70242052c70143e3820a10ec0178c2907bf05c433443d582fe2eba1e6c1e9078f035c726810508f635aa1e1c639168a2b9c0c18b1880c3135c109400f801e01821d4c00f094d0e9e007855a85ff003c17f4083801e020a1d0c00f0f550dc60078d1486df003c318434f801e1eca077c00f01dd0cbe0078678865b003c6ce4317801e0cb217ec00f083d0bde00782fc8423003c10842f5801e3c8a177c00f078d0ba60078ed4814f003c05342e7801e1c0a16fc00f1b850b760078dec85b7003c6e642a3801e32da135c00f18e1094e0078cec8493003c6664241801e336211cc00f1865084e00784568027003c009420d83c609d2103ce4d0cd10816220844e83db170c01741d3801e00b400941cf884622a20e6ca391af228020dac00f1c6106760a28104833700bc0c6cb4b15de05ec589414d8fe200ba095c6e51e6d048e20980dd036e0e84080411982ca09fc5e341158b8e2542083c4b3085503de21b802e81e717044a84015802a23f2073cd11056103961e88093052608844ea80b68087025411486368023003c1248c91011210d420680cf0016094c0828e4d1a09003e008800f00860d3c3c0400f8f22003c1e7802f00860b6c282854901ca3a9c3b2400f85b6010c2828549001e00441a788071d320f0c407802f01ca3a9c3f540e58506038a021c0e50022113421f804309ea0f32072c781089a10fc008804309ea0394017800f0c8617841af80e709c6202c3ff87e91bf616ec14187d50dcd039e2098011001e039c40587ff0fd20bdc6fd85bb0c31039e007878b08260f3c21086e7190631043b2404380860b744b740e580221e42040c23903b5004600880810c0e070c0408607002200bc0728e850eda242c3b240818086004416d8c27005e03940e18b288023348c3058e51067e0cba007c011001e010c1b8878080230044007808101ce010c2288455087e18342ed85cb0b8e3114144876d0eca11b4279875d03fa1d2a040c0810e8900466c68790801f113421f800f1b1a13d2007c0e7005e03cc742800f0eda09fc3b2400f801e00447428e690ef600ba079c0e7005e39c42f0876d0ef60a1413f87ec81cf003c0088c7d1cd2039c017844d088e10fc65780030c2211943ab82df08d2048c27a8abd15ee066c2a340e78c3a0cfc5d1832e81cb1e140db876c811710c42a08bb902fe2fba040c3e305be020400780631cf2111c73f81230eae113421f802f02de13d402d85e103860ac407880e5175e05fc5f540818eae00bc0d6878480770a4c601402f8076205464d885f00762054045886f1a1e20bc065802f0102217414c8d9519860a7a040c03b102a022c4378d0f105e217c3a9814d1a6a21b443080e71902258c372808081cf00ec40a8089074e00bc3a9803b102a022c437814d10da0f3c3a880811e4633dc11e86e910d60fa405c86bd10c600e41b38316811703cc14f80f7011620bc079829f01ce2184333839710d9039e079829f01ce03de01d881481e700ec079881481eb062c72f8675039903ce04487510ea603cc436867d013e370a079c02f182e1b944b18cb9193620bc42f86671b822184120885c81830f3c33b8f58810300bc60b8f5905de0a7a03cc5690c9607e203bc5c701a23c3201dc03b1a7601da01dc07700762184040807910bd020603b803b10c20a8c4174079805e0f4469a886f036a3cda01dc85f00f201dc017808110de13cc6c487a7010221bc017885f07a20a04071854900f2028c10e807709e618ac1178413020200ec1598d89125a156c3af408190be02041178077005e03040498c8112c6) (ReplayFast.packedGroup 6 0x1143278111013604a208ec3b70772085c20285e7080e0e8c524811d1121026e09081310622071c35b86ff01362a0c2ca8a58826327e42ca89fe82430edc1dc8217024227e44fb89f5026a04fa090c3110b7e138c4f74111949e296c5308a6714ca27ec2ca850b0b7d02fe017816b141202fc0f7811102fe2832088c3b7075a03a474085af080a179c0b58a09005e0dfc525858914c629fc12f89e5050a1e4c0018a80817f05ac5048e8101d20dfc022864f024202fc0988a7114ae28145258a7913fa0c44058811104be241a098c02f02fe0442090cef103e9044674080e906fe011432783b70772293c1c48a5b148a298423d8ee51de2067460c89fb0992085c512831103fe23ea074c40703d2035a030c407080a05bc13e404581d205540228c3d01d101161da83ad008a01840a9815106520dd40e14061832603e41c2815f005e05f402281210b9a12e425b8d77026101160c981210b9a0dfc07480f907060ed41db802f02ba05ec0dd8045039638241978dfd09221a140b9852504da0b2a022c0e9005e05740bd81bb034e0ee4392812108fa03e41c18385075a0cf4009813d008a04dc25b8061148204442e88a3d140a27f428a80b1104d05ee074847d0f42054c193415d81d211f40f781e302ba00bc0c980f9070a05ec0afc15f008a004a0bdc0e9034e0edc1dc819303c6085c0f78121096e072c520843702f6138c2e887bd111905ee0bd8a3c832705240a38326824304840c9802f026f03a41bf831d03d611f41c181ef187a072c0f284b702a606ec030811103be04dc51e41df830a05ea090c0e9024205560c98155187904860c980e9068204820e5c3b506fe0eb4074833b187a06ec2568380824304840e581d102d63a04220802e839700bc09080e903260e141c181db08fa0edc61e8153037609b40308ddc83770d0422041a7834e28ca0c9c0e901f2064c61e41a7949e06141a08a5683270e141d6833d030f04f40094121805e048407480f9070a0edc1d68c3d02fa05ec0c28a4f148a0cf452f80130a3202ac09e84b7029222340ff8a2482fb0d04074417b81d230f40d3847d01f20e0c1c283b7075a295c5258441067a004c055813d096e05240308a2b0a2a15e2090c0e9080a0dfc1da83b707720eb40bd8c3d18ae05f419d8121028a179c52b8a4b0b12085c09f8a2a82fb03a40bd8341147905ee074847d005e04dc0aec1210f420c9a09fc1ff138904de0748c3d09be11f407c8383070a0edc1d68441067a28ec00980ab027a12dc0a480610b5a095451f41358a0e27fa094c3b70772085c1d685af14e6294c5238a2714de17440ff85951389048623881ca823b29540ff8a28822302fc5318a3509922994287882681d3140c0f4802f03de03a41b9837501f210141d681110bce10d408e81290242399425c81311dde05aa098c629150229a40c28a4282430eb408880f9086a048408e41299d0204867758686823b00bc0748375075a11047408eeb0381044619f80e9876a0eb41918e610641037e00d8b4a815b091c0a140818592006c166407d8052070c57e4063811e00b644b8571160900a60d581ad1155002e30a801b005e00b401485df067e037c1a08621099a110c2918175029601f400584e10e5e0e5461183b116f2180c03182c3026a36f442a400b805a00a400d85df005e18842668175029601f4239806f040a148c12585a303e20344164800b026a0b7c1e6820f023a064c423407d8bbe0d042b5861109c1018e28d851100c500a600d802f005200b40ba82c903f217bc0a540638252018c5f1406f8e22177462a406382f62e2a014c01b005e00b419f80df06720d04324824b048e0b0c30a817507ca0f3403180d503be052c62180ad0bba33243b08b79086a146c014843e80c700b430a80d703ee0204305843c80532de409b812f0052123a016c0f70037000c16282c7005e01bc00d81110c2a393c0168c15077a03341988d870bda03a2016c02d093a081419881bb06b217b41da830102960b7a016c1c100c61234331802d060205741988d87090e01f42f8817d06320d0a088c01b000600bc19f849c803700bc3418003003501be017800300de1a0c088406f858a00bc30a861100060b1c24e8eed0382393c22184f900de035c005840d192d01be21e8205011e10d4270873d00dd044624e801b8186001e50b8a07030e2832001c2c5058e000c0de85330a6a188c00381051dca083421c843b0241001e0de8686800700bc22381c102a2001c2d482c7058a111c0e08007022205140a88153024a00bc098813f02fe166457b802f1046007c01782b30006006a09fc007005e111c3bd4131888e001c2a3802e8223054c0178547005e1dec017817f16bd006e10082330261001e0e0814502a2054c0928447058a182c38b84cd099e107c23b80f9067e0d04088832504f60fcc388814b047200fc09f801b07de10ac12e845116862a545a78b0b16c22aec0038b5a88a311445448a93153200641ee425d960e2cfc5a68b5704ba1a92228c3110c5d0fce50989f3142a284450c81998a220fca088c0f90369000e22781ef005e0acc0018b37104616a457b854716be1a64100801f0906066411a85530221113e0018ad6888f0b14223444d865a307a223c16b1b520344737420d841a344221fc5051241103e76e840e88130ee41da8385087d)) (q (ReplayFast.packedGroup 6 0x25441940a19d4a38a414f40878a92153c11840798e120a7a03bc74100f201dc17e881c80ef021c03b8cb3104901de050881b102e021c1cb829f078a02e405d8397053e0f1403b882b050206bc40988010fed02ee40b80870142206c03b882b072e0a7c1e28422817301dc415881b102e0a347ad8626814301dc4158087072e0a7c03c80cd0b06205c3a0854d009e0ab466a8c8d01a620947ad84f71032058c1e28f3705221b9433d82090349021e03c8087103a1d0417e4087905201e43a08087013b0ab4226408780ee20ac40d8281102e0a34159802f035605941f181c31e6620941e7862680f300bc40b8079035606b40d4881d104e204c30a8e8a80f301e4043881d003601dc415809d0506206c06885c7185a0a84484409d810e037c40e408780ee20ac159828503862d2c306871c80f3204440b8077105601e440d829b02ca0a0c5ec8bad146a0d5a03cc811102e171c03c881d0542119c14e8cad103101e64088817052a01e403b882b050a2f9c307860d104a048c41340798e3a01de0178087103a01dc30486070c0a20944138829036e205c0e1809b10220a54081802100f22c6a04dc0770c0e021c01781c3102e207441381b7013609fc40d8c8d01a60ab440c86a10185026e043881d00ee181c01781c3102e209c0db8a3501862eb40698165103501de043881d005e205c0d585bd0e820bd42f18e510136070c13f8a4306a6206c0f280768137070c5f34087805e348c4088d311036205c0b2860b0b7a1d0462d8e510bca11cc2af84eb049217ec31682dd09822b1a03dc3970c3d01e640d82ab1031009e203802704710186140883480b70fac122858700f202842a581d106de1f840a3810480af22e41b088c0802301ec02b80610e7e00443b5805b0f120084333875b0f1e021c3b1808919220bd411e80b90f063c6c11c80410e9d021e02b806100221dac02d878900421d6c1c9807a80b701ec02d8c9b0ec5016e03d805700221dac030837d05b2016c73c878e80b7032c20b84131bd616ec37286db1e6e19741a2401180f6016c03d80870ec6026c69a8010813701843c483cf00ae0df416c878f082637ac095408797ca01ee03080570e860f441be82d7010e1d6c04d878f013a1dac7278d3105121d8c3ef80cb0f12365403d829e813b026c3c780870eb61d0c02b80d900c20acc010829304421e241bb8c3f00ea039a04dc0870eb6018402b874307a2105c1be82d71e6e186c372876300d61e2463e876b13c2025e142802e810f02743b5874300ae018439f8d3b0ec632fc147809712c613cc043878f05ea026a04ec06100ae1d0c1e8837d05b234d43c784131e6e1b946f5811c81371dc41b38782810f015c049806107a21cfc32886e5182e1094043829e80af018404d87750e920b6407a874304b6027402b80bf1caa1dc41f48089017502fe08887830e92018407a87431aea1d8c05f876b01da1e3c209809b0eea1b0c6a98c830dca32c45d985490ee2345c237829f0a9e1e22088c0610e9203d43a18d890eb61d546ba8763017e1dac076878f07ea23fc3c440f581da1e3c05f876b01361dd43a4806105ae0b644e186e51aa603d43c18365068e0d2427b805706ba118c3b1846d0eb503d605f876b01da1e3c03089c30dce320c25286e51aa6104c04d87750e920b5416b82d901ea015c1a48e5506be1dc40888549134232c414f87630e5e0bac15682788223018416a846f19a21e24618829e81eb02fc3b580ed0f1e01844e186e50e9203d43b1846d07321d6a07ac061082e0df416b804f1a861e24035875a81db026c3ba806105ae0b6407a878306ca03b43a183d1084a1b946a9834709f61d5207ac73f05e903b66878748817f02fc3a4409b8e921cfc04d878901da0bf43b540ed81da343c3a140ed80c21d541e7873f045e03d43b1828d01461e3c076875b0afa03a40d882ef0f0503b62de8061019a1d5467182af015236e43c180ed03620d5415e84a1100903d603080cd05aa171c07a878f1862085414f40f581e61e0c088857d01e904460308755036203a407acc8d0eb503a611783cf0522010a04dc74901361dac05fc73f05f9026e3a4809b1b1a1e3a04dc06111fe1d0c1e887551e6e1bc4356809b0eb603d43c183f705521d8a04dc06107a23cdc37886ad08da10a43b1804f0f0501863bf806119661e22030c0bf0e860f5c030876b01361e3c16a81110afa1d6c074829f082a153c1c586cf0e6e3d3c08ecd3b0ec50446030876b017e1d0c117809b0f1e0b541bc829f01d303a4765874881d301843b5809b0cce1e3a05fc02b0efd026e04d875b00c21dac3bf802b07e21d0c1eb85490afa0b541be82d70ae20a7c385871f0e4201ac25283ed0715026e030876b0efe1cfc6c2894900560fc43aa87490ec61d0c2a480cb07ae08bc39c83170f0501863bf806109ce1d6a030c77f05aa0df416b86250f123ccc3c18ee1053e0f2468d8d1d0c2e1d243a18c2b085e106c035877106be1aec69e403f828a0712001c00306fe0a7a001c50300c239340f78153024a000c19f803f0a4e070a01fc79f06fe011432783f2800703a40a2879f01f210142018003037a0cfc16685e30812107c153803e80c301840f1850280c3101c05f80d7005e3a040748407080a07bc2f3827d00c21a4461c843b0d0e1e84092811d142e0edc1d685af06fe) (q (ReplayFast.packedGroup 6 0x2f1c3e1848881a714040868f330c0e17d408780670d0e034c0888846822f0ccc5cf4111909a215c429885910960f3c6c9828d00ee08bc051410f909a215c42388590cce20b412d8399043e095c424829117e90436005802e821736c44e0410980020b42083c165035a2eb40b68be081f71a0c07a40498a4e14cc2fd4035812a06c402c82911a9d003600685df0069003600681ef0d0618840ba8048801b003401ac1ef06a500360f7868302ea0124006844901f616842d28035086903ee2ef81ef0d0605d4024800d088a11cc6d040358892111409481170069012626684cf0b6500360f785df0d0605d42988473067200342d985431b4100362d385b30a86084c00680fb01fe0564024406f81aa041a026c66b1591002e02682ff078606fc29a8537093a03f40b7816b09b6136421d80d10ee612cc4de800b09420e140c382f0809b000417f403d850a048a00fc4d109e9005e61d840e801709c42074001803600040058a0b0185002e000802f0d06030c50b81851419000600d802f0cd2002c1a0833f00022c643198ae716062d045958b3f1c9a19cc09282c91662005c5488157028e2d0c57a845f061a146c241818903fe042c24f4017824a2d0400b830f009a2bd400f818903fe042401e404d824a05245a181990961000600d802f0cd20cfc1a0800b0c8a39343398125059200040bb8b09160e0134546830f00de2bc40a48b0b033217d4587406f802e007c17c803d0c7e190433686b3021e10cc172404d824a055c0a38b0b15e2117c186851b09060be424f86f90df619b435984c5021d000600d802f0cd23934092833f06822c7458f804d0a1214c42928b21164a117c186847f07ba066424f8001151e1be40a3866d15e614ec086404d8036282c01786690ce62c5c726812508ee03e4037812b02ae051c579804d02222ada026c01b005e19a40058b1503fe2c84241833f163e0d0458e830d08be2bf4159804d154214443378b250d26148c3eb8234825700bc00d8669067e2c7c3398b17001638cc1a08b1d162a0b24726812b02922bcc0ff82a5054217d429d899282572a3c0928b21033217d45924071889e01da005c00b0ce6006c16482a500e104a6298852513ce0cba038c00b0252034403881db0896182c30a8716825339bc005412194120e240bb81cc8017002c341802f098e006c07b812104da0b22090c01b03d904761ba811c8097185c025411d87b60bb417584a905f5046e24a83d30d7d02a615780a9043500d601a803303e6046a088c025047102ee07c80fd01ed02d605985cd016a02ec08888ac8177183444187690176224c24c809d00d20db409040bb850600ba05ac02f1a22060a059c8a9025222b41cb829f078a220c3b48f370dca258c05982db11fe22ac41b811d025502ce4548129115a0e5c14f83c51e6e1bac38686e919de1b9c64184a506f6160c2098417110601dc04a813100ea30d405a838d0166152410e80bb05c200e442687150fee228c0e788ab060e0c4436c8203026e176428e8e7309ee20dc66a89ab112504c64548129115a0e5c14f83c51e6e1b9c64187690262224c09a85d5026e22ac24c80ec826f138c0174135915a04c44498397053e160c3b48549026a12641278c5703f200bc3278875038600a456e4135915a0e5c14f8549110601dc04a83c51e6e1ba4677884d0176059c451846f1156071409585cf01b62b741a08be08263220c03b8095072e0a7c1e28f370dd233bc2dd80e30a9204d442680bb02ce228c2378130826b1fdc098c8ab02571ff401741299152173420b888302220f3c09488931eb2038c37286e90a92153c3708cef053e345c1cd8d1f00ee228c6b1847906160c4c19e8a5c825317340888d10824321d402e8067109a098c0d1411d87fe1f92075c4cb049101f672884cb04d5018e455804700fa220c2be8077045202542de88a900c60a7c208813b1146305c32c86e900721b846b18c1d092615242f3833f1d9101f669d8893005e21d40b5816500f901b6075806d1a0103ae1568d0103a603aa023c8ab008e224c45788a9023a0a7c3fd802e823b04444558047112622a445783cf0e5e073c71e86e7190631040174111915e0a5c4544047915e22a4753829f0aae22a44578593115618a408885491d4e0a7c20983cf008e305a088c111053e345c08e41118b2618a40888a85115622a44578413079e048403a804702521082023c6e70dd21294370838b18c60b84441857d183a125c1b4859b0b2e01dc42688a3043a011a094c267005e30e40e18bcd17e205dc605412181a222a463a81fd06621b1208ec11100ee0f5c04788ab115e22a468f839b039e228c17084ed1c7904462c98629115e153c14f808f1a3e073c4cf40f58c123942076cb4b0c1a095c10f8b3081bf22b414288d68097012c12380df05820eec217852f0381037e02580ed01be154421d802f059e0f7a076c0df005e1f0424e40e7840a31241b8404b8722012c06f843b029a3b3c0b840df867e10ba025ccb301be0034315832b1ac23ccc615804b12a6039c10281c1063d039e2298cb31ca6368206fcf3305a2037c073819d1d020e8421640e781ce037c3d080031a3610b421781c106a205141f782390669039e2fb8ee281bf037c017842f067e159a06fcecf02e61eda05fc0770456088442440bb844a01da05cc0770126) (ReplayFast.packedGroup 6 0x24fc08b801b0c0e00bc0488173023224d202ac02b116a006c082804f1a1e25141e78043127e045c14087ac809f006c02f8117009e181c032404f8136017c7998117009e22ec33380548137045c04d81051172199c45d409b8c0e017c08b8065805e09fc5a5405f8086225202ac001022e0a3c79988b501b20a0413084f312260e9c1cb88e100aa2442027c117051e22d43fc84f30f31010e02f88b50036045c079804f082600bc14280fd0086065c4a280650e0e269a032c05f0036010c08b80fd116a0f441e2891319f227aa00dc01b116d017e00d8f33116d013e08b80fd13de010e02781168037010c00d802e8087010c08a87e68037006c02f80c10086042202fc0431b260ab444a401b80be363402f8065022e010c00d809b0442029a04dc05f00ca010c04d80a7832e241a04dc05f00ca045c65988b5036e010c04d8285032e276204dc11707a2010c15f86ab198a3cdc04e89d880cb045c65988b50036030446d8d8d01ce251a02fc0d3022e06dc021801b032e275c483805f116a019c4ce405f819a010c2848117021e276403284e3050a033a021c0d3008622d4087850900be026c102833f036a17bc217409b84b200bc02f8edd014e045a02fc11701a6010c45a802f04fe06dc0878cb900ea32cc015801b00be2d1476584e313da27bc48a83cb044616aa021c11f024a045c00d828b008622ec45c82230afa145a021c125022e034c00d828b1a1e045c04d88b904420f442be8042824b363445d811701a6006c23688ff103d034e06088388037006c44240c18036221408b80c1004222e40698d8d1175034e08b80c1052600f601e802e818f06dc01740c1916a32cc01581170526026403b822110ee1f6c0d887d10d4622c4345801d1172004406381111175006e08b801b01a6199c00d81170182034e0928d8901a604940948d89128a045c00d88b51d22236c4e186f10d5a0fdc49a4129996636244a24125822e006c094802b1966244c69d89d7024a12ea094c01b03f6045c45a81291a76225208fc11f022d04a6130828f01960a042dd8287037213cc66589630d2a08dc64041258362269a00dc8bb0036363445c401b9b1220e400d8d3b0251006e45d81250036207a092cd85129220e465988b9024a04a643b811703621bdc44a4125805601da00dc8bb003622e46c4883910ee22d408b876f1a660a7c60b86f10d5a26fc427804182c23244020823880370914302801a8247026414980dc802f0004066802f067e005c0e1808a823f06c443b41178002228a088c36b1a51043e07a85bd00bd042664d893e809f283c027405b8112016a027c8b5009e041444288390002042425a824f0d8e0e9a084c29300ee213c04081af10ed041607f82da81fb065c07980fd0182251a07ec66701e622ea077c1ef078503a600081c281cf00044e186f10d5a1ebc49a84290de6250c1d3891c81a734ec49f40c1907201b603680c11b122212002c52d0009030645a8f5901821bc42a4854f0d5a175c44a829f0b8e262a036cc3701a620e4032ccb900ea362407389b90fba3d5c03686cf00ca26ba073ccb900ea08bc0158e2f1c521fbc0da806d05122744140865481a700ac717891111b6153c65c80751eae12946c487211e0623ea067cb4507b21de2053c27f0ef5020604c83d1044239aa03ec289043101ce11c807280bb11bc27f84fd054501560d980548097000407c80fd00b9008e3d885fb1886092200dc1690b7a178c6e483eb0b0a01f2001c2b100030004017800305fe000c341819a8007006c082843b02de029c00180230101000e16081dd04ea012c00140a7805e081c00dc01b0047012c15080028037091c0404003814e034c01180e90ce6006c001847701ce39340de81450e22107c21e80cf12ee076c2b6889081cf008c06980e90f3e342403b802f00362d2c05380ef000611dc1418105003606f438880c5019a20d42bd828901cd03be44d828311a1029e074801b014d03a60748247021103a60698e4d004703bc074802f0002008a077c16d01a503a6069816d005e006c0c640d381a605ac00d814c81a70424000802f0116091c000802f05fe399c0b840a78bca029a056cce901a21b02053c06f02860544684801b015a316c0f7815100ee2b646cf8b3a80df017401780010319019e2be80e880bf32e419f833900dd017602e802f038618f202ec02f09e21272019c303078200cc248404d906a1f4c41940059872017c2fa852b0a52183430a86070a022d140028bdf17ba01343dd8d21022e2e7c2138aaa809b2eb45ec8ac9033e21f443a887f1dda0172002c05f0bea17b430686150c0e0014017804d07aa09ec0ca887d10ea21fc02ec65b0cce0e64418400580ba04942808509168a1eec6908067154a043c554845b09060012033c50100be14a408687bb00ce17d429580f9168a00bc0bc83d517822e745df818f014e04cc56d405f805e30e4045405d821a017401786150d0e022a02ec05f0a02034c02e85911a4203bc08881410f510446087812d175214a45d3410f956614a455840ef97ce2e7c55585290bf10176069850109fe0434799810f0c0e14a42fa8b191686050409780ef035e22bc059811107320172088cac3023e2a1a077c0f910fa21d443f866710620334077410f81a62f9c567810f0d5e21d2069c0d31695043e0c8818b1752)))) (q (q (ReplayFast.packedGroup 6 0xac03b800500e6000c65c80cd055e01d405382290141000e0028d77005601dc045809300163ccc022801b0006029c155809b094600dc1b5833100a602f2001c02b00ee022c0498f33008a07ec114857d000603442e3802d006e0dac19880530966392a019c02b00ee0f846f28c25011900b620c836305e60a7c789811a804700b479980450046002c0d6802e805b008c79980c710f600a4017402387e203d4239810f0c1200ac03b802d0046022c00580930066026c01f8111006d00fe7998049008900ce30480fb015a01ba016c5bd0bf61ec406f85210491008e3048c2b1e660a24011887b021e20fc0158077000a08bc016889d02120ad2016c01b09ee00ac03b810f1e6620fc04983f101ea11cc1eb8949111a15f4019802d117d00ce1a689c0804700ac03b8005045e0f5c07a84df07e21524304891f057a15dc35386a90e461b8438684f7073e147c24a835f1a26006a002c0a90f0e0014799803f005601dc0118033113e010c157884110fa024c64089630d460fdc46b83f10c1216f4230856f1e0e0b744608049894630ac00d40438066227c002802b00ee3ccc3c380a9036a03ac42088d701aa12ea019cd3b004500b637782dc8047223c017800501523ccc011889f10fa03a40b580f6804700140158077012a3ccc01f8787015203442e381971082048c46b83f101ea18242398c2b10fa008c108801b00be2302002c02f005a234c46780a900ae235c002888f0086227c23680770066364c0b5887d023203dc2f985ef01760124086815102c100ce02b88d70086227c2dd8005111e00cc46780a9108237041fd82610cba05e4641868c8087010c64d8076808702a4467805711ae00cc002888f13861bc4356804310f9001602b8033005a234c0518005113d028e05180a900ae235c46789c30de21ab425e887c8147015c01988d7005a234c46780a900ee139442080050fea227a002cc63000a3c7202bc0a90dbe02a405186d3119e02a4079807707a2039c01688d30f0e040415d84110d560a7c662811d000e309c02b8d9a81e7028c44f80f31a1e2102079c8cf0152040c43e40e7815209fc44f80a3805a03cc469402d919e02a428480f900ee039c44780a3002600b444f899901f900b628480f901ce028c00985bd00ee02a44478221005e06dc467827f0d9a352c03a802d053d039e054802f036e03e403b8509119e34ec44f827f02262104066810b01ce0abc2de84f7187203a45ec8a35175a34fc132806f11822f3c0f28365073a369c2f3410b919e03e403b85090152004c46b80a31386318c378889f0d5a0fdc43e40f9805e233c07c86f10d5a02a4085891b1936227a085c0a90512364c420829510f903e618a8c17053e3d5400d40a38152223c05180f9113e0a2c600810984fe00ba07cc88f014603e403b80a90442234c6da8da90aee072401a887c814701dc44788cf11a6042405182ad113d028e14480a904420f4405188d70a2603f614f8c170de21ab407e4109851201dc054888f119e210406a808081fb10a443e40f9815221041498b5481ef09fc0b281ab175903ae07a83f108e6182468680eb18c9038614e857d04520f5c0498c1d123e1c7c4b1868b01c206441ad403f9966234a000c001007d00a6000802880c7000403140b5800202d2059c001016503b600080ec808f000402340f18002094a06dc00101b5039e00083be81bf000413940d580021b8a069c0010611033e0008766818300043b440bb800206fa054c0011159029e0008882813700044494091800222a2045c001106d01ce00088ae80e300044264045800222aa01bc0011149004e00086288017000443a4007800e0d0407c810c800f002c003840d002611d427482490091004e01b80070016004c06a849d08fa053c3d08de100e1004e61e80370939002e0228013187a0d040054045868202ea009c007081a102c00984e909fa137401bc16b01a2001a009c01309de11f40b780f6802705bc00983410115004e003816f067a0d0400985290b9617d401b804503ae09d2022c0cd012100de11d82e703a9004e000800702de0d0407b833d0492103429e815b0c06055c0a484ab0c9e084c2b0859f0b6a076435c8013075e0ecc13780368067000406f4007800e011407c847d048213fc0228c3d09560cf41a0800708fa026c07c853d0a7205143d08c530c9e1ae4202808f0bd6124401983bd00e5026e00384050186011461e847d01f2001c04d84ab0481026e04d800706820cf429f85ed0a79026e0228c3d08fa03e400383411d02051404d852d0fe1026e3308240808b0d04003840501861272003cc51000e0dfc022864e800f0d040034091800214fc29e85f501e20f52036c8330c9a20d2032c72f0035017e085867e80a717d42f7805280ab162c0ee80a8809f08bc38d40058a4a0012021c2911979006e021889500ca16ec08b828100363ccc45a809100aa0f4423686c90a92013c00d89a70752265a027c06500be045c027806c80ab015447840918122015440f4091822e0a3403285bb0502006c02f8f33116a104c1e8846d02021b2405181af0a9208bc6c4801b10921fdc4dd4065822e006c02188bb0c0e00bc17a85e502321f3a02fc04f1071015600d804f0086045c0158105116a343c49f8945079e017c4a3828100aa25044008d1680bf00040278d0f0086) (q (ReplayFast.packedGroup 6 0x2cc411588530066226c2dd828f019632fc25d865d0d2e320c13485d902f200ba019c1d11e1e02ac21a40318052007c0018031002d009e00f80290006005c0138031850234ec44d4027804e152400c8e9100ee009400f8029107a024c1cb829f002e105411f800316622a4405881390d9634ec4b18c811135009e2a480191d2201dc012801f005220f4049877d002e0e5c14f84150b0e00e42c68075004e00647488029047e029400f8003002e0f9c2d2805116960ba414081d11135009e01380d6805332cc00c401f8006005c04b8003002e00641cb829f182e1b944b18e9100ee007c65f8413078a34ec5a5860d113a1c14439401f8006005c00c8397053e305c37886ad1a76009441a82811696183441f83f710610066001800500c2004e00b8003000a199c012805f106a16ec029841d169631dc00985490a9e0a7c036850480173ccc0028003045e005c012800b113a3ad441f400b805a00c40074003805e00a400280250116005c00c8003012234ec04d85bb01960a0c005829b048613cc34a80770e6234cc03c40038032019c00b802501160a0c0268f33002e01142718b45088600a406080030032163c002801f00360bdc14f84e10a9e2ffa00fc305003d00660148005004a022c0608017014e00d47998003008a138c00c809b05060a640198b450036110c00fcf01092a2fea00cc017006a3ccc02284e30052030400180250116029c04c80050836033c7768da90392006400f80c3009229aa00cc02b00ee08a41eb857d08b215cc14f837b082a153c71483790756006438f87210e521a2c0358c830cae082c2e980b7090a16e42db86530db900d60148005002e02d40234029804a022c6598091006a00a401b80f100b2026c69d80a7072e0a7c6fd86e512c606840054029996600d40488025011601cc0538397053e00a46fa809a8053034401785c71a7e03a40058029141501ce02c80679a76026a02cc035008a32cc00b809108260094045800b0d3a00ba026c29b001500d665980250116030400b80b5141e0b6c005809b00ee0b4c0174025802e01340fd803501820094059802f0506065c04d4035802e0164659803480b3005c0268059032e32e444d87d905020a2c03a80890dfa01da02cc04d002e343c02c807680b710a44394059874a01fa026cd890eb2009402c804d0b060fe202ccd89002e222c0268881072e0a7c47f807700b2223405383cb0502038c2a48c170de21ab43fb88710e32212202cc0a70502305c37886ad069621c2026c017000a362401a888b1eb21b9c64180a70eb20334752829f05c602744404035819a0364752800e804b32cc01a401780b201dc02d889100e6005c012804d000a1e34032c67d013e020a012c06500b201dc3c6825b004a020a032c05900ee36fc02d8891002e01cc0028d0f0099016602d889100e621fc03286f10d5a0164332802e80cb005c468807310fe016c448878d182e366c14f835f00ca230c03d872f005e006c0d5831500ce235413b800480f7005c4688c170fb1019600b88d1182e0a7c6cd8361011e019202dcd89108601cc43f801711a2016c002805f010d016e6c4884300e621fc14a807b00ee005c468805b010f2284081802e80f7362400b80731086234469d88a11cc6258c372807b000a08bc042ceb1005d005e659801680c3164c0428061002d021646886671b1220f2036c007005d018661b806c80bf326c03b80d1022a164c7528d3b013a0a7c126805f00c2005c036c667001d01862ff804c80bf107402f404f8ae2013a02fc7350099015e41688490042214a029c66700c1013e3f983410a09005e799878d002e2352026c84300422342024c29d001500fe6358b390571003e002829f001e32e403a8f570d9e1cdc01a811501820b8c3b0400f805601dc002808b0e8e0a7c2a7800f007e36a40e48d3b1066307438f868b009e20c201fc077011608bc799883510620a340244031806200ba01ac00f036900c61ec802d0b9a3ccc2718285168a1de40668835106203a4083402d8cce001200bc00f01d606d401580771e6600140398843002e00c44504017805601dc0028da90392005c69d8890802f01cc117857d006a21fa007c005005601dc7998023000608bc0078017005a210c0498031114203442e3887f0fa2094446140319d721bda016c003000a008c0078017005601dc11782891e6600b42c782ab007e0a7c0188049906a1d3414086d105c500fe002802b00ee08bc7998031106a1d3414082b70d4e0bdc37087971d420e7a018c093006100b600b8289005602e40168031005601dc05c803f053e0f64026403f845e00c4036402d8512171c016829f007e20c44388043824600ba01fc54f005602e403b83d7036200c4395883280630374017402d81a2128419b8e96802f00ac03b8f33107e235477d889d01a23694446887b010e0382007c02b00ee0014001822f00463ccc15782ad00620a7c007888d113a193446a400f855a3ccc007842f085a0eb400b400f997200141448003005601dc11782af055a01d4018829f007e008c450887f1122021404a857d0bea17bc2f9802d0772208418d800f118613ec5328a4d02d6097c504402d99720214066834f065a003c09388c3078200b41f0801a806332e41ec8e450be600c201fcf571c521b5435a88810d5a0a0415b40038046) (ReplayFast.packedGroup 5 0x4005c08919ee1f8c1e3806e8003000c007804b001201dc04188ed000a00040058089184200bc00d84bf0176036c13f849b17bd002e007800900ee00440028d0f00ad002601780af001e001400880030016181c031800104fe0024066822f01ae05ac074806f01ee07a443d81b717a500260078005015e0044001800b0c0e018c11780010026021441e802f04fe06dc6a580088027021441f4011801e000c025801280172d2c0078005015e002c1178003000216f42f18e5116760784597825f02da2c4a005c003001e001406082f500c5000600180011b1a0012000c7610006164c009889b05ea22740008c17062a002c14f4001802a2204001876105ea227404d801100ee08bc2de86f10d5a21cc3ed81b1106a03341cc8db902e601bc02a848b0a1a000451984d2802b000c3b082f5113a026c00880770b26004c44d822f0afa1ccc00d8d2d053e305c37886ad00b5004e01180ea8023003c002802b1136004444084e5106a000c04480d7018a026c2c783cf0ec223b40208cf7047a25a444e884b07d23b1403e822c8023026c015889b001e00140108d0f1069003e6c68002801734b400d4009809e0a7a001c0190006009400b800b106600b40078019001600944198009002e32cc44589c30dca354c008888d002615ec1fe875900d21e6c02e84f7110e100400d40138032002c6598011111a003c144856280230064005888b0006009441989a50006005c00c8025001600f4419400f8032009400588330012000c00b88811df632fc00289630dca270c659888a8017000c00b800b005a003c00580090006088400b801119663ad444d80151011003e00b8009004a02bc001800b0526034411080190172004c2a48097007d002e005838f001600940048003002e0e1c007883d1a4a01fa007ccb3001d002e0048003004a005c41a846d107a32cc005401380123a94009400980ee002400e8004801300240018025002e199c00f805f1069007e00c80250006005c33388330afa088c2dd82810b9210c4380401d81fe0192004c003004a00ac41e8019111600240028105119a010c00b4009804a00ac41e80090005004e0098003012e005a00ac22105260f2c20d8d95182e02044ee807f01ca0324372868f12c6007400a4013853e004c00f83cb002e10540018027196600b2013c0190006222c3828870803f005c02180028027024c0578017082a0064001801f0026278401d854f000a32cc46687f701d9004e00c888d1e6603b444587f70025007e0578019000608bc11080bf000a1fdc44640198032161c0018025002e007c1cb823f1d220a7c03b8415005220f43be80270062))) (q (ReplayFast.packedGroup 2 0x406880d703ce197a004c001000613c474440058002000c61484f10006000461480d101ae17040a5837f053e1a0c074865f02ea06ec0f181208003000c476800f0096002403b8011000a173404180130002024402280710112002c0698c21014e104400d857d044e04ea009c04b00810006001800900ee) (q (ReplayFast.packedGroup 1 0x4068800501ae003407740038006001400485df0016001c00784db0685003e00180050012177c00080d101ae07bc2e0853703020cd2005c003000a) (ReplayFast.packedGroup 0 0x17800301d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20909 : (runProg 6 (evenMask 217) (s20909,get4 s20909 0) p20909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h64 h70 h78 h80 h87 h90 h94 h102 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1365,Z6186,Z1365,Z1365⟩,⟨(R u45 Z2312 45),(R (R Z7775 u64 64) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4838 u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1523,(R Z6698 u64 64),Z1523,Z1523⟩,(R u49 Z2578 49),Z3553⟩,⟨⟨(R Z907 u26 26),Z4998,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1828 107),(R (R Z7322 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u127 Z2821 127),Z3800⟩,⟨⟨Z1106,(R Z5460 u86 86),Z1106,Z1106⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7425 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3019 43),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4744 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1419,Z6334,Z1419,Z1419⟩,(R Z2457 u16 16),Z3307⟩,⟨⟨(R u107 Z548 107),(R (R Z4857 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u127 Z1602 127),Z6788,(R u127 Z1602 127),(R u127 Z1602 127)⟩,Z2652,Z3613⟩,⟨⟨Z986,Z5205,Z986,Z986⟩,⟨Z1884,(R (R Z7338 u16 16) u80 80),Z1884,Z1884⟩,(R Z2865 u64 64),Z3859⟩,⟨⟨Z1164,(R Z5537 u87 87),Z1164,Z1164⟩,⟨(R u43 Z2214 43),Z7504,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3079,Z4112⟩⟩,⟨⟨⟨Z175,(R (R Z4781 u8 8) u72 72),Z175,Z175⟩,⟨Z1445,Z6486,Z1445,Z1445⟩,(R u113 Z2510 113),Z3352⟩,⟨⟨(R Z616 u80 80),(R (R Z4886 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1656,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1656,Z1656⟩,Z2680,Z3680⟩,⟨⟨Z1008,Z5279,Z1008,Z1008⟩,⟨(R u102 (R u70 Z1988 70) 102),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,(R u49 Z2902 49),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5696,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7600 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u109 Z3141 109),(R Z4328 u86 86)⟩⟩,⟨⟨⟨Z344,(R (R (R Z4803 u8 8) u72 72) u86 86),Z344,Z344⟩,⟨Z1472,(R Z6582 u94 94),Z1472,Z1472⟩,(R u49 Z2526 49),Z3464⟩,⟨⟨(R Z749 u16 16),Z4943,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R (R Z7294 u16 16) u80 80),Z1731,Z1731⟩,Z2736,Z3735⟩,⟨⟨Z1041,Z5388,Z1041,Z1041⟩,⟨Z2054,(R (R Z7389 u16 16) u80 80),Z2054,Z2054⟩,(R u90 Z2982 90),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u90 Z1337 90),Z5741,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2273 107),(R Z7656 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3205 u110 110),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4704,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1383,(R (R Z6242 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R (R Z7795 u64 64) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4843 u8 8) u72 72),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1572,(R (R Z6748 u16 16) u80 80),Z1572,Z1572⟩,(R u113 Z2605 113),Z3560⟩,⟨⟨Z957,Z5006,Z957,Z957⟩,⟨Z1843,(R (R Z7326 u16 16) u80 80),Z1843,Z1843⟩,Z2840,Z3823⟩,⟨⟨Z1149,(R Z5491 u86 86),Z1149,Z1149⟩,⟨Z2175,Z7430,Z2175,Z2175⟩,(R u127 (R u107 Z3037 107) 127),(R (R Z4039 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4748 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1423,Z6382,Z1423,Z1423⟩,(R (R Z2482 u110 110) u111 111),Z3316⟩,⟨⟨(R u107 Z557 107),(R (R Z4863 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1610,(R Z6809 u94 94),Z1610,Z1610⟩,Z2660,Z3617⟩,⟨⟨Z992,(R Z5213 u86 86),Z992,Z992⟩,⟨Z1888,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1888,Z1888⟩,Z2871,Z3863⟩,⟨⟨Z1202,(R Z5572 u87 87),Z1202,Z1202⟩,⟨(R u43 Z2224 43),(R (R Z7538 u64 64) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3099,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z4787 u8 8) u72 72),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R u90 Z1451 90),Z6514,(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u113 Z2514 113),Z3388⟩,⟨⟨(R u45 Z633 45),(R (R Z4891 u8 8) u72 72),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z7109 u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,Z2705,Z3686⟩,⟨⟨Z1019,Z5307,Z1019,Z1019⟩,⟨Z2018,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2018,Z2018⟩,Z2946,(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z1254,Z5712,Z1254,Z1254⟩,⟨(R u43 Z2245 43),Z7608,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3150 109),(R Z4360 u86 86)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u87 87),(R (R (R Z4808 u8 8) u72 72) u86 86),(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨Z1490,(R (R Z6598 u64 64) u94 94),Z1490,Z1490⟩,(R u49 Z2532 49),Z3498⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4957 u86 86),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1756 u38 38),(R (R Z7302 u16 16) u80 80),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u102 Z2763 102),Z3760⟩,⟨⟨Z1068,Z5413,Z1068,Z1068⟩,⟨(R u102 Z2076 102),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u90 Z2987 90),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨(R u90 Z1347 90),Z5802,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2277 107),Z7662,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3210 u94 94) u110 110),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4734 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1407,(R (R Z6266 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R Z7848 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u127 Z3297 127)⟩,⟨⟨Z512,(R (R Z4847 u8 8) u72 72),Z512,Z512⟩,⟨Z1577,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1577,Z1577⟩,Z2626,Z3581⟩,⟨⟨Z962,Z5023,Z962,Z962⟩,⟨Z1853,(R (R Z7330 u16 16) u80 80),Z1853,Z1853⟩,Z2846,Z3831⟩,⟨⟨Z1154,(R Z5504 u86 86),Z1154,Z1154⟩,⟨Z2201,(R Z7456 u94 94),Z2201,Z2201⟩,(R u107 Z3045 107),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4770 u8 8) u72 72) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1433,Z6450,Z1433,Z1433⟩,(R (R Z2486 u80 80) u111 111),Z3323⟩,⟨⟨Z579,(R (R Z4869 u8 8) u72 72),Z579,Z579⟩,⟨(R Z1619 u87 87),(R Z6851 u94 94),(R Z1619 u87 87),(R Z1619 u87 87)⟩,Z2669,Z3632⟩,⟨⟨Z998,(R Z5224 u87 87),Z998,Z998⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2877,Z3873⟩,⟨⟨Z1210,Z5658,Z1210,Z1210⟩,⟨(R u107 Z2229 107),Z7572,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3103,Z4220⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z4793 u8 8) u72 72),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u90 Z1455 90),Z6538,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u113 Z2518 113),Z3432⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4896 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z7175 u16 16) u80 80),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u113 Z2714 113),Z3712⟩,⟨⟨Z1027,Z5361,Z1027,Z1027⟩,⟨Z2032,(R (R Z7373 u16 16) u80 80),Z2032,Z2032⟩,(R Z2968 u26 26),(R (R (R Z3990 u8 8) u72 72) u86 86)⟩,⟨⟨(R u90 Z1281 90),Z5719,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2249 43),Z7638,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3176,(R Z4400 u87 87)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R (R (R Z4814 u8 8) u72 72) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,Z6638,Z1506,Z1506⟩,(R u113 Z2552 113),Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4970 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1781 u66 66),(R (R Z7307 u16 16) u80 80),(R Z1781 u66 66),(R Z1781 u66 66)⟩,(R u102 Z2774 102),Z3764⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5443 u86 86),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2083,Z7406,Z2083,Z2083⟩,(R u90 Z2991 90),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1354 90) u94 94),Z5860,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 Z2299 45),(R Z7687 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 Z3242 127),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4739 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1411,(R (R Z6282 u16 16) u80 80),Z1411,Z1411⟩,(R u45 (R u43 Z2393 43) 45),Z3301⟩,⟨⟨(R u43 Z531 43),(R (R Z4853 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,(R (R Z6776 u16 16) u80 80),Z1584,Z1584⟩,Z2647,Z3593⟩,⟨⟨Z982,Z5043,Z982,Z982⟩,⟨Z1866,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1866,Z1866⟩,Z2856,Z3847⟩,⟨⟨Z1159,(R Z5530 u87 87),Z1159,Z1159⟩,⟨Z2205,(R Z7485 u64 64),Z2205,Z2205⟩,(R Z3074 u64 64),Z4086⟩⟩,⟨⟨⟨Z141,(R (R Z4775 u8 8) u72 72),Z141,Z141⟩,⟨(R u90 Z1440 90),Z6466,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u113 Z2506 113),Z3328⟩,⟨⟨(R Z612 u80 80),(R (R Z4873 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7058 u16 16) u80 80),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2674,Z3641⟩,⟨⟨Z1002,Z5248,Z1002,Z1002⟩,⟨(R u102 (R u70 Z1979 70) 102),(R (R Z7359 u16 16) u80 80),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,Z2887,Z3878⟩,⟨⟨Z1219,Z5674,Z1219,Z1219⟩,⟨(R u107 Z2234 107),(R Z7577 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3113 45),Z4244⟩⟩,⟨⟨⟨Z315,(R (R Z4797 u8 8) u72 72),Z315,Z315⟩,⟨Z1466,Z6558,Z1466,Z1466⟩,Z2522,Z3439⟩,⟨⟨Z724,(R Z4922 u86 86),Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2725 113),Z3719⟩,⟨⟨Z1037,Z5371,Z1037,Z1037⟩,⟨(R Z2044 u111 111),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2973,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u90 Z1290 90),Z5723,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2269 107),(R Z7652 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3182 u64 64),Z4470⟩⟩,⟨⟨⟨Z474,(R (R (R Z4820 u8 8) u72 72) u87 87),Z474,Z474⟩,⟨(R Z1515 u94 94),Z6674,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2556 113),Z3525⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z7317 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2791,Z3793⟩,⟨⟨Z1099,(R Z5455 u86 86),Z1099,Z1099⟩,⟨Z2092,Z7418,Z2092,Z2092⟩,(R u43 Z3002 43),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1359 90) u94 94),Z5990,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 Z2308 45),(R Z7762 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u127 Z3255 127),Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1367,(R Z6198 u94 94),Z1367,Z1367⟩,⟨(R u109 Z2322 109),(R (R Z7786 u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u78 Z486 78),(R (R Z4839 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1528,Z6702,Z1528,Z1528⟩,(R u49 Z2579 49),Z3555⟩,⟨⟨(R Z908 u26 26),Z4999,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1830 107),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u127 Z2827 127),Z3801⟩,⟨⟨Z1108,(R Z5461 u86 86),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7426,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u127 (R u107 Z3031 107) 127),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4745 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1420,Z6354,Z1420,Z1420⟩,(R (R Z2458 u16 16) u64 64),Z3308⟩,⟨⟨(R u107 Z551 107),(R (R Z4859 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,Z6794,Z1604,Z1604⟩,Z2653,Z3614⟩,⟨⟨(R Z988 u87 87),(R (R Z5208 u86 86) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1885,(R (R Z7339 u16 16) u80 80),Z1885,Z1885⟩,Z2867,Z3860⟩,⟨⟨Z1167,(R Z5540 u87 87),Z1167,Z1167⟩,⟨(R u43 Z2218 43),Z7507,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3089,Z4116⟩⟩,⟨⟨⟨Z176,(R (R Z4782 u8 8) u72 72),Z176,Z176⟩,⟨Z1446,(R Z6490 u64 64),Z1446,Z1446⟩,(R u113 Z2511 113),Z3357⟩,⟨⟨(R Z617 u80 80),(R (R Z4887 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1658,(R Z7086 u94 94),Z1658,Z1658⟩,(R u49 Z2687 49),Z3682⟩,⟨⟨Z1009,Z5281,Z1009,Z1009⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,(R u113 Z2924 113),(R (R Z3975 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5703,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2242,(R Z7601 u94 94),Z2242,Z2242⟩,(R u127 (R u109 Z3143 109) 127),(R Z4336 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z4804 u8 8) u72 72) u86 86),(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z347 u69 69) u72 72) u87 87)⟩,⟨Z1473,(R Z6586 u94 94),Z1473,Z1473⟩,(R u49 Z2527 49),Z3465⟩,⟨⟨Z750,Z4949,Z750,Z750⟩,⟨Z1745,(R (R Z7295 u16 16) u80 80),Z1745,Z1745⟩,Z2749,Z3756⟩,⟨⟨Z1042,Z5404,Z1042,Z1042⟩,⟨Z2055,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2055,Z2055⟩,Z2983,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R u90 Z1341 90),Z5743,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2274 107),(R Z7657 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3207 u94 94) u110 110),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1384,(R (R Z6246 u16 16) u80 80),Z1384,Z1384⟩,⟨(R u109 Z2326 109),(R (R Z7796 u64 64) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u78 Z498 78),(R (R Z4844 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1573,(R (R Z6764 u16 16) u80 80),Z1573,Z1573⟩,(R u113 Z2614 113),Z3572⟩,⟨⟨Z958,Z5007,Z958,Z958⟩,⟨Z1847,(R (R Z7327 u16 16) u80 80),Z1847,Z1847⟩,Z2841,Z3826⟩,⟨⟨Z1151,(R Z5494 u86 86),Z1151,Z1151⟩,⟨Z2176,Z7431,Z2176,Z2176⟩,(R u107 Z3041 107),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4749 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1430,Z6386,Z1430,Z1430⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3319⟩,⟨⟨(R u107 Z558 107),(R (R Z4864 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u127 Z1611 127),(R Z6820 u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,Z2661,Z3618⟩,⟨⟨Z993,(R Z5218 u86 86),Z993,Z993⟩,⟨Z1889,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1889,Z1889⟩,Z2874,Z3864⟩,⟨⟨Z1203,(R Z5575 u87 87),Z1203,Z1203⟩,⟨(R u43 Z2225 43),(R Z7545 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3100,Z4206⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z4788 u8 8) u72 72),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u90 Z1452 90),Z6518,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u113 Z2515 113),Z3412⟩,⟨⟨(R u45 Z634 45),(R (R Z4892 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1673 u94 94),(R Z7117 u64 64),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u113 Z2708 113),Z3707⟩,⟨⟨Z1021,(R Z5335 u87 87),Z1021,Z1021⟩,⟨Z2020,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2020,Z2020⟩,Z2947,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R Z1276 u26 26),Z5714,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2246 43),(R Z7629 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3151 109),(R Z4364 u86 86)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R (R Z4809 u8 8) u72 72) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z6614,Z1492,Z1492⟩,(R u113 Z2549 113),Z3500⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4963 u86 86),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u102 Z1768 102),(R (R Z7303 u16 16) u80 80),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u102 Z2768 102),Z3761⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R Z5419 u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,⟨(R u102 Z2077 102),Z7398,(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u90 Z2988 90),(R (R Z4011 u8 8) u72 72)⟩,⟨⟨(R u90 Z1348 90),Z5804,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2278 107),Z7663,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u127 Z3238 127),Z4544⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z4735 u8 8) u72 72),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1408,(R (R Z6270 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2332 45),(R u127 Z3298 127)⟩,⟨⟨(R u43 Z519 43),(R (R Z4849 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1578,(R (R Z6773 u16 16) u80 80),Z1578,Z1578⟩,Z2628,Z3585⟩,⟨⟨Z970,Z5026,Z970,Z970⟩,⟨Z1856,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1856,Z1856⟩,Z2847,Z3842⟩,⟨⟨Z1155,(R Z5521 u87 87),Z1155,Z1155⟩,⟨(R Z2202 u110 110),(R Z7457 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3052,Z4056⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4772 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1434 u26 26),Z6454,(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u49 Z2490 49),Z3324⟩,⟨⟨(R Z587 u16 16),(R (R Z4870 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1625,(R (R Z6855 u64 64) u94 94),Z1625,Z1625⟩,Z2671,Z3633⟩,⟨⟨Z999,(R Z5225 u87 87),Z999,Z999⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7354 u16 16) u80 80),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2881,Z3874⟩,⟨⟨Z1212,Z5661,Z1212,Z1212⟩,⟨(R u107 Z2230 107),Z7573,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3104,Z4232⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4794 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1456,Z6542,Z1456,Z1456⟩,(R u113 Z2519 113),Z3433⟩,⟨⟨(R u109 Z660 109),(R (R Z4898 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1678,(R (R Z7176 u16 16) u80 80),Z1678,Z1678⟩,(R u113 Z2718 113),Z3713⟩,⟨⟨Z1028,Z5367,Z1028,Z1028⟩,⟨Z2035,(R (R Z7375 u16 16) u80 80),Z2035,Z2035⟩,(R Z2970 u26 26),(R (R (R Z3992 u8 8) u72 72) u86 86)⟩,⟨⟨(R u90 Z1283 90),Z5720,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2250 43),(R Z7643 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3179 u64 64),(R Z4404 u87 87)⟩⟩,⟨⟨⟨Z455,(R (R (R Z4815 u8 8) u72 72) u87 87),Z455,Z455⟩,⟨Z1507,Z6646,Z1507,Z1507⟩,(R u113 Z2553 113),Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4973 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z7308 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u102 Z2777 102),Z3765⟩,⟨⟨(R (R Z1094 u69 69) u87 87),(R Z5448 u86 86),(R (R Z1094 u69 69) u87 87),(R (R Z1094 u69 69) u87 87)⟩,⟨(R u102 Z2086 102),Z7411,(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u90 Z2992 90),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R (R Z5966 u16 16) u80 80),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 Z2300 45),(R Z7726 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 Z3244 127),Z4604⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4740 u8 8) u72 72),Z88,Z88⟩,⟨Z1412,Z6298,Z1412,Z1412⟩,(R u45 (R u43 Z2395 43) 45),Z3302⟩,⟨⟨(R u107 Z542 107),(R (R Z4854 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1586,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1586,Z1586⟩,Z2648,Z3595⟩,⟨⟨(R Z983 u87 87),Z5052,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1877,(R (R Z7335 u16 16) u80 80),Z1877,Z1877⟩,Z2859,Z3848⟩,⟨⟨Z1160,(R Z5532 u87 87),Z1160,Z1160⟩,⟨(R Z2206 u110 110),Z7489,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z3075 u64 64),Z4088⟩⟩,⟨⟨⟨Z161,(R (R Z4778 u8 8) u72 72),Z161,Z161⟩,⟨(R u90 Z1441 90),Z6470,(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u113 Z2507 113),Z3337⟩,⟨⟨(R Z613 u80 80),(R (R Z4874 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7063 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2675,Z3652⟩,⟨⟨Z1004,Z5255,Z1004,Z1004⟩,⟨(R u102 Z1981 102),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2888,Z3879⟩,⟨⟨(R Z1224 u8 8),Z5677,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u107 Z2238 107),(R Z7596 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3115 45),Z4248⟩⟩,⟨⟨⟨Z318,(R (R (R (R Z4799 u8 8) u72 72) u86 86) u87 87),Z318,Z318⟩,⟨Z1467,(R Z6574 u94 94),Z1467,Z1467⟩,(R u49 Z2523 49),Z3460⟩,⟨⟨(R Z746 u16 16),Z4928,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7218 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2726 113),Z3722⟩,⟨⟨Z1038,Z5379,Z1038,Z1038⟩,⟨(R Z2046 u111 111),(R (R Z7383 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u90 Z2976 90),(R (R Z4003 u8 8) u72 72)⟩,⟨⟨Z1306,Z5733,Z1306,Z1306⟩,⟨(R u107 Z2270 107),(R Z7653 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3184 u64 64),Z4472⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z4822 u8 8) u72 72) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1516 u94 94),Z6682,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2557 113),Z3536⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4993,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2797,Z3794⟩,⟨⟨Z1100,(R Z5457 u86 86),Z1100,Z1100⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7419,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3007 43),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1360,(R Z5994 u94 94),Z1360,Z1360⟩,⟨(R u45 Z2309 45),(R Z7771 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u127 (R Z3258 u111 111) 127),Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1381,Z6218,Z1381,Z1381⟩,⟨(R u109 Z2323 109),(R (R Z7790 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4840 u8 8) u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1534,(R Z6710 u64 64),Z1534,Z1534⟩,(R u49 Z2591 49),Z3557⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5000,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1837,(R (R Z7324 u16 16) u80 80),Z1837,Z1837⟩,(R u127 Z2830 127),Z3813⟩,⟨⟨Z1110,(R Z5462 u86 86),Z1110,Z1110⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7428,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3033 107),(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4746 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1421,(R Z6366 u94 94),Z1421,Z1421⟩,(R (R Z2459 u16 16) u64 64),Z3309⟩,⟨⟨(R u107 Z554 107),(R (R Z4861 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u127 Z1605 127),(R Z6797 u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,Z2654,Z3615⟩,⟨⟨Z989,(R Z5210 u86 86),Z989,Z989⟩,⟨Z1886,(R (R Z7340 u16 16) u80 80),Z1886,Z1886⟩,Z2868,Z3861⟩,⟨⟨Z1172,(R Z5546 u87 87),Z1172,Z1172⟩,⟨(R u43 Z2222 43),Z7528,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3090,(R Z4194 u86 86)⟩⟩,⟨⟨⟨Z177,(R (R (R Z4784 u8 8) u72 72) u86 86),Z177,Z177⟩,⟨Z1449,(R Z6498 u94 94),Z1449,Z1449⟩,(R u113 Z2512 113),Z3359⟩,⟨⟨Z618,(R (R Z4889 u8 8) u72 72),Z618,Z618⟩,⟨Z1660,(R Z7098 u94 94),Z1660,Z1660⟩,(R u49 Z2688 49),Z3683⟩,⟨⟨Z1016,Z5282,Z1016,Z1016⟩,⟨Z2006,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2006,Z2006⟩,(R u113 Z2928 113),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R (R Z1252 u72 72) u87 87),Z5705,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2243 43),(R Z7602 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u127 (R u109 Z3145 109) 127),(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z4806 u8 8) u72 72) u86 86),(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z349 u69 69) u72 72) u87 87)⟩,⟨Z1477,(R Z6590 u94 94),Z1477,Z1477⟩,(R u49 Z2528 49),Z3467⟩,⟨⟨Z764,(R Z4954 u86 86),Z764,Z764⟩,⟨(R Z1754 u38 38),(R (R Z7297 u16 16) u80 80),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R Z2757 u38 38),Z3758⟩,⟨⟨Z1044,Z5405,Z1044,Z1044⟩,⟨Z2057,(R (R Z7393 u16 16) u80 80),Z2057,Z2057⟩,Z2984,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u90 Z1342 90),Z5750,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2275 107),(R Z7658 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3208 u94 94) u110 110),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1385,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1385,Z1385⟩,⟨(R u109 Z2327 109),(R Z7826 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u90 Z501 90),(R (R Z4845 u8 8) u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1574,(R (R Z6766 u16 16) u80 80),Z1574,Z1574⟩,(R u113 Z2616 113),Z3575⟩,⟨⟨Z959,Z5010,Z959,Z959⟩,⟨Z1849,(R (R Z7328 u16 16) u80 80),Z1849,Z1849⟩,Z2843,Z3829⟩,⟨⟨Z1152,(R Z5497 u86 86),Z1152,Z1152⟩,⟨Z2177,(R Z7433 u64 64),Z2177,Z2177⟩,(R u127 (R u107 Z3042 107) 127),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4768 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1431,Z6394,Z1431,Z1431⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3321⟩,⟨⟨Z559,(R (R Z4865 u8 8) u72 72),Z559,Z559⟩,⟨(R u127 Z1614 127),Z6821,(R u127 Z1614 127),(R u127 Z1614 127)⟩,Z2664,Z3619⟩,⟨⟨Z995,(R Z5219 u86 86),Z995,Z995⟩,⟨Z1890,(R (R Z7345 u16 16) u80 80),Z1890,Z1890⟩,Z2875,Z3866⟩,⟨⟨Z1205,Z5653,Z1205,Z1205⟩,⟨(R u107 Z2226 107),(R Z7569 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3101,Z4208⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z4789 u8 8) u72 72),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u90 Z1453 90),Z6522,(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u113 Z2516 113),Z3417⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4894 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z7141 u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R u113 Z2712 113),Z3708⟩,⟨⟨Z1025,Z5353,Z1025,Z1025⟩,⟨Z2021,(R (R Z7370 u16 16) u80 80),Z2021,Z2021⟩,Z2957,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R Z1278 u26 26),Z5715,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2247 43),(R Z7632 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3158,(R Z4376 u87 87)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z4810 u8 8) u72 72) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,(R Z6626 u64 64),Z1503,Z1503⟩,(R u113 Z2550 113),Z3501⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4964 u86 86),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1771,(R (R Z7305 u16 16) u80 80),Z1771,Z1771⟩,Z2771,Z3762⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R (R Z5420 u86 86) u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u102 Z2078 102),Z7399,(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2989,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u90 Z1349 90),Z5805,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2297 45),(R Z7681 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3239 127),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z4736 u8 8) u72 72) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1409,(R (R Z6274 u16 16) u80 80),Z1409,Z1409⟩,(R u45 Z2335 45),(R u127 Z3299 127)⟩,⟨⟨(R u43 Z522 43),(R (R Z4850 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1580,(R (R Z6774 u16 16) u80 80),Z1580,Z1580⟩,Z2645,Z3589⟩,⟨⟨Z971,Z5027,Z971,Z971⟩,⟨Z1858,(R (R Z7332 u16 16) u80 80),Z1858,Z1858⟩,Z2850,Z3843⟩,⟨⟨Z1156,(R Z5522 u87 87),Z1156,Z1156⟩,⟨(R Z2203 u110 110),(R (R Z7460 u64 64) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3067,(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4773 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1435 u26 26),(R Z6458 u94 94),(R Z1435 u26 26),(R Z1435 u26 26)⟩,(R u49 Z2496 49),Z3325⟩,⟨⟨(R Z588 u16 16),(R (R Z4871 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1646 u16 16),(R (R Z7054 u16 16) u80 80),(R Z1646 u16 16),(R Z1646 u16 16)⟩,Z2672,Z3637⟩,⟨⟨Z1000,(R Z5226 u87 87),Z1000,Z1000⟩,⟨(R u102 (R u70 Z1973 70) 102),(R (R Z7357 u16 16) u80 80),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,Z2884,Z3875⟩,⟨⟨Z1214,Z5666,Z1214,Z1214⟩,⟨(R u107 Z2232 107),Z7574,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105,Z4236⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4795 u8 8) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1458,Z6550,Z1458,Z1458⟩,(R u113 Z2520 113),Z3434⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4899 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2719 113),Z3715⟩,⟨⟨Z1030,Z5368,Z1030,Z1030⟩,⟨Z2038,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2038,Z2038⟩,(R Z2971 u26 26),(R (R (R Z3995 u8 8) u72 72) u87 87)⟩,⟨⟨(R u90 Z1284 90),Z5721,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2251 43),Z7649,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3180 u64 64),(R Z4408 u87 87)⟩⟩,⟨⟨⟨Z459,(R (R (R Z4816 u8 8) u72 72) u87 87),Z459,Z459⟩,⟨(R Z1513 u94 94),Z6658,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2554 113),Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4977 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1801 43),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z2782 u86 86),Z3771⟩,⟨⟨Z1096,(R Z5451 u86 86),Z1096,Z1096⟩,⟨(R u102 Z2087 102),(R Z7414 u94 94),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2993,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1356 90) u94 94),Z5974,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 Z2301 45),(R Z7733 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 Z3246 127),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4741 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1413,Z6302,Z1413,Z1413⟩,Z2435,Z3303⟩,⟨⟨(R u107 Z545 107),(R (R Z4855 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1589,Z6779,Z1589,Z1589⟩,Z2649,Z3596⟩,⟨⟨(R Z984 u87 87),Z5199,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1879,(R (R Z7336 u16 16) u80 80),Z1879,Z1879⟩,(R Z2861 u64 64),Z3854⟩,⟨⟨Z1161,(R Z5533 u87 87),Z1161,Z1161⟩,⟨(R u43 Z2212 43),(R Z7492 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3077 u64 64),Z4100⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4779 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1442 90),Z6478,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u113 Z2508 113),Z3339⟩,⟨⟨(R Z614 u80 80),(R (R Z4883 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7064 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2676,Z3654⟩,⟨⟨Z1005,Z5258,Z1005,Z1005⟩,⟨(R u102 (R u70 Z1982 70) 102),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,Z2889,Z3881⟩,⟨⟨Z1245,Z5678,Z1245,Z1245⟩,⟨(R u107 Z2239 107),(R Z7597 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u127 (R u109 Z3134 109) 127),(R Z4324 u86 86)⟩⟩,⟨⟨⟨Z320,(R (R (R Z4801 u8 8) u72 72) u86 86),Z320,Z320⟩,⟨Z1468,(R Z6577 u94 94),Z1468,Z1468⟩,(R u49 Z2524 49),Z3462⟩,⟨⟨(R Z747 u16 16),Z4940,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7229 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2731,Z3724⟩,⟨⟨Z1039,Z5384,Z1039,Z1039⟩,⟨(R Z2048 u111 111),(R (R Z7386 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2978,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u90 Z1335 90),Z5734,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2271 107),(R Z7654 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3186,Z4478⟩⟩,⟨⟨⟨(R Z483 u26 26),(R (R (R Z4823 u8 8) u72 72) u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1517 u94 94),Z6690,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2558 113),Z3540⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4996,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z7320 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u127 Z2815 127),Z3797⟩,⟨⟨Z1102,(R Z5458 u86 86),Z1102,Z1102⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7420,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u43 Z3009 43),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z1361,Z6014,Z1361,Z1361⟩,⟨(R u45 Z2310 45),(R Z7772 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u127 (R Z3260 u111 111) 127),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4700,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1382,(R (R Z6234 u16 16) u80 80),Z1382,Z1382⟩,⟨(R u109 Z2324 109),(R (R Z7793 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u78 Z492 78),(R (R Z4842 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z6739 u94 94),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u113 Z2602 113),Z3559⟩,⟨⟨Z941,Z5003,Z941,Z941⟩,⟨Z1841,(R (R Z7325 u16 16) u80 80),Z1841,Z1841⟩,(R Z2836 u87 87),Z3817⟩,⟨⟨Z1113,(R Z5478 u86 86),Z1113,Z1113⟩,⟨Z2155,Z7429,Z2155,Z2155⟩,(R u107 Z3035 107),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4747 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1422,Z6374,Z1422,Z1422⟩,(R (R Z2460 u16 16) u64 64),Z3310⟩,⟨⟨(R u107 Z556 107),(R (R Z4862 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u127 Z1608 127),Z6801,(R u127 Z1608 127),(R u127 Z1608 127)⟩,Z2659,Z3616⟩,⟨⟨Z990,(R Z5211 u86 86),Z990,Z990⟩,⟨Z1887,(R (R Z7341 u16 16) u80 80),Z1887,Z1887⟩,Z2870,Z3862⟩,⟨⟨Z1201,(R Z5556 u87 87),Z1201,Z1201⟩,⟨(R u43 Z2223 43),(R Z7534 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3091,(R Z4196 u86 86)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4785 u8 8) u72 72) u87 87),Z187,Z187⟩,⟨(R u90 Z1450 90),Z6506,(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R u113 Z2513 113),Z3385⟩,⟨⟨(R u45 Z631 45),(R (R Z4890 u8 8) u72 72),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1669,(R Z7106 u64 64),Z1669,Z1669⟩,(R u49 Z2694 49),Z3684⟩,⟨⟨Z1018,Z5283,Z1018,Z1018⟩,⟨Z2017,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2017,Z2017⟩,Z2942,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R (R Z1253 u72 72) u86 86),Z5711,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u43 Z2244 43),(R (R Z7604 u64 64) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 (R u109 Z3147 109) 127),(R Z4358 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z4807 u8 8) u72 72) u86 86),(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,⟨Z1489,(R Z6594 u94 94),Z1489,Z1489⟩,(R u49 Z2530 49),Z3493⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4955 u86 86),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1755,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1755,Z1755⟩,Z2762,Z3759⟩,⟨⟨Z1065,Z5412,Z1065,Z1065⟩,⟨Z2066,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2066,Z2066⟩,(R u90 Z2985 90),(R (R Z4009 u8 8) u72 72)⟩,⟨⟨(R u90 Z1343 90),Z5774,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2276 107),(R (R Z7659 u64 64) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3209 u94 94) u110 110),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1397,(R (R Z6262 u16 16) u80 80),Z1397,Z1397⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7839 u64 64),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4846 u8 8) u72 72),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1575,(R (R Z6767 u16 16) u80 80),Z1575,Z1575⟩,(R u113 Z2617 113),Z3578⟩,⟨⟨Z960,Z5018,Z960,Z960⟩,⟨Z1850,(R (R Z7329 u16 16) u80 80),Z1850,Z1850⟩,Z2844,Z3830⟩,⟨⟨Z1153,(R Z5503 u86 86),Z1153,Z1153⟩,⟨Z2178,(R Z7455 u94 94),Z2178,Z2178⟩,(R u127 (R u107 Z3044 107) 127),(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1432,Z6434,Z1432,Z1432⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3322⟩,⟨⟨Z565,(R (R Z4866 u8 8) u72 72),Z565,Z565⟩,⟨(R u127 Z1617 127),Z6824,(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z2665,Z3620⟩,⟨⟨Z996,(R Z5223 u87 87),Z996,Z996⟩,⟨(R u45 Z1905 45),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2876,Z3868⟩,⟨⟨Z1206,Z5654,Z1206,Z1206⟩,⟨(R u107 Z2228 107),Z7570,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3102,Z4218⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4790 u8 8) u72 72),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u90 Z1454 90),(R Z6534 u94 94),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u113 Z2517 113),Z3418⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4895 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z7144 u64 64) u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u113 Z2713 113),Z3710⟩,⟨⟨Z1026,Z5360,Z1026,Z1026⟩,⟨Z2022,(R (R Z7372 u16 16) u80 80),Z2022,Z2022⟩,Z2958,(R (R Z3987 u8 8) u72 72)⟩,⟨⟨(R Z1279 u26 26),Z5718,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2248 43),(R Z7634 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3163,(R Z4386 u87 87)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R (R Z4811 u8 8) u72 72) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1504,Z6634,Z1504,Z1504⟩,(R u113 Z2551 113),Z3503⟩,⟨⟨(R Z776 u111 111),(R Z4968 u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u102 Z1774 102),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u102 Z2772 102),Z3763⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R Z5429 u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨Z2080,(R Z7402 u94 94),Z2080,Z2080⟩,(R u90 Z2990 90),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u90 Z1353 90),Z5814,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2298 45),(R Z7684 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 Z3241 127),Z4598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z4737 u8 8) u72 72) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1410,(R (R Z6278 u16 16) u80 80),Z1410,Z1410⟩,(R u45 (R u43 Z2383 43) 45),(R u127 Z3300 127)⟩,⟨⟨(R u43 Z525 43),(R (R Z4852 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1583,(R (R Z6775 u16 16) u80 80),Z1583,Z1583⟩,Z2646,Z3591⟩,⟨⟨Z972,Z5042,Z972,Z972⟩,⟨Z1862,(R (R Z7333 u16 16) u80 80),Z1862,Z1862⟩,Z2852,Z3845⟩,⟨⟨Z1158,(R Z5523 u87 87),Z1158,Z1158⟩,⟨(R Z2204 u110 110),(R Z7482 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3073 u64 64),Z4076⟩⟩,⟨⟨⟨Z139,(R (R Z4774 u8 8) u72 72),Z139,Z139⟩,⟨(R Z1437 u26 26),Z6462,(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R u49 Z2505 49),Z3326⟩,⟨⟨(R Z590 u16 16),(R (R Z4872 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1647 u64 64),(R (R Z7056 u16 16) u80 80),(R Z1647 u64 64),(R Z1647 u64 64)⟩,Z2673,Z3639⟩,⟨⟨Z1001,Z5247,Z1001,Z1001⟩,⟨(R u102 (R u70 Z1976 70) 102),(R (R Z7358 u16 16) u80 80),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,Z2886,Z3876⟩,⟨⟨Z1216,Z5669,Z1216,Z1216⟩,⟨(R u107 Z2233 107),Z7575,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3111 45),Z4240⟩⟩,⟨⟨⟨Z300,(R (R Z4796 u8 8) u72 72),Z300,Z300⟩,⟨Z1464,Z6554,Z1464,Z1464⟩,(R u113 Z2521 113),Z3437⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R Z4901 u8 8) u72 72),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7184 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2720 113),Z3716⟩,⟨⟨Z1031,Z5370,Z1031,Z1031⟩,⟨(R Z2043 u111 111),(R (R Z7377 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2972 u26 26),(R (R (R Z3996 u8 8) u72 72) u87 87)⟩,⟨⟨(R u90 Z1287 90),Z5722,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2252 43),(R Z7651 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3181 u64 64),(R Z4412 u87 87)⟩⟩,⟨⟨⟨Z463,(R (R (R Z4817 u8 8) u72 72) u87 87),Z463,Z463⟩,⟨(R Z1514 u94 94),Z6662,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2555 113),Z3524⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4991,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1802 43),(R (R Z7316 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2787,Z3773⟩,⟨⟨Z1097,(R Z5452 u86 86),Z1097,Z1097⟩,⟨(R u102 Z2089 102),Z7417,(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2999,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1358 90) u94 94),Z5986,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z7740 u64 64) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 Z3252 127),Z4612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4742 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1418,(R Z6314 u94 94),Z1418,Z1418⟩,(R Z2456 u64 64),Z3306⟩,⟨⟨(R u107 Z547 107),(R (R Z4856 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1601,Z6781,Z1601,Z1601⟩,Z2651,Z3601⟩,⟨⟨(R Z985 u87 87),Z5204,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1882,(R (R Z7337 u16 16) u80 80),Z1882,Z1882⟩,(R Z2864 u64 64),Z3858⟩,⟨⟨Z1162,(R Z5535 u87 87),Z1162,Z1162⟩,⟨(R u43 Z2213 43),(R Z7503 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3078 u64 64),Z4108⟩⟩,⟨⟨⟨Z165,(R (R Z4780 u8 8) u72 72),Z165,Z165⟩,⟨(R u90 Z1443 90),Z6482,(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u113 Z2509 113),Z3351⟩,⟨⟨Z615,(R (R Z4885 u8 8) u72 72),Z615,Z615⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z7065 u16 16) u80 80),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,Z2679,Z3656⟩,⟨⟨Z1007,Z5259,Z1007,Z1007⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,Z2892,(R (R Z3895 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5693,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2240 107),(R Z7599 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3137 109),(R Z4326 u86 86)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R (R Z4802 u8 8) u72 72) u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1471,(R Z6578 u94 94),Z1471,Z1471⟩,(R u49 Z2525 49),Z3463⟩,⟨⟨(R Z748 u16 16),Z4942,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7286 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2734,Z3733⟩,⟨⟨Z1040,Z5387,Z1040,Z1040⟩,⟨Z2049,(R (R Z7388 u16 16) u80 80),Z2049,Z2049⟩,(R u90 Z2979 90),(R (R Z4005 u8 8) u72 72)⟩,⟨⟨(R u90 Z1336 90),Z5738,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2272 107),(R Z7655 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3195,Z4480⟩⟩,⟨⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4824 u8 8) u72 72) u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1521,Z6694,Z1521,Z1521⟩,(R u49 Z2576 49),Z3545⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4997,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z7321 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u127 Z2818 127),Z3799⟩,⟨⟨Z1104,(R Z5459 u86 86),Z1104,Z1104⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7422 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3015 43),(R (R Z4031 u8 8) u72 72)⟩,⟨⟨Z1362,Z6022,Z1362,Z1362⟩,⟨(R u45 Z2311 45),(R Z7774 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u127 (R Z3261 u111 111) 127),Z4680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20909 ok20909)

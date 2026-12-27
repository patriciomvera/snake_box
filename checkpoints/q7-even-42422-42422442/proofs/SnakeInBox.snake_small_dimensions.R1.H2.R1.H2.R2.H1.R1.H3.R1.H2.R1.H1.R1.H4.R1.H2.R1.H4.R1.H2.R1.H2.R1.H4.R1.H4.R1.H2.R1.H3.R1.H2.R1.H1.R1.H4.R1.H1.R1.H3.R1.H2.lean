import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s20894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827140340645946) (lf 57349) (lf 57349)) (node (lf 97318121808009) (lf 139651667968076) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750412365) (lf 882795697656070180) (lf 53331750412365) (lf 53331750412365)) (lf 16443547861)) (node (node (lf 7379454317793767399556) (lf 9150503874056812068880) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288670225) (lf 116009215361044) (lf 3288670225) (lf 3288670225)) (node (lf 2023623) (lf 9002803831672416895012) (lf 2023623) (lf 2023623)) (lf 3285391)) (node (node (lf 1220629) (lf 864793387331960860) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 765699906710355976) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709890896033) (lf 7231979457584931782704) (lf 123709890896033) (lf 123709890896033)) (lf 3260741)) (node (node (lf 8191210140627843104918) (lf 139649252048936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 8707655913298387664908) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1117020816129425608) (lf 1008913528579162128))) (node (node (node (lf 7158066364012550996100) (lf 954875282128011340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 7527136373262611120182) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416017) (lf 882798996190953514) (lf 5436416017) (lf 5436416017)) (lf 2039929)) (node (node (lf 24740957888517) (lf 9371702677753190219800) (lf 24740957888517) (lf 24740957888517)) (node (lf 34638441930803) (lf 122606552809508) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368585) (lf 792724797640802342) (lf 14564368585) (lf 14564368585)) (lf 3391763)) (node (node (lf 10671562903) (lf 92369580261406) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 792708304966385672) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 9003083061446384140336) (lf 1876131) (lf 1876131)) (lf 3457359)) (node (node (lf 1008911880453079184) (lf 7379517379178834346028) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291179273090748661770) (lf 8707908114877520871436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9224444023324234301610) (lf 107212987154460))) (node (node (node (lf 13221601413) (lf 864770297587531792) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 9150539925943575281722) (lf 11611185293) (lf 11611185293)) (node (lf 1745107) (lf 1062947379332612146) (lf 1745107) (lf 1745107)) (lf 2056379)) (node (node (lf 10671480967) (lf 9150422813661565763608) (lf 10671480967) (lf 10671480967)) (node (lf 66524279136281) (lf 1071972721200316458) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608356753915930) (lf 8781442906086034505770) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473695)) (node (node (lf 720660063086346376) (lf 7600878300367170224158) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 8707529812508821061644) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8781695118660283990078) (lf 7315693605) (lf 7315693605)) (lf 3440993)) (node (node (lf 8412490009117514285188) (lf 9150593961442522431532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886871693) (lf 855771900063236116) (lf 130305886871693) (lf 130305886871693)) (lf 7449976937) (lf 918841536971112478))) (node (node (node (lf 40134926082057) (lf 116557896908816) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419471) (lf 9150539936938691559502) (lf 16040419471) (lf 16040419471)) (node (lf 729159) (lf 1071984265401319528) (lf 729159) (lf 729159)) (lf 1148555359906676926)) (node (node (lf 88520417992845) (lf 1144001175226662940) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819325083) (lf 122608297689144) (lf 12819325083) (lf 12819325083)) (node (lf 15101305045) (lf 8707746001783609655338) (lf 15101305045) (lf 15101305045)) (lf 3195187)) (node (node (lf 10478164980977407000588) (lf 9371810767442782191646) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 7674584201973245181964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 3359103)) (node (node (lf 22542605918217) (lf 136351925076026) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 8781442893991406600212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515) (lf 13825761358)))) (node (node (node (node (lf 1138821) (lf 1144021520219095098) (lf 1138821) (lf 1138821)) (node (lf 792726454291169416) (lf 139651802185806) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535523123217) (lf 1071946882005975076) (lf 44535523123217) (lf 44535523123217)) (lf 8121147447)) (node (node (lf 9597722763) (lf 864774695634042904) (lf 9597722763) (lf 9597722763)) (node (lf 12953460905) (lf 116008409301012) (lf 12953460905) (lf 12953460905)) (node (lf 1777753) (lf 8560090981101837107236) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 10182981044251920580612) (lf 900825483422728220) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216672799) (lf 1062937482117349384) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714698912) (lf 8781505959779352690736) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408201)) (node (node (lf 88521357598865) (lf 8265096200508301541416) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107132035269) (lf 7010564465713276665868) (lf 128107132035269) (lf 128107132035269)) (lf 1117020815994978472) (lf 878288798956634136))) (node (node (node (lf 2483101701) (lf 1144026468625399884) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 7822347328837284118582) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858316945) (lf 1071950180540858410) (lf 114912858316945) (lf 114912858316945)) (lf 8121032761)) (node (node (lf 918813498284261508) (lf 9150359763266782461976) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617327796375) (lf 950356289538883622) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 801731996895559718) (lf 16711950553) (lf 16711950553)) (lf 3424537)) (node (node (lf 10671546503) (lf 9150359766565317345310) (lf 10671546503) (lf 10671546503)) (node (lf 17114325175) (lf 8707655911099364409352) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 1098976173398360114) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 352291) (lf 9150404810258172526636) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 792721504877281294) (lf 1679437) (lf 1679437)) (lf 130307900154029) (lf 112161125400604))) (node (node (node (lf 1006706695) (lf 7084261372214724771856) (lf 1006706695) (lf 1006706695)) (node (lf 8707655931444491223180) (lf 9150485886046581620800) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 129753110380600) (lf 1744981) (lf 1744981)) (lf 2056437)) (node (node (lf 9346855575561) (lf 9150449835259330035736) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308769138242404392) (lf 116010288349232) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1728715) (lf 8560090984400371990570) (lf 1728715) (lf 1728715)) (lf 3195173)) (node (node (lf 972865490711134344) (lf 9371765731446508404766) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1663171) (lf 792721504743063564) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3211625)) (node (node (lf 10846928731713944436742) (lf 105565330604086) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130306155323533) (lf 1071944682177413140) (lf 130306155323533) (lf 130306155323533)) (lf 909393) (lf 1144021518340046878))) (node (node (node (lf 79791760605869319544422404) (lf 7084369458605781860368) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 855780697633505422) (lf 950352988990685192) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 581655) (lf 8707610890496253411364) (lf 581655) (lf 581655)) (lf 8523817057)) (node (node (lf 88520417976457) (lf 12482723868) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550758555) (lf 1062972120357503038) (lf 12550758555) (lf 12550758555)) (node (lf 1810645) (lf 7010564485504485965872) (lf 1810645) (lf 1810645)) (lf 3227961)) (node (node (lf 1279072873654419468) (lf 9371873817837565493278) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302198343) (lf 8707610877302113878028) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3473791)) (node (node (lf 31339370061861) (lf 113262583201856) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644899552838074382) (lf 882786895388934164) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007157) (lf 15033983072)))) (node (node (node (node (lf 1138823) (lf 918841539252813888) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 91270202982438) (lf 53331750395977) (lf 53331750395977)) (lf 16712130791)) (node (node (lf 11476787339) (lf 86871619387416) (lf 11476787339) (lf 11476787339)) (node (lf 11289668611578869858322) (lf 122606956314666) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973385241) (lf 1071946878650089508) (lf 5973385241) (lf 5973385241)) (lf 3293449)) (node (node (lf 116558434312338) (lf 954873077803057180) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691372703) (lf 8781388844198808289288) (lf 106115691372703) (lf 106115691372703)) (node (lf 876647) (lf 8781532981377116962864) (lf 876647) (lf 876647)) (lf 3244363)) (node (node (lf 123705863954577) (lf 102266124582956) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262142083443769540) (lf 855760899175546892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846266603) (lf 878307490654584856))) (node (node (node (lf 4630683653) (lf 1144050657881211000) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 7379562422871689527354) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556881) (lf 855780696961564720) (lf 123709085556881) (lf 123709085556881)) (lf 1121531563521933528)) (node (node (lf 1171471) (lf 109961363914776) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 116009885696042) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711884953) (lf 7231979452087373643814) (lf 16711884953) (lf 16711884953)) (lf 3391773)) (node (node (lf 1253401) (lf 116558836432926) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 1071931485487300616) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 8707908135768241799218) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599)) (node (node (lf 1400995) (lf 9371846803936382615596) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 8560090969007209201678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1957999) (lf 116561319460892))) (node (node (node (lf 11208302727) (lf 94567664025616) (lf 11208302727) (lf 11208302727)) (node (lf 12819243175) (lf 7822347334334842257472) (lf 12819243175) (lf 12819243175)) (node (lf 102762974726248130400632852) (lf 1044942876427747396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1941725)) (node (node (lf 26939175837705) (lf 9371900836136794882072) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576115755) (lf 1071972721602969648) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 882798990016839722) (lf 2056347) (lf 2056347)) (lf 3162407)) (node (node (lf 3959660571) (lf 7822257243650597011486) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 882793497290637324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3178869)) (node (node (lf 12282306727) (lf 123157516910646) (lf 12282306727) (lf 12282306727)) (node (lf 130306960629901) (lf 7010510426915794632724) (lf 130306960629901) (lf 130306960629901)) (lf 7315726385) (lf 1008913530458210348))) (node (node (node (lf 110511187435657) (lf 7379562399781945344016) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176328683662) (lf 950356287794053132) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1827033) (lf 765702100364902436) (lf 1827033) (lf 1827033)) (lf 8523620417)) (node (node (lf 97317584773257) (lf 13825064988) (lf 97317584773257) (lf 97317584773257)) (node (lf 1581229) (lf 8707493781512778776584) (lf 1581229) (lf 1581229)) (node (lf 1040479) (lf 9002812845468741419056) (lf 1040479) (lf 1040479)) (lf 3391803)) (node (node (lf 10551960982613777399822) (lf 94569274638376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486430125394151096454) (lf 7010528436916257636364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121032745) (lf 89619861569552)) (node (node (lf 31339370061833) (lf 139650862661696) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717199) (lf 8560145015501272629268) (lf 131405532717199) (lf 131405532717199)) (lf 13724918087124272316500) (lf 17047249022)))) (node (node (node (node (lf 1335435) (lf 1116999922857476160) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 7527109351664846848054) (lf 12550774955) (lf 12550774955)) (node (lf 53331750395921) (lf 792727003643379754) (lf 53331750395921) (lf 53331750395921)) (lf 17114783975)) (node (node (lf 1155085) (lf 8264852997332330070040) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 122608298491966) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901705) (lf 6494019617145101828134) (lf 8120901705) (lf 8120901705)) (lf 3408145)) (node (node (lf 2080579607) (lf 1008922871206674460) (lf 2080579607) (lf 2080579607)) (node (lf 140200686117023) (lf 8781397851398063046664) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 8781695110963702595632) (lf 1892581) (lf 1892581)) (lf 3539277)) (node (node (lf 123708011454617) (lf 123156845821996) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663051) (lf 8707718963693170966540) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 1008913529116033048))) (node (node (node (lf 11074084997) (lf 711647907975233552) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 9371810782835944980538) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322158224) (lf 1071953479075741744) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523833403)) (node (node (lf 113810124972175) (lf 123155503644696) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737953558553) (lf 950367284923760682) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 7010555475006696325162) (lf 680011) (lf 680011)) (lf 3522845)) (node (node (lf 10330573028832560988180) (lf 6863008537417445982238) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575601) (lf 6051198665889813790732) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 882809985133166648) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 10773348923201055662114) (lf 9371873825534146887724) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 130306155323595) (lf 765699907515662356) (lf 130306155323595) (lf 130306155323595)) (lf 140203773452495) (lf 878304192522305566))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040468623) (lf 9372062987713613070400) (lf 16040468623) (lf 16040468623)) (node (lf 8117540287063797563540) (lf 1044949473497514064) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523735103)) (node (node (lf 10035389073414974177288) (lf 864777994168942620) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11585104751532957843482) (lf 1062965522482430002) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321693) (lf 1098971775351849002) (lf 6510321693) (lf 6510321693)) (lf 3195179)) (node (node (lf 12550660251) (lf 7379562407478526738462) (lf 12550660251) (lf 12550660251)) (node (lf 125908377215173) (lf 6493992581253686394892) (lf 125908377215173) (lf 125908377215173)) (lf 16443547813) (lf 3449251)) (node (node (lf 8486322021408760414342) (lf 109963645616186) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854107422429315212) (lf 792714902036152340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 860209) (lf 12885426211))) (node (node (node (lf 7379382255801213173892) (lf 9371810759746200797200) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416605713) (lf 122604942196748) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023635) (lf 792723698129174564) (lf 2023635) (lf 2023635)) (lf 3162371)) (node (node (lf 82814444134824463330082835) (lf 17046683676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356244511) (lf 6567707497755597504520) (lf 35738356244511) (lf 35738356244511)) (node (lf 2089183) (lf 1044931877552980016) (lf 2089183) (lf 2089183)) (lf 3375425)) (node (node (lf 88521357582479) (lf 113260972589096) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259970569) (lf 792710503989641228) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915945) (lf 878304191582781456)) (node (node (lf 128104447402149) (lf 139651399532616) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 792723705108496420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443662549) (lf 1116999922186387510))))) (node (node (node (node (node (lf 155655) (lf 918841538850160698) (lf 155655) (lf 155655)) (node (lf 128104984289445) (lf 116562057658446) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465229) (lf 936838893184614436) (lf 5436465229) (lf 5436465229)) (lf 1117027414004498644)) (node (node (lf 2885787659) (lf 9371864802941729341456) (lf 2885787659) (lf 2885787659)) (node (lf 4362477585) (lf 87970863112212) (lf 4362477585) (lf 4362477585)) (node (lf 1630359) (lf 801730897383931940) (lf 1630359) (lf 1630359)) (lf 3293443)) (node (node (lf 46731190509587) (lf 1008908577555300380) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576148511) (lf 792721504474628104) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714764496) (lf 7674701315354766327856) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293509)) (node (node (lf 8191210140627843104910) (lf 7822257249148155150376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 8781442889593360089100) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1117020816129425576) (lf 1116982327450206224))) (node (node (node (lf 1089541) (lf 954875284275494988) (lf 1089541) (lf 1089541)) (node (lf 59926672416811) (lf 7600923349557583544374) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223377) (lf 936842191719497770) (lf 6510223377) (lf 6510223377)) (lf 8121131113)) (node (node (lf 42334217805837) (lf 94568200896536) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 950363985986175012) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885013) (lf 7010555472807673069606) (lf 16711885013) (lf 16711885013)) (lf 3277077)) (node (node (lf 12282175639) (lf 94568603549726) (lf 12282175639) (lf 12282175639)) (node (lf 17114325179) (lf 7010555456314998652936) (lf 17114325179) (lf 17114325179)) (node (lf 1925351) (lf 882803388063350834) (lf 1925351) (lf 1925351)) (lf 3539279)) (node (node (lf 1008911880453030032) (lf 7527091331768779194412) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893214411) (lf 8781695091172493295628) (lf 13893214411) (lf 13893214411)) (lf 1941613) (lf 1335324))) (node (node (node (lf 11074183301) (lf 900799095143366672) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 9371900854828492554298) (lf 15906218149) (lf 15906218149)) (node (lf 1728707) (lf 104464342564920) (lf 1728707) (lf 1728707)) (lf 17114816755)) (node (node (lf 13892837519) (lf 7379562404179991855128) (lf 13892837519) (lf 13892837519)) (node (lf 66524816023577) (lf 1098994318964588586) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810643) (lf 9002803834970951778346) (lf 1810643) (lf 1810643)) (lf 3490079)) (node (node (lf 7969714099905612644488) (lf 7822239229252087496734) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 614467) (lf 738678309214519308) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 8781713133058793504830) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 1026913085091496068) (lf 9371954890327439704108) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306155323589) (lf 882793497827508244) (lf 130306155323589) (lf 130306155323589)) (lf 909421) (lf 954870333990141982))) (node (node (node (lf 79790579942186610048679940) (lf 123154966773776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040583335) (lf 9371900865823608832078) (lf 16040583335) (lf 16040583335)) (node (lf 729111) (lf 1099005863165591656) (lf 729111) (lf 729111)) (lf 1148553160883421374)) (node (node (lf 97316511015053) (lf 11274616860) (lf 97316511015053) (lf 97316511015053)) (node (lf 12550824107) (lf 130856044576824) (lf 12550824107) (lf 12550824107)) (node (lf 15101305037) (lf 9003056036550084984874) (lf 15101305037) (lf 15101305037)) (lf 3326259)) (node (node (lf 1279072873654468628) (lf 9371846796239801221150) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670170696942895236) (lf 8707601870102859120652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577798375) (lf 3383707)) (node (node (lf 57727112241189) (lf 139650460008506) (lf 57727112241189) (lf 57727112241189)) (node (lf 100948774286038799349235726) (lf 801722101290909716) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243) (lf 13826023502)))) (node (node (node (node (lf 1204357) (lf 900825489529700416) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957412) (lf 123159530176596) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6510223439) (lf 1098968479770247204) (lf 6510223439) (lf 6510223439)) (lf 8523800631)) (node (node (lf 10403029131) (lf 954846689523630104) (lf 10403029131) (lf 10403029131)) (node (lf 12953460881) (lf 116009483894820) (lf 12953460881) (lf 12953460881)) (node (lf 6510288981) (lf 8707664933691781955620) (lf 6510288981) (lf 6510288981)) (lf 3178761)) (node (node (lf 117108257235077) (lf 927847081589604380) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405471) (lf 1071944681372106760) (lf 106115691405471) (lf 106115691405471)) (node (lf 1013431976446263456) (lf 9002866888664269963312) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424585)) (node (node (lf 106113677910169) (lf 9150593959243499175976) (lf 106113677910169) (lf 106113677910169)) (node (lf 128106595131529) (lf 7674647252368028483596) (lf 128106595131529) (lf 128106595131529)) (lf 7315742763) (lf 10939990040))) (node (node (node (lf 4630585349) (lf 1117009268907638868) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8265069186607118663734) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 1098971778305130538) (lf 123709085573321) (lf 123709085573321)) (lf 1121531563521933528)) (node (node (lf 918828891648401546) (lf 100065759117336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 855784546461073558) (lf 950356289807319082) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272217) (lf 8560090982201348735014) (lf 15101272217) (lf 15101272217)) (lf 3473689)) (node (node (lf 12282224791) (lf 100066161770526) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 8781442887394336833544) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 7231979458684443410482) (lf 1925315) (lf 1925315)) (lf 3473749)) (node (node (lf 417827) (lf 8264979109117012951084) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 6494001589552452780046) (lf 59928820162629) (lf 59928820162629)) (lf 15906676941) (lf 112163272884252))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (node (lf 11879669927) (lf 9371846814931498893376) (lf 11879669927) (lf 11879669927)) (node (lf 64327135043605) (lf 134151156957240) (lf 64327135043605) (lf 64327135043605)) (lf 2056429)) (node (node (lf 26939175854093) (lf 9371810764144247308312) (lf 26939175854093) (lf 26939175854093)) (node (lf 11511308765289750265880) (lf 122607358115888) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2056403) (lf 8707664936990316838954) (lf 2056403) (lf 2056403)) (lf 3260709)) (node (node (lf 972865490711117960) (lf 7084387480700872769566) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1613893) (lf 801728703997820940) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3309929)) (node (node (lf 10847144912192706764834) (lf 109963377180726) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130306960629957) (lf 6493992585651732906004) (lf 130306960629957) (lf 130306960629957)) (lf 909361) (lf 1144021519011135528))) (node (node (node (lf 79791760605869320014209030) (lf 7084387473004291375120) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1071961176731369638) (lf 1044909887320645640) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 974871) (lf 8781397866791225835556) (lf 974871) (lf 974871)) (lf 8523817025)) (node (node (lf 97316510998665) (lf 12885426204) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227823600260169882) (lf 720652915320127496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810637) (lf 7231925414389403238448) (lf 1810637) (lf 1810637)) (lf 3277113)) (node (node (lf 1302559) (lf 9150539910550412492830) (lf 1302559) (lf 1302559)) (node (lf 6912811079) (lf 6494019602851450667020) (lf 6912811079) (lf 6912811079)) (lf 15503777959) (lf 3506559)) (node (node (lf 26940786647049) (lf 116561118134336) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405666967755) (lf 936830091722686484) (lf 131405666967755) (lf 131405666967755)) (lf 66528306159701) (lf 16644333688)))) (node (node (node (node (lf 1204359) (lf 927847087293972544) (lf 1204359) (lf 1204359)) (node (lf 32438613270539) (lf 139653010145376) (lf 32438613270539) (lf 32438613270539)) (node (lf 5436448841) (lf 855775199403425830) (lf 5436448841) (lf 5436448841)) (lf 16712130743)) (node (node (lf 13624270987) (lf 7084261376612771282968) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 116010289201200) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288969) (lf 7674701308757696561188) (lf 6510288969) (lf 6510288969)) (lf 3326217)) (node (node (lf 116558232961156) (lf 1117004865827602460) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117047) (lf 6494001586253917896712) (lf 140200686117047) (lf 140200686117047)) (node (lf 942183) (lf 8707800048277673082928) (lf 942183) (lf 942183)) (lf 3375437)) (node (node (lf 123708011454623) (lf 105564659515436) (lf 123708011454623) (lf 123708011454623)) (node (lf 7969930299079227113608) (lf 882782497342423052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726091) (lf 900827138058944536))) (node (node (node (lf 4630814725) (lf 6198790635077291409424) (lf 4630814725) (lf 4630814725)) (node (lf 11611234469) (lf 7527136375461634375738) (lf 11611234469) (lf 11611234469)) (node (lf 123709085524113) (lf 882802294725836848) (lf 123709085524113) (lf 123709085524113)) (lf 136905708339416)) (node (node (lf 43432789811215) (lf 112160387203096) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974220062870) (lf 122606955462698) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761931) (lf 9002866883166711824422) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 31337759285257) (lf 123155906297886) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592313) (lf 8560145008904202862600) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 9003056040948131495986) (lf 1876069) (lf 1876069)) (lf 3473751)) (node (node (lf 1466531) (lf 9150503889449974857772) (lf 1466531) (lf 1466531)) (node (lf 100344827885064449117683724) (lf 9002812826777043746830) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8523735119) (lf 136352529055772))) (node (node (node (lf 13355835527) (lf 6715389541134645952528) (lf 13355835527) (lf 13355835527)) (node (lf 11879637135) (lf 9150512907644345892928) (lf 11879637135) (lf 11879637135)) (node (lf 134704738771141) (lf 1062957274937262148) (lf 134704738771141) (lf 134704738771141)) (lf 137455329968348)) (node (node (lf 44533509398541) (lf 9150593950447406153752) (lf 44533509398541) (lf 44533509398541)) (node (lf 67624193450035) (lf 1071979318672736304) (lf 67624193450035) (lf 67624193450035)) (node (lf 9224371956932425629850) (lf 1044928579018096682) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211559)) (node (node (lf 3959676955) (lf 8264979101420431556638) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943859833552900) (lf 1044923083876270092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3277173)) (node (node (lf 15503532199) (lf 136351656640566) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132676) (lf 6494019607249497178132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 893009) (lf 12215148598))) (node (node (node (lf 110512261177481) (lf 7527136352371890192400) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 1004399483322499084) (lf 1450033) (lf 1450033)) (node (lf 1777863) (lf 7010528450110397169700) (lf 1777863) (lf 1777863)) (lf 991329)) (node (node (lf 114910844690577) (lf 14227767324) (lf 114910844690577) (lf 114910844690577)) (node (lf 12886425772) (lf 720657313366704136) (lf 12886425772) (lf 12886425772)) (node (lf 778271) (lf 855780690384846896) (lf 778271) (lf 778271)) (lf 3440955)) (node (node (lf 10551960982613777367054) (lf 100066832859176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 8707628891700623392780) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 878288798419763216)) (node (node (lf 57728185999369) (lf 116561655005256) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 8707718968091217477652) (lf 131405532684431) (lf 131405532684431)) (lf 1675403390463279188) (lf 878304194132918326)))) (node (node (node (node (lf 1597579) (lf 1144021520621748288) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 9150422830154240180278) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436448785) (lf 801734202898137130) (lf 5436448785) (lf 5436448785)) (lf 17114783927)) (node (node (lf 24740957921293) (lf 9371657641756916432920) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376418857106) (lf 129756533358700) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973286937) (lf 6567806593440074252326) (lf 5973286937) (lf 5973286937)) (lf 3440913)) (node (node (lf 3691192343) (lf 1117009263874179100) (lf 3691192343) (lf 3691192343)) (node (lf 12819325111) (lf 6494019600652427411464) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 9003056039848619868208) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 123708011454609) (lf 136350985551916) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302231115) (lf 9002866868873060663308) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 1116999920173121560))) (node (node (node (lf 13221568645) (lf 756683904920027152) (lf 13221568645) (lf 13221568645)) (node (lf 11879686309) (lf 7822320309438543102010) (lf 11879686309) (lf 11879686309)) (node (lf 1008921229187940496) (lf 97867272749106) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089211)) (node (node (lf 13892722831) (lf 136349643374616) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023607) (lf 950373881993625642) (lf 66524816023607) (lf 66524816023607)) (node (lf 679963) (lf 7231916403891613597738) (lf 679963) (lf 679963)) (lf 3359007)) (node (node (lf 10330573028832560988168) (lf 7084369466302363254814) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575585) (lf 6493920523659648335884) (lf 12953575585) (lf 12953575585)) (node (lf 7047258149) (lf 1062953972912341048) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 10773348921001831055364) (lf 8265096202707324796972) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082829) (lf 792721505279934484) (lf 114912724082829) (lf 114912724082829)) (lf 17114718439) (lf 864780749256523806))) (node (node (node (lf 22541666230281) (lf 102264245534736) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819194023) (lf 7600977402648716738632) (lf 12819194023) (lf 12819194023)) (node (lf 9003002018649834406036) (lf 1062963872007028816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 115457101795695841518534718)) (node (node (lf 10035389090457605750796) (lf 900806791724777500) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11585104749883086422042) (lf 1062972119552196658) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820749) (lf 7674701312056231444522) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 12550627475) (lf 7527136360068471586846) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 6567779557548658819084) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 3187075)) (node (node (lf 1384489) (lf 112162668904506) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 7010555462912068419604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 663601) (lf 12886237248))) (node (node (node (lf 7379454313395251101828) (lf 7527172381168909221904) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288702993) (lf 950363984375562252) (lf 3288702993) (lf 3288702993)) (node (lf 1728663) (lf 7010555471708161441828) (lf 1728663) (lf 1728663)) (lf 3187075)) (node (node (lf 10403094675) (lf 864791188308672540) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 7010429355525432049672) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826975) (lf 1062946276330897456) (lf 1826975) (lf 1826975)) (lf 3547567)) (node (node (lf 105014166282391) (lf 116559507521576) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729796874249) (lf 7010555458514021908492) (lf 57729796874249) (lf 57729796874249)) (lf 136904835899593) (lf 864780748316999696)) (node (node (lf 97318121824393) (lf 116561923440716) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092016033906830) (lf 801730904363253796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114405) (lf 1144021519950659638))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870335869190202) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 123159127523406) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523155985) (lf 1044925284241702948) (lf 44535523155985) (lf 44535523155985)) (lf 2023543)) (node (node (lf 2885804043) (lf 9372062961325334003728) (lf 2885804043) (lf 2885804043)) (node (lf 11879686313) (lf 122606285127700) (lf 11879686313) (lf 11879686313)) (node (lf 2023575) (lf 7010564478907416199204) (lf 2023575) (lf 2023575)) (lf 3326211)) (node (node (lf 46731190542357) (lf 1116994970222805020) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705591) (lf 882793497022201864) (lf 69823216705591) (lf 69823216705591)) (node (lf 8302034753247350751392) (lf 8560145030894435418160) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3342661)) (node (node (lf 8191210140627843072142) (lf 7600923341861002149928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 9002803818478277361676) (lf 128107132035271) (lf 128107132035271)) (lf 1049465172316979368) (lf 1116999919636250640))) (node (node (node (lf 872488965) (lf 1008918479804039244) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 1044928582776586282) (lf 114912858317001) (lf 114912858317001)) (lf 8121131065)) (node (node (lf 112711552868493) (lf 7822194189957278826520) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638441930791) (lf 1004407181514620964) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 8707655927592038826022) (lf 14564368537) (lf 14564368537)) (lf 3375385)) (node (node (lf 10671546515) (lf 6715389548831227346974) (lf 10671546515) (lf 10671546515)) (node (lf 140200551866527) (lf 7231916385199915925512) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 1044932977064607794) (lf 1990887) (lf 1990887)) (lf 3375445)) (node (node (lf 303139) (lf 7600878308063751618604) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 738678309348737038) (lf 13758980235) (lf 13758980235)) (lf 7315742797) (lf 107214866432028))) (node (node (node (lf 13221666949) (lf 1116971880478375952) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 9150593969139103825978) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990867) (lf 107762877497400) (lf 1990867) (lf 1990867)) (lf 17114816747)) (node (node (lf 7600770206283894702214) (lf 7527136356769936703512) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524279021593) (lf 950357389721616432) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056413) (lf 801734195918815274) (lf 2056413) (lf 2056413)) (lf 3522847)) (node (node (lf 972865490711134356) (lf 8264961087021922041886) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1614019) (lf 747685508469276684) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 9003074061943710777406) (lf 7852564517) (lf 7852564517)) (lf 3539297)) (node (node (lf 1026915284114751620) (lf 9372062976718496792620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 1044923084413141012) (lf 114912724033677) (lf 114912724033677)) (lf 7449976881) (lf 1008913529518686238))) (node (node (node (lf 79791760533807327459983364) (lf 136349106503696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040386703) (lf 9371954912317672259668) (lf 16040386703) (lf 16040386703)) (node (lf 680007) (lf 1071986464424575084) (lf 680007) (lf 680007)) (lf 9408965512754617893054)) (node (node (lf 88520417992841) (lf 11543085084) (lf 88520417992841) (lf 88520417992841)) (node (lf 12550824091) (lf 130856849883192) (lf 12550824091) (lf 12550824091)) (node (lf 1843421) (lf 9003074050948594499626) (lf 1843421) (lf 1843421)) (lf 3178809)) (node (node (lf 1279072873654468620) (lf 9150503881753393463326) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172895966150788) (lf 6494001588452941152268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3408255)) (node (node (lf 31338833174537) (lf 109964048269376) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 7010564470111323176980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 900827140743299136) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 136353669906516) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412305) (lf 765703206855852070) (lf 53331750412305) (lf 53331750412305)) (lf 16712130803)) (node (node (lf 11476770955) (lf 1116976278524887064) (lf 11476770955) (lf 11476770955)) (node (lf 864788446778294416) (lf 122606553661476) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5973385289) (lf 855774093315080228) (lf 5973385289) (lf 5973385289)) (lf 3211529)) (node (node (lf 83572884127876) (lf 1116998268757737500) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117051) (lf 6493992579054663139336) (lf 140200686117051) (lf 140200686117051)) (node (lf 843877) (lf 8560172052492199690288) (lf 843877) (lf 843877)) (lf 3457353)) (node (node (lf 123705863954585) (lf 9372062974519473537064) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107668971721) (lf 8560090967907697573900) (lf 128107668971721) (lf 128107668971721)) (lf 7181262891) (lf 13087473688))) (node (node (node (lf 2483134469) (lf 1144030866671910996) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 9371900852629469298742) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085573265) (lf 801737501433020464) (lf 123709085573265) (lf 123709085573265)) (lf 136905708437736)) (node (node (lf 918828891447050372) (lf 102264782405656) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107989974220161190) (lf 1004399485335765034) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 9002812839971183280166) (lf 16711885001) (lf 16711885001)) (lf 3522841)) (node (node (lf 12282159239) (lf 102265185058846) (lf 12282159239) (lf 12282159239)) (node (lf 17114325151) (lf 7010564463514253410312) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 8707718984583891894322) (lf 1990851) (lf 1990851)) (lf 3539285)) (node (node (lf 1351843) (lf 9150422824656682041388) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 6567833601843698991118) (lf 59928551661581) (lf 59928551661581)) (lf 15906480301) (lf 113260637044764))) (node (node (node (lf 2617368583) (lf 7822176171160722800656) (lf 2617368583) (lf 2617368583)) (node (lf 11879669903) (lf 7600977398250670227520) (lf 11879669903) (lf 11879669903)) (node (lf 102762974726248130400632900) (lf 1062953976402378814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007277)) (node (node (lf 26939175854089) (lf 7822320290746845429784) (lf 26939175854089) (lf 26939175854089)) (node (lf 11511308769138242289688) (lf 950363986791481392) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1728667) (lf 9002812842170206535722) (lf 1728667) (lf 1728667)) (lf 3309861)) (node (node (lf 1269787) (lf 7379535385880762466334) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 87970325921804) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3285391)) (node (node (lf 10847144904496058220550) (lf 113261912113206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 738671706507608084) (lf 121509793800333) (lf 121509793800333)) (lf 893033) (lf 11544059948))) (node (node (node (lf 79791760605869320014209028) (lf 8264979093723850162192) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1071961176731369614) (lf 950340894631034892) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 103367511432038938879508502) (lf 6494019616045590200356) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1040481)) (node (node (lf 114909770817677) (lf 13422362652) (lf 114909770817677) (lf 114909770817677)) (node (lf 1581243) (lf 6051162634893771505672) (lf 1581243) (lf 1581243)) (node (lf 794719) (lf 8707664940288851722288) (lf 794719) (lf 794719)) (lf 3326265)) (node (node (lf 10551960965571011592206) (lf 9371900839435329765406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4899528711) (lf 6567806579146423091212) (lf 4899528711) (lf 4899528711)) (lf 1908841) (lf 3539327)) (node (node (lf 31338833158153) (lf 123158187999296) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300559) (lf 1044916484390191124) (lf 114912858300559) (lf 114912858300559)) (lf 66528306045013) (lf 16644595832)))) (node (node (node (node (lf 1597575) (lf 954870336271843392) (lf 1597575) (lf 1597575)) (node (lf 10994736873683535806474) (lf 139654620758136) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388905489) (lf 1044926383753330726) (lf 44535388905489) (lf 44535388905489)) (lf 17114783987)) (node (node (lf 11476885643) (lf 7526983234382605828120) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 122607358967856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967257) (lf 8560145024297365651492) (lf 8120967257) (lf 8120967257)) (lf 3293455)) (node (node (lf 116558434312324) (lf 954876376337989660) (lf 116558434312324) (lf 116558434312324)) (node (lf 12953575583) (lf 7010510420318724866056) (lf 12953575583) (lf 12953575583)) (node (lf 942115) (lf 8781587024572645507120) (lf 942115) (lf 942115)) (lf 3391821)) (node (node (lf 106113677861009) (lf 112161729380396) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262138234951729288) (lf 1062926485121597452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059) (lf 918841536568459288))) (node (node (node (lf 9463472261) (lf 83572547584016) (lf 9463472261) (lf 9463472261)) (node (lf 11611234445) (lf 7600923351756606799930) (lf 11611234445) (lf 11611234445)) (node (lf 941365585509941392) (lf 1044931881311469616) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905574121688)) (node (node (lf 9961593089371192508422) (lf 113259898847256) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076653868811560468630) (lf 950363986388828202) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 6567833617236861780010) (lf 1007709) (lf 1007709)) (lf 3473693)) (node (node (lf 10330428896601853558792) (lf 136350046027806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543153) (lf 8707718961494147710984) (lf 4362543153) (lf 4362543153)) (node (lf 7315726437) (lf 8781713126461723738162) (lf 7315726437) (lf 7315726437)) (lf 3359067)) (node (node (lf 1351717) (lf 9371864818334892130348) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 738678309751390228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773485263) (lf 139651063988252))) (node (node (node (lf 13356032135) (lf 9150359758868735950864) (lf 13356032135) (lf 13356032135)) (node (lf 16040468647) (lf 9371873836529263165504) (lf 16040468647) (lf 16040468647)) (node (lf 134704470204565) (lf 1071964474192019524) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 44533509398537) (lf 10603446300) (lf 44533509398537) (lf 44533509398537)) (node (lf 67624193450027) (lf 1098994319367241776) (lf 67624193450027) (lf 67624193450027)) (node (lf 1810525) (lf 1062942977796014122) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 10671579283) (lf 9150422816960100646942) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 1062937482385784844) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3342709)) (node (node (lf 12282290311) (lf 139650191573046) (lf 12282290311) (lf 12282290311)) (node (lf 8117504253868195217548) (lf 765693304271880212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 892977) (lf 13087719478))) (node (node (node (lf 110512261243017) (lf 7600923328666862616592) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055115281) (lf 76971384438796) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023641) (lf 8707628904894762926116) (lf 2023641) (lf 2023641)) (lf 991297)) (node (node (lf 1204243) (lf 15033171996) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 6272559592575707807752) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 882802288551723056) (lf 1843423) (lf 1843423)) (lf 3506491)) (node (node (lf 86441664369572064459407374) (lf 102265856147496) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120453701) (lf 9002776796880513089548) (lf 44535120453701) (lf 44535120453701)) (lf 108807751456828358694338600) (lf 10939924496)) (node (node (lf 97318121824421) (lf 123158724870216) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297862) (lf 747687708834709540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1675405039932047444) (lf 864791194952532022)))) (node (node (node (node (lf 1335443) (lf 1117002671837872200) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9371783759039157452854) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 93469226237994) (lf 6510223433) (lf 6510223433)) (lf 16577781943)) (node (node (lf 42333143965709) (lf 92369177608216) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 129757338665068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901657) (lf 765703199876530214) (lf 8120901657) (lf 8120901657)) (lf 3457297)) (node (node (lf 3691241495) (lf 1144030862041055260) (lf 3691241495) (lf 3691241495)) (node (lf 105015911309471) (lf 765686707202113544) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 8781713125362212110384) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 864779649745617040) (lf 139649520484396) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5167996939) (lf 8560172032700990390284) (lf 5167996939) (lf 5167996939)) (lf 16846250155) (lf 1144021517937393688))) (node (node (node (lf 10000375941) (lf 9663905808) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 9150503897146556252218) (lf 11879686285) (lf 11879686285)) (node (lf 696403) (lf 855781796473192498) (lf 696403) (lf 696403)) (lf 2056435)) (node (node (lf 10671480971) (lf 139648178307096) (lf 10671480971) (lf 10671480971)) (node (lf 31339772715033) (lf 1044951123436044330) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 8560081977201117233194) (lf 614427) (lf 614427)) (lf 3408159)) (node (node (lf 10330573028832560971784) (lf 7379517371482252951582) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953460897) (lf 7010429357724455305228) (lf 12953460897) (lf 12953460897)) (node (lf 7852630117) (lf 1062977062656868408) (lf 7852630117) (lf 7852630117)) (lf 3375457)) (node (node (lf 774711505958748292) (lf 9150539918246993887276) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130305886871749) (lf 801728704534691860) (lf 130305886871749) (lf 130305886871749)) (lf 17114718415) (lf 878307491057238046))) (node (node (node (lf 40133852274697) (lf 105562780467216) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040419495) (lf 7822347338732888768584) (lf 16040419495) (lf 16040419495)) (node (lf 9002984002601856041108) (lf 1071971071261786192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555360443678942)) (node (node (lf 10035389090457605750792) (lf 954849988058529820) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819325107) (lf 104459175182392) (lf 12819325107) (lf 12819325107)) (node (lf 6241820701) (lf 8707718980185845383210) (lf 6241820701) (lf 6241820701)) (lf 3309867)) (node (node (lf 837756402512576650) (lf 7600923336363444011038) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172896167502018) (lf 738667308461096972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274535) (lf 3219847)) (node (node (lf 26940786663461) (lf 116560715481146) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523139655) (lf 8560081965106489327636) (lf 44535523139655) (lf 44535523139655)) (lf 1990771) (lf 12885450816))) (node (node (node (lf 7379454317793297612932) (lf 7600959357463881646096) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416572945) (lf 1004407179904008204) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023647) (lf 8707655926492527198244) (lf 2023647) (lf 2023647)) (lf 3195139)) (node (node (lf 12013707411) (lf 1008906378532012060) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211743) (lf 8781316786604770230280) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1071953475719856176) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 105014031999119) (lf 123156577386536) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485877828) (lf 7674638245168773726220) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136904835899561) (lf 878307490117713936)) (node (node (lf 128104984289447) (lf 123158993305676) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 90170691354660) (lf 1712209) (lf 1712209)) (lf 16712114389) (lf 864793393975787578))))) (node (node (node (node (node (lf 1106053) (lf 1008913531397734458) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 136353267253326) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465225) (lf 1062939682751217700) (lf 5436465225) (lf 5436465225)) (lf 8523817079)) (node (node (lf 5033517067) (lf 10200776728) (lf 5033517067) (lf 5033517067)) (node (lf 11879686289) (lf 950352989795991572) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002143725928598) (lf 7674647265562168016932) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3350935)) (node (node (lf 46731190509573) (lf 1144016568389681180) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823216705567) (lf 1044923083607834632) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764448) (lf 8707718983484380266544) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375433)) (node (node (lf 8191210140077751713934) (lf 9371846801737359360040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 801717703244398604) (lf 128106595147913) (lf 128106595147913)) (lf 1117020816129196200) (lf 1144021517400522768))) (node (node (node (lf 1409359877) (lf 1117004870861127756) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 9371810780636921724982) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573325) (lf 1062942981286101034) (lf 123709085573325) (lf 123709085573325)) (lf 66528306077753)) (node (node (lf 774698310208405636) (lf 8264916047727113371672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307680295) (lf 950352991003951142) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 8781442903887011250214) (lf 15101272265) (lf 15101272265)) (lf 3408153)) (node (node (lf 12282159251) (lf 8264916051025648255006) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 8560081958509419560968) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 1062947375842525234) (lf 1892547) (lf 1892547)) (lf 3391829)) (node (node (lf 319523) (lf 8264961094718503436332) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 765699907113009166) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315497005) (lf 107215269134364))) (node (node (node (lf 13221798021) (lf 86871082516496) (lf 13221798021) (lf 13221798021)) (node (lf 15906218125) (lf 9372062984415078187066) (lf 15906218125) (lf 15906218125)) (node (lf 1728659) (lf 127554087092280) (lf 1728659) (lf 1728659)) (lf 17114816699)) (node (node (lf 1187857) (lf 7600923333064909127704) (lf 1187857) (lf 1187857)) (node (lf 11511056563710617518104) (lf 1004400585250062384) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810587) (lf 7010564482205951082538) (lf 1810587) (lf 1810587)) (lf 3178789)) (node (node (lf 972861642219094152) (lf 9150404802561591132190) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 765699906978791436) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9003074085033454960744) (lf 6778560549) (lf 6778560549)) (lf 3309923)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1062937482922655764) (lf 121510062301325) (lf 121510062301325)) (lf 909417) (lf 1116999920575774750))) (node (node (node (lf 79791760605864921497911300) (lf 139647641436176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583311) (lf 9372062998708729348180) (lf 16040583311) (lf 16040583311)) (node (lf 974919) (lf 1099008062188847212) (lf 974919) (lf 974919)) (lf 1040505)) (node (node (lf 97316511015049) (lf 12214255644) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845856947) (lf 1062965523287736382) (lf 16845856947) (lf 16845856947)) (node (lf 14832804045) (lf 801737494453698608) (lf 14832804045) (lf 14832804045)) (lf 3211577)) (node (node (lf 10478164980977407000588) (lf 9371864810638310735902) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 747674507715854348) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 3441023)) (node (node (lf 57728185999399) (lf 112163071557696) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 855765297222058004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224480056519836713138) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 918839888039215168) (lf 1597573) (lf 1597573)) (node (lf 1044931881915941000) (lf 139652204838996) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465169) (lf 792724804620124198) (lf 5436465169) (lf 5436465169)) (lf 17114800375)) (node (node (lf 13624254603) (lf 1143997876691763224) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 116009886548010) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1062939679261130788) (lf 8120901717) (lf 8120901717)) (lf 3227913)) (node (node (lf 954846693886673028) (lf 1144019866924613660) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575607) (lf 8707601867903835865096) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 8707746005082144538672) (lf 876645) (lf 876645)) (lf 3539273)) (node (node (lf 106113677910161) (lf 100067101294636) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035209) (lf 8707664920497642422284) (lf 128107132035209) (lf 128107132035209)) (lf 16040960235) (lf 878304192119652376))) (node (node (node (lf 2483200005) (lf 1144037463741677664) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 9150593966940080570422) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556937) (lf 96767761121328) (lf 123709085556937) (lf 123709085556937)) (lf 136905708437720)) (node (node (lf 918828891648401540) (lf 105563317338136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974220161174) (lf 950357389318963242) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564270233) (lf 1062940778772758566) (lf 14564270233) (lf 14564270233)) (lf 3375389)) (node (node (lf 6715326495144419672198) (lf 105563719991326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9371810785588751548574) (lf 1062924286098341896) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1597603) (lf 9002866889763781591090) (lf 1597603) (lf 1597603)) (lf 3359063)) (node (node (lf 1368227) (lf 9150485875051465343020) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 7010555459613533536270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1067481769849749676) (lf 116559171977244))) (node (node (node (lf 9597689991) (lf 9371702673355143708688) (lf 9597689991) (lf 9597689991)) (node (lf 16040468651) (lf 9150503900445091135552) (lf 16040468651) (lf 16040468651)) (node (lf 102762089264516544363790356) (lf 936856485370658884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007261)) (node (node (lf 44531361898505) (lf 9150539907251877609496) (lf 44531361898505) (lf 44531361898505)) (node (lf 1531963) (lf 1004407182319927344) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 855777391849963562) (lf 2056395) (lf 2056395)) (lf 3326245)) (node (node (lf 2080612379) (lf 7527109338470707314718) (lf 2080612379) (lf 2080612379)) (node (lf 97926681079912863791333380) (lf 855771899526365196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3482023)) (node (node (lf 88859811120682653817520134) (lf 116560447045686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 6494001592850987663380) (lf 130305886822541) (lf 130305886822541)) (lf 7315726417) (lf 13087637548))) (node (node (node (lf 92919001391241) (lf 9150422809263519252496) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176731336846) (lf 950352989259120652) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1777875) (lf 6567806592340562624548) (lf 1777875) (lf 1777875)) (lf 1040449)) (node (node (lf 114910844559501) (lf 13690830876) (lf 114910844559501) (lf 114910844559501)) (node (lf 1532077) (lf 6493884492663606050824) (lf 1532077) (lf 1532077)) (node (lf 778319) (lf 8781451916583824146480) (lf 778319) (lf 778319)) (lf 3359035)) (node (node (lf 10551960982613777399830) (lf 9150593953745941037086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 765688906225369100) (lf 13893181639) (lf 13893181639)) (lf 8121032777) (lf 878285499884830736)) (node (node (lf 57728185999397) (lf 136352327729216) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967695) (lf 1062930883168108564) (lf 131405666967695) (lf 131405666967695)) (lf 1675405039932162148) (lf 17046986878)))) (node (node (node (node (lf 1204363) (lf 1008913531800387648) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 7084387493895012302902) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223437) (lf 1062940782262845478) (lf 6510223437) (lf 6510223437)) (lf 16577880247)) (node (node (lf 13624500363) (lf 7822131139562495524888) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 116011228725310) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288921) (lf 8707718976887310499876) (lf 6510288921) (lf 6510288921)) (lf 3375377)) (node (node (lf 1237015) (lf 1117005965339246620) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 8707610875103090622472) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 8707908134668730171440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 123705863905425) (lf 116559775957036) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443769480) (lf 1098955282677432332) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846282987) (lf 954870333587488792))) (node (node (node (lf 10000343173) (lf 7084234350616960499728) (lf 10000343173) (lf 10000343173)) (node (lf 15906218155) (lf 9150449853951027707962) (lf 15906218155) (lf 15906218155)) (node (lf 1008921229322190992) (lf 1062946279820984368) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056315)) (node (node (lf 10671497359) (lf 116558433779736) (lf 10671497359) (lf 10671497359)) (node (lf 35737953558569) (lf 1004407181917274154) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 792726996664057898) (lf 761883) (lf 761883)) (lf 3490077)) (node (node (lf 10330573011789929414664) (lf 139648580960286) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047669808) (lf 720657313635139596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852597349) (lf 9003074055346641010738) (lf 7852597349) (lf 7852597349)) (lf 3391835)) (node (node (lf 24741763391493) (lf 9150512896649229615148) (lf 24741763391493) (lf 24741763391493)) (node (lf 100344827939109294114897932) (lf 747685509006147604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718443) (lf 10940039198))) (node (node (node (lf 1122313) (lf 9371720687753653223440) (lf 1122313) (lf 1122313)) (node (lf 16040583345) (lf 9371900858127027437632) (lf 16040583345) (lf 16040583345)) (node (lf 9003002018649834406084) (lf 1098986071956291652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833407)) (node (node (lf 10035244958226898321416) (lf 819741997224149020) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11585104751532957909018) (lf 1099000916437008432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321749) (lf 1071950177184972842) (lf 6510321749) (lf 6510321749)) (lf 3162411)) (node (node (lf 10671579275) (lf 9371783745845017919518) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 6272631652368769122316) (lf 112713432342661) (lf 112713432342661)) (lf 16443547845) (lf 3252619)) (node (node (lf 15503646887) (lf 105565599039546) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 6567833605142233874452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 860241) (lf 13087752250))) (node (node (node (lf 6198790635083801870468) (lf 9150449830861283524624) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703017) (lf 116007872430092) (lf 3288703017) (lf 3288703017)) (node (lf 1777815) (lf 6567833613938326896676) (lf 1777815) (lf 1777815)) (lf 794689)) (node (node (lf 3422724115) (lf 16643981340) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244535) (lf 6493920521460625080328) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827023) (lf 936845484885475376) (lf 1827023) (lf 1827023)) (lf 3350935)) (node (node (lf 105014166282395) (lf 112161460944936) (lf 105014166282395) (lf 105014166282395)) (node (lf 44535120437257) (lf 6567833600744187363340) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915977) (lf 13087408144)) (node (node (lf 92919941079177) (lf 136352864600136) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 765702107344224292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114419) (lf 878307492667850806)))) (node (node (node (node (lf 1597587) (lf 1144024269602144328) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 7379562420672666271798) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 855777398426681386) (lf 53331750363153) (lf 53331750363153)) (lf 9372063017957968363702)) (node (node (lf 42334217707533) (lf 8264898033328603856920) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 116009483042852) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 6567833615037838524454) (lf 15101272277) (lf 15101272277)) (lf 3522833)) (node (node (lf 10268893331) (lf 1144050653250650140) (lf 10268893331) (lf 10268893331)) (node (lf 140200551866551) (lf 6567833598545164107784) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876163) (lf 9003074054247129382960) (lf 1876163) (lf 1876163)) (lf 3440975)) (node (node (lf 1008894837821472912) (lf 6863008545114027376684) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302214667) (lf 8707800028486463782924) (lf 5302214667) (lf 5302214667)) (lf 15772246187) (lf 89620801110044))) (node (node (node (lf 11074117765) (lf 837748699420655632) (lf 11074117765) (lf 11074117765)) (node (lf 15906250925) (lf 9371864826031473524794) (lf 15906250925) (lf 15906250925)) (node (lf 679955) (lf 1044932980823097394) (lf 679955) (lf 679955)) (lf 2056427)) (node (node (lf 13892706443) (lf 7822257240352062128152) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136297) (lf 1062965521945559082) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007643) (lf 8707655929791062081578) (lf 1007643) (lf 1007643)) (lf 3440927)) (node (node (lf 88520954912905) (lf 7527091324072197799966) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624206496) (lf 7674512144379207122956) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693637) (lf 1071986461069115448) (lf 7315693637) (lf 7315693637)) (lf 3408225)) (node (node (lf 1026915284316102818) (lf 9371900847131911159852) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 112713566560397) (lf 87970862792724) (lf 112713566560397) (lf 112713566560397)) (lf 1144045712696983758) (lf 900827138461597726))) (node (node (node (lf 40134926016521) (lf 109960827043856) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583339) (lf 9150539933640156676168) (lf 16040583339) (lf 16040583339)) (node (lf 9003002017000365523092) (lf 1062977066146562152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443547838)) (node (node (lf 10035389090457605734408) (lf 1116979577059786780) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12819325099) (lf 116011227922488) (lf 12819325099) (lf 12819325099)) (node (lf 6241755165) (lf 9002866885365735079978) (lf 6241755165) (lf 6241755165)) (lf 3162419)) (node (node (lf 1279038238836817932) (lf 9150449838557864919070) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 7010501415318493364236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927719) (lf 3416479)) (node (node (lf 31338833174565) (lf 123157785346106) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028331806735) (lf 8707655917696434176020) (lf 61028331806735) (lf 61028331806735)) (lf 7852679219) (lf 13087801408))) (node (node (node (lf 7379454317793767399558) (lf 7600977371862391160848) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362477609) (lf 950352989393338382) (lf 4362477609) (lf 4362477609)) (node (lf 1826967) (lf 8781442902787499622436) (lf 1826967) (lf 1826967)) (lf 3252619)) (node (node (lf 12013756563) (lf 1116992771199516700) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 738678308946083848) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 1098975073886732336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195205)) (node (node (lf 8191075032088930599054) (lf 136350717116456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135164195684672269221896) (lf 8560081960708442816524) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136904835670185) (lf 918841536031588368)) (node (node (lf 128104447402121) (lf 136353133035596) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523156041) (lf 855774099891798052) (lf 44535523156041) (lf 44535523156041)) (lf 136905641205973) (lf 878307492936286266))))))
set_option maxRecDepth 524288 in
private def p20894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c410d43f989ee0fe21fac4f707e90fee27b83fa8ccb13e4332465d89f21972330c4f90cc10a6e0d9829a853b06cc14e429983660a6214ac1b305290a5e0d982969a9306cc6a4476b82461daa0c2c4fb030905fe27d817e9aab13ec6aa418189f606020c1c4fb0305197e27c865e8cc713e4331431d863a37da057c1b1015d025e0d880969ac3129c6b04d5d89f635720c3c4fb030d38b60b684bd07c538ae1d183d69c5300d403b4e278a4a160a1acc4410c020d626d1c6191b45389631d86e49c471bc435e4e218c1e18ca384c7090e29387e09181469c2713e43238e129c3b1c9c1be4e1b8242377209acd950269362e0c68d8a9b2313d40c68d909c3313cc08c816e9b8713740828dc28e1718fc31e85308df71d6438546b98df61ae270bc6130c651b9627d832b0dc9113e21e844e9c2b02740b24e138646197a708c4dd1b5f04146d74e0f86d20e026f8c4df1be135f62518d7c9b5313746d44e0d896218ba705c60f0c5d38261a6837c8d07001439d86829c0f046409c4e0590ae02744da49a390a602744d14d4d89e60c246a6431f89f20c7a701c0710281380635886988d3f1bec34f471b8ec61c6a09ec08b006a029a09ac13d08c604d26ffc4e51bd313d40c68de899fb196467e4d7d888235f26fec09d080a036a2b5c4410ad537ee23b84850c5d115e275865286b30d6422b4d7d8bfa35f26fcc0b7034537862488de09ad304140b146a98d5235a40b04df789f604ac0ac81869beb15bc1c04df3890612041574df1813a0582156c3a309a50aae1558485055937be30d8dba9b1713ec6c54ded89ea37a2189c4f90c76186c189865e8de31d7c3784deb887a0d342264de98956141a6f3c5b71bc91cbe3b1872f08d9379630a86190a611da63b487218e9e1c826f1c05d0275378608281389bbf13d46cd4ddd89f60c946aa4ddb8aca16126ecc6130c5d375e02e8136861713ec1854dd58926107c27f430b861635526e9c0bb084937462d8826c8eab11043aa46c58df61b126e7c7411b9b1d643544dcb88da1a943b1872e9b7313e418c818109a2197a35dcdb90d75372632286430a6102b601e810d002e02b26c0c4411b01116e220845a9b8f110422b4dc581fa0a526e1c15102c536560b18d5f8d621a9a040c14f023236540b7407f9abe04e2003c07f000e02026e0c5610a9216126dfc1051b5310f46d44dbd8c1e36ee27c863b0cbd36e63b1873c9b6f13ec188812b030136862588da09b5f124421e8dae8ec31d8c3b04db5819205826c5c31d0256355218fc31f1b1536ae27a8daa9b6713cc17c815302dd36c6145833e8e4f1c9c384c75f0e1136962588da48e531d643944daf88a204e46d6c7270ebe1a9a6d5c4a91b3536a62288da78e521d6435981629b4b062c09081449b47158432e4da1824605126cfc0b301b936762fb85fb0a611b0e3a186c28d631d7c3584d9b89ca141a6ccc1230c360aba6cbc14f1aae36560b18d938d761d8c3574d91824235526c7c4a30c5d36360ab81808ad7139c1aa84588ad315ac2b484869b17191c372c61b0cbd1b6601e80ac8daf023405346d18a92160a2c9c54b0b0508d60d8808d046a086a11cc0e3014d02be2ca808d0472086a04ac09509a502ae0558009015d144625684868a1f069437286eb0eb61d3436886cb039607242868001037508560d98592837301340d2850f039a143428881b90dae0852287c1a50da21b4c3ad875d0d8e1b640dc850f04291b9e16486c90eba1b9a10ac08504291d56270845a877f134c04583bf01591b5e36b86c68e071cec38143d1815a0f061e083d109a51a1e1a0844b06a118d634387548c5b18b423a86349b13153c6c346798cf2001233ec67d0009352e328864b01150d961a283cf06c91b7e1a0854308960d4a1e5c1ad1a950ef61e583bd09a51ab63ad86de8d131a24356487f868a0d9202ac055090d1d4e2b085848d470d041a985f30d031c0433dc74d0ea5042607b85df03561bf4380867b0d021b7c351875302120a4a2f8c2c10be104262f882c1021109060d6803f048206f243ec559037f06b40df46d5835a21fa33fc1ad10f9164e07e8a5a8acf1d6c36843f38cfe1b52029c34700a60fcc2b383708b2316442c984d2838b06b42ac85e1038a002c14c4d87835a07126c2c345008e156c1b04d83868a011c2ad83629b03128c22e4d7f835a153c0df46d78eb61b5a370c75d0dc10f6e27583da9afb13a422d4a5b8bc20a6a2cfc1ad008e156c0e040978b3e025c10d487f8ab2178414d800b038921f614a8297001614740e2487b8ec61aea386c5530ca51626386842108261622386c70d0b12100c43e470d8836103c52d458990fe101c43d45878e9e1c3228cc5890a32161a6bdc4f50952141a6bcc4f5084e0e8c1fb4d778b3216fa6bac157004116662cc859709a535ce25781469ae312bc0a44d6f8ebe1c9a6b6c4dd089e05846b5c7291ad31d643594d678d621d7c39f4d6587360ec2212c4f706de0e8c21283f69ac7191c3304d6189ea10bc27185029abf1aec3b186a48ed712c40a4414b8d861d0c3b54141829611dc0a042e985d2025410d4d5d824a05540c34d5b8a9616026acc5ab0a61355e279814f1aa135560ac81809aa71fb43f585309aa30bf46a64d4f917627bc15c89d29a9b04740b7408b8116023c2694d4b808607126a4c0fd0531) (ReplayFast.packedGroup 6 0x46442b885310aa26a44d084a900ba1d04354813690af041426e830901010a4e0c989230922041427284dd0336053c08c82930c42215c4548855134201746b68625026922a60a7810509ba229e6ca8e6690af041426e8d95133d215608c814f094e140c3a0842b02c2215c4d242938232124408284e509ba215414989a9114a26bc02e81370d4a0bb443d8e75135922960a784a71ac2140c4d9842b013a39044db4857816638fa149c119029e124408284e509ba066c2548e451d72229470289b502c20a4c1a686af136221ec2158ea702d921560cd88551d72215a3a0c9a309c6358428189a107fa109c02e8741134922962718d610a0626c41fe842700ba26e43a0c3691cc116e64c985b9137626f44dd866d1d7226fa2dcc9931d6e16e418989c513862702002c6f7000916e675b85b911ca1d04453867311511d064c988a5031e249c7638ecb08461d0475d4927820a266433989a910aa046c2118dce914b264c0cf80c7114a249c7648ecb934e0b044e04ec98ce6266a493c10509ba04e435386b11d923a3c4934ec98ce63a3c494499f90a6399c42a47418e82373439f86b1020a1374176816302a2267a763c853058221524cfc9ad1cce267a75bceb713253b16336899c9d6f26643368eb713393b0e72783e49b9f04e46e78eba9d8301447144ebf8692134a02fc05f01b93af608b82ae9d77135c27f4eb9867636f24e2c6730cda27124dec67313793ade18b8dbc9d6b135c7408e749d6715846e44645890a061a321c65f0cc6382c31986450c8615842a585309387199c4e14eb1807e361a757c28903a2082a756c58f0a6139c60598e7103753aae2bf86329d5302cc06c4ea7816626e2732c0b302d924960a98e64914b046c08c8853031e24922dcc5b9114a125c4dd45b98922122c45345b58b7216d42984ea588b6371c329810b1d47154c1b04e9f8cba197c2d882f51d3e0f926a6c14f1a993a860a7816e86e30dc42434e418166390274fc7230d8a05c274ec34b07b139de357887b0e3637f673b816c8b8b37f42e283b49d3721ec0b84e998aae0d7274bc04900093a5604480a69d27191c3324e918e16194a747c14f02c53a361cd87049d1701041af4e89890a0512743c0b302e13a161b4874c817b02f406080209d07189c6244e818d7613fa73fc63b1cfb183c32e457d8afa14c26b9c63b0c1e16f432e407580ea35ca73dc485029139e609081489cef11a41f14e758606054c7184e738c1a0a5a738c4bd02d936762dd85b71b3939be2c785ae9cdb138c6bd4e6b8c7639a630d83290cbd399e08d82c11bc10cae19581809ccb0c1c70c4e6380820d82730c119016604dc72fcdcd0b31397624281809cb70da40598e5b0b3135b66b684509cb71bec1c04e59894e141a226c5e90899395e26783d89cab0c94729c6470cbd394632f865d05ea16c40b981bb1c9f1c843604e4d8e860e52725c03b006a0f6a724c03d014d1d7e193875e88db11b42c383808e4f05640c34717802e04321c1c3830e4e11322ccc6bf0e3e1c5a1bfc4a31afa17f40808dc7026e0d2c234837e874f16641f883a69c8f046c160813a8e631544318412d825a1cc2722c4a90a05390e32584d29c83058471fcd9302d91cae1a6844f075e1c543954e1d89b60d3470e844e8e13127c6ef437d86fa1c241d74df586d237d271ec32d1b7938ee2b686309c7317bc16486350dd938de1d183f49c6b13942844e2d897a0f8a39cc63b0cc11a0e26f81051bc20d3439c45178d06145a6eac4a70a0536fe2a6836087c317041f04d6d9b5a04da3b1c1d104dd1d7e0e882b28ebb138424f85028eb7166c10d4759808e156c6c3475785ea37ba3a7c63b0cb91d361cd83e08e8f13647174743890218ca39dc04506c11ce66d6844e8e6f0744155473589c6140a399c03700761162398c12700411c4e1d783e10e361c4a38bc4ef1c59020627980808d4713746df465b8a861a8a149c43d1ad907262768dd482e313cc0b841a7834e07220d5c1ab05250a460d58290839b069c0e641cb834e072a10bc1a9042d0d3e1a0834e86a30d041a8435386820d4a1f1c4ef07c5114621e8450889b10f4226417589e605d20b6c4f302d905ce279817287d313c432d43e789de0fa21f2c4ef07cd0f8627783e0837713bc1f241a5834a06ea260c74309811ade3a186b68d1f1d5c34746e98eae1ba233ec75d0cf91bfe3ae86fe8d931d7436447158e9e1c5a34ec74f0d391a163ac86848d431d7c35040f98ebe03e2388c75f0e291c163b187108ddf1d8c37746f78dee1c1234ac73b0d291a4639d86908dd71d3437546798eb619e228bc7470a2d130639c84c08e231cd426046a18e6e1302236c73308d91a16398846c87431c441d040f98d4203e2002c685000938ce2ae81cf834e073a718c11d02df13cc0b74e2f892e13fe27684fe9c2f005c14d4d5189e635421acc4e906b1368e27c8da29bef12c470b4d8d89f636326e2c1b31b89366e27c8d9a8dbf00c436f4a5b8366296a6b1c4f91ac5070e0d681c286bb0d141ae4363868a0d8a2f3c4450bcd0ba60d882e8838306b40e041bd835a06f20ecc1af03b1142627a85088a0f13d4283450589ea1412281c4f50a05117e220845e88b3110422c445d888211721d3c349074d0d7e1a2835e86c30d141b043f789ee0fda285c4f50a150dc61a383708437)) (q (ReplayFast.packedGroup 6 0x16dc3e7811117aa1f545c685d919a52e362a4854f19aa1f9e1168c708fab18543018de519b20d143f3844b19a11f3e23a863b09d218043ea470d88ea18ec14987cf0e19077623a863b066233144e6829309d2180415f861908ea16dc76684b7021a3adc22c83451bca06bc6418ca903ba25c410582090716356a4e6c21f044608846418d27048a2e1a3ebc63b0cc213e42cd82e9169609840c384e504b112061ac8071067a0c4c1768eb90c7619846dd84810fae339c679898f054e097465047d7862636ec17882ed00e20cf41ac84811d7211e431d866109f20b043c5878d0fae08442db8de5139a0c0c4488673032622e24e6c6290c4a34142a589cc8faf1f5c65c86251696193c68547d785420a9465a825d193d120624082c11159120675c863b0cc2339c67982a7194206bc3eb88e9115a16dc240811113ba04145ec4b5b81163922386cde70c0313a4300870d1b8d27366618d0b05a233c24c7cce719e60b4465b49298d4e1ac40af47d58902006c64345939ace05921acc07105e236f418989d3131e164c13d885903360d622c9c3131b7601c46de89d305e2263c31d866105da16dc2c9892b0b7a27344e388e702a21f4c3ea84750ce627440cc84e50a06066c24083fd10b2273c04d80b309ba24a22c9c31303260d62038cdbb08ea0c4c6ef859300e20d625a5c0970b360ba426942bf89d211d40d68ec91b0e146c28f848080e33b4c2c98dbb08ea377c339897d057e01c24d3ccdb043e324a240c4e90c7637943008ed10ca501c6038863b0cc20cfc2408c42932f089c5e3492982ca380406d4593862636f4038863b0cc20cfc2c989d318860a8c12a8c128b27164c24089d28b270a844e94201840206f2240c2a704aa3042038c63b0cc201c4127833e86b319cc4e842598ce624ca038cdbb06260bb475c82f1090a18ec3308dbd00e20cfc1ac892904b206121acc31305da3ae42408ed31882306c113822917f609045a541b983720d64676821f19150d66111822718ed06e66658cb5045a31ba038c63b0cc201c412a833e80e306e476984811b7611d46ef831305da3ae41788619090a36f40a48145199230ec03886290c4a34c42c98d3680e300dc0de807106b2089c4b881ef03be32aa1acc629191101c601b81bd0a32160c03883590226005c05389970452089c5ad499792e20afc4d341b99da6120418982ed1d720bc46dd86190c2a36f45c68111199206e46938be31d962ec46998d290a9e15346418d23044e112c4cb4bb18a96173469241b9862618ec33082ed1d7236f419f8dbb0c32185412c8ecb1766152c2ac86291a6232ac64481b917612ece699854f17f6189469b8cad176606e611381b89d97180c2c18d329993331431486251992164c6664b8d9da618ec24084e90ca618046de83131b760bb475c86191d9630ec178863b09d2194c30081bf1b7a0c4c19f8dbb08ea0bb475c861908f2198427c828b04b22e2c2c18b8d0c5234c46558c89176208a40dcc1df03713b2e66286290b063322643c475096e3b346f280151d952e2e0458e5d014d269e33989a68b1319cc4ef448186260bb42408eb918351206326863b0cc2163c6dd84751bbe0c4c1768eb905e2186430a84851b7a0cfc769886d0da234cc14582590b7a06144948d53090211d42a985ab015610dc1c88589171608946434ed385120cfa699ced31a6618946924ed38c52188c6944b8d970e18a45c64ed188ea3adc6e385531d993b3e7678b5b043e2dda4d5c673133126a633989aa925326b44d489a112513b3e112822118ed3b3600e801f1bc921b62aa81be896f00340078de482d326ac04d886c82bf057c25b81688ac7158c30f4ecb821a00841a284589d93010c023845889731b0439086bf09e602cc1b4868509720f8a763c5bd1ac53ade6e38eb708b53ae614b85e50bc6197a75bc04502193a9e5a78bff048a3132730c4e91b7618ec23a866108b616dc3008de48ad712842b54e5d807a010422c4d75824a06140c181291ae9091601f82449b933724720c65f1c7f379c3304e0582b2060a6e7c47709060e526dcc22d18e536d6294860282ab388c16b412582aa04940c04d598b1e3562395c11b023224aa354c11b0d510f86209839b07c21caa6d7c0b7030526e627189b880ff0414248814f00fd2dd62168508919b123c24c88cc938b0c544e1c0b7030927064e0850708ea11dc6dc49c1898e131418c8e5d137f0c6432f49bd894e10cc285446d89de0da423649bb89ba046c6d749b9886214224dbc49d00ba391a4dacec302e901fe08e807f1c610e361b4838c935f26bc5c28225198526ce23b850693630c0c49b49af843e08ac5ba49a58086268e2ac8d8693430c0c61e499f89b60e6c70e85cd0e55249e33388d0871b01747304385871a0e1424348a9823201fa452c667141d215e333886690ab278433389e2848b15541228d8690a719cc3338a128e5b046c09c46bb869a113a354c119128d16e63588164822b1aec75d4111822a002c0884293932e264c2dc81930336239414988530cce228c4918491020a139426e811910a21ae42f482ed0e5a26b44528925135e1aa435f485385260c4c4ce47418bd21cb62548dd88d7304640a78491020a13746b684510e4a1cb443d86b91b6a05b2354cdcd1bad0a4e451819303360a4c33389230922041427284dd029e) (q (ReplayFast.packedGroup 6 0x13846e34391868a0d1c293851f094e10cc1c8839300e6160a659cdcf1ae132be6578cd5045a32da657c21f044e33ea656c64109a532ae1838e8699532de45ca822316dd327e26b85931205070610181c09913322433b8531193e1f7a650c4b108860d1c3098123090d327e18b866d0fe1327618c8070822b04540b74c9b868a1f3a649cecf1969322e1948dbc99131fa429847258cea19cc333882f102e0c5e18b807087c30da426f849b069a04142278e1d0e4a1c6c1f04c8789c21162637c1d106360aca2bec45506c515e62bc857c8d47124435145978ac2165c29846438952183c3214be38956366a1b2c0410aa60d925d9c5a10a612ec60758ec0971f06c410d852b004107062a7803f03812a765468a9d045a2a52367c6350d9d2e360a98e18840b153c102803903812db60ff8b6c83b315940ec49a99352258250bc307142d2db62b2805103b12d9e01b807a8193032402480629473052c1f449cd8a8a177c2f7493986020bfc17d893893570c24182894a839b012c0e649a9860628e2491c04b039d24162b084f709f2163c2df41cd8abe0732481c48b1d7521fe258863290a30c540be82bf00ed01f625684b100f905f618a817c9043208c410802082fb063c6d7417982fa05e419f47cf894613a42fe8dc68f170e2c2a6803b06c51cc62028ea88e1b1524398466191760af44bf45b989d213ac43f4589851602aa247cdbb0c7638fa1acc15d09a50afe0c58180822b122c08a4275813a037a12cc4270a0507760cc8dde8197216c13a897480e336ec23c863b0cc236f427c82f105da01c41ac80cb03ba096424788f70542266c4f081510b1222ec13d88650336063c508893509b239d404086bd020a1ac4506816509d20afc110822b169631ca2c4c9e102a2062c0ca8199126a21945088e75013612de26c84958b721af2247c0cb05e236f44cd825903ba032c1ac8071067a0c4c1768eb905e236ec30c861508f2121431d86611b7a13e424a82a501a6063c24784b70f1602ac275808b0b12003405344b78c3218542428c9b035e09940c381570b122db4115822f18de12dc66545898156029c007803f1ab206e224ac4790c7613e42c48495198e02343ad4589843e088c64284b71a5912565c48cc7045e2d2c3288d2c84b3032c1788dbd13360774065835900e20cf417682f11b7611e424284750c7619846de831309f209640c9818f0316125447b82a10546328c45d886504ca026c0c38b7b098e2e2c0888a0d020a2f6a24aceb9090a18ec3308dbd19d20a9464f8265030e053447b88bb10ca284404d84d902ca1ac4211873f0e8d0966065835900e20cf418982ed1d7236f412c80d319d10a9e482809b10dd09660ee80cb06b201c419e82f11b7611e424284750c7636f427c88f7054209640ca858916f6026c432425980e20d640ee82a11b7a032c49a88f7029e38c4360869d0d7a1ac46dd8475117609640cf886509ca140c04d83fd02be04cc06f4259819636f41ac81dd11761fb403882a111ee053c71886bd0d620cf41518ca3035e066c50884d91d1e04040828e6114190776065835900e20cf418982ed1d720bc46dd84850c7619846de899b03ba33cc069833d091e263c4f041dd81960d64038831305da3ae41788dbb08f2121423a863b0cc236f427c870d11ee07741538259031e062c24787cd092a02ac2758b8b02222f5445d810514191f3616889e0892b2dbc115822f18e212dc3e6448f8b360ba4130818684b336ec31d866105e20bb40ee80cb06b236f4069c0d3126907765c68ccf04b205a62cd823481a70c0c4f040cb86b201c419e831305da3ae41788dbb08f2121423a863b0cc213e40ee818b032a06642c4848f0f9e032c38680d302d209665c8822b045e09620b4c2a702d227345b7821f04462d7425b8b9481a7034c115822f04b20c0c46a809b108d096664684b71a75032e4d480d311ca248c428899902a2047424a84d90195034e12c8b908197032c0698e8102d91f3e5bc8cf304b205a63e7867302d11f3e3398902891f3ae423c863b0cc213e424789ab0f9e0a845bb825911d2026c42d4259860609623e7cb7b0c4a342c326864f1a0e2d2c1148cb8891f123c4c888e5124621444cc81511cea125426c86bd10f61ac439e816501a613fa247ceb908f218ec33084f9091e2d2c12e864f0f9e2d9c151862519652d9e3128d2e8f9f0a8415286251959123e31d8661091e0a84312878b16da3334117864d19951e2e11182211d9e12dc5c7448f8c761984312848e8b1302ac275808b014e00d401e8146891f123c10f822304422d7c25b8b98891f337c5b8864d090308bc66e41dd86b201c417682f11b7618ec330848103ba0b0445688a30f1616f42db88b50f9e09ec45b8835091e066c0c788b91122102c75a41dd890201c417682f103ba264413d885b033616224e6c59b046a09745b347cd99aa0974657470d939a33142cd823516962e1c328870c896f163c2aa84b71b0d1c361178d2683bb120403882ed05e236ec19881dd0e1a06b40d887cd0fab323410f8cce8e1b18ec33087d5199e1c345c6c21f0446088464687d79a7609145c847d588f218ec33084f90b3608d45a587cf17221944149822f1a750776240835900e20cf418982ed1d720bc46dd8479090a18ec3308dbd06620c0c3eb81dd054e0b4464e81af0e1a) (ReplayFast.packedGroup 6 0x383a288c5850b06184c2884eeb813612526f6c0ab09d6022a6d9c2031afd0e0e20a834d070526d61b48409016626d2262c4631b661aba0bfc1891c35014e258860f024213ec0c68ded0986131426384871cfa014c0bf450b831a142a755c4b11d5514de013853706f2112c1a88ed39da615d211dc23b0401398e30982ae861b0c34038476b9b421dac01b81129b3b183c6ce874e8273046c16081389bf306046fc818698cb183c33143cf8aa2117c22d83cf0942398a5d9c443088a13242658bb28d03150c3404c5d8a9a0d8a1d5c3ab06ee0d3a285c4ab0a151a0622586870d0217d262dc0ef01551b8e07b85df0dba14f437186350bdd08fe11f85c90ba6319211fcc5d0b86316a03dc23f05190046008800900f53ba647b8ee78cd223d2772c011001201da36ec5df03551a562a2802f034902d605a86950db914ee29d81a49c7f077c0d2472d85721cb26eac4331ba9378e0cb8dec8dd3126c6f143438dd20d0a13ec0b304fa38fa0ccc1991bd93b3638d887b029e3b3232dc44b0bbe196a771c5571cc503ee07d815c9dc319cc7704edd835a06bc104498b9dba262c770c66d13193b7e2b386ad1246144c0d54edd930219a44be41c3988630741688c3a804306b401081c29db30c5476c4edb83160cfa76cc07110a53b5e03889809c870c5419f4e2f888e11040894dfd8ca2390a0a1c4a50216050a322c5e1052d05d60a9811d060605d2049c0930c89217e42f821a9acf167410d4c0b8c2631ba3b4c23305c63b5414d80171a5115a66058bb5089630021b8c56906e10aee19882bb1a9d12fe6b38e2e88d31c6c43d8dfc87cf03ec086417382e605c4234846b097a12fc1f3876907d117161cd84050166137c04e814f02da06ec35e86c10e221a742e24ed5801600241718233043614a414d4ed1804a14d41d68ebf86f20d3a752c105010139c63368a568563048c30982b09717186c2de83290cc509f638d887b1da1017e13e805e927302cc43d871b09ee0bd433185b11ce10bee49c82fa8d77123435d437f89d20dfa4cfc4411715101e203899e9adb13a475244b9881212e21c1c48d07051a0e2488682880712446b643e188060f8269bc1d11a6d119e23383e89d6b128c2fe8dd88e8711cc3a141bb81663ad40dd4e9386463a4a2bcc579041d391e2a783ca86b7268c1ad8d869c5b111c22282988a2f19b44f8413b80b60af409d44f78e3621ec059817302e211a471644299c8e22ba1fcc4431d7d0e8e13c80da817702ec21483a307f10ab627b82ac873b0e7428b4ed38dfe1d22768c0b31ce339c423483e49c830c8c7204ecd873637f60598dfc9a1f0ca468782b28297052c0ba4e7b88ea39ea765c5b31215007608289ea801b003400e810c9bcf116c22f84a11b09368e01485410349356e6d18de71ab6194a2bec0450af93b061188c368ab7156c1b14e8789d602942d68e869d77010c0de4939860224e275ccd9b08ea36ea6d9c87b1b65059e04c81669d6b1c8c362816c9d5316541744e9b8b4632a4114822f196d388e71182d89d1f00a40d244b389660592744c4df01460592010c51f00410d6e1ad845e9d0f0e8c21483d69957054c6554e858136059273bce5d01510ffe1ff8e849cc304046d44e4f9d361be2724c399076928ae059839b1cee0592161c11702dd0aee15d82c31155285e1848a168aa702cc515435d8aa60d7203ac12300e938262098e088e33106c04f871908c938162538e049acb10146b24755893e1d5238cc0db0d3e1c62723c2c11391391634b80dc9c7f1a5c06d4e1d8ade279270ac1d10411119620d809f0b4e0ed21f1c4f3073602cc20283e302da119435086bc9c0b10ac2814de78a92160230fc5270a5a187c1a34de58a3e149c2c04dbf82460aca6dac2b30556185c14d435f86be0d746c2803b0a9a083a6d7c51b0a46160a6acc0fd05352e561158b949aab169c13d809f1701351e04b84d2876f165410d43b3876612cc1db4389871236fa624cc49178e04cc5844d3785560acc093829a9a6704647324d3188e2134a2a8c5510aa6117a50ec5551b0d217e048826e8823104420c885e92af0bd4038443b81663a7a1b7c3f907f60dbc21d47338a3636d20a1c733028524e617e82f914390bee49c82fb12ad0f8e1cd80b302da393c1f14d298436146c6c34347868e110c2434d0f84aa09443324ce59a1e08b410f8ce49a1f347c1138cc299c7346c6a3822319c53386687822f04423382687cd0f045232ea0a2c46f08f60512692c4751d112d0643681bf0ab2194a59ccb41167208b459d42b1836606bc1584d2388f2111414d82b0996b048c65a81488903088424047b18896340217dc2f905f51ebe21e84db0d4101b63d787b1004101ae035800100d9337e1908e0499b70c846aa49b38306061426389b299a718ec32f8e4108ea18024a4c12b064e061235dc4db0d750bee17b82fb129126ae26f8e1485ff0bfc4d5443f893a391a1d0c4d91d1d03e621f80f886870d0c1d0457d8aae15f25d8c1fb17611b462b086d084b3138c12c42bf82420afa100c0390401233624e88cc938b063c4e24ccd8952382a195c12b06550c2e090830a990f127c64341dd895607724e0c19313810e9e2728e448617062c185409389a6024c1d3471387361c4a665c15909f6190427584d299931fa433487f0996b11d41584393893e)))) (q (q (ReplayFast.packedGroup 6 0x2d1c3a483518dfe0d421b1c34f02122fdc10e83631b6630921b1c10917ee087475d8201160204245fb821d0b3e30841bc836197722c0460e8141026622c21a7c10917ee168c10e8ef91dee00fc0de821d02122fdc60c834f07960d6e2a785d118490d46015837906a214e422483a90226005c36c434f843a04245fb85a31df23bdc01f820116022ee41a78c211b0a156c1e6835a869f009c0ed821d02122fdc2d18ef91dee00fc1a786f70d263074099836306f230941aac54f1d610d3e013821d02122fdc2d18ef91dee00fc4d18c2b0a7a1a1c1bc8d89184908060848bf7043a081461282010ba23062100c10917ee08741004011840e0e2c008411f81d600d400880a6821308b41138c1904622d1c08f8b010b462a6c10e810901d600d4548820d8c92193c04580a68213168c0da808318ce168c2a08227045a30641188b47023e2c041068109132e03ac01a8a911536087405580a7002e0d3c1e6808b0c8218f4179829b0672307c60d862505421b8a1a7c22704622d1c10e822d1832047c58080eb015600d405383a50b46071627583d28213265c01780eb006a2a4454d81b5043a0d3c63380ab014e0ea41e283c7002e022c0e2844b0dbe042477d8c1a869f03ac01a8a911536087405580a7078e1924045420d845a089c60c8231168e047c58080eb006a2a442d18a9b043a02ac05380170226043427384a5011608341e286491b8d08361138231168e047c5808035043a08b460c80eb0b46029c05583a518460d5400882070b9e2c2208fc22704622d1c1168c190a82168c0da821d0052047c0e2808303da08345dc836118460d3c1d54361807a03bc05580a70752005c089844906a60d3e38186cd034908e60fe8dda823f168c11383610472047c4cb81331839047e1138231168e0d8411c80410052015c2a081b5034a1b1c365867b01060d3c08f8c2a869f1ab40988111021a112407a80fd1836177c2f886dc8473089c1188b47008200a41168c190a8208741a781a50d9a1a4411c8062823f010422a857d0226044408f8d7086c307b460e434f818e01040558e95078a2e9c0678c22847301245d38089811208e2106c1b5010607b46d186cd0d221c0c0808057028204cc017822704622d1c1168c190a82168c10e820d18ce0d3c625804106c20d8e034806b0092031c74a8ba686c3089c1188b470b4608742a0822d183200bc09981ed1b461b2c366870318ce0d3c6258041113a1a4433d810106e60d841e28c2306f630940fe8c5d181a1d5402588b9083e018a1b0c22704622d1c02085410b463a2c1b084490a9a17d43138b08869f0eac36f8c230752316a106c083026607b40808057028222746d186cd0d221c0c017822704622d1c1168c19152215042d18a9b041a30942a581fd181a012c034806306e60d3c0e283ab1846169c1a988b307760f1c32484d30b86053461488870ac2327c2c08dab11710d3e1b98ee300820d8c1e683c508a61414611841f11710836080805702822274017856d041a0d3c1b9837906f6312c61183c51dc50d3e034804904a62e9a0e2cc4b1801020e5fe82271839011e10e887d134a15644d18eb103b6008c0238039069e3be43a58db303ea2d146138bc718a63a0c62f8c49182e06a404183410aba012c034868b0ace19e449180f7053e07146204b4584522ee46108c25183a30341bc8ed10266012c346c6f70d2601a21a7c1db043a2cdc77b8b5516a22bac6d981f50a7e2d4c5a28b4d06f2012c09980690d1a1bfc2d3834e98cf30ac1138c6695372a3c1138a9a9897314c1138c20932f265c5dc4b09984a089c62f474b961208a458046a58d9e1a92299c21d134a0f2c2998555043a36cc0128043189606f40ed81f51da608a462f8c531d06305c2ae804b0aea1d243a586ff0d220d3c04f80669da7309c6128c21181a3b441bc855d1da5244e31388ba9103220404d809f12253a0e62f837918a5312e10e8e830796153c2aa8c4a9d0708741148c2b0796153c77f4c4b98ce3a0c62f46238c46312c3148c628c4718943118c469dff30743138c249103220405188449dfb3bf45a3821f16853bf6115822117ed3bee17385e505353be677c822f0452306277ccc27044230da77bcb4916aa088c5a344b38166053c04d827901b611a634b869908d21ac42594ef58b3e1172637c12318dd39362568e4c86570cac26886e480ff0bf415c807e9de3137408282f901011c0630984b11de237da28ac36908120f9207cc3410a860d3c37e87010cf617bc28a85df01f219e2227c105089d3b3627484411afa17f43e78653008a0ef61de8ea29c1717f42518e0a9d230bd4729c60f1ca51cc60cd8d7a8aff027476686970e61058626e810502c10e5e2bf83969acb064c6ef43c389be02746b2410b8956139428185fd0f9e35f40858e0d0c5a18441c4854d07863a42779c1971b553bc631785fb0b092f8e0c68be29457053c04e840514553bbe0cb8be299bf02dc66f4397895a0e5a1c3c487070e052275fc1b3035e0aaa29cc5391d7d0d56273835507a5025604b8595012a086a50dc2fd05f2286a232c39908c93bb60d981b105d53a3e222829a9c77341468485c11a0d1aae3558bf89c1f08a463646ab983208945a446a58a8a3a3a2c3c4e50a05100e1b484ef093610f408284dd080604dc2f486a50d561cbc2c386051c76) (ReplayFast.packedGroup 6 0x183c0bd8346822f13f408b811b068e183c3378536808f19bc1678047092a13d427280eb0c76157477887b4808f1f8c33783450f9218ec3e784f90f860b3c3d080eb1b86139427586b10f8a1f0439f80468abb0d143e7882c8a6f20bc3fd812b0a6d156e2d98bc880db0d14007801f003600543e7806c8a7f0ae40d4417b9b7a05ec6d54539868a003c00f810d821a321a29bc613068d14d632083f989f605641fc45339382141631d80ea868f13d425483468977184c27d812b068d1256296852f0a3e14ac2938c8888b3053c26c833f05ea125470c445588aa08ac1128cb888ab2dec10f8b7088a717242e585c31a2508e608c823888071b9c0d2440199f2189468d43f38012002c0ae43df8146026c44143cd81da02aa1e3c1d1051908ce66a82d11a4d03e611982e31a51016602c80f8878b1c1435789aa877f2de45ae821f16dd05f60c780b719be05f4145826904de055c3ad43bb8e420ffa1d5c63b1ab50e960828340870700246c3437b8c36343a1b8c4050afd0d8e0908cda82b704642e24027804e056c333899c8523017424c81191cb618a4148435b89ca378a1aac12b0c261d7a013c02713350d4e1b485b301663b0c732434f89721a1425d8e64838b13943984027804e19bc0e289928683126c6eb4291816610241b481191cbe1ba2109c4e30331056e109815a84773b244d142398936017472d42138caa009c109422989ba35a210bc4df013a053c24a8d50842719d44cd4027933a07140138dbc80ab01541b8420d857226ea101c14f0d4507160e283311b5607740068292840304844e2416f829e0e846c9816e83eb30540f78bf483e70c3c19f40199abe04da006c4e908821f3c2fe8d7d0c5a363c1a2854d008a003423e86110c1a0f9c298870b003107160e28ec5133103de2a580f6838b266433b815a83830ae408d81a99b86357c6f0415b862e264a09dc60f1c2504be08684588213005400f812f068d03de3078c651d66197a07ac11b027503be0c28183090a13444df40eb8036007c0ae83f881c7136c1c140b59c9e0cda044c19b16e9021626e8ea48107137c515406780ba100a032c4990971011e2008746804f267419182f2803316443294011878a0e22002c109008e08a40718b43000a30041118bf9043a009c0088019079a162200cc041151a2a2c045828b014d004619c8bff05da18f4145808f180601040448ba5068a162c05385cf002e0064602829b0a9a00442cb8bfb15fe30241688049019e02d2013c109008e08a40718b43000a3004041822317f208740208a8d1516162c044806505e62e9406380eb01de0b3c3208aff1806012405a8c0901ea009c03385b90a9a06a2033c041077d009e5d282cf00920214172815b05c22fec5ff82a1042e1b6c1f9868f034e2fd407b806700d6009c098810d176906a62e78c04823f134c31d8d7681eb079407a40b5810a0f7c05a821681ef0dcc1bd8c050a9a08e207ac25517e9038e00280470452088c1018c3316a2038c6278c45043a00fc4d18c5701de03d45e181c118a2189c11d8b05028204cc31688ba81eb00fc4d1836281c708741148b51044630cc0e085cf18a1023e07783c50155019602080ab05e6029c1e68641011500160478057008e088c084811f17f2020c002814100ca2fd412a85c3181101965da813304522d0c1118bf9005614fc1a58341009607940328c0306ee1a341d54065976a04cc5468a8b043a03bc0328bfb01c615a41a788b681c702ac1dd83c70c920834269800b05ca296a032c1e501ee06a402582a3034e1b4c370867d04260a42002c109023e011c1148b4304462fe4047821d007a02245d28049000a2a34015853f0696071409881130892129407186f70d2613a46e38649133e031c077806506ee300a071c02b0a7e0eac0f98352800b00ac29f83410352005c07a80a701c603bc5d28c03010a012400283aa838b00f4015834103520444056810d08920ea400b80f506a6029c37b80e3174a021474b411f811e00ac02b85cd0a7e011c1148223043a047c61a8b53188e00fc4d181c50796147412081db03ea30541008c3f05460d5408880ad021a11241d480f506a63b7c37e4355982a311c61f82a300ae0d2c6598cb513960ddc62c80ef0156029c1e3801706b6044a100c0fd1a92356408682dd1cf636fa0e2c21d007e268c6318c4700ae0d2c5e281410266112c3118200823f011c11485a3043a047c6d98ef6823f08741aa408f8b9a011c1148223043a023c08f8b0315d60704583411f843a081411d8c34811f042457f81090b9a301410e804704462fe41148b43023e0e3c01a80eb0696168c05580a7011e071208fc207023d0d8e05580a7078e005c089810d06b712946e3434f88be139c05542019176360445b41f38752316c601403180621a02023cc1d069e08040848bf7043a011c0de81bf008600e42a78bb9160232cc61281f306a304cc44e404783b60d3c610853f04020dcc0848bf70b4608741ad80471b6608ec0fa8c2b184a2c0460686270aba3b4c2ba8537168e1d245dc803f06a10d6e0848bf70b46087477c8c191dee0d6c758436180621a1a1a7c10917ee080e10e8758840304245fb821d04021d6461042018b4604245fb8201069e0d8c0ed8203184a14d40fa8c0d0aba2c041bc834b183a08740238c2b06c2189c02185330aea)) (q (ReplayFast.packedGroup 6 0xbb402f87ed092a12a427a800f00561f8c3ff87a5029e07743c78539100a124426e810509ca1cc407585030ef218dc1fe8059071a200c6b0880080bf00ac054866f00be39ac404405f8cde1fb424a84f501523284198800f0fc6042410c805f105210c41d3405f8f3a0e9c219853900bd08660ce8daa82f713d41a4844309ca32b2084c13b0fd902de0a781708153125400787ed015202dc015866f101102de25484f50c1e15d408440a98fda04ec33787f080cf0c243058a391a99003e29b87e90fda003c015817b0cde202400fc4e50a69003e10c87ed092a12a46b2802b0ffe019c1b187910fc6003c295801f0a4e1e9c29c8815021e04141908e53103616fc2ad40678efa1f8c20784a909761fdc01587ff001e007c00d818d0f2214e408787a70236205408280671ac202a4408809d016e2cfa033c7910efa12a403342198fda08646d58219005614dc66f88068433064424a40d98e8a1a7c06c411f820a1cb205bc5010a6901e6323832502b214b400f82191cd20a64175402b8a5614b429785270a3e32243f1802b078a02dc08f87c7193a20c42d9852b0a4e16fc0ee8d650326129c6f2881d0e1220ac1a2800f002a3154630834d06f2209c58589b900f1047e01583c50f6614ac296852f0a4e147c644801b003e05ac167815d016e00ac1e287e3001e0d24221852709ea077429c84e50a0a1e6c415810f023e20c408285b3124a2f241a3819b0f09157626c8d688a6f13f424a43c5816e00ac3f1872503ba0b3c33383c50a0a1ed21e2c5390cce0b3c007801f021e1394282879d105a04141e28e591bca207c2b78bc4878b041424e82cf0a0a139427a819303360f143c386b907c6189445445338c4a2efa282c4e509ea14ca236c47713890f1628287c886330f1418c82be878b36dc23641898cd620ba086c18902420432097c345001e007c274812e821b0cb44e140b7892a00ac05b83c50afa19d427a82cf068a003c00f87b30f36139431d80eb0dca1fe415c811b03520434415446d8242187a1e2c0b700560f143378830878b19d405bc02b10320b3c295852d0a5e149c28f80b71912199c27a881b02ef139428240b782ee1df401588190a5614b429785270a3e02dc1e28c89032226ca1e2c32d08a90b4e64389a5072505de0158819059e1f8c0078015018e103c29b84f90aba15f43c8849d09ca18ec07586e50fee182408d81771ac23794406807900ba15bc535846c82ef20643c8863b09f20b3c27280eb0dca1fdc160801f0a5a0a743d383490886134c0a680c709de003c00d881101520e6c04e8b8714ea0b4c5a6817717210b4e26f82d3078915f6167857589f2139431d8dff01d515760158725103114de015881908ab199c40d440582a213643a3809b0b250d1e0598639081e0d1a1f1c1531a6503be18c818f016e03ba1cfc18f062a36c20e2c33b00e106ee22a8c7b18e608845af41759d023a82023cc8319ce087c662402b892a011c3f1802b037605d4779877c82eb05d429b87bc82eb13d465087f7059e05ac059817509ca0e9c07583fd0c6e18ec1a3881a83770774015c4a9008e00ac3ef8539037635943e141bb8fc600ac02387df037607141cd83a9001e14e400f810f09ea0b3c277801b087a136c6d5819303361e84054877302a20414202809d1be22cfc35785010e0a18dc07541c5895235943c441bb808e00ac3ef8539073e06ec3ca81c50f110e7e3e18823038b064c73641bb8fc600ac02387df0a720714007801f021e13d416783490886006c29380150376138c6b08d7b00f2064c0ae87a10ee603ac3df81050c76017408f87c90b662bf20ddc4a91aca1f02033c067101901b60c88daa8057011c3f1834500561f3c27283a707fa01b43c8881503761df46ea87a707c220320ddc3450f9e205426d81190736054c02c81bb0c6e18e42d88e7d103501b66d584e5068a1f3c0a9816b09ea0b3c0cd80eb0c6e18ec1cf83e300da218426f805887c70e6c0a984ef09b61ebc02c86bd124a1e1a1cfc39b02a613bc3cb876f0f3a1ebc35e8caa80bf1ed441683e1103d016608c83e28057011c6d583a700560164218877680b320440cd877e80570e9c1fe84e5068a1f3c0a9816b09ea188416787e309de003c00f801b002a017c3ca8821023210f42488e6501d61eac35e86bf0c6e137435c81051ade3734350844f071a04dc1cf802b00b1017e6b0805f074e0ff427284f502a6046473286bf1b9a02cc0b582cf01d618dc31d83470f6a15741d2881e868f1b143b686c10e4216cc183846707c9017e6b080b3074e0ff4272816b09ea0b3c3c9836901d618ec3ce85b31d8632aa023c0470f1a017c24a84f50aea0b3c65084e501d618ec33787fa80bf1f8c0238575068e12542be829f09ea054c19882cf0afe13941d38ef301d60ff46a8863b0d820cbc34e84f5059e1394075863b002a006c06282f90fc619bc41487b50f0e358405982830966207c02f8baf004e0a143e5457f82a60b3c337839b09de354435e84f509ca03ac31b863b0f5e15722bec29f095213d4084860f0cde1e722bac677008e15d43cc866f02f61e722bac52b0a5a14bc293851f191214de0c68daa868f19dc16787c509ea1394075863b022f19bc3e440478a5a14bc28f852b0a4e011c64481310a72045c1a384fd0cde05ec3da853f0a6d0d1e337882d02f7) (q (ReplayFast.packedGroup 6 0x2af43c58b6d1572094422582af1586000c14d404980022a9c0088a69155607a444e81ff157a0124012c64d0ba22afa008c04b150e000455381af088a110c220847b08de015c0f68133028e227445b802515861a5422586cd15721a44024856503fa153455580110a62013453780d1045601ac45183730b520d7a026caab036a2afc116824911450046220804118ba00441b98abb01aa01aa024cac308f211bc55e863112250096237804b08f6015c0a38a87026607b444e802f00022a9c0da864d157e368c3668691004a29bc0268a7f009201a403180cf019a2aec555823d03fa023c55e83791571013602b81af0996132413285a104a611142218441041e15e421b402583da193455f8da30d9a1a440258a870266000455381b5013208c40128027009a29fa025c441088e00cc537802d0226044401b8045026229a455c81ed0a8e06943668691004a29fc087864d00962b0a087cab914de000455381b50992130c55f83d904620eb44ca804d84a60922025c441022204c42238113006e29a40f680451572151c0198a6f005a069436586eb0cf6189416589cd053e04fa019c03d1c5d000e177864d004e08c455f40018002000c1518aaf088a0a7c22382dd0539000e00186c70ace00040ef81cb034e157c0268ac104ce29fa014c6210595000e014800280030004014c5410a8a2afc3268ac28003000436986c9000738fc0118029005e29a4543810f151d000655a82a503be110400186ad0d8e000471981cf157a143471f803300522ae43c58a688003077c2208001009638fc29d8a690a8e2af43c58ab8827f38b45574003956a0a940ef81cb156a0a940ef8513027e2abc0d58003034d04fe23c847b038e0acc716410f8882111c09f810e8a030a8c3e944bb88de34c224ace9b1952088466a44839d3633ea22ac455045608bc1108c7488ab11545b1821f16e51156111822d16ad113e2468dea8873007c0d044378a96180a1dfc3bf086e31e41108c70886f08ac1128cb688373bf43554407880e34642e68d1c880f170c2e38d1687f716d473f43f98ade2c1a054c27b01510b1e163866b05950f163238e4081930da41e24025804a032209cc49d0271017e24d805e87a71244227438d888e0e3207cced501f10d862a18360846f08dc754437f89360dfa1e2c48d080d0e462528d6c871b11ec691436f8602285a1b1cd9313550d6e308856510fd05d626c817486af23e417689e302a20bd419c835b142619cc50a835709620d8c507848b06de27546ec8da10bd239821b7c4b113c6054408e816f022a0404692862f0c9a176c2e98c3686c73ad46be89d5020204740b7435791f222f4006835686b7077438488bd06af02145074349806a3a5218cc63902a20cec0ca833d0316218c499809b060e0594357887b0dde1d840b882d907d202c41088dd085d722f408288f8859f283c3348a0a8533115c500424d8a7a189471c42198462089465f41e597a6089459d41e190fa3bd20c1c2e501fe296a0bec22d045e2d0a0bcc9ff083621920abcce9190a08ac5c440c1807608ac1168b688077329401d8b64802b0054721403f845e2d7200ac01505e2025c19c824f04f2086c0be824d0b2a26cc1b78218807708c40134015802a131c18a8183030209340bc401585e200ec18a81b1024a09e45c78015018235d201dc03f02ae076c17880970012086c2ca859b07b2167c01d81e0807f0bc40ab808d046a02bc2cd831502fa029c01a803f03c30794608829903c2323c2e18c9085332cbc2e18b3083cb07940ef81ed1632170c58b41e583ca31ac2e18c6883cb079458785c3162109e60d88009003602446ba423f837e06f428d80090435055e0ab8315049a0cfa0cccb7d16c208b45cf4157862a0494178809709f6060c0c284c7029a133426881571d520ba423b8483090a04840948b4b0a36148c1fd8665171e09bc1458289136625c40cc8e5d0156010401a83d307fa10e46e785831bf617a411f883310761a8c426423f847e2284336889e847f238c3518989080a260a0ccc09709060fec0cc8219886e08fa0ccc3d708720d5c1ec4189825636d20b5c51d1c4d01e6258818b1cf1019609282951879017e204838c80570bbc4c9401f89ca14242c384ab0339003e02f816b00f200ac00f800f0fc6205c22a87a702f6053431084ef063e1fdc304811d00ca1df41ad83910a721e444068815119a0da40bbc43d1b96399a032ce650b8a20446b08065101905ae339800e8153026c06d407985da00ae00f816b001e00ac03c87ff0a6e201c27a866b02ee202203cc00f0e4a00ac00785050331007e007802b015214dc03c801f100e06240ccc667101106263d2878f09f60d2422184e50a7218ec372880509a61fcc26e8105029a229a00fc5370fd2007c054417f890a395203cc0a909f6003c3108121033201e40bf84ab1b16187a0bfc079015206641858537001e062440b40798152066418581210a6e1f8c192817f1b221c9c3c08817016201e43e882790c8e0fe426a83490886332c412839b0e31066605485370056201c255818d1b3600ac404800f033219ac3ff419989f612ac0c686210632131c0cc41178c12046c3974109864a056470984851bf102a608487bd00bf19d4007c05f001e02a4084c02b05da1ee2054c00f0056017c3dc87bd0212045a02fc05f0fbe) (ReplayFast.packedGroup 6 0x24840c5818f0326214444e884b014e25f41b180d50809086619d833d0a1a296c005801709960d6410c8513044e2f7c12a80a7032a063c074889102662ca21acca5b002e025c10d83590b36147e32c8ad28a272dac053818f01d224840f68b1a8a1b135c1ac8097088e141668382271971111e116844689af2ba41168ace82af06e426b865902ae33a226bc4d7045a2b6c69a8ad91695135e5638ac5169633ba16dc33d05da040410a80d10372084416d44cb867a0cec16184d685b7054416d86f50d6e057c115823119d90b0e26582c309cf08b45ca4233867a0bb4178864b012a26bc0fec64b05da0bc40fe403f98f2323c119803e879b192c1e644cb858633ec1188b7887f30fe41768653079a29e40578ab287f300cc53b43cd867a0bb41788095077e07f66a581fd0a260f021d6c6510c9602521acc06307590b0e6578169099508ce63c8c91191e088c0b48c7083f3146c28e8e170435052e06883cb067a0cec17682f10c8a371433f8295052e005c0058233079a0f5c6be84a906b20cc414988e9110e23cc47a83050236052c0dd81f911a908ce17680d105e20a5c33f83cb067a0cec47388e511d223dc18284e70faa33ca0fcc18f014d03461e5823305860344183830507f103460fc864d0c92193c1e582c30c7208cc19e833b05da0bc426b802701a2341c5668acf11ce139c0e588f71946141463d8227046232e42228b7b012e235404684d30316063c2898887014e2f6c09980351645141643e875907ee07dc6808d051c9a2c8c1bc88ec81a31754176833b067a0bc40fc864d09ae0344324864f192e2ba4573821f19ba2d2c2e58d42845f08ac1178c9681a326944d18443007217545f98b99166a04cc0688887032a20f226bccf31a76009c117843708862e421eec3dd11a911160a98e231ce907e617882c306760cf41e5823303f2111418288e50c1618e41ee88d51cea1b143b6848b8b960fa21eec18f04f620f20a5c48b09ae10f4182860b0c7213c40a98e75022a1af435f83fd0d421a141cc836707ba052c47844e78582221c0ee8ee682af32140ab822d043e34b40578cc6888b08cc47341f983f2239a1fcc8d703260d6633688fc83f30c146798d0b19d2072c3128ca311ee18b45b68b2303f2238c6bf81ed18f507e60ed81f918f61a944e642c385da23a2119c2ed11d20cec02483f90c9a192432782ab07960cf417682f10c721cdc43e84a3046610dc28682c30a0a2b3c6838227046223dc65c8b7b1cc6025c046812702560d62161c87d009231ec5528c970446111404b84d3029a0b6437a86c311ee398c16184e68a272d6c0c780fa8a1b188431485130a1a3252289c5051a0a14362a585650b0514160f488e2846721f418384e7046623da273ce6302562352119c30704662354471818b058a221a119c2ab099609740238233131e0b443f344cb99fa132632c8c91045a34fa251c2f1004d120e2228c97088f087c66e4445844636e2221c5591d6110de6798d3b045a32321fcc33b07ea23dc33383ca87ef07e46bf43f59bf6398a1ebcdd91ce618ba1e6c04b05490a5e14b82950a52005c10d43cb838a23e21e4c09700c619140c185e109a611f469b43ad8306134a1becbd917de088c5ea437b9ba20fa2026c39b06d215bc45284db00990dce13d827710950d8e1b1822d045e2bb21b1cb0f04562bc20facb99045a2d7a0f3c5bb0c323a4a0f1c1e303ea30420f1c1e3188e077c60241e383c6079c5fe435f8232125c0ba4335909e35842718de91af622844c680070a320cd2066c66d12f9019662180cd00c90cd64c3805d07f10bde3338ed685970d8c6a6414b87ea0fdc2d880b102960fa2152c2970c8a178c70640d981b2240a14ec315057d095622a8c7d197e08945c04251877e21b424142479436251c17b8954805f31ec6368c7918ee0b440174243867201c211ec2e91a8d07fe77c8ef683fb022c36c409388f2024a0fdc3930e761d520e7cd6b0d75072e15282a319d107262fb85e6836b13ac1eb41ab89d638aa0d3c4e71c5505160078dc90b7d04fe2aa82430795043e16082af13a103c645d87311171033e2ea85c3187103361518c128013002438b408f8946023c2ff862a80d701ac6ec408f8a9a152c6e3407b89b20722035c54b0c6501a66ea819c80c7111c747404d869a0df2025c4b11bb1012623c847b055d00be15089c680531b7c20a8360804b1584008400180022ac2008c445088615247564003848e0f241e6400180022a9c220847908de012c543801114d2000c5478049155607a40148abd004a2b0c3188627141a041447b402580962a1c0018a8f00922aac0f48001154e00445348029004a2af2014c44103fe25ec08288e280070044534804b150e00bc0008aa7088a1104001814500922aac0f4804d03fe1e2c5b6897b15720a7c2a3844b034a2b0c365854b0dd600a4301404d8096000c0a28049155607a4543802f157a14ec36586eb15562af43148335059901260088a6900962a1c0008aa704aa07ec078833d1582012455e81ef009a19342e08abe809b2af423c846f158618c4313897e809307ec12a81af099a132c220847b0aca1e2c5b6825300f60dec55c8bb304a2152c55a81871586112c4f589310602283a001c001154e0044534804b150e1114220844708f211ec45b804903f62ec444e8a6f03de))))) (q (q (q (ReplayFast.packedGroup 6 0x2782024c8e918f201ec45682bd058a271c4f08eb5022201244ee407b83ba19b44ef40078002071417689e2800307141788001000e267413b898080d7125c08c81050aba1acc6e6813703e2381a02dc0170016029a003c0010796054419e81c505e226744c08041126e001c0ee81951426219c26c809b02ca1ad4358869d0e7e01ec4fc805b015628045ac8b79083207b413a405b80b6108c06d405b816202cc2128a08800f00040e283cb05e22674020893713020cf445e80ad09ca066c433805b019a35840038b21161a077c0f782bd058a2c4c59389d5142a075c30984a900d61612066c8bd1302219c02d899d013602ac5008aef06e2001c7028a08815b00040e288bd07960bc44ce8041126e0544509819f09b202b45008e89082e12fa056ca13117a0544056873d0e7e21ec3588e750aba27545078eb50183214c50a40ad917a1d1c20e840b13f2374c50440418316063c0c988bd10ce02b45094001867a0cec000804118f60c1c03e80c111c6248444e819301aa25f4334897e80fb07740c5807c81830004020833b067a31ec18380c11122064c33688b881830004020833b067a31ec18380c1060a033446a81930cda23d2066cc79058a0544066819301aa04f63368a1081ab00340888bcb020a19b450540cd858a24ac0cf89350e820862060c19b031e01f63368932809304145e54041808201240cd80cc80930bc41b9802680830bc413b802680670cec5528aa3067a0bb41788b5f03760eb4117400185e2009c31c833d06760104328864d009200cc47180d512420c1c000821f159a342c56781fd079e2f6c4bd83650f610006471815105da02bc04c864d0ca20cec16c8001156e1bd40fe86b7079e059426e897a806701041768049015e192c32882f1006607a410f81eb1566000409e8b1c8067010402480030c9a194419e81c5067601f467f8acb19e633dc019830717b20f3c1b28cf5089624c40c7819310c2282c167841f006101f6326833d0676077c0f681ef00fa11c427d847d159e2b5c317830703e901f6325864d0ca20cf419d82ed05e200cc03e8acd027a2c8a03ec0af060a0b6c168807c8067194401981fc80fb0f3c1b2865900fa069c368840117ba346c0608d0c834f34845f08d110c4a03062258a0c80fb0d94316807d1bb20f5c4e78cf117ae112c675407d895a37045958ca700a200d403e40498082192c3268651067a0cec17682f10092030418381a7077e07a40ef81ed03de075416d82d1044a3b3c5b28aef16fe29c42a48b6d0aca19641548b83058e1b4216dcc99163632f400086590a922db42b28cc10da237ec163cdd908e614420eaca73044a2ab20d3c097046e12ec0d381ab03be06dc04a84fb08fa2b5c31781f4836f2aa412e865915a106ae5658ac90129069e0f4822b14f229dc04a40c1837601dc0f4822b172101de5668acf01290126325864d0ca218e419e833b05da0bc447180d512420c1c0dd8211012e08dc22284bb12e6376417b897e80830cf417682f1009201dc18382c30082030447189210316063c0c9889d109625f420283fd083210344bb81ab12f103060f481df0182021c12a865904ba3472043c231044e2dac32c825d17050106176833d009201dc1618307060a021c0d381ed036e01040748b29044e196458d81691655010603b833d06760bb417880ab0752115c31e863f046a339402080a7002e075414d818b12560fd40fac62512690106005803d006a010414d8b1f15ee196c59241d5802e3b9414d8b1f05a22c6a0d3c8e3124203560c5818f03262274425897d015b108c202408783d224840c7837280ef0cf419d82f1086e01dc22b808702ae02ac0ca80e9015a035411681e9166a0d445f940d596462f6c0f68350810f08bc1188d0680ef0cf419d82ed05e218fc03b822b088e07d40468d6680ef341c118822702ae08d465c4049867a071419d82ed05e2193c32484cb01aa0a3c068804909ae01dc04381e903da2b346838b230462055c09ec0e90279021e2f48921010e06540cd889d12fa080c334897b0bfa25fa043c92102a218e4278884b0136055c05583a9034e25ec21e84dd0d460594357887b0dde1c147188cab05b20b1c2c680870685069e4cf849f094a067a0abc1f516f501de0a885e90316063c0c98077113a1a8c4c585fd12f501de0f481df03da341c6518b230462014403b803516f5012614780d102a2192432785e906760bb41788305060e0b440ab81e903da0b6c0d383590316012445582c50d460752024c4fb067a0cec024812b01160abc73180a708ea00d472e8b1b06c71ccc11e43599256086444881dd024624cc73186691269069e2f480d102a20c1418382f10676193c324815705b607b40ef81e9067a069c06042db832a063c448892b04330b1435189351d6a24c20d3c2f1067617a4327864901a20c141838157067a0bb40d3892b108e012404d8b6b14e62d2c32c8b82834f062c0c981a7115622e40958e630cd222ea0d3c1510bd20b1435181a703ab274c2fe89ce834f04ac7318a1110ca075404d840508322bbc1fe89ff1c9601da0abc15112e6248427d818b031e064c095889d109625f415786a3080a103420c847512f60ff44bc8977133e069a06ac2f105da132c324864f0c720cf419d82db02ae19140c18a5b0026005c00581270a1a0c1c10c81e911c6) (ReplayFast.packedGroup 6 0xbc4016820b041209a413580470a9215842c785af0b7e0fbc06183f1017e0ab41ea80fb0f160e2c6be8580805f11bc23c806315aa2b145558acd0c5e18943e6402d8002074c0e881af00361934008833d06760bb40168265005e11c427d847d15ae2b3c317862501a6274a017c14b004a006c325864d0ca2004400081db067a071419d82ed066200fc0dd80311b8a00bc11985450c4a00ec4e68c92807719ec31a86cb0dda069416480a105422dda018c58f0062116c22f855108ea12841a285310bce0a5400580ff077900c60d3803b00622f4c4e389cf060e041403e88aa807f052c012801b0c9a1944008800103b60cf40e2833b05da07f41e7836500ee00fc63d4077834e00ec0188cc317a632ec22589ce807f342c5ed8d010a8a189434a844b0d9e17d201dc1a70062271c4e7830705a224ac03e8d5d11560a540828bd68063195c2d8830500ce0a8403d88ad13ba24b40828d5d052a2f5a016c025067a0cec136814b004a006c326865100220cf40e2833b05da0bc4018803f159e06ec685800303fa0f3c07086251a062f6c1b283491a0200b45914031804a006c326865100220cf41788ad3198231fc69082250c4a2e0c00181fd079e038468a8be106ca0d246888b2b005b0ddc01840258036192c326865100020cf40e2833b05da0bc403b80230296069c01281c704ba06dc28f8094804b0edc04881b1041609bc01280cc80470744757838d0199006e008800103b60cf419d8331004600a400d8c7d170200b401d829f010e032c68f85450c4a100a043c03b06761cdc000403b867a008c00d8b810676341c0148011038a0bb4178814b052e069c04d80a719d9006e19e80230052004400081db038a0cec17682f10662036c1188b7b025a006c14b81a716ee021c150803b138e143c18382c901db24ac334819313a1006e011833d0052036c118801b0b862e0a00dc29f067a06c4008800103b60cec17682f1066209742cd82ab0416086c0fc80cb0ac2006c29880ed170904b619d833d04622dec17683cb029623a432c8087060e2e0c46a82611aba062206dc33d004600a419d8c7b01b60f2c0a58659025a31fa06dc33d00462d6419d8c7b05da0bc40148011038a026c06d812d0b8631fa096c29f067a06c4008800103b60cec17682f1066209742cd82ab0416086c0fc80cb0ac2006c2988c8101db177412640db852e069c63b80a78542271c42c8307031e24aa014c255005208c4707402996b2089c5b54023867a0cec01180290a0a31ea014c00105e20cec19e8023008e07440538028808f08240238268814f16c4008833d038a0bb4178814b034e195c046830500ce0a8449681b9031e016c14a408d938e0c1c4958051832600f633689d08053000419e81c506760bb413581d10296069c32c8c7f1a3a089c660402380020cf40e2833b05da0bc40b482350a5200a402d8023053631ec63f80d10e6e00fa014c2ed02d2000419e81c5067603840768763029600a42298d088053069c32c8d1d0ba63452011c2ed05e2023411a852902d2004400081db067a071419d805b014e0a6c011803d006a034439b80291a0e347401fc659034d00a61988541034a1b2c37585c31a122f8459581a70266199c166401180020cf40e2833b05da0bc4013803f002231e40148cfb195e0b0c11883cb034e2de40e8816904121d8c023c0e9069100a619e801118f22b2c56482f1004e00040ed82ed0ca2193432583cd19fe02545ec83bf0d2a000c1e786cd19ee0d943818cf506c2112c014837710c203a45904011802200fe1788027067a0cec570843715be1944028401185e2009c1768011079623a418383dc80230bc40138001067a0714176812d034e1964008803f02d2036c32581ab008e018c14a801700b605540748905041d036e65780da83570bb417880270cb200fc0b486510c9a06ac5508a9f18e20f3416883cf179a277403d8105115906ae325864d0ca2026417880270002076c10f83f919b20f3c5ea85450bbe0d9434a8cd10d96112c33d85f2807f132464880af043e335a008c2f1004e0cf417683bf012e00fc328864b0b2a08dc008825d15c62b9426941a793c6275402089b080230cf4000820b05da0bc401383bf012e06c419d82e910be16c42b0803f0ca2004448284d2825b0bc40138001067a0cec1768ebf034e1cdc0e88063053608246da85290a5a179423f812d077e08f442f86510b6200fe273803e825b11fc01a80e91bda04b20d3c001067a0bc40d3805b01d238520d3c00b002e0bc40138001067a071419d82ed077e0edc6b3821b0e6e146c2cd80fd0196132414c8653014613a42dc8b39172e283c2258b9282ab002c07f83d081b731c41118c8e81ab18f470b8d66819b194c04a8595120a217a065c2ed05e2193c32483c880d713647424051867a0cec17682f1191a10dc679821f0c96025466740498c72054c18381551249001e339866d148d0006003800105da25d2003c00105da001c03d82ed06760cf4000800700d6012447482f1132222b40288acb19e62b2416186510c9a192c0d583cd04a22f641e7810513b9014645688e913220af416281ed03be271c4f08eb5022227740828bdb15ee2f3c32c805117c209740f280e91c5101ae00082ed11d20bc44c88007019606540cd818f115a277c496814f00d6277400680ad8cd2)) (q (ReplayFast.packedGroup 6 0xbc417680010cfe0cec160802f006604cc0828a0d00762c541518b2c807700e410289a30c5900ce5f282a317a100be001801305e20cec19e800105da0a7c33f8025022200bc1fb8033026617645f8403385e2000401983f70006004c19d833d05da0a7c33f8025022200bc2ec8b32805f33cc5ed81cb0266328c0198b22802700d41788331004a0a4c001829f029600043ac833d06760bb445688b70c720c1426e803b008200c41518013194634041fb80331a0a2c8c3148379117639344584013800600ec19d833d00020bc41988025052600d417688ad060a0a7c0a58639116e13740208031054604443ac803f044200bc0098625089622ec65883f70c5901060a8844505b2224437a818f0d6e3a1441a403f80060a7c0a58025116e137401a82ed115a0c140a8863905e20cc414980010eb20cec327864d088600fc35786ef05b208841118b98807f22b40a88e8902ca22cc240809707b100ee001829f0296009445b84dd087a00d417688ad060a054431c84f102220bc41988293000219fc3ac833b17ca0b5c69586f508961adc2608d2f1d120e64327864d08860f644594035804a0bc4198829300060a7c0a582ed038a22f44f18a0f034e01040428936804b000c14f814b05e200043ac81c506760bb43e782d30016122425284a1004a285450988bd13f2278c4ce8609058213b408d8041034e24dc56e8d391cea0d7c35f83750d090096178800100060a7c0a582ed067a0cec00584a1094a11dc23a875905a61f3c012829f0cfe009c31c8151060a19b445c89f51422046c0878031088a0b6449986f3031e37343748862801713a43ac800a806700e40fb81bc806333cc11182210fad00be68582211a162e6c11182451a8900b60fc8ed51b0d004e5ed8b3d044609145f9400b8476371a001c2f100021d6419e81c506760bb401380030296271c4ea800b13a61f3c4e7808d0026026c42c8195031e22ac042892a80270bb400082f10676071401380030296275419e89c70016274c3ac87cf011a273c26e863902a20594357887b0dde1d8416c8211002624ac0b88ea1016211ac1bd401385e20714013800300a22752005c9d500160c1c076400b8016216404d827b16f633cc22186251a15002e0cd866913a1000e00182f100021d6419e81c506760bb443e8d7f1d7606fc43681bd048208fc316851d001600e414d80d100260544017803108ee048c0958dcf03c200b450a88bb141a24d41838084806321b4120802f02a237cc0de803910fa35fc3168ebb0eb20abc23a81e1028e0e54016897f117628344fb810500c22bec57a82d115f100b6016897b058a22da017c49504a100b6017889d116215cc671802d089633845ce402f820a1a8c016c62506f9004e0df851d037a002c14d8039047e21b475d897513c2004c157847503c2051c4ee88ad020a0b141be401392ea06f401c8ebb1afe1d6423b81230256373c0f088ad125a27644ee82c5029e018426e81050269000e1788001038a0cec17681d10e6e1b54009801b0006278c012c0ad13bd000e19d81d105e20bb400087370daa006c00980031dd20f2a00dc6131bf60aca009c2f105da000419d87370daa07441c681ad067a13d4272819b0326004c77d8db50536194c23b851d0a4a14a404a850304d609a41f7814480271cdc0e88013002e049c07c82b304d609a423a80c507de140a001c15105e20bb4000833b0e6e1b5414781d10eb20cf40e2800314262844303801b11720124499818f0256062443182b3002e002c02d80fd013611d407c8a1d1952117450586250d45006e19d8123063236d426a84dd01fa117c505400382a20bc4176800106761cdc36a81d10eb20cf40e280030316065409182b31b6a11d430b8013002e002c02d80fd1c3e11743b48a1d00ea015c1358269016203141f883ef036a006c012866713fd0096051841110a6008e64f8a0c80370f7c4338a0f13f2280420a80d880070cec39b828f038a000c4298011942a24d402488ba80070bc4176800106761cdc0e8833d038a04ac0c482b3002e002c6ae861d01f2361c061826b0a3616fa000c2f1004e000419e833b05da0bc400d8023005a026400180110296271c0188151032a066c0c788ab13a224ac25b8b8c8023074401240038036008c0168099038a0cec176829f029600444f1804102a224dc73a86bd0d62059425a84450422000a008c01b004600b419d860b00220a7c0a58151005d00b6019822b005900be31c800304220b6437887650915000e24185db0006269a016c023067a0cec17682f1037629ec0ab8a7d0759004614f814b0046006c00882ed005e27840168195031e22b4006892d010a2772017c2c1115a077433489de8047006c0e282ed0046052c0d3802f138e0c1c495818f006309ec42c402f85da0714011814b034e006c1828309125a063c016c27b10b5008e000833d038a0cec17682f11d7e074439b8eaf071a0824012802d03f2032c06a802309ca13ac328802f0436217c00b8561031236d40918dfb033e01cc2c0402f9d5e074429185290b3634dc137861301ca214c2c0817911020e3c0cc402d85e20cec19e8001004a006c176845504d209ac328864b0a92163c2b085af028a0ab406180bf01fe0572012c209008e03a401a86d680370bb419d833d0022006c3268025005e192c3288001038a) (q (ReplayFast.packedGroup 6 0x400581dd005a0a2c35e86b1005e24cc74489fd0062019c01240318b6216cc05d8a04805b0a2c000801500360024005802f03ba001c0018001005900be3368014805b24cc73a802583e62742005c66d117213944dc80890015006e00a80010cda199c47a8dab11ed005618b800700060004176893706ae23e400488bd03ba284c49b80c100262754152811d060626840b78c4302020a8c0a08d2518262db443f4013896237640918da1042a398a008c413069a0eca005c70909fa07746ef8e590a1222cc07888b5091222c41fe85a7062e0132004c131000605440038001001636ac00980090672090c127800d0046044426e81050d46058c5e08bc90bd21abc32c887b126e39d4125801b13a90026009821100161884098800302a2001c00082ed05e20024088801109ba0414351816317761acc39483d30a8600545da802d047e2ef40ed85df067e00ec2f7825b04be2bcc3a88bb71792159c0e64015845608b459b80af178d002604b844109d21f3c6be8759001203ec1db8d67153a134a008c931062e283c31c8011060e111418789ce802700040058dab05e2004c012841b03fe1d6409f87cf002a2ee45dd8221166d00960098001001636ac098800302a20bc4121800d0222008c08286a317722cdc2f482250c5a36cc5da4013800200140058dab026200340888013178e005608283170045004e098800b001a044404c80011b56001c001864d048a0d94009833904860054011ca0b002f19b450740158c9602640a8800105da0bc421e84dd020a05845408a8317822ee454286af1a960b541688705177a0e640aa815d1bf9004e00981050ad22eec10f8bb8802724c422c8a0a802318e449283070d7a30c437882d90442088c10f8ea68017001c18b800b126e199c49a400b862e002c001800105da0bc40088357142a0cfc145828910ae004c4c0809b05a20b142b88b4d1876311c02d816b0535004618380850cce2834384813c8017000c0a880070002002c0178935062e285431c8925060e388a005c00b04860ce4098800700060a24125801110a600042728e59006a1464311401398860b1417b4011942a24d40088639060e111414782ab13a5002e17682f1012e04c40038001067e0bd400586510c9a192c1db8237062e005c01184bb061e3adc39580130049002e000833f05ea0bb40038003062e0c3c3958031001608d42ce8653006a214c012400b85e20bb40008003000e00c419f82f5012e00543ac83d900161c2401a8033126a021450640358002377c237870909ea0bb4178864906c500ce32986231ace153c1c1400b85e20004001800700620cfc187872b062e0bd401280130016188c7238de680170bc4005847108820bb432489a307e6134a009c1310222004c08282ce80272efc160801280630cfc187872b062e0bd4098815109ca13a40128111059e041429986a2805f001460e8c270c4a19346154025942224d422c835f02de02140518101141a27fc2b5841d13ed005600a817d180e08ac5aa402389ca12ec6ef401597f23b045a44007862a000419f8015000e000c0008c9d05e20a2c1448025004613946b28e591366142423b8519018610d40c084d11682078c19a866712fd008e1768001004a0a2464e82f11316008c13c823f043636bc0f1402385da0004092802503120a541448c9d004500961448001024a32741768253049626cc4a482950047070c012803d10a6198200ac007193a000c00082ed1b5600340118339002a0a240178253030a252423b848502520764319402f824a062414a802f007a0c14032401584960052017c11111f222f45078105177a2ee41688bc08047000472140078002001c18a80228053115401440239b4a01e401b8121024a061476d8113009e039c3e785fd0c5a081c1c58b66800f04840ee8c9d00020c5414e8125030a131c0a68ed9000e1fac47b8a11138a030c05e8865140e050c04d840d0045009664e80c0802727444ea866913a5001e66487ec80070bb40008003125a001c4ef8c9d0cda278a003cc9d1b562152001c2ed11d2053c000800710b6004c00186bd10f61ac439e8e8913b626e44ef84d90742040401289d90ad627742ae8e0311590096249841d09fd004e176800111d2001c42d89c70626278c33689df09ca1cc433389e0800f053c04d801313ba1c244ef84d902ca1abc43d8003138e0c4c75a80068027053c26e81650d66373400989df09ca077472c88ad13b204641d24003829e3534718895713c5000617682f1038a000c14f814b004a00040c58195004e00bc4f189dd125a216c26e8d4d029e3baa017c2f1000600040c58027032a0774012829f029605440188931108e00bc499403180060a7c0a5815105e207140008027032a077473a86bd0d6200c4509806b10cd00c6001829f02960bc4000802703ba0094305866d06321374505402f8136004e2118c9e80030094001829f02960bb41788331052600d4278860b0026046c000830506122774496843d020a12440c7819310b6277c04d815f0d5e1acc358872f1b9a1cfc1b38139026e0d0407a890313c2015c4ec897507fa0e5a000c013006a009408882f106620a4c001829f0296000419e833b05da00bc5f38031020a277431c8151088a0b6449886f5031e064c35b886100d6282a017c013004a0444001829f0296) (ReplayFast.packedGroup 6 0x226c4b3896307c225a2035c66f0cee284a033c61318dd01062138e36806300c4013403b9b4e1aea01bc491023d004e01d80131cd6274a009c067007600dc035886500262f8c49a89e102a212ac31d8d51023a085c4ff82591ac2281c02089f6806f004c0338037007624d40a7806b10ca137418f89d31aa21af43588e8505de266a035c0131dde019e01d80538cee2842024c14f1dd6355a020c48d00ca181425c4037831a386a009ce6b002500b60c8832a802700ec45d803b057611240888331020a2a2431d804109f2137400986a90092378470886a70bd21ac42728653005a0bbc1d5815f02c6009c5f6814d029e028c26989650772175c5f540138076274c01d844902220aec0828bbf00820644248863b023626ec39681a90bd21a9c3588013006e0a9c437809d135a139432985ad1479012601d86a9048e02144a3853f12a90106024803b0082014c17a808500cd014e6f780490076014c020807f00cf19dc4b740499c4a00ec033804880d313746f08dad07a5019e19881088093012402981c10081014e33b8a2e809319dc522403789ba00da020c67711a500de0af8037020a230201dc03b009204ec033805309f218ec27280eb1b7a183c32e804104ce098c12b85bd00161edc0a781b3050636f417a87e1016602d45d585011759019e01d8049027618ec02984f909ca03ac77987750015018638684e50bf6194a029c4b10c1e13e409080530a1637a42618487070a1d0a024c677009200ec19884491c7a068403083291b321dac07e8da080c304ec19881a110c60a0c6de8e7f0b7a099c13182571752303c0308553128901861528c2f054630b202cc14f09ba058c2628da8809300ec02c8677007e01844e8814f1b7a18ec73e825705ea38c443d86f9066e012415b897c80c304344994059807619dc13f827312fa012673f85bd001e36f413184b10c1e01bc3178209035a367201fc4f91bee0ac4650832901ee012a01dc03b007e12a41988e3d033a366a01fce3d007d00ee71e803a808f16b422b403b807600fc254803d0082011c44a893f02360ae40d4813b129d011e254803d11663bc403f80851d22286201fc049008e00fa024c6771b7a0bd404288b8807f19dc44c403d88621cd201dc03b112200ec73f85b1007a0e9c219842d007e39ac455403f807e355a01ec677117100ee6de82f5010a011c1d38433085a04ec01e8e6b0075011e6de82f5010a183c33b8e130652254c0e089448083183c19486630b7a003c75f8642807f1b0445a83bb116100f608d82b90d0606a44a6403b92820f8449e403782a2059201ac993016202a2016c0691cb1005e00b8a0c8027056432083211dda139429a8013078a16ac32940178cea005c4f54023893a01746fa4017804619b400b81dd1415008e18b8a0e802f23cc1768023005a064c2728e591c6a005c01a803d086900d62368d64805b277445b802d0046139400b89fb006a218418b80371406381449883a707fa283c31c8307124a1afc36086c50df61a743b689f30936017413a85d90b96119c1c04037914a283201ac4e503361cc44de808914ba29842b7806706260eac51482c1188d00b601184e5002e27ec01a88bf12a204642e288610e622904333802c806b008c2728035112e0c5c03a88d10e6201cc4304035806a005c4fd84df006e218418b803b0c7201644984037802e27ec01184e50e620c5c5078037124a1af43588047094500f60c98315018626ca01dc15b12d900de333896a806b053c0a88950804700d41868022806b00d401b8918806b282c01a803b193a010201dca0b006a22fc00b89fb12a2105c336803b06bd00d65058035062e00f201aca0b006a282c24b801713f600fc498806105ea01241818071145901864988119082e05d2023c1511d11005e00b80470426282a023c2ed00c235840008e6d137221842718509084e01dc1fe806b008d01de18b8074808f246c48886670ade247464e804680d7018427180010a12109c2838489137221847368d6100ee0c5c0358a0f0cce297c530805d0b66016c0588315136501ae736806a80ef000403089b910c2138c28484271cda358403b831700f629045308a67068e0f8a03bca3b00ee297203ec2ef004d01ee00a806680ef02cc1f1840f0d821a7405484a280d701ac4b54075924e233a039c347195501ae333896c80cf199c531406581660da42048e9e80c3005c505405b88420da428a871f0e461bec34f83810bb20372028c15f009b380406f4049860a0c1c4a14047911623744888239122900de18b8046805f05447424017805e0c5c00b4033806e00ca023c66d123901063368a42807f19b41898a0e807b19b4468403b92ae290a01bc6711ce100d664e8016806719dc52b40318136057a017c67713d500b618b8a42804b05fc6ee401b8c8e004a00ac4090521004e0ac84fb064a39540498d62801736746664009816613dc722400780362392001c003004d001626d844e8007006c00480150002000c0ee8dab0cce22ea001c01b0012002c00a866d1172001c00d8003002a18e400082ed05e224cc4318307013609ec3338a11000a0ce454b8a99169e004c055805b13a2009403385c31899001600082ed05e22d2454a8a930156016c0128c37000a05a4067402585da192c6a5815d0781002e001801b02a2002400a8639000e)))) (q (q (ReplayFast.packedGroup 6 0x2434c869b00d61bec6e6837f14a1017e02e849b0c260024254805e80ab02c4193812b04b2358427a805480bf04ac12c8d6109ea27c42d9805e818702ec0048d6113c900d600484e30952140c1fe8d6105de00ec01a80270d32026c358801d02bd02ee06a88ea80bf016c058832700ab061c26684d100aa011c0c182b4806719bc4474015802a000e17880028047189405f401589c6005421382590a1210e423980c31af100566b080150012008c00f819d07fa377c23a8033106e232446188c7112602ec1b4814f0c7610ea019c0150012008c0ce8709002e3584082805f002a0024011819d0e12005c6b080e71d720bd4042884912ba25647358032804700540048023115d02ee00486671195008e00a8009001e3584011877b019621dc05d80ed001238944348609023621d41b484ef093605da05dc0090cce21e2011c0150046016600489ee80470054004800f01d2389431d80f10176005c011881300b1008e210800900461c3c34489b70fea016205dc0090066288c16080ba806710f4210800909de0da4011870700662722078c0e90c76389400a8009001e35844058a1f058202ec076c059002d02ee08d8009137602ec2f4809b008e264a074c0e7002900d600482ef006a0c72073c00901cb199c4f840159ac2038c48589091112210448680150812008c02e86670e1e243c3448e25087e23ea071c67511ed0386337891e80bf21dc5248a5300be257a00ac90911122104486890b002a236206fc4790c2235da00cc4910452041400c40db881e367a06cc00901ab19bc47c40d3901e00243d440d190d6002441f40cf9092002441c40cd92b2002446d40cb90e2002442140c7851a0f1c18d8c0b055611ec17182e709a60fac1f68270818b10a46a740b7829e02dc0b682f51d79030605e89a9144d02f61b780bc817f04640a784dd020a36546f040bd85fe24ea05dc10512523782056c5bd001e06c405640b5899e06d2057ce7f04ae36f2056c25f091d0106020847304b1029e765890e814708540a3409981322404183890e81432104059890a81330c0417c890680d7041426e86b102ce01aa04bc35b0e010256004809b014621ca048c0011b5500c62208030811b326c085408b8106294a044c2e105ca0aba035c4dd087a35bc350806b07323a72043c1510025013630985fd00990206082802e80ff272418289d680ef14840fd40098cea002203ac4dd09be27ea038ce9906ba194a003c2f1000d01be30681c880d713741e94069881e0d4a029c4af070d00ce24e81168063022c73b4009801200cc00b807f00d2014c3848071031a00cc037803100ee27fa018c053093e09646b0803300ea01fc034870900e20634018806b048e1d741fe84e107560a0c04082b712fe24d44fb8a07023a12cc4da80270b6216b414284068103014c019807500fe01a43848071031a01ac1238283066e1be443d8d57126901c603780330662014c24f8069018e1c240ce812f0fd60162034c0530e1201c40cb806880e3014c384849f006604bc0408087032201c43c18058810f014c3ae83310e120674216803300fe01d4035824707fa353c04384df0112355c6cb86bd10f6040450387110df2321c1cd8337069617541d74089806624d2043c03313fd0206029849f025e1c243ae8033066210c4038878300b2067203fc03300d6274a03dc32d091d01de10b893480eb01bc3238053093e00cc0f383231c26358c30a85b70c02354a038c66f110901be019866f142901ae33780331cd62852034c03310c9014e019805280b30cb4669404d8eaa0e4c02284a90e121d74315819d08620e22019c04d0066016470587cf068a042c33787ee80c73aac21a4059801a00ca024ce3b0bb2172c6a04033809a00cc004804909ca13d431d813b01d61f94005404d8012013433b8e0b00e1013633b8a0a80670024019804d1bfe0032026ce3d009319bc50740338cde002433b80331c16284a019c3311c7a00cc532403b89f605643208ecc8027137401d40098cde004c0048a14806f13bc7464031829e05444aa402f813a073c0af4009802601bc141866f00d600dc6ff83a707fa12a427a8069005e00c4091804b1bee018c2f4856d05ea01240808147126e015c1c789f901c6280412c80091411012649b805913c500c6337828306620cbc17d893713aa053c6ab811d042e21ec50086f904b210bc2d68337141227e415b89b51302170c1428d06805f0ff425484f509ba009c04d80490246012c03182f5006204040a389e300ae013401740318bd2137401886af0d6621ec394845108c63a8449b406985de0e9c27a80c70662009c04d80690c26048c18d80671bee0acc14681d70e0210bc1c280ab14e101a60138dff009313744ea8049126d00de337806b09ca01d403b803700d2184c4f1815100f617a435188bc80f712a431740698cde275201bc2eb117a00dc15c820d02361a9c03485e903521ac41a5815f0132027451f85ad1cae011a03bc33105e501d617580c7066236ac0ce83a707fa0bbc01380310d6a1a7405480b1063a275445e8105006e357c01840718cde284a031cdf70246184c15782b300c607440eb83850e0101be009866f0cee01bc5098ef310cd01be337806b10ce0e9c254866f05d600f40368433085a01bc45e814f09ba058c3598dcd092202041998e0680df) (q (ReplayFast.packedGroup 6 0xbf401a401989ca006c09d88de802b001418b80150cea210200ac21d0002001417984e50036007c1fe8013013e19d446c827b064600346b1890b0b6209f2009c00111dd003e1a684db004500361918ec6800b00140488014800b02ec00489f1002a0e9c6d584e50176002400084f5001a003c0028de301e610b402380130f9e17f46be804d008a3a8c0fd83e70712194c04780df0c820cbc05e8048802700244f58009005600640a7801313c900664ae80c901990016007800d002a36ac000819d000a02342fe8076800b02ec004885d002a02ec006800f00b636ac0ce80090032012c01985e913d600244eb89e502a200146b589aa803300244e48019125d00ce00482ef132600040558dab033a0e9c27284f50c26012c091864d011210d40638d54801f003405d801509ca3754004885d000200242728dd51c0a003c177802f10e6256c51980731499003e2728dd50012217400083a707fa13946ea8e050012264c007802f801227a4041892e801f0024439895b00662932006c015017637fc007800d00da37fc02d8051007a00ac01b802b001200bc4f240519bfe01b4088800100ea0e9c1fe84e5001213d432082ef02b202ac4c98095007a00ac0af8a6d0d6a134c2d387151c9100de06880870195003e6ff8015001a005405d806d0012217402e80bb002a37fc088800100ea00244f5809d09ca3814007806d1bfe0e9c1fe8009095200ac0af86b50e2a017c4f4809d02be1ad438a86b30e521abc38d843d00120e6c1e183b50696168c2d985d50e9a01441b3846100ae0e54228857b0aee17a432986370e1600dc0a887fc80bf02742728009000213d432082ef02b202ac4c98a6d08ca134a02ec0bb00b70004023c00913cd00f600489ea806b02cc27b8697013e0e8a015c009020a22ba011c3690e2500560018014802315bc24c809d09be0d340178e09000a00441d8810702060dac1b685ed0bd616941ce4019829e0b2a00ac01513de039400ac0090cea0382000c4e30002378c10984ab04b2003c00c8015001200ac011877b001621da011c02b002a002400c80010956096400782130046294c409800a804700ac00a80350c1e008c0a78047005600d400084ab002a002412c800f04263584405800a806b005400480190002084c4f7402b802a002400084e30426378c42e8015001200042558259042627a46b080010426138c6f484ab003200540158009006a008c0a780b3007a016c06081710d821c8428a85b313e1016e004804b0c2627c409180b3029e16cc034851508c61c8c02d86c500ae028c05b403d949601cc518403b801224ba01aca3714b201cc4af402b802a002427180010426378c42e8015001200042558259042627a400a80230012138c00084ab0a060ff410980330055008e01d801580320004255825909c6140c1fe82131bc6358401a8023002a2434420890912160284307803d1202054c023c63b00c900f618f8647007a23ea00ac023003200042558259001e138c6f180150ee2002c42240158046006400084ab04b2003c00a89170f5a002a00ac023006a006400084ab04b2003c271850307fa358414188f70c1e005402b863b1cfe01847108753001602bc76e40418276211201ec11d00ca12f47284023806a006427180010956140c1fe82590426378c6b080d9121a2104484890b0142243c053836907ca1c8c3628cab02e62404184802311f500d600c80010956096400784e31bd2084c46f88d90f3e002c33788e08047184c09180670636025c15940198002138c1098de30046002442e8035004600f400480010956096410989e91ac2138c10984ab0a060ff4004814f0c7602cc02a80650032186c4e4403d804600ee004800109c637a4109892e806b008c004800104260392019c0b3029e026c23480a88047138c00084ab0a060ff412c8de90426378c6b0867510822364484890b0142199c487863b003223ec30d831f00ca054c480401986d21264279811d0c120d3c2cc401592721a5c06d4001800226e401e819b0952005400c888d0012232200cc015000226e40cd8019001222ba00cc015000226e40cd867511110056000803d095226e40cd801500b200f425488f6802b000401e84a9137206440cd84310eba005400480170046006417985ad014a02d402385e904061a8c0a8894a803326e40c8819b063e0062011c009085202fc4974019803200243338960802b000401e84a908ea26e40cd84310eba358401982f30b5a02941ed80b51b06011c2ab80350046005c21e8014806b02942d6874f050e02b41244033800200f423a89b9033623ac70980238cd623e200cc023040500564dc81910336236408c84f31ac22424480803d091202644878b8d0c0e18e435f86c50d0a1db41b483e9121616c4020400189c6005425485070002005400c84e30952141c00ece3d0339006600c88af001200ca00cc0bb0012217400a84e30952141c0ce80bb0012096428183fd1ac200d402a805d003a27a400489f100ba16cc004807f1392275c08d860b02a218e41f480190ece27ac37d8dcd06fd007600484e30952140c1fe8d6105de00ec013827b0136007402840558012279201ac01509c612a4283819d0176002412c850307fa184c01a82f30b5a030c02e805f14aa28d427881510c7201ac02a805d01ba0a041aa898480d7) (ReplayFast.packedGroup 5 0x2c1448edb000d002e18a800b001a001c0c5812109f60afc09281851b1a1334009804f00220cfc1298ee103c600e4010401180221462009c007031604840c28125001613f40a481411ae2129428c811300860cfc12981e31315002e18a800700f2015c6d281010016062c09084d9057e06140a680b1067e09cc0b186b50d3a035c04d84a2802305ac2b180528017001c100800a801b001c0c5812106220614092830b067e094c0c4400789fa001c0048003034621744578011004a275c0048673084627bc0068e0b13d5004600480030a2d002e3368866800f002c0048007001f19cc4f740078016002445780070c1e39544eb8e0b13d6003420589e90172107420b89e5084a279a006c1510e8e1cfc358855c801703bc003c39f000b002428b400180020c5c0024001800e0014006800100da3bcc7058dbd05ea002400c89ea8003001c27a84e5000a18ec000800d001e37fc00980eb1cfa002400885bd0016204c3dd80830ef5004e0008005001a003c254863b0c1e01841d38e7d1b7a139403e82ef05c20b7c16e80ab015e39bc0bd806f005206b45a083fb00c50046004881101a6002a007c01d1b55003600784ab000e13d42728de3000a18ec0008dff0b0e0034018860100121f7c3ed89e710ba0274017842b075600541c8864d0bf22e842da85c3174500361fe8009002e00ec0a7800d008e1f643ee885d135600bc35986b508561bec394871500222792007c4e5000e001431d80090002004c6ea83ab001e1d74384849f0c0203cc0fd864d1cd6031400a8d3d0baa33e2007c4e51baa18ec0048017022200ac00d805900aa003c1a6801f018a01c45f4401f9bde0bd400c400f8012003c4ad401980120064497401b89ca37541d5802d018a2fb400ace1d13dd004e0038009000a0004009819d0e123ae400b82f5002a006604288ae8027001c0028013093e18ec097860100121f6c03d4013800e005c0008075000a0cb4015863b0dca002427284f51b761ce4049814d02c61acc6e689c913de04e4457400d829e00245278877002626ac357887b001a2e2c51b8e751449003e00488c5017e0214160800e802b033c004895b033a224c04080cd094e366a009c009011621da007c7571441001e00283170002001c2728de31baa004c002863b1cfa16c41d3842d1c160ff4477888711da23c447984db09360d341ff800f0e3a168c6b7844d0ca5004e07188ea800f0014009800700fa005427a84e50c7603ac47b87a30015005671e88f68027001c251867511d5001e0038015043a00141798041043a000400282f309ca006c00f83fd002a004c00c831f0276003448b890d11fe))) (q (ReplayFast.packedGroup 2 0xc33b840b001227a2005c0030022001433b8c8b13920c0c6b989e908160d7c4754009800619dc20b842313ce2174004800a800b00340028677000623aa008c6770006275a006c0011266000c33b892e80173a1c0134009843a0bca003c9ed001223d2002c005000e002471e800e800b0014003cc9d062a) (q (ReplayFast.packedGroup 1 0x19dc001800f0cee000c002813b0a2d00160018677001e19dc00185170cee000c00588af002200140a98e0b13d600246de82f5022a047401f89c88013) (ReplayFast.packedGroup 0 0x200140018006800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20894 : (runProg 6 (evenMask 217) (s20894,get4 s20894 0) p20894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h87 h90 h92 h94 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4520,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,(R (R Z5631 u26 26) u90 90),Z1027,Z1027⟩,⟨Z2051,(R Z7300 u16 16),Z2051,Z2051⟩,(R u126 Z2989 126)⟩,⟨⟨Z193,Z4880,Z193,Z193⟩,⟨(R u56 Z1220 56),(R Z6170 u16 16),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u107 Z2238 107),Z7432,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3324⟩,⟨⟨Z459,(R Z5138 u78 78),Z459,Z459⟩,⟨Z1582,(R Z6766 u16 16),Z1582,Z1582⟩,⟨Z2476,Z7660,Z2476,Z2476⟩,Z3637⟩,⟨⟨Z773,(R (R Z5351 u26 26) u90 90),Z773,Z773⟩,⟨Z1862,Z6978,Z1862,Z1862⟩,(R Z2675 u120 120),Z4032⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4626,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5664,Z1098,Z1098⟩,⟨(R u56 Z2068 56),(R Z7325 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3052⟩,⟨⟨Z264,Z4951,Z264,Z264⟩,⟨Z1361,(R Z6312 u92 92),Z1361,Z1361⟩,⟨(R u107 Z2270 107),(R Z7502 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3403⟩,⟨⟨(R u107 Z545 107),(R (R Z5195 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1612 87),(R Z6819 u92 92),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2510 113),Z7685,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩,⟨⟨(R Z827 u78 78),Z5445,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1913,Z7027,Z1913,Z1913⟩,Z2731,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4758 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1138 94),Z5740,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7349 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u87 Z343 87),Z5009,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1423,Z6438,Z1423,Z1423⟩,⟨(R u45 Z2312 45),Z7575,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3464⟩,⟨⟨(R Z612 u92 92),Z5251,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6913,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z7809,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3760⟩,⟨⟨Z932,Z5500,Z932,Z932⟩,⟨Z1979,(R Z7180 u16 16),Z1979,Z1979⟩,(R u56 Z2841 56),Z4224⟩⟩,⟨⟨⟨Z161,(R (R Z4832 u26 26) u90 90),Z161,Z161⟩,⟨(R u87 Z1190 87),Z5840,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2212 43),(R Z7389 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z381,(R Z5072 u78 78),Z381,Z381⟩,⟨(R u94 Z1495 94),(R Z6540 u92 92),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u109 Z2356 109),Z7614,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3555⟩,⟨⟨(R Z693 u16 16),Z5276,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1780,Z6940,Z1780,Z1780⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨Z992,(R (R Z5605 u26 26) u90 90),Z992,Z992⟩,⟨Z2017,Z7235,Z2017,Z2017⟩,(R u113 Z2928 113),(R (R Z4442 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4552,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u92 92),(R (R Z5637 u26 26) u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2056,(R Z7304 u16 16),Z2056,Z2056⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z221 65),(R Z4911 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1232 87),(R Z6194 u92 92),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2242,Z7439,Z2242,Z2242⟩,Z3339⟩,⟨⟨(R Z483 u26 26),(R Z5148 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1591,(R Z6775 u16 16),Z1591,Z1591⟩,⟨(R Z2485 u128 128),Z7664,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3653⟩,⟨⟨Z808,Z5403,Z808,Z808⟩,⟨Z1875,Z6984,Z1875,Z1875⟩,(R Z2680 u120 120),Z4056⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4648,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z5687,Z1105,Z1105⟩,⟨Z2079,(R Z7329 u16 16),Z2079,Z2079⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z295 u78 78),Z4963,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1400,Z6354,Z1400,Z1400⟩,⟨(R u107 Z2274 107),(R Z7512 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3434⟩,⟨⟨(R u107 Z556 107),Z5219,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1616 87),Z6825,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2515 113),(R Z7695 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5451,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,(R Z7056 u16 16),Z1943,Z1943⟩,Z2770,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1144,Z5758,Z1144,Z1144⟩,⟨Z2155,(R (R Z7358 u16 16) u92 92),Z2155,Z2155⟩,(R u126 (R u94 Z3191 94) 126)⟩,⟨⟨Z354,Z5018,Z354,Z354⟩,⟨(R Z1435 u26 26),(R Z6454 u92 92),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2322 109),Z7583,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩,⟨⟨(R Z616 u92 92),Z5257,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6920 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3794⟩,⟨⟨(R Z957 u23 23),(R (R Z5588 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1985,(R Z7185 u16 16),Z1985,Z1985⟩,(R u64 (R u56 Z2848 56) 64),Z4252⟩⟩,⟨⟨⟨Z165,Z4839,Z165,Z165⟩,⟨(R u87 Z1195 87),Z5978,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2223 43),Z7407,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3270 64)⟩,⟨⟨Z390,(R (R (R Z5116 u26 26) u78 78) u90 90),Z390,Z390⟩,⟨(R u94 Z1500 94),Z6616,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7635,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3583⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5297,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z6955,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3884⟩,⟨⟨Z1000,(R (R Z5610 u26 26) u90 90),Z1000,Z1000⟩,⟨Z2022,(R Z7250 u92 92),Z2022,Z2022⟩,Z2946,(R (R Z4452 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4560,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z5644 u26 26) u90 90),Z1042,Z1042⟩,⟨Z2060,(R (R Z7310 u16 16) u92 92),Z2060,Z2060⟩,(R u107 Z3033 107)⟩,⟨⟨(R u65 Z232 65),(R (R Z4924 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1275 u26 26),(R Z6244 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2246 43),(R Z7450 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3357⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5159 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1604,Z6790,Z1604,Z1604⟩,⟨(R u49 Z2495 49),Z7670,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3665⟩,⟨⟨Z812,(R (R Z5432 u26 26) u90 90),Z812,Z812⟩,⟨Z1884,(R Z6993 u92 92),Z1884,Z1884⟩,(R u113 Z2712 113),Z4084⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4728,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5708,Z1114,Z1114⟩,⟨Z2090,(R Z7335 u16 16),Z2090,Z2090⟩,(R Z3102 u92 92)⟩,⟨⟨Z300,(R (R Z4982 u26 26) u90 90),Z300,Z300⟩,⟨(R Z1410 u92 92),(R Z6410 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2278 107),Z7539,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3452⟩,⟨⟨Z565,(R (R Z5241 u26 26) u90 90),Z565,Z565⟩,⟨Z1625,(R Z6845 u92 92),Z1625,Z1625⟩,⟨(R u113 Z2521 113),Z7723,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5480,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1965,Z7123,Z1965,Z1965⟩,Z2787,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4800 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1179 87),Z5768,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2178,(R Z7378 u16 16),Z2178,Z2178⟩,(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨Z365,Z5046,Z365,Z365⟩,⟨Z1477,Z6482,Z1477,Z1477⟩,⟨(R u109 Z2327 109),(R Z7590 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3498⟩,⟨⟨(R u45 Z628 45),Z5262,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1755,(R Z6925 u16 16),Z1755,Z1755⟩,(R u113 Z2553 113),Z3842⟩,⟨⟨(R u87 Z967 87),(R (R Z5593 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1989,Z7207,Z1989,Z1989⟩,(R u56 Z2853 56),Z4352⟩⟩,⟨⟨⟨Z185,Z4859,Z185,Z185⟩,⟨(R u87 Z1200 87),Z6054,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2227 107),(R Z7413 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z396,(R (R (R Z5120 u26 26) u78 78) u90 90),Z396,Z396⟩,⟨(R u126 (R u94 Z1560 94) 126),Z6727,(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7641,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3591⟩,⟨⟨(R Z748 u16 16),(R (R Z5314 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,Z6963,Z1833,Z1833⟩,(R u56 Z2646 56),(R Z3978 u78 78)⟩,⟨⟨Z1006,(R (R Z5616 u26 26) u90 90),Z1006,Z1006⟩,⟨Z2038,Z7267,Z2038,Z2038⟩,(R Z2970 u26 26),(R (R Z4468 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4580,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1070 87),Z5655,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2064,(R Z7320 u16 16),Z2064,Z2064⟩,(R u107 Z3042 107)⟩,⟨⟨Z247,Z4932,Z247,Z247⟩,⟨(R Z1304 u90 90),(R Z6264 u16 16),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2250 43),Z7489,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3393⟩,⟨⟨(R u43 Z519 43),(R Z5178 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1608,Z6803,Z1608,Z1608⟩,⟨(R u113 Z2506 113),Z7679,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3679⟩,⟨⟨Z822,(R (R Z5438 u26 26) u90 90),Z822,Z822⟩,⟨Z1890,Z7012,Z1890,Z1890⟩,(R u113 Z2719 113),Z4104⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4751 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z5716,Z1131,Z1131⟩,⟨(R Z2100 u120 120),(R Z7340 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u45 Z3121 45)⟩,⟨⟨Z335,(R (R Z4986 u26 26) u90 90),Z335,Z335⟩,⟨Z1419,Z6422,Z1419,Z1419⟩,⟨(R u45 Z2306 45),Z7570,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3458⟩,⟨⟨(R Z588 u16 16),Z5247,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u94 Z1653 94),Z6902,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u49 Z2525 49),(R Z7741 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩,⟨⟨(R Z905 u26 26),Z5493,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1972,(R Z7175 u16 16),Z1972,Z1972⟩,Z2830,Z4212⟩⟩,⟨⟨⟨Z146,(R (R Z4826 u26 26) u90 90),Z146,Z146⟩,⟨(R u87 Z1184 87),Z5787,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2203,(R Z7383 u16 16),Z2203,Z2203⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z375 u16 16),(R Z5063 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1490 u30 30),Z6518,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2333 45),(R Z7595 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3519⟩,⟨⟨(R u109 Z660 109),Z5268,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1771,Z6934,Z1771,Z1771⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨Z986,(R (R Z5599 u26 26) u90 90),Z986,Z986⟩,⟨Z1994,(R Z7228 u92 92),Z1994,Z1994⟩,(R u64 (R u56 Z2858 56) 64),(R (R Z4429 u26 26) u90 90)⟩⟩,⟨⟨⟨Z189,Z4867,Z189,Z189⟩,⟨Z1215,(R Z6064 u92 92),Z1215,Z1215⟩,⟨(R u107 Z2233 107),(R Z7424 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3317⟩,⟨⟨Z429,(R (R (R Z5126 u26 26) u78 78) u90 90),Z429,Z429⟩,⟨Z1575,Z6753,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7647 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3614⟩,⟨⟨Z755,(R (R Z5345 u26 26) u90 90),Z755,Z755⟩,⟨Z1853,(R Z6972 u92 92),Z1853,Z1853⟩,Z2663,Z4008⟩,⟨⟨Z1019,(R (R Z5624 u26 26) u90 90),Z1019,Z1019⟩,⟨Z2046,(R Z7295 u16 16),Z2046,Z2046⟩,(R u126 Z2978 126),Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1028,(R (R Z5632 u26 26) u90 90),Z1028,Z1028⟩,⟨(R u56 Z2052 56),(R Z7301 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u1 Z200 1),Z4882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 Z1221 56),(R Z6171 u16 16),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u107 Z2239 107),(R Z7434 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3325⟩,⟨⟨Z466,(R Z5143 u78 78),Z466,Z466⟩,⟨Z1584,(R Z6767 u16 16),Z1584,Z1584⟩,⟨(R Z2482 u128 128),Z7661,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3639⟩,⟨⟨Z774,Z5367,Z774,Z774⟩,⟨Z1863,Z6979,Z1863,Z1863⟩,(R Z2676 u120 120),Z4038⟩⟩,⟨⟨⟨Z35,Z4628,Z35,Z35⟩,⟨Z1099,Z5665,Z1099,Z1099⟩,⟨(R u56 Z2069 56),(R Z7326 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u64 Z3063 64)⟩,⟨⟨Z267,(R (R Z4953 u26 26) u90 90),Z267,Z267⟩,⟨Z1362,Z6318,Z1362,Z1362⟩,⟨(R u107 Z2271 107),Z7504,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3417⟩,⟨⟨(R u107 Z548 107),(R (R Z5209 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1613 87),Z6821,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2511 113),(R Z7690 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩,⟨⟨(R Z829 u78 78),Z5446,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1918 109),Z7028,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2734,(R (R (R Z4138 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4759 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1139 94),Z5742,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7354 u16 16) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u87 Z346 87),Z5012,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1432,Z6442,Z1432,Z1432⟩,⟨(R u109 Z2314 109),Z7576,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3465⟩,⟨⟨Z613,Z5252,Z613,Z613⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6917 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2530 49),Z7812,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3763⟩,⟨⟨(R Z933 u90 90),Z5502,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1981,(R Z7181 u16 16),Z1981,Z1981⟩,(R u64 (R u56 Z2842 56) 64),Z4232⟩⟩,⟨⟨⟨Z162,(R (R Z4833 u26 26) u90 90),Z162,Z162⟩,⟨(R u87 Z1192 87),Z5842,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2214 43),(R Z7390 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3262 u128 128)⟩,⟨⟨Z382,(R (R (R Z5075 u26 26) u78 78) u90 90),Z382,Z382⟩,⟨(R u94 Z1497 94),(R Z6558 u92 92),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 Z2357 109),Z7625,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3561⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5284,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1781,Z6942,Z1781,Z1781⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨Z993,(R (R Z5607 u26 26) u90 90),Z993,Z993⟩,⟨Z2018,(R Z7238 u92 92),Z2018,Z2018⟩,(R u113 Z2934 113),(R (R Z4444 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4554,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u92 92),(R (R Z5638 u26 26) u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u56 Z2057 56),(R Z7305 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z225 65),(R Z4915 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1235 87),(R Z6234 u16 16),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2243 43),Z7440,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3351⟩,⟨⟨Z500,(R Z5150 u78 78),Z500,Z500⟩,⟨Z1601,(R Z6776 u16 16),Z1601,Z1601⟩,⟨(R Z2486 u128 128),Z7665,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3654⟩,⟨⟨Z809,Z5409,Z809,Z809⟩,⟨Z1879,Z6986,Z1879,Z1879⟩,(R u49 Z2688 49),(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z5688,Z1107,Z1107⟩,⟨Z2080,(R Z7330 u16 16),Z2080,Z2080⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z297 u78 78),(R (R Z4979 u26 26) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1407 u92 92),Z6402,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2275 107),Z7517,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3436⟩,⟨⟨(R u107 Z557 107),(R (R Z5235 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1617,Z6826,Z1617,Z1617⟩,⟨(R u113 Z2516 113),Z7705,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3712⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5459,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1955,Z7083,Z1955,Z1955⟩,(R u126 Z2777 126),(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4786 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1175 87),Z5760,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2175,(R (R Z7360 u16 16) u92 92),Z2175,Z2175⟩,(R u126 (R u94 Z3193 94) 126)⟩,⟨⟨Z356,Z5020,Z356,Z356⟩,⟨(R Z1437 u26 26),(R Z6456 u92 92),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2323 109),Z7584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩,⟨⟨(R Z617 u92 92),Z5258,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1731,(R Z6921 u16 16),Z1731,Z1731⟩,(R u113 Z2550 113),Z3799⟩,⟨⟨(R Z958 u23 23),(R (R Z5589 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1986,Z7190,Z1986,Z1986⟩,(R u64 (R u56 Z2849 56) 64),Z4312⟩⟩,⟨⟨⟨Z166,Z4849,Z166,Z166⟩,⟨(R u87 Z1196 87),Z6009,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2224 43),Z7408,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3271 64)⟩,⟨⟨Z391,(R (R (R Z5117 u26 26) u78 78) u90 90),Z391,Z391⟩,⟨Z1518,(R Z6715 u16 16),Z1518,Z1518⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7636,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3585⟩,⟨⟨Z724,Z5300,Z724,Z724⟩,⟨(R u43 Z1792 43),Z6959,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2617 113),Z3885⟩,⟨⟨Z1001,(R (R Z5611 u26 26) u90 90),Z1001,Z1001⟩,⟨Z2025,(R Z7251 u92 92),Z2025,Z2025⟩,Z2949,(R (R Z4458 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4562,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1050,(R (R Z5646 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u56 Z2061 56),(R Z7312 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u65 Z233 65),Z4927,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1278 u26 26),(R Z6246 u16 16),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2247 43),Z7462,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3359⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5169 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1605,Z6794,Z1605,Z1605⟩,⟨(R u49 Z2496 49),Z7674,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3671⟩,⟨⟨Z813,(R (R Z5433 u26 26) u90 90),Z813,Z813⟩,⟨Z1885,(R Z6994 u92 92),Z1885,Z1885⟩,(R u113 Z2713 113),Z4088⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1126 94),Z5709,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2093,(R Z7336 u16 16),Z2093,Z2093⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z309,(R (R Z4983 u26 26) u90 90),Z309,Z309⟩,⟨(R Z1411 u92 92),(R Z6412 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2299 45),Z7544,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨Z579,(R (R Z5242 u26 26) u90 90),Z579,Z579⟩,⟨(R u64 Z1632 64),Z6858,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2522,Z7725,Z2522,Z2522⟩,Z3721⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5485,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1966,Z7126,Z1966,Z1966⟩,(R u56 Z2795 56),(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4801,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1180 87),Z5771,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2195,(R Z7379 u16 16),Z2195,Z2195⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z369,Z5048,Z369,Z369⟩,⟨Z1479,Z6484,Z1479,Z1479⟩,⟨(R u109 Z2328 109),(R Z7592 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3500⟩,⟨⟨(R u45 Z634 45),Z5263,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1756,(R Z6927 u16 16),Z1756,Z1756⟩,(R u113 Z2554 113),Z3847⟩,⟨⟨(R u87 Z969 87),(R (R Z5595 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1990,Z7215,Z1990,Z1990⟩,(R u64 (R u56 Z2854 56) 64),(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨Z186,Z4860,Z186,Z186⟩,⟨Z1201,Z6056,Z1201,Z1201⟩,⟨(R u107 Z2228 107),Z7415,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z399,(R (R (R Z5121 u26 26) u78 78) u90 90),Z399,Z399⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),(R Z6748 u16 16),(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7644 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3593⟩,⟨⟨(R Z749 u16 16),(R (R Z5340 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,Z6967,Z1837,Z1837⟩,Z2648,Z3984⟩,⟨⟨Z1009,(R (R Z5619 u26 26) u90 90),Z1009,Z1009⟩,⟨Z2041,Z7268,Z2041,Z2041⟩,(R (R Z2971 u26 26) u62 62),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4588,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,Z5660,Z1093,Z1093⟩,⟨(R u56 Z2065 56),(R Z7321 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u107 Z3044 107)⟩,⟨⟨Z261,Z4936,Z261,Z261⟩,⟨(R Z1305 u90 90),(R Z6278 u16 16),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2251 43),Z7490,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3394⟩,⟨⟨(R u43 Z522 43),(R Z5180 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1609 87),Z6806,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2507 113),Z7680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨Z823,(R (R Z5440 u26 26) u90 90),Z823,Z823⟩,⟨(R u45 Z1892 45),Z7014,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z4112⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4752 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1132 94),Z5719,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R Z2101 u120 120),(R (R Z7343 u16 16) u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u87 Z336 87),(R (R Z4988 u26 26) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1420,Z6426,Z1420,Z1420⟩,⟨(R u45 Z2308 45),Z7571,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3460⟩,⟨⟨(R Z590 u16 16),Z5248,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 Z1654 94),Z6905,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u49 Z2526 49),(R Z7744 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩,⟨⟨(R Z907 u26 26),Z5494,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1973,(R Z7176 u16 16),Z1973,Z1973⟩,(R u87 Z2831 87),Z4214⟩⟩,⟨⟨⟨Z158,(R (R Z4827 u26 26) u90 90),Z158,Z158⟩,⟨(R u87 Z1185 87),Z5789,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2204,(R Z7384 u16 16),Z2204,Z2204⟩,Z3237⟩,⟨⟨(R Z377 u16 16),(R Z5064 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1491 u30 30),Z6520,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2334 45),Z7606,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3521⟩,⟨⟨(R u109 Z663 109),Z5269,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1774,Z6935,Z1774,Z1774⟩,(R u113 Z2558 113),Z3866⟩,⟨⟨Z989,(R (R Z5600 u26 26) u90 90),Z989,Z989⟩,⟨Z1995,Z7230,Z1995,Z1995⟩,(R u64 (R u56 Z2860 56) 64),(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨Z190,Z4868,Z190,Z190⟩,⟨(R u56 Z1217 56),Z6070,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2234 107),Z7426,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3318⟩,⟨⟨(R u65 Z437 65),(R Z5128 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1576,Z6756,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7648 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3620⟩,⟨⟨Z756,(R (R Z5346 u26 26) u90 90),Z756,Z756⟩,⟨Z1856,Z6974,Z1856,Z1856⟩,Z2668,Z4010⟩,⟨⟨Z1021,(R (R Z5626 u26 26) u90 90),Z1021,Z1021⟩,⟨Z2048,(R Z7296 u16 16),Z2048,Z2048⟩,(R u126 Z2983 126),Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4532,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R (R Z5633 u26 26) u90 90),Z1031,Z1031⟩,⟨Z2053,(R Z7302 u16 16),Z2053,Z2053⟩,Z2999⟩,⟨⟨(R u1 Z206 1),Z4902,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1228 87),(R Z6172 u16 16),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2240 107),Z7436,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3327⟩,⟨⟨Z472,(R Z5145 u78 78),Z472,Z472⟩,⟨Z1585,(R Z6772 u16 16),Z1585,Z1585⟩,⟨Z2483,Z7662,Z2483,Z2483⟩,Z3641⟩,⟨⟨Z775,Z5375,Z775,Z775⟩,⟨Z1869,Z6980,Z1869,Z1869⟩,(R Z2677 u120 120),Z4040⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1101,Z5669,Z1101,Z1101⟩,⟨Z2076,(R Z7327 u16 16),Z2076,Z2076⟩,(R u64 Z3065 64)⟩,⟨⟨Z289,Z4960,Z289,Z289⟩,⟨Z1365,Z6320,Z1365,Z1365⟩,⟨(R u107 Z2272 107),Z7508,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3432⟩,⟨⟨(R u107 Z551 107),Z5210,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1614,Z6822,Z1614,Z1614⟩,⟨(R u113 Z2512 113),(R Z7692 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5447,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),(R Z7053 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2737 56),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4765 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z5744,Z1140,Z1140⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7355 u16 16) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z348,Z5013,Z348,Z348⟩,⟨Z1433,Z6450,Z1433,Z1433⟩,⟨(R u109 Z2316 109),(R Z7578 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3467⟩,⟨⟨(R Z614 u92 92),Z5253,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6918 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z7813,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3764⟩,⟨⟨(R Z934 u90 90),Z5507,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1982,(R Z7183 u16 16),Z1982,Z1982⟩,(R u56 Z2844 56),Z4236⟩⟩,⟨⟨⟨Z163,(R (R Z4835 u26 26) u90 90),Z163,Z163⟩,⟨(R u87 Z1193 87),Z5856,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2216 43),(R Z7392 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3263⟩,⟨⟨Z384,(R (R (R Z5089 u26 26) u78 78) u90 90),Z384,Z384⟩,⟨(R u94 Z1498 94),(R Z6560 u92 92),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7628,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3581⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5289,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1782,Z6947,Z1782,Z1782⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨Z997,(R (R Z5608 u26 26) u90 90),Z997,Z997⟩,⟨Z2020,Z7240,Z2020,Z2020⟩,(R u113 Z2937 113),(R (R Z4446 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4556,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1039 u92 92),(R (R Z5640 u26 26) u90 90),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2058,(R Z7307 u16 16),Z2058,Z2058⟩,(R u107 Z3028 107)⟩,⟨⟨(R u65 Z226 65),(R Z4918 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1253 u120 120),(R Z6236 u16 16),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2244 43),(R Z7445 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3352⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5154 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1602,Z6781,Z1602,Z1602⟩,⟨(R u49 Z2490 49),Z7668,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3656⟩,⟨⟨Z810,Z5416,Z810,Z810⟩,⟨Z1880,Z6987,Z1880,Z1880⟩,(R u49 Z2700 49),(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5697,Z1108,Z1108⟩,⟨Z2084,(R Z7332 u16 16),Z2084,Z2084⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z298 u78 78),(R (R Z4980 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1408 u92 92),Z6404,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2276 107),Z7520,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3439⟩,⟨⟨(R u107 Z558 107),(R (R Z5236 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1618 87),Z6831,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2518 113),Z7708,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5461,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,Z7107,Z1962,Z1962⟩,(R u126 Z2780 126),(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1177 87),Z5761,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2176,(R Z7373 u16 16),Z2176,Z2176⟩,(R u126 (R u94 Z3202 94) 126)⟩,⟨⟨Z359,Z5023,Z359,Z359⟩,⟨(R Z1439 u26 26),Z6462,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2324 109),Z7586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩,⟨⟨Z618,Z5259,Z618,Z618⟩,⟨Z1742,(R (R Z6922 u16 16) u92 92),Z1742,Z1742⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨(R Z959 u23 23),(R (R Z5591 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1987,(R Z7192 u92 92),Z1987,Z1987⟩,(R u64 (R u56 Z2851 56) 64),(R (R Z4318 u26 26) u90 90)⟩⟩,⟨⟨⟨Z167,Z4854,Z167,Z167⟩,⟨(R u87 Z1198 87),Z6034,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2225 43),Z7411,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z394,(R (R (R Z5118 u26 26) u78 78) u90 90),Z394,Z394⟩,⟨(R u126 (R u94 Z1549 94) 126),Z6716,(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7639,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3587⟩,⟨⟨(R Z746 u16 16),Z5302,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1793 43),Z6960,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2628,Z3886⟩,⟨⟨Z1003,(R (R Z5612 u26 26) u90 90),Z1003,Z1003⟩,⟨Z2026,(R Z7252 u92 92),Z2026,Z2026⟩,Z2960,(R (R Z4460 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1065 u23 23),(R (R Z5651 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2062,(R Z7315 u16 16),Z2062,Z2062⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z237 65),Z4929,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1301 u90 90),(R Z6248 u16 16),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2248 43),Z7463,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3388⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5172 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u87 Z1606 87),Z6798,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2503 49),Z7675,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3672⟩,⟨⟨Z820,(R (R Z5435 u26 26) u90 90),Z820,Z820⟩,⟨Z1887,(R Z6997 u92 92),Z1887,Z1887⟩,(R u113 Z2714 113),Z4092⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4738 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1129 94),Z5710,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R Z2098 u120 120),(R Z7338 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z323 u23 23),(R (R Z4984 u26 26) u90 90),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1412,Z6418,Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z7567,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩,⟨⟨(R Z586 u16 16),(R (R Z5244 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u64 Z1643 64),Z6859,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2523 49),Z7727,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩,⟨⟨Z883,Z5487,Z883,Z883⟩,⟨Z1967,(R Z7173 u16 16),Z1967,Z1967⟩,Z2827,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1181 87),Z5773,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2201,(R Z7380 u16 16),Z2201,Z2201⟩,Z3211⟩,⟨⟨Z372,(R (R (R Z5060 u26 26) u78 78) u90 90),Z372,Z372⟩,⟨Z1481,Z6486,Z1481,Z1481⟩,⟨Z2329,(R Z7593 u92 92),Z2329,Z2329⟩,Z3501⟩,⟨⟨(R u109 Z657 109),Z5265,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,(R Z6928 u16 16),Z1768,Z1768⟩,(R u113 Z2555 113),Z3849⟩,⟨⟨(R u87 Z979 87),(R (R Z5597 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1991,(R Z7217 u92 92),Z1991,Z1991⟩,(R u64 (R u56 Z2855 56) 64),(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨Z187,Z4861,Z187,Z187⟩,⟨Z1213,(R Z6061 u92 92),Z1213,Z1213⟩,⟨(R u107 Z2229 107),Z7419,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨Z406,(R (R (R Z5122 u26 26) u78 78) u90 90),Z406,Z406⟩,⟨Z1572,Z6751,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7645 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3595⟩,⟨⟨Z750,(R (R Z5341 u26 26) u90 90),Z750,Z750⟩,⟨Z1838,Z6969,Z1838,Z1838⟩,Z2652,(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z1016,(R (R Z5620 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2043,(R Z7293 u16 16),Z2043,Z2043⟩,(R (R Z2972 u26 26) u62 62),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4612,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5662,Z1095,Z1095⟩,⟨(R u56 Z2066 56),(R (R Z7322 u16 16) u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3045 107)⟩,⟨⟨Z262,(R (R Z4939 u26 26) u90 90),Z262,Z262⟩,⟨Z1306,(R Z6280 u16 16),Z1306,Z1306⟩,⟨(R u43 Z2252 43),(R Z7491 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3395⟩,⟨⟨(R u43 Z531 43),(R Z5182 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1610,(R Z6808 u92 92),Z1610,Z1610⟩,⟨(R u113 Z2508 113),Z7682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩,⟨⟨(R Z824 u78 78),(R (R Z5442 u26 26) u90 90),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u45 Z1899 45),Z7017,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2725 113),Z4120⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4755 u26 26) u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1135 94),Z5729,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7345 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u87 Z340 87),(R (R Z4990 u26 26) u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1421,Z6430,Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z7573,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3462⟩,⟨⟨(R Z591 u16 16),Z5249,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u94 Z1665 94),Z6909,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u49 Z2527 49),(R Z7759 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3758⟩,⟨⟨(R Z930 u90 90),Z5496,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1975,(R Z7177 u16 16),Z1975,Z1975⟩,(R u87 Z2833 87),Z4216⟩⟩,⟨⟨⟨Z159,(R (R Z4828 u26 26) u90 90),Z159,Z159⟩,⟨(R u87 Z1187 87),Z5796,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2205,(R Z7385 u16 16),Z2205,Z2205⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z378 u16 16),(R Z5067 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u94 Z1493 94),(R Z6537 u92 92),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2336 45),Z7608,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3524⟩,⟨⟨(R Z665 u78 78),Z5270,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1778,(R Z6936 u92 92),Z1778,Z1778⟩,(R u49 Z2579 49),Z3868⟩,⟨⟨Z990,(R (R Z5602 u26 26) u90 90),Z990,Z990⟩,⟨Z1997,Z7233,Z1997,Z1997⟩,Z2893,(R (R Z4431 u26 26) u90 90)⟩⟩,⟨⟨⟨Z191,Z4869,Z191,Z191⟩,⟨Z1218,Z6072,Z1218,Z1218⟩,⟨(R u107 Z2236 107),Z7430,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3319⟩,⟨⟨(R u65 Z440 65),(R Z5133 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1578,Z6761,Z1578,Z1578⟩,⟨Z2435,(R Z7649 u92 92),Z2435,Z2435⟩,Z3632⟩,⟨⟨Z767,(R (R Z5347 u26 26) u90 90),Z767,Z767⟩,⟨Z1858,Z6976,Z1858,Z1858⟩,Z2669,Z4012⟩,⟨⟨Z1022,(R (R Z5627 u26 26) u90 90),Z1022,Z1022⟩,⟨Z2049,(R (R Z7297 u16 16) u92 92),Z2049,Z2049⟩,(R u126 Z2984 126),Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,(R (R Z5635 u26 26) u90 90),Z1034,Z1034⟩,⟨(R u56 Z2055 56),(R Z7303 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4908 u26 26) u78 78) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1230 87),Z6182,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2241 107),Z7438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3328⟩,⟨⟨Z477,(R Z5147 u78 78),Z477,Z477⟩,⟨Z1588,(R Z6774 u16 16),Z1588,Z1588⟩,⟨(R Z2484 u128 128),Z7663,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3652⟩,⟨⟨Z776,Z5389,Z776,Z776⟩,⟨Z1873,(R Z6982 u92 92),Z1873,Z1873⟩,(R Z2679 u120 120),Z4048⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4640,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1102,Z5671,Z1102,Z1102⟩,⟨Z2077,(R Z7328 u16 16),Z2077,Z2077⟩,Z3067⟩,⟨⟨(R Z294 u78 78),Z4961,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1371,Z6350,Z1371,Z1371⟩,⟨(R u107 Z2273 107),Z7509,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3433⟩,⟨⟨(R u107 Z554 107),Z5217,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1615 87),Z6824,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2513 113),(R Z7693 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5449,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1939,(R Z7055 u16 16),Z1939,Z1939⟩,(R u56 Z2750 56),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4771 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1141 94),Z5751,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7357 u16 16) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z353,Z5014,Z353,Z353⟩,⟨(R Z1434 u26 26),Z6452,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2317 109),Z7580,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩,⟨⟨(R Z615 u92 92),Z5255,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6919 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),Z7844,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3773⟩,⟨⟨Z936,(R (R Z5587 u26 26) u90 90),Z936,Z936⟩,⟨Z1984,(R Z7184 u16 16),Z1984,Z1984⟩,(R u64 (R u56 Z2845 56) 64),Z4244⟩⟩,⟨⟨⟨Z164,(R (R Z4837 u26 26) u90 90),Z164,Z164⟩,⟨(R u87 Z1194 87),Z5861,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2222 43),(R Z7393 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z385,(R (R (R Z5115 u26 26) u78 78) u90 90),Z385,Z385⟩,⟨(R u94 Z1499 94),Z6614,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 Z2360 109),(R Z7633 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3582⟩,⟨⟨(R Z696 u30 30),Z5291,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1784,(R Z6949 u92 92),Z1784,Z1784⟩,(R u113 Z2613 113),Z3883⟩,⟨⟨Z998,(R (R Z5609 u26 26) u90 90),Z998,Z998⟩,⟨Z2021,(R Z7249 u92 92),Z2021,Z2021⟩,Z2942,(R (R Z4448 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4558,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u92 92),(R (R Z5642 u26 26) u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u56 Z2059 56),(R Z7308 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u65 Z227 65),(R Z4920 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R Z6242 u16 16),Z1254,Z1254⟩,⟨(R u43 Z2245 43),(R Z7449 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3353⟩,⟨⟨(R Z507 u78 78),(R Z5156 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1603 87),Z6789,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2491 49),Z7669,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3660⟩,⟨⟨Z811,(R (R Z5431 u26 26) u90 90),Z811,Z811⟩,⟨Z1882,Z6988,Z1882,Z1882⟩,(R u113 Z2708 113),Z4080⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,Z5699,Z1111,Z1111⟩,⟨Z2086,(R (R Z7333 u16 16) u92 92),Z2086,Z2086⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z299 u78 78),(R (R Z4981 u26 26) u90 90),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1409 u92 92),Z6406,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2277 107),(R Z7527 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3451⟩,⟨⟨Z559,(R (R Z5237 u26 26) u90 90),Z559,Z559⟩,⟨Z1621,(R Z6844 u92 92),Z1621,Z1621⟩,⟨(R u113 Z2520 113),Z7710,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5478,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1964,Z7110,Z1964,Z1964⟩,(R Z2783 u120 120),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4798,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1178 87),Z5765,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2177,(R Z7377 u16 16),Z2177,Z2177⟩,(R u126 (R u94 Z3203 94) 126)⟩,⟨⟨Z360,Z5044,Z360,Z360⟩,⟨Z1466,Z6464,Z1466,Z1466⟩,⟨(R u109 Z2325 109),(R Z7589 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩,⟨⟨(R u45 Z622 45),Z5260,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1754,(R Z6924 u16 16),Z1754,Z1754⟩,(R u113 Z2552 113),Z3830⟩,⟨⟨Z960,(R (R Z5592 u26 26) u90 90),Z960,Z960⟩,⟨Z1988,Z7203,Z1988,Z1988⟩,(R u56 Z2852 56),(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨Z184,Z4856,Z184,Z184⟩,⟨(R u87 Z1199 87),Z6050,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2226 107),Z7412,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z395,(R (R (R Z5119 u26 26) u78 78) u90 90),Z395,Z395⟩,⟨(R u126 (R u94 Z1554 94) 126),Z6719,(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7640,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3589⟩,⟨⟨(R Z747 u16 16),Z5304,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),(R Z6961 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u56 Z2645 56),Z3976⟩,⟨⟨Z1004,(R (R Z5614 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2032,(R Z7253 u92 92),Z2032,Z2032⟩,(R (R Z2968 u26 26) u62 62),(R (R Z4466 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1068 u23 23),Z5653,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u56 Z2063 56),(R Z7316 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z239 65),Z4931,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1302 u90 90),(R Z6262 u16 16),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2249 43),Z7464,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3392⟩,⟨⟨Z512,(R Z5175 u78 78),Z512,Z512⟩,⟨(R u87 Z1607 87),Z6802,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2505 49),Z7678,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨Z821,(R (R Z5437 u26 26) u90 90),Z821,Z821⟩,⟨Z1888,(R Z6999 u92 92),Z1888,Z1888⟩,(R u113 Z2718 113),Z4100⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1130 94),Z5714,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R Z2099 u120 120),(R Z7339 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3105⟩,⟨⟨(R u87 Z334 87),(R (R Z4985 u26 26) u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1418,Z6420,Z1418,Z1418⟩,⟨(R u45 Z2301 45),(R Z7568 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456⟩,⟨⟨(R Z587 u16 16),(R (R Z5246 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6901 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2524 49),Z7728,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩,⟨⟨Z895,Z5491,Z895,Z895⟩,⟨Z1969,(R Z7174 u16 16),Z1969,Z1969⟩,(R u87 Z2828 87),(R (R Z4202 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z4812,Z141,Z141⟩,⟨(R u87 Z1183 87),Z5778,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2202,(R Z7381 u16 16),Z2202,Z2202⟩,(R u64 Z3215 64)⟩,⟨⟨(R Z374 u16 16),(R Z5061 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1489 u30 30),Z6488,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2330 45),(R Z7594 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3517⟩,⟨⟨(R u109 Z659 109),Z5267,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,Z6933,Z1770,Z1770⟩,(R u113 Z2556 113),Z3854⟩,⟨⟨(R u87 Z980 87),(R (R Z5598 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1993,Z7227,Z1993,Z1993⟩,(R u64 (R u56 Z2857 56) 64),(R (R Z4428 u26 26) u90 90)⟩⟩,⟨⟨⟨Z188,Z4865,Z188,Z188⟩,⟨(R u56 Z1214 56),(R Z6062 u92 92),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u107 Z2230 107),Z7423,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5124 u26 26) u78 78) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1573,Z6752,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7646 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3613⟩,⟨⟨Z753,(R (R Z5344 u26 26) u90 90),Z753,Z753⟩,⟨Z1850,Z6971,Z1850,Z1850⟩,Z2662,(R (R Z4000 u26 26) u90 90)⟩,⟨⟨Z1018,(R (R Z5622 u26 26) u90 90),Z1018,Z1018⟩,⟨Z2044,(R Z7294 u16 16),Z2044,Z2044⟩,(R u126 Z2973 126),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,Z5663,Z1096,Z1096⟩,⟨Z2067,(R Z7324 u16 16),Z2067,Z2067⟩,Z3047⟩,⟨⟨Z263,Z4947,Z263,Z263⟩,⟨Z1360,(R Z6310 u92 92),Z1360,Z1360⟩,⟨(R u107 Z2269 107),Z7501,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3399⟩,⟨⟨(R u107 Z542 107),(R Z5191 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1611,Z6818,Z1611,Z1611⟩,⟨(R u113 Z2509 113),Z7683,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3683⟩,⟨⟨(R Z825 u78 78),Z5443,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u45 Z1905 45),Z7023,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2726 113),(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4757 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1136 94),Z5731,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7348 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u87 Z342 87),Z5006,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1422,Z6434,Z1422,Z1422⟩,⟨(R u45 Z2311 45),Z7574,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3463⟩,⟨⟨Z602,Z5250,Z602,Z602⟩,⟨(R (R Z1676 u92 92) u128 128),Z6911,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2528 49),(R Z7763 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3759⟩,⟨⟨(R Z931 u90 90),Z5498,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1976,(R (R Z7178 u16 16) u92 92),Z1976,Z1976⟩,(R Z2834 u120 120),Z4220⟩⟩,⟨⟨⟨Z160,(R (R Z4829 u26 26) u90 90),Z160,Z160⟩,⟨(R u87 Z1189 87),Z5804,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2206,(R Z7388 u16 16),Z2206,Z2206⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z379 u16 16),(R Z5070 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1494 94),(R Z6538 u92 92),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2338 45),Z7610,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3553⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5274,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1779,Z6938,Z1779,Z1779⟩,(R u49 Z2588 49),Z3875⟩,⟨⟨Z991,(R (R Z5603 u26 26) u90 90),Z991,Z991⟩,⟨Z2006,Z7234,Z2006,Z2006⟩,(R u49 Z2902 49),(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨Z192,Z4876,Z192,Z192⟩,⟨(R u56 Z1219 56),Z6118,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u107 Z2237 107),Z7431,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3322⟩,⟨⟨(R u65 Z449 65),(R Z5135 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1579,(R Z6764 u16 16),Z1579,Z1579⟩,⟨(R Z2457 u16 16),(R Z7650 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3633⟩,⟨⟨Z772,(R (R Z5349 u26 26) u90 90),Z772,Z772⟩,⟨Z1859,Z6977,Z1859,Z1859⟩,Z2674,Z4020⟩,⟨⟨Z1025,(R (R Z5629 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2050,(R Z7299 u16 16),Z2050,Z2050⟩,Z2986,Z4516⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20894 ok20894)

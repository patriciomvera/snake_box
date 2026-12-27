import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s34246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 12684992677) (lf 113259898847256) (lf 12684992677) (lf 12684992677)) (node (lf 12249052440094493458500) (lf 783720896652492844) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803497552822404) (lf 3228003) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131954281685166) (lf 13825065012) (lf 131954281685166) (lf 131954281685166)) (node (lf 1080987069898653896) (lf 116556554731572) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 7674593222366639472676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 12483584058) (lf 12282175639) (lf 12282175639)) (node (lf 9224218816401005428890) (lf 8264852997332330070040) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007643) (lf 1008918475039309900) (lf 1007643) (lf 1007643)) (node (lf 13724936101521842143284) (lf 7674638261661448142890) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1026915284114751620) (lf 819750800632234030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1080950779504132126) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1062965522348212272) (lf 1990851) (lf 1990851)) (node (lf 17114783983) (lf 9445831947411052724284) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 11142328842871013457934) (lf 116558836432926) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 15906611405) (lf 1144008871808827436) (lf 15906611405) (lf 15906611405)) (node (lf 59930162339885) (lf 6936768483318561112078) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 105565599039546) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 918834387863830582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 8560081973902582349860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959676955) (lf 15033720928) (lf 3959676955) (lf 3959676955)) (node (lf 12953559227) (lf 774702707113295896) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 1004406080123928584) (lf 1810525) (lf 1810525)) (node (lf 17114783927) (lf 9445795908718429044778) (lf 17114783927) (lf 17114783927))) (node (node (lf 22542605918217) (lf 13087244340) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912860231) (lf 1008893186271871006) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 1062965523153518652) (lf 16443580645) (lf 16443580645)) (lf 141304358904001))) (node (node (node (lf 1613957) (lf 3375437) (lf 1613957) (lf 1613957)) (node (lf 16040452267) (lf 16107044904) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 9371810776238875213870) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994217999302828) (lf 6936714443421567451156) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113811198697607) (lf 3391869) (lf 113811198697607) (lf 113811198697607)) (node (lf 12282388647) (lf 139650862661696) (lf 12282388647) (lf 12282388647)) (node (lf 1728711) (lf 9372026955618059157562) (lf 1728711) (lf 1728711)) (node (lf 132507057856721) (lf 9445579732637779984420) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120958896783508) (lf 89620398637080) (lf 120958896783508) (lf 120958896783508)) (node (lf 17114292407) (lf 7822284261949826400280) (lf 17114292407) (lf 17114292407)) (node (lf 778271) (lf 950356289404665892) (lf 778271) (lf 778271)) (node (lf 1153056760913527000) (lf 8781587024572645507120) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 102816082665643) (lf 105564056027200) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 123151745187880) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 6493992579054663139336) (lf 6912794663) (lf 6912794663)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446957) (lf 100067235512366) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220488) (lf 954865381221548084) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192058063) (lf 9002803822876323872788) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182836929063844724740) (lf 13087473688) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11584825526706189451290) (lf 131955220676686) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101272277) (lf 8855446067257749012544) (lf 15101272277) (lf 15101272277)) (node (lf 7852679219) (lf 9002803832771928522790) (lf 7852679219) (lf 7852679219))) (node (node (lf 417827) (lf 107212987236382) (lf 417827) (lf 417827)) (node (lf 8657575997) (lf 9372026936926361485336) (lf 8657575997) (lf 8657575997)) (node (lf 876647) (lf 1004399485335765034) (lf 876647) (lf 876647)) (node (lf 68727329366077) (lf 8707746011679214305340) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 59926672416805) (lf 1144037463741677664) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 918844280247222312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960348811304) (lf 7674638242969750470664) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 10201563160) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504260) (lf 94566321913900) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 6936642382528994508814) (lf 16040943819) (lf 16040943819))) (node (node (lf 109961364447364) (lf 3211625) (lf 109961364447364) (lf 109961364447364)) (node (lf 63225878454323) (lf 1015860) (lf 63225878454323) (lf 63225878454323)) (node (lf 1745107) (lf 1144037459110920244) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 6494019616045590200356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 12886237248) (lf 12282224791) (lf 12282224791)) (node (lf 68723839311931) (lf 819738698689347608) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 1008922873085821012) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 9445525692740786323498) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952419553314) (lf 1080959579020197934) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 7527109338470707314718) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1153037514895786032) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 8781713156148537688168) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510351) (lf 139648580960286) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028331806735) (lf 1080959575597154350) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 7674692289463813898254) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1679493) (lf 3441009) (lf 1679493) (lf 1679493)) (node (lf 64325524299813) (lf 116560715481146) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 1144014369366966326) (lf 729111) (lf 729111)) (node (lf 111225898279994892218925104) (lf 9445525689442251440164) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269899) (lf 16107044931) (lf 1269899) (lf 1269899)) (node (lf 12953542839) (lf 8855220865286147522584) (lf 12953542839) (lf 12953542839)) (node (lf 6241820749) (lf 1004392886386851854) (lf 6241820749) (lf 6241820749)) (node (lf 2023669) (lf 8707664940288851722288) (lf 2023669) (lf 2023669))) (node (node (lf 57727112241161) (lf 918834390481076278) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 95661001654312) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 1153024867290570812) (lf 15906676933) (lf 15906676933)) (lf 141303419248833))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 11543150636) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 8265069182209072152622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574767) (lf 9002749779680795328532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837190347636870) (lf 3506557) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1499287) (lf 123158724870216) (lf 1499287) (lf 1499287)) (node (lf 2023647) (lf 8855337980866691924032) (lf 2023647) (lf 2023647)) (node (lf 132507057660081) (lf 8707908128071660404772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579279) (lf 900827138058944536) (lf 10671579279) (lf 10671579279)) (node (lf 12282355871) (lf 8265042148516679974936) (lf 12282355871) (lf 12282355871)) (node (lf 1826975) (lf 1004406082002976804) (lf 1826975) (lf 1826975)) (node (lf 8523833459) (lf 9003074054247129382960) (lf 8523833459) (lf 8523833459))) (node (node (lf 8633913991695816810658) (lf 109964250021960) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912455598217) (lf 918834384642424872) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 8781388844198808289288) (lf 15638257831) (lf 15638257831)) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124826914795126824) (lf 112161863598126) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709085573321) (lf 918839882200645684) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191861423) (lf 9002812830075578630164) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295408787) (lf 548904) (lf 14295408787) (lf 14295408787)) (node (lf 12685107379) (lf 131955623329876) (lf 12685107379) (lf 12685107379)) (node (lf 15101272265) (lf 9372026958916594040896) (lf 15101272265) (lf 15101272265)) (node (lf 16577880243) (lf 7674692302657953431590) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 1008913529518686238) (lf 1466531) (lf 1466531)) (node (lf 12953559217) (lf 6715389548831227346974) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 950367284923760682) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672121417788) (lf 8707800054874742849596) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97318390292645) (lf 139648916504700) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181295691) (lf 1144026463994478632) (lf 7181295691) (lf 7181295691)) (node (lf 15638257865) (lf 9445534681248343408648) (lf 15638257865) (lf 15638257865)) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 95668115193886) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480331) (lf 8264979109117012951084) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 9445471634152094990350) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171595) (lf 3178861) (lf 1171595) (lf 1171595)) (node (lf 837769598262853778) (lf 109963377180726) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 8264979114614571089974) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 8560054952304818077732) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10330573011789929414664) (lf 13423370312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738221977645) (lf 1008889885857480728) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826971) (lf 1080987064193646688) (lf 1826971) (lf 1826971)) (node (lf 7986798647) (lf 8560136020396645777450) (lf 7986798647) (lf 7986798647))) (node (node (lf 100617059360903) (lf 107214597963828) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 7379562407478526738462) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1153037515030003762) (lf 7047258149) (lf 7047258149)) (lf 70927023611969))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 12214255656) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929432590) (lf 7084387489496965791790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 9002857862773317533710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43433863667727) (lf 3228021) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950764785684) (lf 139650460008506) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 581655) (lf 8855301948771138011194) (lf 581655) (lf 581655)) (node (lf 132507192107185) (lf 9002812838871671652388) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12550660251) (lf 1597564) (lf 12550660251) (lf 12550660251)) (node (lf 12953510063) (lf 1080947480969248792) (lf 12953510063) (lf 12953510063)) (node (lf 15101305037) (lf 950349691261059092) (lf 15101305037) (lf 15101305037)) (node (lf 17248985305) (lf 7674692308155511570480) (lf 17248985305) (lf 17248985305))) (node (node (lf 57727649128457) (lf 100066497888310) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 954858784151683112) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1071984268823871592) (lf 15369543845) (lf 15369543845)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 3539279) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 109962706092076) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434573) (lf 8855446057362144362542) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332567834702) (lf 9445480644649884631060) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 12282388647) (lf 113263388508236) (lf 12282388647) (lf 12282388647)) (node (lf 2023575) (lf 8855355995265201438784) (lf 2023575) (lf 2023575)) (node (lf 141303419117745) (lf 9445795905419894161444) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6509813785) (lf 954870333587488792) (lf 6509813785) (lf 6509813785)) (node (lf 864793395251757214) (lf 8855355973274968883224) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 141302345441489) (lf 1062972118612672548) (lf 141302345441489) (lf 141302345441489)) (node (lf 17114816699) (lf 7674692309255023198258) (lf 17114816699) (lf 17114816699))) (node (node (lf 1417261) (lf 1080980469741125716) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 1008908577555300392) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 7674593206973476683784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490079))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751783085) (lf 131953073193006) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579145) (lf 105561438289972) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 8560136008302017871892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954846693886673028) (lf 11677491246) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648923) (lf 15033401440) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564270233) (lf 8855355999663247949896) (lf 14564270233) (lf 14564270233)) (node (lf 68727329415253) (lf 9002857875967457067046) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274414894044227608610) (lf 116559171977256) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17248559293) (lf 8264916051025648255006) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 1062972119015325738) (lf 1876131) (lf 1876131)) (node (lf 14093889002893577470046) (lf 8707908141265799938108) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 130303739125925) (lf 94568200896536) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 1080980466318344232) (lf 13893197963) (lf 13893197963)) (node (lf 16175145161) (lf 8707709954294892953608) (lf 16175145161) (lf 16175145161)) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 105563719991326) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513101) (lf 8265096202707324796972) (lf 15906513101) (lf 15906513101)) (node (lf 59930564993069) (lf 8707610878401625505806) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10403045515) (lf 3342701) (lf 10403045515) (lf 10403045515)) (node (lf 8929061901273685835922) (lf 123157516910646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 8855301946572114755638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186161) (lf 9445498667844487168036) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14563877013) (lf 13825065027) (lf 14563877013) (lf 14563877013)) (node (lf 11658630518499585720364) (lf 774702702281457688) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2056395) (lf 116009886015530) (lf 2056395) (lf 2056395)) (node (lf 2023607) (lf 8707800044979138199594) (lf 2023607) (lf 2023607))) (node (node (lf 1035923583015338118) (lf 123156241842228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670170696942895236) (lf 864777998195752990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 950373883201585212) (lf 7852564549) (lf 7852564549)) (lf 70926084087873))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 13690830888) (lf 11745452199) (lf 11745452199)) (node (lf 114912858267791) (lf 7822284274044454305838) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152620) (lf 8781713106670514438158) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124955787) (lf 3449251) (lf 113810124955787) (lf 113810124955787)) (node (lf 1396180759362289702) (lf 116561118134336) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1827033) (lf 927843786141843514) (lf 1827033) (lf 1827033)) (node (lf 141303419363537) (lf 8560136017098110894116) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1548437) (lf 734173610880778264) (lf 1548437) (lf 1548437)) (node (lf 17114341551) (lf 7084387477402337886232) (lf 17114341551) (lf 17114341551)) (node (lf 1810637) (lf 1153037513016737812) (lf 1810637) (lf 1810637)) (node (lf 2007257) (lf 9002857881465015205936) (lf 2007257) (lf 2007257))) (node (node (lf 90068884532267570048622626) (lf 1008911880586788928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729259970569) (lf 1144009971319816232) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 7674512142180183867400) (lf 7986815079) (lf 7986815079)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688745) (lf 131952938975276) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395977) (lf 9372026949020989390894) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 9445498659048394145812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581209) (lf 13691224140) (lf 1581209) (lf 1581209)) (node (lf 5973385241) (lf 8265096213702441074752) (lf 5973385241) (lf 5973385241)) (node (lf 9445818464107209818288) (lf 6567833615037838524454) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 158336117375006) (lf 89620399226904) (lf 158336117375006) (lf 158336117375006)) (node (lf 1144019870683611294) (lf 8855392002071987912728) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1153045214564942032) (lf 950362886608748582) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889558125) (lf 9445579740334361378866) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33538124898341) (lf 1080987066810892384) (lf 33538124898341) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 1008911876090232872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040712) (lf 6494019600652427411464) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227941))) (node (node (node (lf 9740205152083657170948) (lf 3514795) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105564995961004) (lf 12482723892) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322191048) (lf 112158508154932) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9372022478413690945710) (lf 9445831925420820168724) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3691241495) (lf 1597492) (lf 3691241495) (lf 3691241495)) (node (lf 12550758555) (lf 17046683772) (lf 12550758555) (lf 12550758555)) (node (lf 761883) (lf 9371954905720602493000) (lf 761883) (lf 761883)) (node (lf 68727329300533) (lf 8781713119864653971494) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 94569074278532) (lf 13087244328) (lf 94569074278532) (lf 94569074278532)) (node (lf 614467) (lf 864777994169122846) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 950357389721616432) (lf 1892515) (lf 1892515)) (node (lf 17249067259) (lf 8781713131959281877052) (lf 17249067259) (lf 17249067259))) (node (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 1144037459110920232) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 7674728314962298044424) (lf 7315742763) (lf 7315742763)) (lf 3359023))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 90117) (lf 90117)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (node (lf 12249124497688531386436) (lf 918828887084269612) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726091) (lf 9445669789237164769288) (lf 15906726091) (lf 15906726091))) (node (node (lf 109960357789828) (lf 3309923) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281685164) (lf 14227767348) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728595) (lf 1144030862041055284) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 8560036937906308562980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 12482797626) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 8855148807692109463576) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 9371954907919625748556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443662549) (lf 8707655929791062081578) (lf 16443662549) (lf 16443662549))) (node (node (lf 1368103) (lf 864786796906020910) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 8264961087021922041886) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1062972119417978928) (lf 1990819) (lf 1990819)) (node (lf 9445881521099734106334) (lf 8707908152260916215888) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3244349) (lf 1597587) (lf 1597587)) (node (lf 11142328842871013425166) (lf 123155906297886) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707854109071898132676) (lf 819750793317351470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 9445525677347623534606) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1417355) (lf 3342703) (lf 1417355) (lf 1417355)) (node (lf 64324987412517) (lf 109963645616186) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 8265096208204882935862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926083956785) (lf 8707655926492527198244) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 3959644171) (lf 15033172035) (lf 3959644171) (lf 3959644171)) (node (lf 12685107373) (lf 783709901536215064) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 950373879711924232) (lf 6510321749) (lf 6510321749)) (node (lf 16577781943) (lf 9445831937515448074282) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241189) (lf 139648916504628) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 9371954882630858309662) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 1062972120223285308) (lf 15638241477) (lf 15638241477)) (lf 17248952545))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 1015848) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 8265042160611307880494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (node (lf 12282388631) (lf 112163608428616) (lf 12282388631) (lf 12282388631)) (node (lf 2023635) (lf 1144016568390221882) (lf 2023635) (lf 2023635)) (node (lf 132507057856689) (lf 9445615761434799013924) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302559) (lf 107212584681496) (lf 1302559) (lf 1302559)) (node (lf 12550791327) (lf 8265006119719660945432) (lf 12550791327) (lf 12550791327)) (node (lf 1843423) (lf 1004399484933111844) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 8707908134668730171440) (lf 2056315) (lf 2056315))) (node (node (lf 129205167038635) (lf 107215269625920) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 131948911951912) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 6936714436824497684488) (lf 16040927463) (lf 16040927463)) (lf 3293455))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446953) (lf 102266258800686) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 102262903357492) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058031) (lf 9445525680646158417940) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645083369476) (lf 10940039198) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104750433446281258) (lf 13825441870) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14564368585) (lf 1008911877969543232) (lf 14564368585) (lf 14564368585)) (node (lf 111830139851395719213236274) (lf 9445525690541763067942) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1351843) (lf 783715955963707422) (lf 1351843) (lf 1351843)) (node (lf 8657575985) (lf 1143997876692549656) (lf 8657575985) (lf 8657575985)) (node (lf 942183) (lf 950357389318963242) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419804) (lf 8781532987974186729532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 59927477755949) (lf 131952335093872) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 1008918473160097832) (lf 1663051) (lf 1663051)) (node (lf 13282160193960214593576) (lf 8560081958509419560968) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1138821) (lf 1138821)) (node (lf 26941189349415) (lf 139648178307096) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432139) (lf 1144008871808237612) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 6272631653468280750094) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3228009) (lf 1138699) (lf 1138699)) (node (lf 63225878470707) (lf 17046683700) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728707) (lf 131949717749812) (lf 1728707) (lf 1728707)) (node (lf 70926084202577) (lf 6567806592340562624548) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12282159239) (lf 12885450816) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504365) (lf 900803493189976088) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810587) (lf 9371954912317672259668) (lf 1810587) (lf 1810587)) (node (lf 8523800691) (lf 8707664936990316838954) (lf 8523800691) (lf 8523800691))) (node (node (lf 88859811084653856798556166) (lf 95668451377198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 8264979101420431556638) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 1153044111965552688) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841345) (lf 9445831973799331790956) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221931) (lf 11543085096) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929465414) (lf 95665833541678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 8560136005003482988558) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1679533) (lf 3457393) (lf 1679533) (lf 1679533)) (node (lf 64325524299797) (lf 123157785346106) (lf 64325524299797) (lf 64325524299797)) (node (lf 974931) (lf 7527136375461634375738) (lf 974931) (lf 974931)) (node (lf 132507192107241) (lf 6936777502612443775012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1532059) (lf 16107724912) (lf 1532059) (lf 1532059)) (node (lf 12953542831) (lf 9371729699350954491928) (lf 12953542831) (lf 12953542831)) (node (lf 8389369941) (lf 950352989393338382) (lf 8389369941) (lf 8389369941)) (node (lf 17249001705) (lf 9002812845468741419056) (lf 17249001705) (lf 17249001705))) (node (node (lf 26940786647049) (lf 954863187500105782) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 819750793317302312) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 1153044112770859068) (lf 15906676901) (lf 15906676901)) (lf 1157564758318907584))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 16040452239) (lf 100067101294636) (lf 16040452239) (lf 16040452239)) (node (lf 1712209) (lf 927837189072076846) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 9445471637450629873684) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927837191354310794) (lf 3539325) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 2023607) (lf 131954818023496) (lf 2023607) (lf 2023607)) (node (lf 1826967) (lf 900825486912454720) (lf 1826967) (lf 1826967)) (node (lf 141303419314385) (lf 8781695104366632828964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546511) (lf 918823944382414872) (lf 10671546511) (lf 10671546511)) (node (lf 17114259631) (lf 900803496679899160) (lf 17114259631) (lf 17114259631)) (node (lf 1843297) (lf 950373881590972452) (lf 1843297) (lf 1843297)) (node (lf 8523833403) (lf 9445795912016963928112) (lf 8523833403) (lf 8523833403))) (node (node (lf 8633859947400709554314) (lf 1008918479804039244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 954863182198259752) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 9445471630853560107016) (lf 16040911047) (lf 16040911047)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678124) (lf 113261375242286) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132505178595529) (lf 954868679756480564) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485231) (lf 9445534687845413175316) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268876933) (lf 1597480) (lf 10268876933) (lf 10268876933)) (node (lf 12685107371) (lf 14228095060) (lf 12685107371) (lf 12685107371)) (node (lf 1843417) (lf 1144019866925105216) (lf 1843417) (lf 1843417)) (node (lf 16846315699) (lf 8560136018197622521894) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 1080953531370700830) (lf 1351717) (lf 1351717)) (node (lf 1581233) (lf 6862963501421172195358) (lf 1581233) (lf 1581233)) (node (lf 1925349) (lf 950373881993625642) (lf 1925349) (lf 1925349)) (node (lf 114852675792886373586534460) (lf 8781587031169715273788) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11879686315) (lf 139651063988348) (lf 11879686315) (lf 11879686315)) (node (lf 13893214411) (lf 1080977167783411752) (lf 13893214411) (lf 13893214411)) (node (lf 16175145189) (lf 7231970428395444469768) (lf 16175145189) (lf 16175145189)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 10603626526) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 837764097012875308) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 6494001589552452780046) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 3195245) (lf 1269899) (lf 1269899)) (node (lf 1089973376620322978) (lf 112162400469046) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 7379562420672666271798) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 8707628904894762926116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893333) (lf 13691543628) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311925) (lf 1080947480969150488) (lf 68723839311925) (lf 68723839311925)) (node (lf 1728715) (lf 9372026976508780085344) (lf 1728715) (lf 1728715)) (node (lf 2023667) (lf 8707709972986590625834) (lf 2023667) (lf 2023667))) (node (node (lf 127005338427527) (lf 102265520603188) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172896167502018) (lf 7527136360068471586846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 1153044112099770418) (lf 7852630117) (lf 7852630117)) (lf 70926889525345))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 11879702671) (lf 12482723880) (lf 11879702671) (lf 11879702671)) (node (lf 100949364644899552838074382) (lf 8264979110216524578862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 9445579720543152078862) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448981879698046982) (lf 3277173) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 864793391358541882) (lf 974871) (lf 974871)) (node (lf 141303419363561) (lf 9445534696641506197540) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269909) (lf 17046986878) (lf 1269909) (lf 1269909)) (node (lf 12953510047) (lf 83571205636120) (lf 12953510047) (lf 12953510047)) (node (lf 1843421) (lf 950352989795991572) (lf 1843421) (lf 1843421)) (node (lf 2105589) (lf 8560136023695180660784) (lf 2105589) (lf 2105589))) (node (node (lf 1400875) (lf 107214598537270) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1008901980485435432) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1071986467847127148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3244369) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 112161729380396) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 1008901982364893230) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567834670) (lf 6494019607249497178132) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 12953510041) (lf 116561923440716) (lf 12953510041) (lf 12953510041)) (node (lf 9076798002143725928598) (lf 918839885421969472) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107210014928) (lf 9445831934216913190948) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6510092319) (lf 1008913529116033048) (lf 6510092319) (lf 6510092319)) (node (lf 1144019870952112302) (lf 918817895189413912) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 9445746397716005191888) (lf 1153037514090479652) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 16846315707) (lf 8560136024794692288562) (lf 16846315707) (lf 16846315707))) (node (node (lf 26941055131685) (lf 116561319788628) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 102262903357480) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (lf 3293473))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030849709) (lf 11677958190) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 1144019866924613684) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855513644349823500462) (lf 8707709960891962720276) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 139653010145376) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777817) (lf 918844283468480584) (lf 1777817) (lf 1777817)) (node (lf 68727329415221) (lf 9445579733737291612198) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274378863047984037892) (lf 123156241842216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559281) (lf 774706005648179230) (lf 17248559281) (lf 17248559281)) (node (lf 1925351) (lf 1071972721200316458) (lf 1925351) (lf 1925351)) (node (lf 14093889002893577404510) (lf 8781695117560772362300) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 12684992683) (lf 95667712540696) (lf 12684992683) (lf 12684992683)) (node (lf 8634004080183119200394) (lf 1144030862041055272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 8781496930589865377800) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3326251)))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 109961766567966) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 8855446056262632734764) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 9445480641351349747726) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 3162479) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 131953610063926) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 864791192335286326) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722499121) (lf 6567833613938326896676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14563877001) (lf 13826023502) (lf 14563877001) (lf 14563877001)) (node (lf 11658900734477227950124) (lf 6715389545532692463640) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1663131) (lf 950352988990685192) (lf 1663131) (lf 1663131)) (node (lf 17114783987) (lf 8707908131370195288106) (lf 17114783987) (lf 17114783987))) (node (node (lf 1035927981061849222) (lf 123151745310772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 9371810767442782191646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1004417078730031164) (lf 7852564517) (lf 7852564517)) (lf 17249067249))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 13825065000) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 8265006131814288850990) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 6272631656766815633428) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113811198697611) (lf 3187075) (lf 113811198697611) (lf 113811198697611)) (node (lf 1396180759362289686) (lf 123158187999296) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1777863) (lf 8855392020763685584954) (lf 1777863) (lf 1777863)) (node (lf 141303419363505) (lf 8707709969688055742500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1810581) (lf 878288798956634136) (lf 1810581) (lf 1810581)) (node (lf 17114341535) (lf 8264979098121896673304) (lf 17114341535) (lf 17114341535)) (node (lf 794719) (lf 1153044110086504468) (lf 794719) (lf 794719)) (node (lf 2105577) (lf 9445579739234849751088) (lf 2105577) (lf 2105577))) (node (node (lf 90068884478223274941366282) (lf 1008913531800387648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 100059182432296) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 9445399573259522048008) (lf 7047274535) (lf 7047274535)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 11543740460) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 864791188308672564) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 6567833605142233874452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 10200834072) (lf 1220629) (lf 1220629)) (node (lf 12886392984) (lf 139651667968076) (lf 12886392984) (lf 12886392984)) (node (lf 6510288969) (lf 8855392024062220468288) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464106941382832) (lf 6936768496512700645414) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 303139) (lf 107212585271320) (lf 303139) (lf 303139)) (node (lf 1144016572148727966) (lf 8855446045267516456984) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 1153045214564909264) (lf 1004406082137194534) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70926889558077) (lf 9445831941913494585394) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 59926403964965) (lf 1080987068958376032) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 1080969471201902632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040680) (lf 6936741458422261956616) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260709))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 110511187370119) (lf 110511187370119)) (node (lf 1080969475564880044) (lf 12885426228) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080978823360118984) (lf 1144026463994478644) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1974385) (lf 6272640672762163413028) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 12215148598) (lf 10268893331) (lf 10268893331)) (node (lf 16845856939) (lf 6346391613663047041048) (lf 16845856939) (lf 16845856939)) (node (lf 680011) (lf 1144024264971616328) (lf 680011) (lf 680011)) (node (lf 68727329169461) (lf 9445831935316424818726) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125355869642914) (lf 139648916504616) (lf 125355869642914) (lf 125355869642914)) (node (lf 1614019) (lf 918821190502875166) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 950362887279837232) (lf 1990891) (lf 1990891)) (node (lf 17249067255) (lf 9003074060844199149628) (lf 17249067255) (lf 17249067255))) (node (node (lf 130304007577765) (lf 105563317338136) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 131949717749800) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491)) (lf 3457327))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 90119) (lf 90119)) (node (lf 15906349229) (lf 123155503644696) (lf 15906349229) (lf 15906349229)) (node (lf 12249124504285802504266) (lf 1008900880973856812) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906726059) (lf 8781695088973470040072) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 3342691) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 15033172020) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 1080987063388209204) (lf 696403) (lf 696403)) (node (lf 70926084202601) (lf 8781397866791225835556) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 783709901133512728) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810643) (lf 1080976069077368908) (lf 1810643) (lf 1810643)) (node (lf 16443547861) (lf 8781442906086034505770) (lf 16443547861) (lf 16443547861))) (node (node (lf 30239724216359) (lf 954858789453594670) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 8855256897381701435422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 1071972721602969648) (lf 1597603) (lf 1597603)) (node (lf 2105473) (lf 8781695128555888640080) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 131951999451166) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 837765192095268910) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 6936777490517815869454) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1679499) (lf 3375473) (lf 1679499) (lf 1679499)) (node (lf 64324987412501) (lf 112162668904506) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 1008906380411404342) (lf 729159) (lf 729159)) (node (lf 111225898279995991999184976) (lf 8781442902787499622436) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 6862972505321892069400) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1004417075240370184) (lf 6510321741) (lf 6510321741)) (node (lf 17249001717) (lf 6936777509209513541680) (lf 17249001717) (lf 17249001717))) (node (node (lf 26940786663433) (lf 139651063988276) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 1080950780309930014) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1153024867290472508) (lf 15638241445) (lf 15638241445)) (lf 17248952513))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 11745419407) (lf 17046683688) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092566125297806) (lf 8265060175009817395246) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 8560027921910960783380) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 783713206178758790) (lf 3441021) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16577388723) (lf 113263120072776) (lf 16577388723) (lf 16577388723)) (node (lf 1728663) (lf 7822320312737077985344) (lf 1728663) (lf 1728663)) (node (lf 141303419347153) (lf 8560226089090658467876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080595983) (lf 878301993096364056) (lf 2080595983) (lf 2080595983)) (node (lf 17114292399) (lf 864774699660869656) (lf 17114292399) (lf 17114292399)) (node (lf 1827023) (lf 950357388916310052) (lf 1827023) (lf 1827023)) (node (lf 8523849851) (lf 8781695110963702595632) (lf 8523849851) (lf 8523849851))) (node (node (lf 102816082649227) (lf 1144021520621748288) (lf 102816082649227) (lf 102816082649227)) (node (lf 128106595147913) (lf 8321925160) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 7674584199774221926408) (lf 16577798375) (lf 16577798375)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 11215908654132681343016) (lf 105564793733166) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085573325) (lf 1144016568389681204) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 6936777493816350752788) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981059645284720644) (lf 10603749406) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11585104750433446281242) (lf 139651802185806) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1777877) (lf 9371954901322555981888) (lf 1777877) (lf 1777877)) (node (lf 16846332147) (lf 6936777503711955402790) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 89620801290270) (lf 1368227) (lf 1368227)) (node (lf 1441222253865304112) (lf 86869740421150) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 942187) (lf 950362886877184042) (lf 942187) (lf 942187)) (node (lf 114852675792889672658419772) (lf 9445615774628938547260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 59927477723173) (lf 131954482577520) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 1080976068271767592) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 9445525674049088651272) (lf 16175145191) (lf 16175145191)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 26941189349391) (lf 10603528222) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 8264961094718503436332) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 6936714440123032567822) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3309929) (lf 2885804043) (lf 2885804043)) (node (lf 133603213631667) (lf 102266795671606) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 1144046255204073524) (lf 1990867) (lf 1990867)) (node (lf 70926084202545) (lf 6936741473815424745508) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 918817891967893528) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827019) (lf 1080980467123880020) (lf 1827019) (lf 1827019)) (node (lf 8523800679) (lf 7231970447087142141994) (lf 8523800679) (lf 8523800679))) (node (node (lf 88859811120682653817520134) (lf 107214061666350) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 8855274911780210950174) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 950362887414054962) (lf 7852597349) (lf 7852597349)) (lf 70927023743073))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 11677319208) (lf 11879702695) (lf 11879702695)) (node (lf 100948774286038799349235726) (lf 1144009971319865390) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 8707709957593427836942) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112161729888388) (lf 3482023) (lf 112161729888388) (lf 112161729888388)) (node (lf 64324987297813) (lf 131953878499386) (lf 64324987297813) (lf 64324987297813)) (node (lf 778263) (lf 7822284280641524072506) (lf 778263) (lf 778263)) (node (lf 141303419363565) (lf 7674647265562168016932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671579283) (lf 1335420) (lf 10671579283) (lf 10671579283)) (node (lf 12953542815) (lf 864774695634239512) (lf 12953542815) (lf 12953542815)) (node (lf 8389369933) (lf 950362884998135822) (lf 8389369933) (lf 8389369933)) (node (lf 2105591) (lf 9445534703238575964208) (lf 2105591) (lf 2105591))) (node (node (lf 57727649128485) (lf 1008906383028650038) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503777927) (lf 864786790262095912) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1071972722945146948) (lf 16443547845) (lf 16443547845)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3457359) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 102266124582956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523156041) (lf 8265096203806836424750) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 6494001592850987663380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927837191354310790) (lf 3359103) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12282290327) (lf 13422788680) (lf 12282290327) (lf 12282290327)) (node (lf 2023623) (lf 9371846814931498893376) (lf 2023623) (lf 2023623)) (node (lf 141303419314353) (lf 8781713118765142343716) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 999886538786652302) (lf 918841536568459288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114259615) (lf 9371846792941266337816) (lf 17114259615) (lf 17114259615)) (node (lf 8657838161) (lf 1004417077119418404) (lf 8657838161) (lf 8657838161)) (node (lf 17114816755) (lf 9445804919216218685488) (lf 17114816755) (lf 17114816755))) (node (node (lf 8633913990596238000266) (lf 1008922871206674499) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502109321) (lf 1008906378532012072) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 6494001586253917896712) (lf 16040911015) (lf 16040911015)) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 40134926082057) (lf 40134926082057)) (node (lf 11216124835161333678120) (lf 116559910174766) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132506252353743) (lf 1008911876090232884) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773255855) (lf 7231970434992514236436) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295441557) (lf 13087637548) (lf 14295441557) (lf 14295441557)) (node (lf 16845873339) (lf 139652204838996) (lf 16845873339) (lf 16845873339)) (node (lf 15101272217) (lf 7600977402648716738632) (lf 15101272217) (lf 15101272217)) (node (lf 9224480056519836713138) (lf 8707709970787567370278) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29140078370853) (lf 89620801880094) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105537) (lf 7379472335485979164702) (lf 2105537) (lf 2105537)) (node (lf 1990885) (lf 1044951123436044330) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 9002947960054632546364) (lf 2089087) (lf 2089087))) (node (node (lf 130304007577771) (lf 86871619387416) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 113258019799080) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 7674692286165279014920) (lf 132506789388489) (lf 132506789388489)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 100066161770526) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432133) (lf 7527172396562072010796) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930667) (lf 6936723447322287325198) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1400971) (lf 3244397) (lf 1400971) (lf 1400971)) (node (lf 1089971177395601554) (lf 113261912113206) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 7527136373262611120182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 8781415881189735350308) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893321) (lf 13690830915) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311917) (lf 83571205537816) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056403) (lf 1144037459111149664) (lf 2056403) (lf 2056403)) (node (lf 2089207) (lf 8781496949281563050026) (lf 2089207) (lf 2089207))) (node (node (lf 819750800901554310) (lf 107214866432052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7822338331541218279556) (lf 7822284265248361283614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 950367286131720252) (lf 7315693637) (lf 7315693637)) (lf 70926889525313))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (node (lf 16040468655) (lf 12885426216) (lf 16040468655) (lf 16040468655)) (node (lf 131405666967755) (lf 8855274920576303972398) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 9445669792535699652622) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105863866925062) (lf 3309941) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 30239992635415) (lf 112163071557696) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038938879508502) (lf 9371810782835944980538) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 7231970443788607258660) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12684845205) (lf 17046683715) (lf 12684845205) (lf 12684845205)) (node (lf 17114341559) (lf 1143997876691959832) (lf 17114341559) (lf 17114341559)) (node (lf 14832804045) (lf 950357387842568212) (lf 14832804045) (lf 14832804045)) (node (lf 16443580633) (lf 8707709976285125509168) (lf 16443580633) (lf 16443580633))) (node (node (lf 32438747504683) (lf 1080966176089964602) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 1080959575597105192) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 6936615357632695353352) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3342673) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688749) (lf 113261241024556) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 9371954891426951331886) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 6936741465019331723284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 1581239) (lf 123158993305676) (lf 1581239) (lf 1581239)) (node (lf 6510288981) (lf 9371864829330008408128) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107210014896) (lf 6494019617145101828134) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6510092313) (lf 1080953530968047640) (lf 6510092313) (lf 6510092313)) (node (lf 1144019870952112286) (lf 9371873814539030609944) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1013431976714764496) (lf 1153044111160246308) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 16846250171) (lf 8781496953679609561138) (lf 16846250171) (lf 16846250171))) (node (node (lf 33538393350187) (lf 1144030864524427348) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668906121) (lf 918839882200645672) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454227529) (lf 8781397851398063046664) (lf 62129454227529) (lf 62129454227529)) (lf 3178789))) (node (node (node (lf 79791760605869319544422404) (lf 3473761) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132504104607919) (lf 139649654702126) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 109959484866612) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762365821102) (lf 9002857866071852417044) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080579607) (lf 1335348) (lf 2080579607) (lf 2080579607)) (node (lf 12550824107) (lf 16107143280) (lf 12550824107) (lf 12550824107)) (node (lf 761931) (lf 8855365006862502707272) (lf 761931) (lf 761931)) (node (lf 64329148440629) (lf 8560226090190170095654) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88255274414891845003001860) (lf 123158389325864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 8264925058224903012382) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1098994318964588586) (lf 1990887) (lf 1990887)) (node (lf 14093889002893308969054) (lf 9003056046445689634876) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 130304812884139) (lf 10200973336) (lf 130304812884139) (lf 130304812884139)) (node (lf 1679437) (lf 1080987063388209192) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 9002857859474782650376) (lf 1925227) (lf 1925227)) (lf 3391789)))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 1008900882853265452) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 6936741461720796839950) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3211631) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 12214829110) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406084) (lf 9371810780636921724982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084153425) (lf 6936768495413189017636) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 972861642219094152) (lf 14227767331) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11658900736126696718380) (lf 6862963498122637312024) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 2056347) (lf 950356287525617672) (lf 2056347) (lf 2056347)) (node (lf 16577880247) (lf 8781713122063677227050) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322024707295297670) (lf 123158389325876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8265096195010743402526) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1044951124644003900) (lf 6778560549) (lf 6778560549)) (lf 17249067233))) (node (node (node (lf 1220741) (lf 3424585) (lf 1220741) (lf 1220741)) (node (lf 131403384971431) (lf 14227767336) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 8855301942174068244526) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218401956012) (lf 6493992585651732906004) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 1396180759362191382) (lf 131954281152576) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 2023641) (lf 8855446063959214129210) (lf 2023641) (lf 2023641)) (node (lf 132507191877809) (lf 8781496945983028166692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832607381) (lf 783715955561054232) (lf 14832607381) (lf 14832607381)) (node (lf 12550856879) (lf 837753101896597528) (lf 12550856879) (lf 12550856879)) (node (lf 778319) (lf 950352990869733412) (lf 778319) (lf 778319)) (node (lf 2105561) (lf 8560226095687728234544) (lf 2105561) (lf 2105561))) (node (node (lf 90068884532266470469812234) (lf 1080969474624847936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 109955995041832) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719)) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 35737416605737) (lf 139649520484396) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192781) (lf 1008906378532012084) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 6936768486617095995412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122323) (lf 10939990040) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 116562057658446) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 954868682440998976) (lf 6510288921) (lf 6510288921)) (node (lf 9445818463007429755056) (lf 7674638259462424887334) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 319523) (lf 1144003925751349272) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 9371954879332323426328) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1153037514224697382) (lf 843877) (lf 843877)) (node (lf 70926889492541) (lf 7674728343549600366652) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 59927477723179) (lf 123156242071648) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 105561438289960) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 7674611221371986198536) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309861))) (node (node (node (lf 110511187370117) (lf 3162467) (lf 110511187370117) (lf 110511187370117)) (node (lf 131953275027628) (lf 13422362676) (lf 131953275027628) (lf 131953275027628)) (node (lf 1080987069898670284) (lf 113258019799092) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946281) (lf 6494001601647080685604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671562903) (lf 12214362166) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 6715326495137909162008) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 8855365009061525962828) (lf 1007691) (lf 1007691)) (node (lf 13724936101522781798452) (lf 6567833617236861780010) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1026915284114751620) (lf 1008900885470511148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 927828389891833886) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1004406082808283184) (lf 1925315) (lf 1925315)) (node (lf 17249067247) (lf 9445795918614033694780) (lf 17249067247) (lf 17249067247))) (node (node (lf 12685025453) (lf 109961363914776) (lf 12685025453) (lf 12685025453)) (node (lf 59929625468997) (lf 1144046255204073512) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 8707800026287440527368) (lf 7181262891) (lf 7181262891)) (lf 3178801))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 131951596797976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601153092) (lf 1080958476085526572) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846282987) (lf 9445831918823750402056) (lf 16846282987) (lf 16846282987))) (node (node (lf 109961364447366) (lf 3178857) (lf 109961364447366) (lf 109961364447366)) (node (lf 32439284441139) (lf 16107044916) (lf 32439284441139) (lf 32439284441139)) (node (lf 680003) (lf 123153624596532) (lf 680003) (lf 680003)) (node (lf 62129856913489) (lf 9445480653445977653284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 12885426211) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026797) (lf 83566373699608) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 1144026463994871884) (lf 1810635) (lf 1810635)) (node (lf 134706416615636) (lf 9002803834970951778346) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88858040197222780681601030) (lf 1008901984982138926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 819742001921966110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1098994319367241776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70927023841393) (lf 8781713142954398154832) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 10604216350) (lf 11879702699) (lf 11879702699)) (node (lf 44535523106831) (lf 1008901980485484590) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630630956) (lf 7231970431693979353102) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1417349) (lf 3408241) (lf 1417349) (lf 1417349)) (node (lf 33538661720085) (lf 113262180548666) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 9371954895824997842998) (lf 974937) (lf 974937)) (node (lf 111225898279995991998988336) (lf 9002803831672416895012) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269907) (lf 16107462768) (lf 1269907) (lf 1269907)) (node (lf 105565801365676) (lf 8264925054926368129048) (lf 105565801365676) (lf 105565801365676)) (node (lf 8389402717) (lf 1153037512211431432) (lf 8389402717) (lf 8389402717)) (node (lf 16577896681) (lf 8560090987698906873904) (lf 16577896681) (lf 16577896681))) (node (node (lf 57727649128487) (lf 837769597188259894) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 9372026940224896368670) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 1153037515701092412) (lf 16443613413) (lf 16443613413)) (lf 17248821441))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 95669054717996) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125265038) (lf 918829989817319470) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 8707601874500905631764) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394254614662) (lf 3473789) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499303) (lf 116561655005256) (lf 1499303) (lf 1499303)) (node (lf 1827015) (lf 8265042170506912530496) (lf 1827015) (lf 1827015)) (node (lf 141303419347121) (lf 8707800041680603316260) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10551960965571011592206) (lf 900809545872900120) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114292383) (lf 7822320290746845429784) (lf 17114292383) (lf 17114292383)) (node (lf 2089183) (lf 950362886474530852) (lf 2089183) (lf 2089183)) (node (lf 8389615675) (lf 8781713125362212110384) (lf 8389615675) (lf 8389615675))) (node (node (lf 6862972516324592599178) (lf 1008916278633300040) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035269) (lf 139646432870440) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 91882494649641645491191848) (lf 109962840309806) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132505178595533) (lf 900825483422728244) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735727) (lf 7674647256766074994708) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268876947) (lf 13087522846) (lf 10268876947) (lf 10268876947)) (node (lf 11585104750433446215706) (lf 123159530176596) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14564368537) (lf 1080969472007602240) (lf 14564368537) (lf 14564368537)) (node (lf 16443662515) (lf 7231970444888118886438) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 954852741804097566) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 774706000816341022) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 1004406082405629994) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672658288700) (lf 8560226102284798001212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11068532865974057410602) (lf 1144046257687216240) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5167996939) (lf 112158508154920) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 7674647250169005228040) (lf 132506789404873) (lf 132506789404873)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 61026184060971) (lf 94568603549726) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980293) (lf 819749698503360556) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 8707601871202370748430) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885902347) (lf 3342697) (lf 2885902347) (lf 2885902347)) (node (lf 133603213598867) (lf 105565330604086) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728659) (lf 139646433460276) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 7674611236765148987428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677893641) (lf 13422362691) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860077) (lf 954846689523728408) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056415) (lf 1144030862041382996) (lf 2056415) (lf 2056415)) (node (lf 8523800631) (lf 7674692304856976687146) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811120685952352403462) (lf 100066497314868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 837756400431480862) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 950373882530496562) (lf 7047258181) (lf 7047258181)) (lf 70927023743041))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 97318524477583) (lf 426024) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 8264961095818015064110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 8781496933888400261134) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 11363716799950764785700) (lf 12483264570) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 974919) (lf 8265006138411358617658) (lf 974919) (lf 974919)) (node (lf 132507192107217) (lf 8707664933691781955620) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579275) (lf 1015875) (lf 10671579275) (lf 10671579275)) (node (lf 17114341563) (lf 1008889885857579032) (lf 17114341563) (lf 17114341563)) (node (lf 15101305045) (lf 1062972117136277518) (lf 15101305045) (lf 15101305045)) (node (lf 2023657) (lf 7231970450385677025328) (lf 2023657) (lf 2023657))) (node (node (lf 57727112224777) (lf 1008913531129298998) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 918829986595848232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1062977069569114216) (lf 16443547813) (lf 16443547813)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 105564659515436) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 8855392014166615818286) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438094895) (lf 6936723450620822208532) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 16577388711) (lf 139651399532616) (lf 16577388711) (lf 16577388711)) (node (lf 1630359) (lf 8265060184905422045248) (lf 1630359) (lf 1630359)) (node (lf 132506789224625) (lf 9003074047650059616292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4362330137) (lf 954852741401444376) (lf 4362330137) (lf 4362330137)) (node (lf 17114194079) (lf 8265060162915189489688) (lf 17114194079) (lf 17114194079)) (node (lf 106390194929471084095537232) (lf 1062965521542905892) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17114816747) (lf 9445831940813982957616) (lf 17114816747) (lf 17114816747))) (node (node (lf 8633913991695749628042) (lf 1008922877850550356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595131529) (lf 100063880069160) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 6936723444023752441864) (lf 15503777959) (lf 15503777959)) (lf 3359007))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11216124835161333661736) (lf 123156980039726) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709085556937) (lf 1080969471201902644) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 7674692292762348781588) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295408773) (lf 11678277678) (lf 14295408773) (lf 14295408773)) (node (lf 103916399648939) (lf 131956428636256) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777865) (lf 7822338331533634011208) (lf 1777865) (lf 1777865)) (node (lf 2007157) (lf 8781496947082539794470) (lf 2007157) (lf 2007157))) (node (node (lf 88253503491431971867082756) (lf 107215269134376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559217) (lf 7822194193255813709854) (lf 12953559217) (lf 12953559217)) (node (lf 1876163) (lf 1062965521945559082) (lf 1876163) (lf 1876163)) (node (lf 115457138711704186634747998) (lf 9445669817824467091516) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11611234469) (lf 10200875032) (lf 11611234469) (lf 11611234469)) (node (lf 15772278987) (lf 1008922871206674472) (lf 15772278987) (lf 15772278987)) (node (lf 15638241481) (lf 8560136001704948105224) (lf 15638241481) (lf 15638241481)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 102265185058846) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832771277) (lf 8265060173910305767468) (lf 14832771277) (lf 14832771277)) (node (lf 68726792478765) (lf 7674593210272011567118) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1663115) (lf 3309933) (lf 1663115) (lf 1663115)) (node (lf 1089973376418857106) (lf 116560447045686) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 8265006136212335362102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084186193) (lf 9002776810074652622884) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10268876937) (lf 13691805772) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810925) (lf 1143997876691861528) (lf 68723570810925) (lf 68723570810925)) (node (lf 1728667) (lf 1144046255204171888) (lf 1728667) (lf 1728667)) (node (lf 2023655) (lf 9445579735936314867754) (lf 2023655) (lf 2023655))) (node (node (lf 1035927981531652258) (lf 105564055535668) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412634141899923931268) (lf 8855301933377975222302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1004410481660166204) (lf 7315693605) (lf 7315693605)) (lf 70926889394241))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 13422362664) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 837765196524503086) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218402152652) (lf 9445777878926756741134) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 96217938911371) (lf 3252619) (lf 96217938911371) (lf 96217938911371)) (node (lf 1396146124410372118) (lf 113262583201856) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1777875) (lf 8855364999165921312826) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 7674692301558441803812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1548443) (lf 17047249022) (lf 1548443) (lf 1548443)) (node (lf 12953444511) (lf 819738703387082776) (lf 12953444511) (lf 12953444511)) (node (lf 1810645) (lf 950362885400789012) (lf 1810645) (lf 1810645)) (node (lf 2007273) (lf 8781496952580097933360) (lf 2007273) (lf 2007273))) (node (node (lf 90067113590792198824411146) (lf 102265521143866) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 95665833492520) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 7674485120582419595272) (lf 7449944167) (lf 7449944167)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622121) (lf 123156845821996) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192783) (lf 1080959576402952238) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361574202983892762670) (lf 8707628896098669903892) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 1499289) (lf 131955086458956) (lf 1499289) (lf 1499289)) (node (lf 5973385289) (lf 8855365002464456196160) (lf 5973385289) (lf 5973385289)) (node (lf 8892402629997261095088) (lf 6936741474914936373286) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 158336117096472) (lf 1080971123154092056) (lf 158336117096472) (lf 158336117096472)) (node (lf 1144019870952046750) (lf 8265096191712208519192) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1153045214564942040) (lf 950352991003951142) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1144052310303654074) (lf 9002857882564526833714) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 59926672416811) (lf 1144030866671910996) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 927847081589604392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 9445480638052814864392) (lf 62129453998121) (lf 62129453998121)) (lf 3195173))) (node (node (node (lf 9740205152083657170950) (lf 3490145) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132504104607917) (lf 12214255668) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906966728) (lf 1008918473160097844) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762097385646) (lf 9445579723841686962196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691192343) (lf 548916) (lf 3691192343) (lf 3691192343)) (node (lf 16845856947) (lf 139654083887216) (lf 16845856947) (lf 16845856947)) (node (lf 1007709) (lf 1008916276016054344) (lf 1007709) (lf 1007709)) (node (lf 68727329300565) (lf 8781695105466144456742) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88255274414894044026257412) (lf 10939760680) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 8855220868584682405918) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1153037514493132842) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 9445777904215524180028) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15906218155) (lf 100065759117336) (lf 15906218155) (lf 15906218155)) (node (lf 44535388921925) (lf 123153624596520) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 9445579717244617195528) (lf 7449976939) (lf 7449976939)) (lf 3457325)))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 11142049619144025096206) (lf 113260301500446) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 15906480325) (lf 1080958476891324460) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 8707628892800135020558) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476885643) (lf 3244399) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 139650191573046) (lf 64325524299827) (lf 64325524299827)) (node (lf 8117540287063797563540) (lf 8265060179407863906358) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084153393) (lf 7674638258362913259556) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1269787) (lf 14227767363) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 8264916047727113371672) (lf 106115557187757) (lf 106115557187757)) (node (lf 9224371956932425629850) (lf 950362884595482632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783975) (lf 9003074050948594499626) (lf 17114783975) (lf 17114783975))) (node (node (lf 26940786663461) (lf 10939760692) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 8855392005370522796062) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 1044957721713770556) (lf 15906709733) (lf 15906709733)) (lf 141304358904033))) (node (node (node (lf 1351813) (lf 3490121) (lf 1351813) (lf 1351813)) (node (lf 11745452175) (lf 15033172008) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717199) (lf 864786794288775214) (lf 131405532717199) (lf 131405532717199)) (node (lf 1067481769849749676) (lf 6567779561946705330196) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113810124955783) (lf 3375485) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499315) (lf 12885917760) (lf 1499315) (lf 1499315)) (node (lf 1777815) (lf 9371954898024021098554) (lf 1777815) (lf 1777815)) (node (lf 141303419347177) (lf 9002857874867945439268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1810621) (lf 878297595049787416) (lf 1810621) (lf 1810621)) (node (lf 12550856863) (lf 7379562404179991855128) (lf 12550856863) (lf 12550856863)) (node (lf 1040479) (lf 1004396186398179364) (lf 1040479) (lf 1040479)) (node (lf 1908953) (lf 8707800048277673082928) (lf 1908953) (lf 1908953))) (node (node (lf 90068884532267569981440010) (lf 1080971125838446656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147973) (lf 116553870114856) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 6272631650169745866760) (lf 7986798631) (lf 7986798631)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3490133) (lf 10134610055) (lf 10134610055)) (node (lf 62125695672361) (lf 11677368366) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 100063880069172) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 8707655917696434176020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487979) (lf 123159127523406) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 9371900858127027437632) (lf 5973286937) (lf 5973286937)) (node (lf 1990771) (lf 8560081975002093977638) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 1144021517937393688) (lf 352291) (lf 352291)) (node (lf 4362575921) (lf 1080947481775046680) (lf 4362575921) (lf 4362575921)) (node (lf 876645) (lf 950356289807319082) (lf 876645) (lf 876645)) (node (lf 70926889361469) (lf 8560172059089269456956) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33538393350181) (lf 123158389555296) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769480) (lf 1144019866924613672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 6936768480020026228744) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326245))) (node (node (node (lf 83572078723204) (lf 3195235) (lf 83572078723204) (lf 83572078723204)) (node (lf 1080969475564880044) (lf 13690830900) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670280) (lf 1008922871206674484) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202605) (lf 6936723459416915230756) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893319) (lf 13087719478) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 7084261376612771282968) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 8855446073854818779212) (lf 614427) (lf 614427)) (node (lf 112434676543674628493180980) (lf 6936768498711723900970) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 125355399856260) (lf 1008913530458210348) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663171) (lf 1008893184392462366) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1044951123838697520) (lf 1925283) (lf 1925283)) (node (lf 17114816751) (lf 9445804925813288452156) (lf 17114816751) (lf 17114816751))) (node (node (lf 15906250925) (lf 112160387203096) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947140) (lf 139646433460264) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p34246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5bc0b98fcd0b3a16447c78df91bf60b141bd804509363ed41cc4ba98b4e05ec6e28027006600bc6fc8db906f6126c81c48b382b6166c154817083eb0afc0fa441b8bee189a0facdd11bc205a40bd8dc503ea0a44837817b1b8a0b740ad906d0fd61f840dc81b70ac200140c541f58fd637446f0816902f637140ad801b001a008c06780d701aa034c6dc802f175241a4149856d0af61b7c37586e90dce38042cd82ad02ea1f643ed88b7114222543e288b320e230040e6841b1bda07d46fe80e302f637142cd8d231a4a12442498df907320e6c7da83f51bf61a54314441b82f63714156859b083637f43b090310c55106e0bd8dc5055a00bc6918d2501c612442498df908360e6a600c17b1b8a00bc0ad82ad0b3605d43ed88a10f8a1fac6f08ddd20a206ec2dd85bd011a37ec6ff8db7180241cc103903d01c541ce0bd8dc5005e056c156859b02ea1f6445b88950fae22f43ff82051bfa41cc1338f9d06ba1d64701824b116941ce34c873b1c0530061258c00a0e305ec6e281d103a607346ee506982f63714834906f83be074c7ef506985ba05ec6e2815b037241b25d4c17b1b8a1fac3f08dd11bc2056c2b0818b000a014c6db8ba905ba41a4836c2f51bb941a60ad81d3036d2ea62fa817b1b8a034c6dc801b02d20a4c3738e01055a41a46fe8ba920d637742fd824b1bfd41a62fa85f920d2073c6ee506b83ee0732834c5f90bee37741218dfea0cf005414842c38586035414a506589c6134a831c6e920c31cfc269505f8b4217ca82ec6ab0be5416e033819aa0b3173c2694faf808a3eba82bc09101894156400888b916e222a829c5ff0c7141460af87e10fd6062c00281baa09f1fbc3d887cea09b08ec03081cb0ae60672825c6e71c0141262d58638a08b4114700504782960312822c7610635410e306851ea08322dc44a503f83a23ffa81ec491092637e481dc37b2073107c1cd47cd86ea166424983888837106c206851e82f700fc0bd47b98f721f3245ac77d06a51bfe37f80e30f6622d2818c6ff07ea40c281bc5f70b6e40da0bfc16302fd40de3138567112222ec43e417f8b4a05fa0bdc1791bda408c700817b200a37840b1817f0b4a16ac6fd8dfd0ec240dc36e86d7178a069c6e887a518e2095c1238c2aa06f408c70081791bda37f43b090051bc21a540bd8c8aa06b16ac819c16302fd40c62488493073637e2817c06309a540b61bd839aa057170c2f95029914222ca813d00d112505e60b1803f040205e2810c0610331403645e87fea01706540cb80130ae6073a7e9c163204105ee0bd8fec9133058c7e9417ba01a05ec0b188991bce402c16e82bf05260a4437380d31c020aac6dc489983de3774806817b05be402a3dac7b51131406645d87e0a01b057c8018ddc8b27058c2c9500383de3fb20bdc16302f6164e0e8900282f7058c2c985ab040605ea3d6c7371bf5164e0b19021204638047f681ef1bba37f42c990051bc2058c2b685a51bf61a541008ded053e0aac3b08de71b723e747c7889120321eb43f5900ca04b058c02385b102fd408e0b185af204300fc0bf500fa01e1f823f2c1391b711ec63d887e4910b1fcc2b387b511093f7e7ef8ddca03f17e40dc501d8c6e406e30086030a3d40360e8900ca0330b447e150178fc222ec3fe50158f62222c2ed47c785de1f1a809c7eb0f5a40463fe8268a01f1eb444385daa01b06e42fc82031bf9402e1008dec9feb0ec42f047ed917a1fb20bec163044a40240be85690ad63fd2804c009001606642b981caa00f08940e4500583f23fb2801c03f02f140062d78ffe8303058c0c04fff82c600fc0c04ffd86f6011c2d883969ff70dec02385b107311f1e30281cc8f671ecc3e34ff982c616940bd4ff791761faa7fac1990026072a7f9c4e31fe314dc2504fef916e20d27f6c03f1fd13fae11381c69fd3058c0bc4fad82c6011c7d64fe7912a3f9645b87d89fc7165c01781769fc3183c05081cc9fbf0bbc6f64fdd86de0c9a7edc6050c7d22063d888810acd3f6630581ca9faf18a47eac7eb117622427e9c291052600342b681809fa316dc2ed4fcf8a5e13842aa4641840a18f631e856b0c811f3e0af8053042e062a066c8cf0f9d032e065801301993f366e28ded054e36e2738cfcd1ce2116c2268ae09f9b39c4565845115893f2e0b4812702560a5a738cad115ae11545614e459ce239141558eb89ce30aa41568e709f93013c2dd818a9f8f028428f4fc5813618140e74fc39ba237841058ddc9f831b441404fbf8a86122427084d29b8f069c0cf8dc69f7b150c27587a30aad3eee092814c9f7315147d34fb782ba056c0af8e7a9f6b0f2c1df84d29f67182c3394fb18c1a072a3aac30107c31d543a9858687b70f8425d83da9f5f0dec24d85ad07353eb62d881808c0f1824303851e9f57049c094802490b321cc2f1c8c310b117862f1855d0bc1213e46188728f6f0fc422444ad8a0213fc25984b1095a1dc432388d708561edc4274fa98a8a0e8c1f5846308853e9e1d184469f4b0e8c2a1846908853e8e1f584228cef182c0e746758cee15cc33a4fa18fa221e446b4f9f838e072c095860d0c1e147a7cec5f90c4d3e6e2db85fb0ca93e66124819c9f2f0a1c15d4f9581ee037c0884f93850e0c141584f918d0e1a047b840938126025c28f4f8f81a60a527c6c15b02e5) (ReplayFast.packedGroup 6 0x41e629f9078a123136c22f854ea11f123428f508d8b9217ca82dc54309d6416a18dc4890635422e1548eb2a1130aec408c8b910211f2645c87c8a10f1c5c3898586a06340c446648b1916e22c2842c66508811d3e3a7874d0b0d420e246874d0dd9420610d8f3689431224250449d8716127283fc489093921de43c887681130e9c2694087810e002404450378bd640da82ec5c30b3e417283ec5a10e0d41ee3a383090ecd41e63248772a0ef14cc0a04815905e2052806c3132019412e2a184eb209541d630281caa0e7233c46650718be21b72837c0ed028141b629f870f0ee141ae27c8766a0d317c436d50678e1e40f2831c0eb01ce009282dc5330aad41661d183de9183230c460485b90b61d9c45c88c4a0a30a1c158504b8a661e9c2ab5045850e0b9281ec53f0e8a1e2c80687712073230446188d0909f213c46050378e2a151c2f285870e9e19643c147d190f21f42818c8cf104d40363c590078e8a1d9a7e7c5431f9d05ce01981729fd7138c29b849e9fc714d41c5849e9f4b0fc47d24fd9812a08f47ec47e180e61eee3f088bb0f753f7e30586709fbb16342ed45cf82ca173c82d4fcd8e2e416206bc57b0afe035c14b4fc38afe15cc02d81988f9721e43e54fb583a218e2701c605012a41aa700d00d0fad37762e48ddc9bff169c31f409f813e147a6fec0951fd507d60b481f49bf713bc2694df98c0a401a6f0c57b0c713776030819c9ba317ec10d808d0375348e11785c92041208e062805f09a51fae069829182d20a423ecca41147e1e4c52147c78b8619c218ec08d042e06ea18dc52f09410c6604d8dd081c702540564027857e0c740bd8dc5063237f401381e503b63f7a013c3191bfa05ec6e280e31a4a38042cd831d05ba009c0ad87c703fa37b4411876106360c646fe80270f8e07ac6ee85f901c6349470081fd1bda1d84411817b1b8a166c18e82dd02d2056c001802f037a36e43f78f8f116e1b7c45886fc8f8f0c646fe80e31a4a38040bd8dc50f8e00bc6dc81391bda208c3b08c088f8f038c6928e0102f637143ec88230f8d1f660bd8dc501c63494700859b063a056c0bb906d0fb222dc44a87d511761fac18c8dfd02f637140718d251c02166c18e82dd004e056c80f820906d60ba46f6827f0ec219ec7ce4319863a348c09583189a4b05a437382949a47038c0b486eb05290c666918d25051e0c6241bc86f106d374611481ca8633009c0ff8318904705a40bd8dc50552412c14a475b8b3e18da1cdd0190fa90c6e0bb87d9116e208c18d431981c605a414a82ef8ada15ec31f40e3863a05ec6e28d231a4a006c00680d701c607441cd8ded05de0bcc6ee81db063237f21cdc1d1063a05ec6e28d231a4a07640f28ddd1bfa0bfc18cc0ad051f1044210851e81c705ec0698db9063a0a3c06782dd073637b47e6875b1bfa0c6470085a702f63714017815b01c50c660bd8dc5005e056c2cd81770fb21f6c45b88a110461f140708319021a22d61ae82da8eb7034c0bd839b1f9a37b46dc831d05ba37140ad8fe30fb222dc411904501a605ec1cd8fcd1b8a056c6dc8fe30fb222dc44a8ded02f637142cb831d0e6e1ccc6fd8e030d221d747ce906c87370ba418ec39b004e22d41b783731c060b546f6816902f6371414982910dbe1b9c06780d701a638046dc8fcd0b361d6c017831d0dfd22d615f88b48587103c28f40e38e0e124407187c511421f6c1618176916b0e6c0b4817b1b8a056c14982910dce033c0698e011b72166c01782ad02ee1f6c45087c501c2043416d439b804e05a40bd8dc503a20e6c6ee81d911690e6e0e8839b116b3f746f6439b82f637140f28dfd012a18143f2431d8046003400d8d231a4a12442498df907360c746ee439b83d61f947f0856b0c1a0e6c20e851e863b124c6fc817b1b8a056c2cd802f02ee1f6445b8823112a37442d185a91bf637f43b08f9d063a106c348835d1bfe380c11a88b49ba3124c6fc8491004600340bd8dc50b360e6c81e83f51bfa1d846dbc5f90c5530062e2858697530dac11982808fcb07ac0e6441b8cfa106a162c67d206d06e61d3802482df0dd42498386804f37840bd8dc5004e067c6e882c102d206b46fd85c90336019403380151a4634948318294804f37840b4816f05820b1416e87e51bba009c0cd817b1b8a15d42e685c91bfe37ec2c881b8804f0b740308ba91b6e1b9c0138e008fcb37840b782c504720b040b487e5175206520dcc16902f637140ad81d3041e17ec0dc87ef116e1f640b9802f1f1e36e25d4c2c1116705a400a82948fcb0b7416081690aea1b9c0ce8e0100c236dc836802782f637142cd815b041a074c04681b70fde22dc3ec802702e21f1e6f682ad0fc91eb60b485730af6067400a8298858b05bc16081690f5a419c16247ad82de0b040b4857505250b160b782c102d2066a0fac013003606742ba829882df37840b48dd102de08241088fc3042636dc6ff809b0c160bd40e7416f9bc205ec6e2815b03ea22ec3ea80271bda0b14161816f02e50b0e0bd8dc50b360b0c70042c582d205ec6e281d103a607846ee8dfd012a1f1a161c17b1b8a16443d6416f805e1f92013c16902f637140ad830303be22cc70086e702de37f42cb817102e63f3401380331f1e034c6fc849b05ae03c20b7c1690dce0b0c0bd8dc502b6348c69285a71752)) (q (ReplayFast.packedGroup 6 0x72a824c605209145ae3648552a2d31d2c3b85167812a072a8b2c66908ce11128b1c05b21a145861bf851ea2bf1994220515d8df6429a0c8c1c5032200928adc74f0f0545662d391578bfe161a853c747214d45561188672a2a714e428f515190721f7a8a7c4ed228545362d48396a29704bc05c814ca29302bc0a651478c8e1d148398772a28b0ebc26951438a6642da8a0c49510ba102289fc84711ad44f63a38502a27703e484d870f227312d4469513785ca208641088caa26b0e8c220513384863eca25ec4bd09a20472898c041072944be1cf8fc8a1df148c26a8459070643ba896c0b7017a009229ec0610a7944ae29c8fab02813e8e2338fa2a2531c543c1428d851a1bb2893c5b12059449607e8fbaa24714140a04875909a21d2890c4fd0809447e1d1847ca23b122428f849f0082103c87e511b81ee044288cc041072d445e8648762a22b210c20451138a7e03dc387886511ae1dba888c42b21261dba887c0bf1f75443604880aca1f711ac87d510b82123eea884c52b01be1bec24c510780760202882c4e30e0a0e3483f510380ae0202880c8d301ee12d2044c05f011143fe27e876ea1fb024c056443f8c0e10fc1f950fb8746110a87cc5a70c7143de1f6851ea1eb13ac3d1855a820b042c082485990b2125242ec84510b943ce21890f1a1261dca877c4970bc621cc2a750ed82060092875c7450ee143a62d68396a1cf0fac22050e5873e10c2871c4eb21c314cc2aa50df9f1a380413750b387ca10b2826c5911f1940de08180d8a03f181c339500b8bc6125a804c5a3072d3f261f2842a9f3f19243ba4f998e8a41e27cac5a3072537f61d183d69bf300dc01d849e9bab042c6e3c05d09a5233e1c8907e9187169c2d48741099a0f5a082c105004922f61ff842b1092210245dc1671f3d22e638782bc916f1e6c81b48af89b23e52456c46b1ba9228e12e90b282e716740b948a182ca37e244dc1672015224e0b3904c8837162c20d488f83d637f23f2c1670fc90c760ae831c910706946e3487f83523f2243cc15f203d20be0b39008830f05740c3453d82ca3e620c5c15d0315063e0ae818e831305740c441bb82be06ea0dbc15f036d06f60af81bc837f057c0df438586ea0e121c3c375070d0e261ba838882e3056c0b8417782b605da216c53d085912662428498892b121424a454f8a76153a3b8c53f0ee1051e2a081468ee714fc3b9476f8a7e1dba3bbc53f0eed10ce29e8432886314f4218442b8a7a10aa217c53d085d05d60ad8174904320bc410480b905e202a432c87910c920fe43c883e800f22dc00347bd916e1ef2434c8bd10d120ce45e88328faf22f43eb487d917a224a422c8ad10891fde45687f6896b22e425a48079172201a371c8c30dc5219e46188669087230c42147f591861fd2281c8cf0a05205e46788168ff3233c3fc4825904a228a437c825111d215641288549073209441c47d390de1f4a3e1c86f0f851efe43787be8f8b22843e245679176159a436c8bb11351b8e45786e28acf21f42b3486b9106159a434c87f0acd140e435850290cf21b428144b590ce12d2432c86909691ebe43284b4800f1ebc003418d82ba0632848c53b2121408617a81c90af6071c00d8296893b138c29a849c8eeb14fc3ba4fa788d63e9a7f5c4891fd51f3601887cc9bbb05946ee4dd182be374218cc16706313f660b290209f8b059c7ec4fbb8a923eea7d8c1671f8937160b38fb08f6f15143db467782ce19da1c9c37b07250e661bd83988ddb123437640d9891e03620cdc165033506760b2819c838f059c0e345598a8615622aac5430aa9154e2a18552833305940cc419782ca065a0cac1650329128e24484a2893f122424f43f386fe0fca1cac37b07290e5e1bd839688871514221455b8a86156a1d7c37d075d073e0b381ce8393059c0e441cd82ce07320e5c167039511162a284448883151422044478a8a111a224c54508911e0e2a3878282f705ec6e24de7804e379a14bc169052d0a660b48298852b05a414a429382d20a4a7c7c1691f1d05362a4814ca08313a48204e0382ce380a691c1651a453f860b38fe082fb07a40be50dd8a66155e2a184e90aad436e3c2905aa1b3150c2758556a1af0e9426950d5802a03c2869c5f10e81434601a807ea19f042426950cd8a8a0e8c26950c5850e3b92861c3c509a541062a190c29153150c27787a3218920d68208834907b22a441e50cb9192211e43c8846a193217c46450c7830a3bca862c4750ab5430e298846f0aa943064168364a17f40c41b24fa78cd23e9a466c8cf0a7e23343b850bd8e9641b285dc48f09a53e9e2a480c31f4d125e2428496a1730f9420250b78a86155a85ac39f077922a645c88a8a10b167c2c34dd58746421242fc87910bd37267028dc903463752424c8cf109142ce1318a58a0eb059c83a50838e82420c81b449d891212727f1c4891fc522ae45688aaa1631c5c2f28740857b061415e50af91aa1fee45687faa15b230441450ab87d6147a854c3c309a5429e1868766a14b10ec06550a3824242827f9c4891fe5428615d909f85ca203c40cc8c31031427624283830929426e3a2906ca13300d4056480d919e2032837c53720dd218e46788630969425e38d871f0b0d3fc62448ff0a12b150c23a84e90aa520b6417882ca1272354426c8ad1099) (ReplayFast.packedGroup 6 0x1384297907e9b7b36f46e481a9035e3a12741c7570a3d38167c18f3d0d063e126f1c6710891374e492815111c136f67028ef703423b2a441cdbd1bc6220c74181ab1ba54ace245837d0e724ac639484d285f30be428f4edfa402081a6e6c4e71b993a861bf837d22bd378e6de8de31d42068476f517186f60df48b852af89ca4ab629b849ea557139424f52a989e6122c1be87190202134a953c2e9052d4a9612a8f028fcb02543f2483d88aa42d441e86a8a5471e6c89452a1a42a18dc3008782a53f13542a751178a56445c24c476b88d637f2280c52f093d0b8e3c5906c85c30b8c28082e08ecb1d9427b876aa51b1874353521d8136182c90e4d6782a227c26a1c399084534fe6a1928d1ace077c69f528d83aa4a326a1cd7d1a8607646b05075812a41d41958e02a5132dcc5908151183934866908d7c9b07002400980ac9aa34a246a881df03ca360a6a8cd4303c6354281dc0410b5240ea6c5cd551b56077c6c5529d8cc619742c3498d82a2282a4c5c98b131a161a94dc09520e94a660b4816706011bb637685869ae335c46b381db1b4535c60ec81e51ae14a5e3088586a02f014c80b487f82ba21fa94ac05b00fd4a4e2b981caa52346fc2ed528f82ce07342be8024a51b074c6a4528ba5160d7c1b08d8aa51735f41b18daaa513368c6be81e11a914a1e04a81c6a50b053c5b85283829e054c58f5281858e49fe2e48196a4fb169493dc039030149e64368886a4ef1f743df806ea4eb1efc3ee52738d9e0a0a68bcd170f223442938c42915c1348669081ab1a9149be2e6819aa4db15dc0c98024a4d717240cd526980b6015c12652678b92016c0cd52658bf206ea7eacfd51ba1312e3238c4aa4c717340cb526180c2065292fcc590f121e1c628525d8bee18a292dc4291f3549663cb878b18a9310661d87891881495e6a48d7d033e356a925c5c92495495602d8198a4a7016c0ca52518b920662927c39b2475331626d8cc4a49b166c37086fca497066400c8586a493013c91b52478b9a0662922c7ff04d134563cc878f0f2a3452921c3bb0bb949062fd81baa47f1a2491ec5b70bb948ee029821d246d1ebe22791728dc71b8c3d752398b8615142a385ff0d5619ba91bc5bd031548d60468fea97af026c33b4bd597b22f5c2278bd4a46701cc3de8800a463062c917c5dd245b21bc3f4522b941a48a651f815113dd0ae62e68fd8856f0ae425982b6a44f13bc2798084a44b026c11d81caa44700ac7c6522180ce0184221521f9fce18a27f5c5fb041e09a47f581baa437014c90d521d8486072a90dc5bb202f08441349017031548662ae85610c51485e03988390f8133f63278772885b0e7c229842c99eb192c22b842e99e333d4678845319f933b622e845708be33b267ac44f08b233d290ac5ff0c6d484e33083a90881484629a83eb08ce18c41c88422a41f0f3c2d1803b0731483626783c50239202626b8808a417167c2d38740a413136c229854ea40f136c902c5270a9d0b162c582c4a0f31d2c83c520388ae191c252876f094e12bc2a788750855129646a88d7109a21dc21584a50a9d480604a81cea3ff00ec2d183cf072d47f60f88ffe9d5f08ac0e54dcd81da127a6decdcd035a069c0d88dbc9b9b3abc0d781a31b993abe7578dc0a3f7182c8b351f98cca11e436e51f781a60a628fac1a3034e3a728f9c185145547c623285529e532aac4fc8151142d3a5e74b8ecf03ae3a9a785c2a31cf13bf630581c89d5f06a473e4e8b9d163bf479481d31d5d3bf60eb81db1d353a2e7858efd03c23a2a7ffc5ab1ffd14f62e6853ca3df14bc27090b6a3db281c22e89fea3d714942a751e98a4a11742a751e78a4a11642a751e5817e02e401251e388f21b7421d86d4a3c3010c023849ea3bf14dc83f51dd8a6e05028edc5270a4a31e2601d1db0c3a186c60151db98f2187c604518fa31e21ca8ecc5372281475e27e842aa27f0f943238405227e1dba8eacfcd0339474e267810708860fc61f880249fc7138c7f151d18c060fca8e7c4e307bd473601e8041093d472e6ec810f1ca5472601f9034a38f1d1c3b351c5812203228e1c56d052547062ee91bf90de1f7a8dec1250a7205028ddc74b22e546e67c6839b031546de38782baa36b0a7c15d51b3a2a20e1281bc12d206d46c60928140967b2cdc1438b3ca35f177403991ad8f7e22328d5c43b08f946a61f2842ea1db041c87651a78cce1b528bcc53122f146963a3861b0ed1049e09383f30a3d468e0938290a343049c0a0514182560c840a048098a520e0c8a042b189322024158519f8c461da28cec80920a1466e0e981e103be3c4a8ccc1d903b63cd286ac00921a9465e02191958b5e06028c9c46b0db517162e385c509a546462918498a31f210c202518d8a52101442e8498a3170a1c54c518982a227d28c3c15f03a605ca8bfc1d903be3c22845d17f230e422c7ac5187853e0a8c760517f9da645fc7c05173a2e6153a40ac81510c146161c18496a307432480351818dce3e3a0dbc08d041a06da2acc46d0ab141d60fb9074a2ff0a6c7ad41c38386161a8bec03d01e145ee40a88d89013217c404517988e61562828c30d20a145de83990bc9fd71fb43ff438f871e03bc7f551758f6a18a28b9c8cd10e145c627785f107ad45be00580809127026c4494fb388863eca8b6c60b047a))) (q (q (ReplayFast.packedGroup 6 0x4e3e18b938ea7cb1bec9ca53e38a4e135442d53e18b4e1c1a9efc7450ed14f76247848d052944fe3ba84af227d4f6e39784d2a7b317942c353d7a7ae33ac3c98ce8a7af1e343c48ce6991b4f5c647879319194f5e3c6878919154f567d48237277d4c461f59310a71f18743b4486b8be20f6a37bc6f10dee21aa9afc019003e0df40628442a1cf15141f58467271e439a2f6c44f26bd179e2f685e6a7a700fc9bb45e78bce161a8b0c48b22c14f462938768a79b4f34559533d8d8a4cf29e7c30b19654f3622f8abca797149c80353c987d611129e3c84f0ed14eae2918494a4271d1c30e93aaa42312242a283eb08ce484c90850ab8a8a42aa8b2c3eb22c94f160588ae2a78710642088440818302ec0605217a42e0e129e0c83311114efe1f5846322694d9605280c4a42348449b2508f8b0e0f84847515f87d6119c8af53bd8752134a7d0cfa1028d4c662929318a53304ac94c4c838056165c0ba44f589ea10aa63dcc7b21de320a9ddc8250fd14ee624f90e90941010e0218fe8a76f06949244ff3a2fa3fca9dac04326290af607c82bca76716a42d3907ea7631e0c3338350a75f15cc31c482182421d1c41053ad8a56216a410c1b5061e187417388210ed14e5618b9394a7570c3c3b453538a564d4a9d4c05700494e9e10d81bea74b2bac566838315b14e8e2848300a74329cc12d8af4a73f094c539539d882a44c29cdc25b04c62eda9ccc4f125920092890c56f004911ce29884730aa9228e451912114814e5e118827aa72b18743b2535980c203129aac3ff26aa1d8a897d3590cca11b42838509088213343c1444d889a44ba9c9c9f304b6281a9c8c12b20dd0e2e1c58dcca71f130428f534b87160f6a7f1cfe3014a4d2a9c6c25b06c94afe2988465257e439a9c5c25b150d4e26232855487230e446e4534b871e4d2c8be538781560c9a9c2c8250fbd4e0e4fe845514014e06130928ca167113c859537f868a0a029bec30914f14dee1918140a6f34b94012537783de038a9bac1d121f90e4e2d48392a6e74304430537184ba28fa8cfc52d062a467a9b7c52d20f54db68578220a6d70f8c433536989d211a42a953678c1e0fca9b2c3e10a3d4d8e30d93618c3e296a18dc4e106354d7e2578fc883730df40dc535d89c24734999535b814604129acc79f0ab14d5e3908782a6ab0e043778dc8a6a7037c42d535183a63b027e3cfc711754c0e2969302a69f1efc039534d875a17429a5c105265944de89b90a6a6933f340cd4e838b0215f41bf8e829bc715dc1be857d06fe378a9a3c00901594d1622486b908854d0e0488d92a68307b431e533f83f2475a6c9c057018934ee6aa8d3b0542364a893c047224d4cf63578782a677010c81940d381a60a5a99cc3ab08f54cde8cb8ffd1b914cd60ca819700ca3f327a4cf7b1e92077c767533389c20c6c8748500a66304cc28f47b78cda1eda997c0a1039d4cb61d39064a013077c76844098c0a0732201c40309ea10221e3c3c720114cae18083291f1d4ca62d486030c6d4c9e02b807ea64b07ac07153238b5a010481653218e8e1d1465f531f83fe18f298ec4b90a3d4c6e2d385a909454b2e597830d167539e6703810f1cf115062a092caa6330f94227864f094a1dd298bc44f23d525e62d581808323059c5db897903214c562d79032a5f33fcc97c53139e2e3c240ef8e98a6230eac224530f8a6e147a986d1d71d814c2e2a283a320c903060608024a61321cc27e884308014c1e283851b02814c0e3a393028c5f18bc2c351f9a3f21b52982c45915214c0e187919ea6032c6c0a88b68a5ff05444fb52cf88d64b3a88fc3dd223e0f6a97ec74522e54bee02d808290b311641c188590a9d4be67fe84a2a5ef116456552c589ce4b1297ac1b505cd4bce1318a42a5e30d948568764a5df192c8d452ed8012002c06252eb84c627ba890c26304c228aa3b8c8a5114e41cc421877109ef13dc890517d81d203bc0124f03860a0c241838c089c3f45f40a04db39d4646647814daf9b0236bc3448db29c1f38b470781d91c3d4ba61be848b09a5049e00d848f024d4b9e55c910914f53c7e6e684e721d24b1274bce9725ce07840e98f1ea5cf3d240ed8f06a5cb03ec06c52e387be0f642d1902ca58f14dc27392c6a5c3015c96fc03501054b760a98a26a5b7288496cc15315cd4b5e54292d582a6284a969c4f11b9a03b41e4811ca5a311742288ade80f3234440c82e480ef01dc0008078a59f19a489a52cd8c8e1dd484991a8a597048489e47b781761eda964c0ff00f60472963cdcd258a16b48e68396a58b03b47f852c3860e09841b252c189d211a42aa52bf8976155295ec64708a21a9a8c2c52923094aee4f6926d82a62812925c1652495486e0d3921aa4071e3490151a58a5a469221fc507087d230e2cf88c299e305949364ced99da33c295cc70f1f3d4ade081814ca41b12ec906519983a6466295ac7871f313e0e2a38f82a53f148c94f42e38e8a0b8a8f8c53123e13abe3058eaea3af00e47f4510989b24422456c547115905ce0ad8172914307b4450488f82ce223a280c4e10a0144fe32391d70ee50fc6223844507560fc2832c48920c910fe04e843e917b0f9445e4f85826205327c1c48b06fa13cc38a84d29def0c248d2485b8df6216c24c4ecb89ca477a742c451227d373629b8dcc9b93) (ReplayFast.packedGroup 6 0x247c0918ab902a20cb45104aeb8f5245e2569c8d110321be2554c4db08b24c0c536c84f23d5247e0918ab905aa247c5368a2114062a5c0a88ae6952f048c8258ab894db2a5c50180f715062aa41438123157229b4576870f0576204446990bd15a6522256ed42d1c3d2b4e3c48aea94db048c19d8ab880f30a1c03c90bc923f048c16c8ab88df31d1c18792f48963234446988d91032204441682e1123e0ada252c64f07ca129467e412395d61be42588aa928fe048a258c4b114da2bb437c8ae725b60cfca4144b18df24b6c37c8ae715d61e5c1a4834309622aa2536ca6d14422bac37c834d02460d1c5544ac7895e10ca536c6f925b128f62998fbc8df314cc575932f15da1e2c37c8a97213623644168fbd15d22a0c189836504c628f237cc6f91442053ca3e491f84160d9248ed0f70b0d1be637c8aa9123a0cfc54b491d89d62474575891f06262a0a48fd32f15da2bac3c5909b11b220b437c8aa906864e3453646f98df22baa48ecae90f46450a442c06703311be69978aed0f1612c408484eb20b61e8c57486f911a22354460884d1dee2b4c2998fbb0aaa0d2482080af089611945368ac715ba192487246f9a0f20d24536464d916e1d3495144b1952e12c4576870f2136234c408864d140603dca3d464d952e12c4576909b11aa213446888c11032048c1848747229e43843d1844b15d23bdc569904108ca2b1c56e8647073e10ac27f82e5050e2a0a258d32f02472b9c0aa8a0315062a5c57382870a4e1e5c1848747123a247ca45948504122bb4387909b20ce4b6c46888d311b21bcc37c80fd10322304408882d1f760b9417087691f2e0d9405780c309fe048c0eb85f909622b740dd91810c9a2212a45c2dd06ba52141a95489a0962b9a89bc747050e0c3489b5485a90e2b9c96d8347069a0d3c5548a9714da2a0c5758287060a1e5c51e8257030a52141b254878f3a453aa42c827101a0ada870c4ed21c1520e54b8a6d0f222bac84d88d9105a2a0c189836504ae28f2a40c31306c951fe573815528fb0b5c501547b9f2e2a0aa3cd031217951de7be8ec103b63c5aa3ac6310b0d51ce3a88326a637072c19581cca09f413c18e4c218f224a8c61044a3a636128c250841f09c644629ebc77d049619d294bc23b0b923f62672c48b091a144c28a929699c34f5c6708ce50f0e338aa38c5a3073151be1fd83b70709156e276855a88c31a042148460a8db12fc1669464a8d71e5c60d41bd8bf206f2a34c3d5218551962e7819b00ca134a927cfe702ed3d5e92781749d6310a45354e7586d60a02734c1db28c939962de819f202d3926009800b010538fe71f8f571cca0aa414d8e689c7f38fc7248ebf054a3aaa724c29d05563ac271fce3f1c820a7c7244e659eae39941518e749eaf0ab415382a11ead519e009800b00fd51962cb81770faa3fdc2fc831ca8c71a0c92e54618d024972736d461005e00cc73654619c8200c475a545f859e499aa2ec11b07aa021aa2dc59b055a00bc0ba5427805a509c0395459811a374405a87c30fe1515e2c88174a8ab1fa43f99453831600140dd54518f164f7aa27c665212e456aa26c4f10372009403d83d88ab31ea42ac5093a12633f289fd0731092191c89f544b80ae4712200c8430801476607691d8a59b11449664db783b636daa24cab5143a054c56a544793e2053c5075445834206ac7715443a5ae29eaa20ca4f02aa295a88fd433223e12028c5caab23162a12a1fd2bb13f550f6a1e943f1c960a74759543f854e0a6c735543d9d8239dc1508f58a87737dc1dc8f64a8730e941ee5437803a003c05654358b5a4462a19c4ef09d61202a18c0330fae20cc0b9861f070950be538826314c950b600a801b019150ae14887eb01aa0472a14c30d27c5509e93a8172a84b409481985a507b9508e04d81cea843232443b929e931f26444c7912d184544860b191212065507e01c817ea83b317461381851781506e04d81c6a8331b9c149440187061002a0bc12101f2051aa0ac58b0b760eec34985dca827163c43f9411870a503e41987e2a7f716743eb883327f605d2096c09100fe00946c9812d25c9503630681cca81715240929160a1ff212483990fea8130d9c8d85407824a44340a64223830a088a2f6d0731092193c2f6876ea80b13ac2ad52aba5561c1aa01c0530422062a0e4c60d039137f62318dfca8031c3c3c89172a7ff12242468706a1ff10c421784af21fd4ff61a08721039e18343c151818eea424c2194ee18ea21e0a726c2a705520a6c7268ee123023b629fdc0df070d4fe61dc8384a7ef0bd433b53f580be018c269811909ca43529f9c291052600542ba819ca7e313ac3ce90b6a7df14ac42dc6fb10b6129c81e53ab8c1e072a997c4eb0f3a450a994cc3f0f2630f264ccc990f26326a687c5ef0bd21d3a66eccdd0f221e5c6874cdd99ba1e2466f4ccb99961e243cb8ccc919f1c1427288cea5df11449774ef78f2a3bda21fc51b087d230e27788c2a32313548c852c989aa4eaa146c71d051910362069328a30b135c8c252b789e24b223d6c12d256d0b46307932e83eb0b4411c82f503ea1eb40e751158a52445288ec5372239451e3c39146a3a7040c8e9513b8a7e44ea77bc52d1ded4fb63738706a7d70c0411f835899f71e444f44ccb99961e4467d53e98cce4a8a9f3c5af0e0d)) (q (ReplayFast.packedGroup 6 0x29dc1a38a79134a29ec4cb80fd1f7602bc94f8a2f10f620b4438880d0ff2087e12b818506ca087c16f82b6931f263c54549a5931e268619d8a8a932f0b644d04089811247124c7c8f5086229f44c789938f122a224c7c98f134a264c29184d5134629ec199832d14ee29e4387874b263245cc2258996934b048c07380eb01fa3eec47c912d14bd263e4d184310f22263c225844f14fa264c26a852311ea265e47c89930246039c07580db01fa3eec057912d14be29fc32789910702125c42b884920e61dcc3ba899589fa2b1a4c7c7911346048c07380eb01fa3eec0578993253e21c487f864f131e297a4c9c12301da247a4c7c791253e21c4839835d06920d0c4c78993217a26524c9c52309aa1db44cb912d0e96264a4d1c9991501264607380eb014a5132218c999150210c44c8833b13432a243cb8a7a933f1c54841499185b226446388791191d26463c4879718e510c609180ed18ba036c07e8fbb015e48244388817109241cc21684ff09fa10c4196833b066e26446478cfd1855264619989a318f6319461680ab0df2302a218c0fd1f7602bc09180ed18ba48244388849085a13f41cf8453086221cc46085e320e6136c2a4899f18be26944d0909b2552264262fc4db024603b462e920910e6178c46080fd1f7602bc4388849073e114c218842d09fa267c07380eb132e318407e8fbb024603ac07384db08a603b462e80af241221c4424842d09fa21cc2f188c1073e10c44cf899720e60cfc6358c71191e500462f4c6b867e2a2c4d1d09b19fa308a4cbc209069244b44c789a32802265a630c2d706a5267e09180ed18ba036c4cc80fd1f760d1c1a78f83133e3184377949501fa3e0c1a78c7c98c312643b38c6b0612318263eca5f0c86192c5438c7789e631d638a8c74933f190c615899f1902192c27987152322322c3778c758f3619343a0412385b2048a62ec52318f9048e0918c5d069e2a2a62ec0fd1f7613cc08e805713324712091c99901fa048c7dd84f30f5f512c08e412393322a0453d834318ba0b5c0928c6d23b61ebc83781228f5f1db463a41238f2229dc53c812314fe1c3c3a584d50f5d31d607e8fbb016e0d0c279811d00ae0b5c4cc81250a9204fc01a90bb11ea009497282930af61bac0934c6da70e46f262ec42f1509266621780fd1f760494061910f017231d43b682d7274626744cc8c5d20c61c3c6438745293a43ac46888d31182204416c835318da4de463b919f180a029c01292e5050a507415b549d990e1e2c16c8c6ca74731d49d187910f120b5c3b680fd1f76030ca4e82d906a552761968c70a7470b5c63a876d01fa3eec06180af024a527416c835311ea4de49d1870f14ed4e8e53d8a7714be28bc5448a7f04ae06143a290eb11a2234c46a88d9118220443fd882d233e0adc10f836514920a140d9830327464deaa4ec0fd1f7602e488788f911ea418a9bcc0fd1f7602e488781250a9214e41f591bd293a42ec054937898fb149c6404c798a6e03b4a044c7598ea0e8c27880fd1f7623e405c910f0a9223d4831811d00fa009424784d30e2a2a2a63ac8f911ea03f47dd80b9221e418c631c0fd1f7613cc970811c985313cc08e442fa90e30a46478c2921c2112c8a787850a6603f47dd80af0f46267c4d08c8b085e31d463c8c7d0c8e0e7c218884d11aa1dcc3ba874b0e1e318c19f8c5e98f313b407e8fbb221e02e483192df023910be82092c118f231f41f28647259a10bc387884d18be235419f87730e96318a614c5331f7a23d416b8c28a17704942a4848b28160bb47414c29a0964384a43914f09da03f47dd81250a921ccc396873b25d242ec5d48343295a52fc09c809120c64fd428a93dd06024a6ca618c6f185253046c054c39b5e53046d8c6830d2a36c2a60cd7b0ec2361aa5fc34309da03f47dd812520ee0474174812d80ae00d409654bda37e1782a5dc64f0eed52d6a5a8826a9731e9c86c54b78f224c62a5ad07319f9182630483f2a9671ccc96250bb8a6613ac85b855527e2150c07e8fbb06a602dc05e906323620474193872d014e020c89683c3217552c627790cc894b149422784a4a95f193c3a5877687bf13bc1ef54ad887619d2a55c78d0f0e2fda9fcc58f27f1514e2de85fb0432514aa54d0191fee1f3c2b0831ca94f131c25d84cf098217141e285f2a94b3c4477582171c55403e807818aa947193436954a19efe3c5c10c8ef2a93f2aec3c48ac0a93b0cfc17b93dd0a3d526e030823b0329443e07f910ea9333f84302809f0399525e23e849d08fd525600b801d0191524e2468296a92303f40a653ad81b64eb2614d38b18512e165c08b8d050e2e12a47c121291b1bec89b548b9146293ca44ca3504be2af29bdc12b26f5027604e80c880e320e43e08070a90b03fc6e34099813204940635483833604547e653af8ad24ebaa3fd47d1f760d42a3ec10101fa0d42320c4190c8151ee368827ea713412c52753038682072477e87829bf717cc38c8dfa9f234c0c7c88f670cfa3da2981cf6b1ee61a4c7bc5199a606466c8cc8efea6073a7475d81d71d194b6635b864ca2f30c3461350e5a66a3bca32dc65b22692bb608b8037264d2b9e1098654957303f47c24a21909241cc7e4876f895e1dba501c5312711247e0918ab9123e0b64501491f952e247c57348cd8e8a1c3c46688be923f) (q (ReplayFast.packedGroup 6 0xdec1bf848b2286049476585370a3e1bbc3a188c520d705544ef48c5918a05544d748c5861205544ce9051050e20144038817118a41ac172530186f64ab28b0c7510a8614cc0959160a57b13641899352a513139438c92e8a50b4454468519582560d52897c7191fcf152408492e898b3145428784d2989f17dc2cb86271fce488a319c605244918be319862e985f08bc7ec4c2d8b4237ea612c8250fe5308e275879d0e81304e0f4927a965310544d14559865a0ccc19b833b182630bc2ac8c25185a10bc6119195164515666098c2f0a4e15641968333066e0cec8978a9b186a31643c48c1f21362ca44688c7911824574627512f86660cdc8978a60a2f3149ca10915ca25f0cdc6098c2f0f2644bc16c89f2a25f0cb419b8a63066e0cec60f8a74985f304c8258559065a0ccc19b833b185e30cc62a8c510f0e44bc2958c4d18f2309c60f8b26a25f304c19d8337209631542ac8c510f0e0ccc617870f21d62344460832d1866484c52380ab188a45e48d24c13866e29ca2acd12f182614cc2ac4c13824a44bc3d48c13029a12fc8a1528382fe470e98a874098270cdca16912f0f52304c1b391ef0a66387a8cec091268e4712897d12f066e29cc1968333066e0cec5308a7514c60b648ca89f2a3231bec8c851958f12307c52f512f866e29ba862cf3b034e3bca850d1c320653c0e6e181a51cfd307e3878c1f2179113646a884d0899359e6ea8df900fd308628f840b21f9307e8bd8c18983b1e7c8974c1981ee3e5a609c4ed0f52450a608c4e51fe13026228861b0e8a51443238a21117d155e30d83e50c8e2884420840486bf2944604904b09d214cc2aa844b2582155c8208a4f0f72296c529936314aa14b43ce8a5d0e8a191c51088a5117e4af41af9450981f0e6c9114c0991522962602d1e123292dce529845914a12dc638c84d296df0f4c2404b2181f2428258fd48501052c7638b87130dba456436d4b1b81ee22e258cc80d1f2d2bee6b38a0e958f3f9c0b9497f805a4fe24bec6fb23391ee63c294cf0e2a1ee41a290db15f62c645278c1f0cce0d2c1a793b10e861d34563879706122dc4090928312fe25f445b8c0d145631dc1938293180a40041438eab1ea60b940d194c8958f0d3c5638c1c9633533c19c87b895f7436ca6787b9068a304460987970672293a44ccedb1c42085c77f47b9a99e4cbc3dc82d705aa293c58c94c30f720b5c16a8a4f1632533c3cb834d25091ee6a678a2b113213cc52387b9149e2bec58ccb210f2e2c7a57dca2b1132291ca6794410f7313cc19d8afb0f724a2257dcb1918091ee6279833b065e1ee458e8b1b15f61d1c1438b6d861a0614a6647b9865e13943dc8c0d182230640c282872212205415b47b989ca0cec5b786fb09de05443dc806d16d92266a67878516d622645234b6b8a8e498c99a8b698a2a44a244cd4cf11320cbc1a38a4f14ae1e5c563c15316e52266a678a2b158e0b641b3833b16d2303460e8c11180a061444c4b69a60228ac0c28b69163a05445b54b69a98a226458ccb6916312266143830d1dca0a4c3f588990dce393c73f82ad1de12b1ea67871514561e145278c1f04ae536c3cb8c0f18260614604877f064e3c0c5634c09949e1e5ca678c210e9a304c6078a4f064e3c0c8628c08a9b728ac5278257181a307460881850612536c894874d064e3014862c2932189536e38a877f149e30746088309064e2b1e5638edaa9b3123c24485171c3d535e1239262a9ab0b1c9314b6f82a22dba5b4c15116cd1ee606f8151232221843dc88af02aa293c19d82d516d1534e01b80f0a99f1e1482d94cea9a3045c7d783dca99f295c52e878914b5484629a9210a1430a1c090830d21415336090909fa13e0adaa65c1190226134aa64c81b10220adaa63c46b2269501e0929407007a0502575caeb0c7d51ae38780f9060a1d2c851c2872145307ea358c1d0f32307aa35c79528d553165b981511641530e0aa8c1ca33b037c8ce9108a983167c3558638a97f0ba414940b3842e014c3e780b30f861f9a61ecc3d18a21e5c62b4bad976e2eb43cb8bb2878f10541e3549d8b464462a26c231248d507626982cf26914de62dd9378a74716dc2ee88872032086443f53798bba48b43e742c380820b0c87e4071809600b42ca83b700e251ba97ac86d0ca948c616b8d24a3b706a48ed522f812226641178279066649828edc5bb077200b42ca941310fe187c917416f806205ba8a8c059022a01fa87fc03502ca016c8b1811502364d2416082cf25ca4ba401250f3834616ec0299230a10708c40cc4c8fa41e0f3c962808699170f244d1808098fb453c2404c7b911222349fd87bf00e931ae2dd900e98cb00ec8a64c5f8af6169c19387070a6e04ac80d4c5d899a1d02615c7410e32302e3898294958f1e0c333836b04f11bfe249803101a21b8415286fe9507187497849a5860e4bd24d1cf1f072926661179358932f16741c38991a2a205ca4c7c39f05bd21ee01a80808ff343b4269442f885e048c5424431a0721dca16fc64f21e5048e2188a7d131e0d3c52f82df131e0d3c4cc80fd1f76525409142df931e087e07e8f828247048c0768a830246263c1a68347134a265c4d180db01fa3eec05784d50a4629ec53c8a7705be112c2278a7f13220e0424b885710c21fe4406882d043e28ba16fc98f069a) (ReplayFast.packedGroup 6 0x77c51554c19aca077c3dc94bf8e7635da8abc48d0916167c8ab54b9891200cc81d8d688ce71ac42ff8672a91b0f4c96f546f87620ee41dd8d69273a35aaa36c04b00e5516690c85daa54f123424792a6a8af04e469953a9806a122c2478091275151360f281d91add4c7625b931ca8830684a18485387f6214aa18c5bd24764eec32a5421829e01baa09cffd276a41faa05c5b7005606bc1dd91c1a3823e3288bc4d9222d4fee2d393fea7f315a42b58670a61f122498753f78032007c062509d89ae42729e5cac308ba2b223c0c4cd0f02110221ec545098210f428f53c582e63a147b042f985f60be2429d2e9076e3fbc429846098031c7460053ab94de096c57750f5876a3bd2380c7011e8a1a447a347018cfe1a147a146fda78a29ca315c46d21e91666486892b04b623ca2b2c6c3263d158e01982a928ae1f7c43787b50fb640a42cc81e50ec21bf438085650ac618ac1c185de928b024421d806112894e0e35e91aaa7031344a365367843651629b1c2151d614d7e0169412a6bb1674a185347805e4fea77ac0331de91bfe2cc86fe932f00cc4cb53038e424c0a974c59528dd4936151924c9b6f165c6db4f9f8f1e3e7a42cc52510b13e662ce8f989d07075c741504983e24122611c71518454a2612394d4a3db17fca60465b857e52fa1f7c3ef0cb505be2cc816ea3bf09049fb50b586fe42d26f1cde3093d10fe289843ea39f00e498a51b383f23fe2050c0a126cd45c605093aa919f14d44674ea19d42127a8b0c23b1fb215cc912515d8f2a4e028a9d383140d42d69af849ea0e31e249e54fc98a564572297c52f26b93e6601983889e031e94838428d8ea60a3277cc5390a6e40b277ac59d236605ca76ec05b28993b161a9855906b50ae6020903b083e473c8a6424984920ae2742c5971f193a0e106808d24c93a0615082a51da538e671c8e811d3e069c7624e818346067c79e4e399dea3b740d68e809833113c5704bd78af615ac3834ab9a3da281254bc597244527ae278807d0239273e4e78ef9042a38624e7c213042238e24e5ca45147e1e24521493b84862f5a48dc7951f3124162458e828bdb193c3ba449f893e17b4473449f939614cc24f890d2972272a24fc9cb093e150c954893a893f23fc24f890512360d144e749d38c8e1e3c3ba49cf926224dc49d837b1b9a23e44a6c8ed123d24ee0a788e091db14ac476491b8bda0d741a8835d139645842f6835891db0c4c4a645ed8bda249449d84eb225e127c48d890511fe24c41a3893711da28f449548ed85c6235445587950c8e273c48b853301561554476844b2701273e30d852d0f2a1c3c3a28e84927724ec4e5c5ed124921d62278525094e12bc2a788751f912446438929e8bdb24442f649af8e2a1e6c770480b89de0f722f6c9cf093e241448b880b065e24dc48d844f0a960dec4738dd3126237343c487450656247c94f88f30bda21c2405c90d093e24144d7880a92bf14941f287452405244649889cf1222202c4864911939e239c4e5891b065e24dc488832911fd24463c4852706f6426c46b887702a248244708911139237344af929f123d273e4e589af803e00644d78969065a24324e5c49f120927262389170938b175c85a49c3a68e270c3c489c493671d442a3837f091604ac8a949af95720d0c064499d9e1e3c040ef8e8e92d30554470495f88ae24aa4adc4e323bd255e3c7906a92a73c5c79d81d71ef9254628091971b91251612480c8927f0ccc54d485989aa216224fc945093e254449f88e1124a24dc19d815111cd127e24f890d12a6255c2ac88e692a7255c4a988e692af24fc4a88dd292a70ccc4a888e1123623fc38794af11a6204460c88f892a30b644a249499c7e23e24a2c49f121924fe24f893ba096243224fc49f1261231638a93b0893f2314470849f1276150c95488fe9277127c4a2893b0242453c3c2837b1b9a2a5c49f88f8893f127c4924945893e23144a48549128a0b7410f848b024a25444e585391d0525464a285492552087c4d7899d060a0dec6e689cf13c214a44ef894d8df6419a4a2c2dd1289252616e8953128b13ac2a4848b0a6604948a1879d1d05250e13183649277127c4b488c51276150c95482dd06ba521c1aa493f8a56523224fc49f1017054c473449f918a246c9b1893f043e256c10f8549093e2514084912f251213bc4a8894908a645e44a1449f8a4e087c24f8951101621cc460915d1285202e904929f1292112c22b917112ad127e1bd84e51d9614dc377849f1286036c83d8f931016232a49fd363118a0b7448d857d0b0226cc3a385270eae27244af940b0a6e14e44a8894d09aa113c2529401127e0d244a249c9939213cc2a480fd25d21c242938309126e40f437d812293930dec6e6891e93674d8c2a488c513d6256c95489b3217a235c43b891b13a6115c4e48af493a70dec94f8dcd13a54d8e3cb88c5268e087c4ad53478f2224da462c155118a436c49249c99236114c2259171139123164629301829e239a239c4eb08e52316462858105ba15f43ab940b0a660554492506b8e96191c3b948c5829e23140aa932f12d13f9e1bd837f0a72108a462d32f118a3f9c3a38155257a26727f3d32f20d52316980905b118a3f9a980c8c50f3a3f9e0aa89ce918b23141bd87331d9523162a3871509ca3f9c98080db09ca))))) (q (q (q (ReplayFast.packedGroup 6 0xac0d78b4b0fba1efc1328d5f072635cc1cc80730096013c6958d570b9a30ba1ccc5df1a350e4e68d802b04ca357c2c881af16961f743df87df10de0e646b587d5203216dc23a83931ade19f42ed44758b6e0e646b580730bba012c3428d2b1aee2cfc1b98fc087330eec039804b009e34ac6ab8c2f049216d46b986870bb9099668d802b04f607440d58b4b0faa1f7c3eb901910de1ffc1328d6b073235cc347861704d2355c10492811ada16441dd923e8733346c1328d6b005606ac5a587df10de0e643788d6c882709bc0aa80768733346c1328d6b005606ac5a587dd0f7e12242e1839922ae05940078d57009e01cc1d883b728e235a21cccd1b04ca35ac01581ab16961f7441b827b0912130425b8d6f25d235a42d18041073202ac97142659a3600ac0d58b4b0fae1ffc3ee87bf0fb640a43ea90190896104c2ef84750aa634ac025806f09be09949448d5684cb35b413d81d11a32120ca0182110b8216fc0c3826504d203dc43188a50d4a35bc34c94be8d4b35b42e186430c26455c352873702d21e546ba924d1ac5154e68d84130bbe35b423a86b5076205ac21d847e88eb346c20985df1ada0ec45a48d728827346c0d5802b16961f743df946d1a5605ac2098d6d08ea154c4e6c6b52355154e6b68d1b17de35ca23ac27b03a23052209c1ab00562d2c3ee87bf28da34ac3ef886f0b2248fc6b9894518fd05ae68d8413139a35b42ef8d1b0826357c0d58a370826357c68d81ab139a35b42a9827b02d6122426084b708ea11bc1ee9323207635d46b78207298a1a545e149cd9abe273401581ab16961f5480c8cef1ae6185c6ab85c90fba1efca368d2b00c20b1c0cd4cef835600ac5a587dd0f7e51b4695824918ff355c0278072982b0fd420a8ef51ad127366af855307622734025804f1a56355c5a482491ae527361d889cc97df00ac0d58b4b0faa406430b8d57048a4a024e6cd5f0aa600ac0d58b4b0fba1efc0378b491ae6170c4e6827b02d6081c0879456969300ac0d58b4b0fae1ffc3ea901904f6074430b8d570b9227346b7868304d2082410a8fd91a5527362cf86c10be5185e10993b68aa700ac0d58b4b0fbe21bc28284b71ad6154c30b86f183561a841dd85e08827346c4e68b490de10e4e24483b1077235a420983929693141425b8373216d2736015867b169235bc2cb89cd1ada06bc5a587df10de2fbc35d86d11ae635ac2db924297df27346b68b491ade165c33d8505096e154c35e8fd11ae5273628284b70d9a1b3c2a946f19a360a044e686f1177f00ac28b84c516961f543ee90190f7e2cfc695814d00962834a108a34969709ec0e88f8d0b3616446ba87371ad92cfe1048237045e35cc9248d56939b0a0413d8d770f6e07f40ff8d651ade1d745fd867f046a35ca4cdc5c322ad1ede0d0935e8de306bc30bc73b1ad909ee5a58bbf050609ec67d8bbf0a0a12dc36885548bbf1224a3745638912123c154c11729a509ee67d8b4b167e2efc39d8d6d139a1bc41548d6f04f635ac34985df149e296c3b08d650ac6068c6ab81530a2e1314917814d141d177e67d8b4b177e1cec6b682a904f635ac6b78693139a2cfc28b84c5289a3594a6285630346355c917814d2885158e2cd899a84f709ec67d8b4b177e130436887ab0082105413f80ad0f6e11f213dc2a91ade2efc5a58cfb0e7635b44e68b3f0b36056c6b480330c2e1b4413d85631456177c6b2861f13374a44a6146179ad20dd46b78d6d0a2612242608505096e35ac1eb8423076a0fec6798c15070a33bc30b88370ded0aa65df8cfb0e7635b4a5c86c70c7a09ec1fa82a91ad2177e5df8b4b19f6273459f859b133620dc3ee888d28b6177c69983b107721bcc68d499b8f9a25fc1c28d331a360ec4379c117010d0aa667d8bbf0d8e09ec31e94b91696273459f859b0b52104c31c8d6b0bfe35cc34385db11121f5c0ba82a9054635949538d628de32efc67d873b1ada1bc4363827b167e12245fb8bef0df62f02378cbbf169633ec39d8d6d139a2cfc6b792310ec2359437886f3133653224e6c5bb0b6e355c6b986bb272d1bce30a85f70c2e35cc35d8c1a8de3122437986f118fd266e59f859b02b612242b389cd0df6266aa64cbbf169633ec39d8d6d167e166c3ea88872986068c0d78d571a36016c76e8d730cfa17641d894c90f561b446b583b51ad200ec04154c999f61e6c13d54c3a8b6515a13dcb4b177e068c13d935f845a355a918ca5b289a359459f94c5190d33ee5a58b3f177e48c49af82830dde12dc2618d770e8242c436185eb1ade1d6435b8ce5138233ec4ee535f8a2a130c3c18bbf046a2d2c13d8bbf167e145426187830dde12dc35b8740a463141425b90b6a2d70ee49af4b4b86d62efa5a4c505096e1b1c8b54b3f9aea4fec6ba94c3289a359439b8bbf299204e41b793ff0e6615c42d68d77246235a46b68d330982131425b8d1b023a0f7408783b916962cfc3cb8b48a46334cc28b848f098a4ea40a6944302da0a8491592311ac5532628284b70e6642daa61d4c31ae92efe6af8bbf1aea4fec6b781e129871ee43998d76977f357ca6181e11ade2efc0d6819f035635b46ab8d1b29830b1c9334bbfa9825314244903b1ad212245df8139092634caa62c2ad28ad32062498c80a987357c3dc8d770e7635b40d68a2aa98353046b681ad1aca) (ReplayFast.packedGroup 6 0x41e294ec3a50cf11dc63b886a6a51f1c5493cd20b2541497638793189ae704843a58d7299df07248944b4b8a4e1d1c1868cee93af0c14143836516960b924eac9d713aa0092927c78d257149263169474a36b076c7a551138892127a888d08709a52c3e090874b061a01e2585cb0f1615288605082f88ed31d1438780f920da234446988c110221d8c8da876889f7444427d91129083191c3a2852d0c360f945108841117e4d524e2c4df00da2712625c649189547868f09413262a4be221ec4ed1ad9027603184c10a3e10f404e499193223e62921c2951c7d490601f817ea46337dc76081af1eed48be66e8cd897bf2f7c3c48bd8a2ff04e47f84e9f9e9e3b4c0d58e06933b267474f81d922fd3a7e74f8eb69e570ab479551af82da39f28cdc04f0b7646ba6eccddf03b2376272ace5d03a639528cccf15042a38722aec55d0abe195274fc99d03aa3a7a8bfcf0f03a63cc2749d3131d264d4479d4e93a2fe07547544e8986fa0dfc220849e9b6746646d98e8903aa078c7494e899d4607747444db3a332466c0f28db2a41f02540e64c5d8976317284ec5292139456636c85c30db939ee73d8e7d03aa39fa76aced51dae074c76d4ed583be076476a51578cd2127c94e4e479c8e38f2891c2111dad434e78481e11e41427e74c90851d512c8e16c8b2292f300e44bc507f812a4a3a201c45b0706100a602cc0520fd42160e981d71da11f1e2ff86ab0f8d391e72981d71c8d397ea06851e9caf076c72f4e539cae394c0f08e3aa08f3f3492a5029a1ba11ea809c79322f1403e8f7914f01e140065208a390c36290a5f4cbe917fa186c5ff4fd99482117451c4fa18f262ffa7cac2d9209648aa587cb0d07062c3a6bbc5190efe11226bac4eb0aa935ce22084430c8602bc7d087769adf149c3c9938e9adb03f408e4d6b89de1c543cd90d29ad3095c1b24d658c361e543b24d63a87e358c0aa814f1445358e55d81511431090e121805708761eea6afc67d24b91eee04d80c880df01bc3dd92489abb16440d78f8c9a07340c3c58d0098a34ffc3a04c3b9a5630ec628879518a51bb60b391df0dd9355e29a90aa9a7b13942694d3380be411a3adc5ff0eb534ae99487970f32315a693c1d7041a404c7414a6d8f2629b268dc20723321ee21c8cdc907220e3423d4d198b76413a67dc287030a427a536c45d14da4692679c5bb0b22403a5dfd3b5177d2d1e5a38dce99df4f1c2a7484f909e1d8a640d3b30daa168c2d0907e93630b5c4d84c7f801a020a60ad38b14bd2fbe2ed92790ca52f0e02985bb0422403a5a3cb471dd50ebe2e583ae8a7b14f47794bbfa04a16bc9554bbd842e086c7774b4b902e209a5a4cddf03523cca5a3c1af1cfd2cfe24794928f6f1edc399914e8f6f296c3e29487258a1edc52e47dba17e426a3e2c2d714951ede48f88ed14911ece6ae8d530342349a3b0c597249e18a2378c6d70f551ae611d941a8313084c0c446a597b62fec3c58bfc8d0b0854134456382ce123424585628bbf351c0d68d9c8ac7181484240e1834e03822a9c43b0d724f5a241c2c7048a498223ac48d091645620c4c5bd03110f663f988250ca50e4e107924082d720dc44b888d24321772068c0d11a7a05e428b8515091a123c0b5830104f70afc14a416b891a123c14b8d631aca0e4c246848f052e358c0b58d1b01a234f401f827b1abe05fc6b681b107b105ae6b280d11a7a47241c98d6f1aca034469e8489239e05ac8128d751a6635a43b08c8087b335b403580d11a7a130425b90251ad20f741dc8bbc84f7034469e81f904f50e4e0688d3d053a0a7c69993b51ae909ee0688d3d200235d413d80d1008634f213dc0d11a7a09ec7fc8d6c84f734cc0688d3d1f5a35a4249827b098a12dc08e84c1096e09ec2e983dd1a3635a41dc8489021e2d1a13dc0d11a7a475c06881f91a7905ae01c8489091e045c07840d18912123c0b580d1055234ca072c6c50c6d03460728d6d0b2205ac245848f005e0344695827b1abe06b401a8b4b0faa1f7c80c886f01c2355c0b2805b004a39241d8923f251235ca13dc393005e03946b685910cf609ec6ab81a30b764a445a5427b84f609cc0b58399858e494a1c9c16b0726355c116925305aa0a021c9c0d11a5600bc0728d6d034616ec0298b4b0faa40640c582091ce903862dd940281a305ac02b80e51ada0e4c06881ad034601fc6af8d57045e0b5c92940d1872605ac02b807f021a4ea40178b4b0fb61f140b48d6301a20a840704393806a05aa138c591034616ec2ee40e582d609ec0e88489241e35a4019859d04e234cc39b8d7509260ab40bb87dd106e1ecc0b783b1010e043407242718ac605aa132c517224505ae28984c10a0a12dc68d839308ea35ac0b5859f0b4635bc2118d6907b20fec1db8ac282d70e4c68d816b0342355c2e4816504ca357c13d8483073209c416a927e89071b0c35b8ce482d711d46b58d1b090634ac02584c10a26110c0b5802b169628ec51f87dd08a64d3a241cd1b072609946af8d231aae0684241802b16961f5480c8b3f0fbe1ed43ee883708ea35ac13d81d10a2a144c246848b0912130414086c30d6e35bc6b984410c22165c9749461292a179c6b483f51f29120e132836b1abd11d61328d5f06d6346c1c982651abe1b3c1408bbf0733346c1328d5f0f6e0a021c9cd6d1a36)) (q (ReplayFast.packedGroup 6 0x185c0d2815da03240420abc33109f60d2462290c50662311427d812502860434892906f048a092c11f8ef31efe3c5c0ae85bd0bf631344918ad515322bcc48f81570a521f4c57886f720cd313619884fb0412156455d4c0d83a202b2447ca05010e48a46fb44fb988a344c1988c0d111e3cec62682c714de3bcc109820b09f5223e1988d13188a30345378ddd15562bcc447874b049e0d9416388271de641cc10c87729bbb30341998aba992300d49934c4da21630361a98c0d1e76156429e8f17189a3ec449d86d51efe3774a784c4d9c6631347dd4c0d86a609dc863941b24c23c5c7798a6f192247cc60650c79b4e36ac7198fbb097e156499a8ef3042e223a622c331069a0cc41a78c4506613136083821504223dfc9378ef2988b53cc5378a9924c2431c51f4c43988a310c1c18c4ca9e73eec537810729e553d63328d770f0553ce54c8a3f032a431aa78c2131de553be0e882829a27416c72b83311a260d24a7753cba7962b52689d4f11a260d4c061912521894f2e22d93caa18b431450254f1869e53be68993ab95764eac1408f3aa9c7124c7b2488f911e3c5a689cd131caf2bbc23e8f6f25a22b52689c2d906660cec6898f6f218a2ae2689c33b05b2538c49f8cbd16b7344c72b8b5aa9c70cec092833315e615643248f7f087638cc0a6810724de3bcc108836b1e7543165558af315322e2e60f8a8486630cc45c590c4a6c3299c0368a2ca5df27cc0588a00a3ef286453280b1156d431651e90c518360d52862d0c506964fa4284851d0e9a05048fb918b1eb143161a88c1b85ae358a5c5d0c51716412c16a82d91e522bcc54c812100f22a125c5d04b17162e8c16a8b8305b2306c58050c5a0960cc48628a22a543069c0cf81a51eee4bbc7605229959201b451f50c586720b649148335254217c4277836b1eee2dac86252a1a452021c6fb8a0500da2b22947d185123d395e60f8c849837307c5bf453d84160834107853c81af035c28f433198360b641984c1b9cae0cc48a78c1b09e64a3a72bc33107ef0b5c1aa43319cae0cc48258a228663395c198904b07ed150631e8c171ef90fde7948aef15aa2bc46d2852d0c3646947be88bf07ee150293cc715286649e21fbc7152542482c2d494331eca0fdc7b74e5786624cbc6b14e538a5a4f7a1add4e313f50cc682d8d6315e63ca4577835b06622a6485e88d111822bc48d28ad486b70b541ad4c1b98363df2723c2071dbe3406168904298372bc456a861b15dd305e60b8d1126c2340260bd4ef1836186c60b4de18ada3782433c60d0ead1dbe7238e5303a6395a228c3e50c8e114429f8867109623443b7842aa9df18743118cfea9db247ca75c74526a53a1e0d28e86a9d3082c72854e7a9ce2d7c3118b50a9cf187430f8b52a9cb539430e861f19a55396673862319a146a632391a8a9c728d40368ab2a9c3234c40888b889f73c5c49d8f7e88ab115426fc4df0e1e13ea420c451108113ee323839f09f5537e12c8222a303193c8c052efa83e37da849d09325dd53761dd8f308a7b3dfc29e8e32a4eb377c79883b71e5d3cb679682a11d5101d6015807524ea3572a6dc5fb009e16f410c94d983164eec3294c91836a32440c28bd0a9ab061415b54d394de095c51f54d184c22bdaa67c4931e5d53362d59214a993492421154c584b642fc7cf54c384b63e7c324936c8ee319243b84b2980822ca2604c52d1811528e3cd94a295cf16f457340798e9601e21f8ce8907e1357e2c58d5e90a700b4429525b8d0e496a9c0c50529b13456262938099c334546705415835250526aec02b1ab94ba601692e8878f01041e343ef88d60fba21fc50d087d10062948400a97f028c31e4c7b805e31ea604c78b18114e8e0d493a282330464a684b218e8e2c82a51ce892945267e3cd899e8167023405950f38b2243ca92dc21b24b54d4e26c9352a96f10a410e9430a77b03fc269471b8e364ec2391c5450e464ef2889c43909a5345e1be837f222534263c58d1705c5337612d8a74988f311c66e878b1a114ece11e86789acf12246b3534b8f321e5c57a491d8cca4a8a29ac489119e14d41f0891ca1ef11c49a54d0b8e2e421c1f090f6889b193c2268cfc90eb193c43a94b6994312249d9901c988f33746854be7988e32840c28be69a0b480468d4c9f993e1e643cb8d04993f33fc3ca8d0097c7311464f818517c5110e221849ea973179436d534b8be24d2aa4ad01b0c71524e38b87130c5d513607e854922964c4ca268024994f094c53a4c55994e2fe40c28c548ed717c43b554799ece3adc0d18ee889a312fc2688740a8df17c44cac4ef0ed517b632785ed132a33f2654d46f195151d63cb8af2a8df1e2c3c88ca4995332a43cb8ca6a0630d9481885eca8af1e3c12d90bf257151369a89484a87f0b8c48d8a60910b134c7e68884928751e44a154218b4617ca68bd0311ad1345668a8d170f2e1e2c68954138396002c0c050819c42420477f53b785ae127c279879b0e2a151c2f88737116e267c24693b705214f5e20584170a3d4f1e9208206a76f005407d9144a72f25a4492538b8d2e3cc29afc74f22514d561318a3ea6a3145c0a64b19850e3e4c15888050952129c58c534f830a384a4e2c45513894ca654d87990f2a329298cc51922514c4e8a580bf004946a622891a8a5f3067c75b52a7a072) (q (ReplayFast.packedGroup 6 0x3df479d8ec103c205cc3ea90190c1f038492a8ef28bc319ec0f091ff0d6a3d947bf81730bee1f544368ae7070f4bec779404d809a40141c344e39a323bca1c3c04d007e37dc0ab8f3b070e06c40bf8f76870f00fc1c381d101c6254a1e5c1d11ff10e1e79d8df71efa152c9208f770d2a0e1c7b786dd07960f6c89384e320b2168e60c8ad6870f3df47bb858b1e761a541c383b108c238cc90d8d271de63c5c04a81ef22da3dfc91f90550d0911867be8f770b163cec34a803f012202b40f78f170bf2104c77989451efe1b5491f85b7041e11f4443842525e9104e10585bb0bba21bca2a43879e763df41c383f9a3c612021e5cffd189a3d941fd8ac2877f013c3f08616870f38cc01f84810cf6349c9bb8f16811f185c9dd8ae6809b37dc7be81571d82013479d81ab03c22a5c3ef886f070e0ec40478f770d2a1782047c02b03c206ac54b87dd0f7e0ec42cb808f1ede1a6c03b815521bd023e01581e103562a5c3ee87bf076251b471987d51fee152c6d28da908960f1c7b28ef5132e14941fc929f10e227347bf8683189e0efc78b8393041e023c89e8878877f00ac0f081ab152e1f743df83b128da38cc3ea90190c2e4a5c77943879bee3df47608157009a3cec0f081ab152e1f5c3ff87df10de1f743df85970056152c1c383bf1eee1a541e5943b28da48fc1388e331efe251477943cb9efa3b0479d81e103562a5c3ea8ff700820f2c78b82071d06443471943cb80820e5429b80951b4e36ac24084790daa10d433482f90ced0efe0ab8ec11e7606ac7be81e1152e1f743df87d70ffe0e1c2a583bf1e2e120433d86b51efe083c13443bf9e7607840d58a970fae1ffc3ea901902ae152c240867b0d6a3dfc30b8ef30d0a4a5c71943879e763df47b7869b189a104a026cec11bee3df41df81db1e2e013491881a11de601461129280809b3df476083bf03b63c5c04a81d11d5e3dfc2cb8df70a9601341d880511ede4c9401e80411cee3d941c38f770b72222463d87d70096320c719943d045240821c3d32500823d941d880951d5e3dfc367847d084a09f42fb8209045208947198ef3288248ec9ae87e280a30ec40ed8f17012a07447578f7f0056112c0288e331f72012c21480730f822154230862317d9014604a8eaf063208a43079135233901367be80951d5e3dfc2fb85970056056c2a58da51b52168c7b79325090211e401e80410cf61b3c2128e771eca3ddc1ba83cb077216dc443888918f6159c43687d71066013402886511906516c1c3870b0e920a8426a86e28b47168c7b280412649168e6268f7d07f62f821dfcec10b2e37dc015854b077e3dbc6168a970b461f743ef83c70f7e21bc7bb8c45076216e47bf938328da38ca622cf6f0a96120433d86bd1fa23dfa616cec11bee369c6d5923103421b3c779847d0902172439f8d1507464f6a2dcc67d2479168e7b28f6f0a9637dc2cb81730fbe21bc1e584810762265c94f887109aa36946d485a31eee509c026804b00a238cc43193830b723dfc33e85dc8b47509c025804f18890f2e33d86cf0d7a3ddc7bf83b924790efe7608df71b56112c6168f650082168c91881a1293a0f2c1df8ef325c6172468a872f20c9168e22585971bee00ac54b87dd0fbe1efc43790e50ad2168c7bb83bb0d2650542ee80731de616dc02490831efd43960208df7223240b41d884e300e60124025804f1c663bcc691822f20b24712616cec10b2e37dc0158da71b560edc1fd92e91dea20dc91881a1112e1f74779946102ee17247bf8d150d6e08c493f81990582019c616908a8ac33fac7bf90e504d220043fe888b1fee06ec2af85610bb94396106820b1c66092477950c783a23eb2862c5ab03f649ea846c1d123ad404635791aa9f634e0c76e8e331de6068ca5487d502e5395e1da83849bbb00e4689c0570105328e651845d25ed32960e8863c99472b5c22f8ac298a716a488c4c4d87760edc7bb949d1ec918ee31d86051d2531167198d231de52b766fb8ec1246206842cf908d1de5223e39794648b83400427dc35d04ae50ba25fcef30bee50c20abd05b097e055c19f84bf02ae0d0c25f8157065a2aec25f815702560d1ca6985c1224a41bc930842f06ca3bcc413882918aa2f8c83988c109f63294651852d0df6401a27dc2e309f51706a698da71b56223c27793351de631541b2882720e6170227dc4fb18a517065378a9909f706141718bf6897f055c25f84fa80ab170402a818a897f2b746b182d7097e2b746b1834502562a645798abb20de2bc454288ed25b52b7619584bf897e358c56e82d706b12b765118c451c662b7406544bf85aa12fc79d8da71b560b64447922b09de4a8487244bf897e09cc104867b05ba08cc11a8227045a38cc7bf8f171de602342fd85bd037e1fcc412865508522b5452b8f6f0d923df43118af0988b29bc0588adf15bb19944d744bf86d6306c1b5835914de09e44d7866529ae032c7798e33042e12fa294c43b226513ee0ab852909f63cec2a0caef26aa2aea27dc32b09f514a627d854103823c5c72b842503a208cc11a822d1c663dfc779805326cd13ee9d58aef06d63cec5378259147d12fe0f58f1686634f2c57741579a2619ec198812502ae450ca028533229e22a425f84e108da05047dd8091007a440c0568df703a22b74104824b046609147bf8f3b1de6) (ReplayFast.packedGroup 6 0x3fe47bb887f245a50521c3cf7f1f5a0e1a1f3cdf7009a0fd420a8f65070e3dfc8fd8fc504123bcc8b58ff91eed0e1e7b285951bee01341fa8ff91eee06c40ddd43b02eb25fc9e085b882d73df479d816b1ede1a6c0938a590dba3fe40ab416b9efa055c6fb8f3b009a0fd420a8f650b2a049c7fc8f770d2a06c4a1d816b12fd055e6fb804d02ae3cec76081ab00560fd420c841f1ede3d942ce83b71dea0e140e88e9310721f04a3680731c66013c3198ef282af3df40938ec11e7607846fb81ab1455049e055804d82ae013409381bb02ea43147604175837607fc0938035015a0e1c7bb809701224c9478b817507ce1ac498f43e78b223dbc7198f7f088a1a1c214821b1f36227c44e888b0fda37441f3816d15010f9e2db85dd076239221c3c6c3297d05d60dd8127006a05d20ddd1c9024e06ec7b78035070e038c0568e930122025c5b98a53089e117452a90fb14b10e1e09381bb1ede3b0479d803503a207dc0518f17070e3ddc35081ad08c20ec41f38f6506f640ec2d48ef90ac214f47794561835a082c271453d82ca016c7d5917d0281138e2c885bb04e2221c44490190fae062c0008f8c87cf3cec1f3820b0a7a0b1c7794461835a1a846328f65076a52f48c3438783ee3c5c0e880351b4e36ac8ff8f65070e3dfc3558ca3078a0f542308fd8870f00d46d38dab0d1e083c1c383c507aa0f9c230c19f1de6517c8a884d287cf461c1d3c7d724890e1e01a83a5033e0e1a1d2d1870faa3fdc6e892e11c6506ee7608f3b006a152c0dd80e31e2e0e9c7bf86af0c7906ee2a583a51eee06b4225861303a207dc78b83a71efe1abc8d584811c660ec41e4820d011a3d948c389971dea1f54291929f1fee21cc0dd88430bfa10121d3c3a51eee16440d683a707620f2491f8f6511121f5c8c343a7841e0e947bb8689035a11e463284251eca3e6c9c29186874b1b045b74127a392049a167c429286105d60ff86c9297e02b2093c2cf1eee48c40ba8f6f1bee049c0ff8da71b560e941ed80410b523be487e86010c7d0e961dd8a36859f15940934175824e1b2498f4127a392049a0b8c02d0b1e51b48d6923e824f37dc79d8ec1035600ac6d38dab02e23dbc0ba8f770d420eec2c8919b1de6059416783db06f6010481d85a9057214dc1d283a3074e3eac80d85870c7e028c0dc8ff30dca049a167cf771e7637dc7b78ec100561a840d585910776466c7798ca315861b6c2278ac50cd24a6c5338f17058e14f20bacf3b1d82167c0ba82cf0b3e0f9c90a8f6f07ce167c6d38dab1efe1a3c2d191350a0e146c80e43e7876206ac015867b0d563dfc51581f71e2e083c7f58269000a48ca0bac59f1e763dbc7608ca3293a31343558f651efe05d4167c1d11fb63a4a0bac59d0356488ca138a510faa00140fb8ff707263c5a0b8cdf71e763b040d5802b0a9605c47bb8591059e0ec41f38d5d02ea074474980e3012a4a6c204800d007a39dca1e945b1f020cf469243e78b2206ac01587dd0fbe1efc437946d247e38cc8088f7e859f3b042c88df71e7606ac01584810d5e3dfc6298f65287648fc4438889111a40643eb87bf02e651b40e88e931c6618cc30b8ef282e33b0479d859f0d8205c40e8863a82e30f1c7b2859d0a961b0424083b1089606ac01586132446265c77a87d50fba148c94f90191fee1efc439946d108638cc202901107ce3dfc1c986171e2e3bcc11d929a809b055c0268461267e00d49928f171efa152c6d38dab1d82076c0b882cf1ede138c7bb869303463bcc8a881651dba458c02d86d31d12045c08d8fab269243fc16080a3287a301a271c54b1d820b3c7b78035264a3c5c0ed85970bf2369c8ff8f6500660fec27183b107aa0e1441b88970c52115c56891510e5e4332271d1ff1eca0fec01a93251e2e17e465192e10cf61adc71986291faa3dfa167c0351b4e36ac2b08f7703463bcc8a8916300b6046c04193490786063616784d282e33df401a93251e2e076c2cb854b0bc23dbc33b8f770d26138c1d88a2b1fb209dc13986d31dba3bcc2dd937904e238cc443888900ae4c9c9a191c520321f5c43e81250cca3a140b88f9d20de29140008a35123e23b40c644e39eee3dbc7be8035264a3c5c2fc8ca30da64b8476e84e31c65178601a93251e2e076c2cb85f90ac23ddc2f083b107923d947d881731efe183e3ef886f0b7117862b08f77006a4c9478b84810d7a3dfc2db92e1010638cc02d904f1de515863678b6e88c3013401a81571e761784230941f1eee069c779805b239e3e0403f92c5022e449c73b94e3123d00c61c280311ced12fe8a8808307860f44a0e44618a9611847b7870b1ede19dc7be44619e7600d47be93771e2e254c25f83b107a611847bb8e330d2a02342b044bf806a4ddc78b8f3b1efa120423c84251bba38cc25f8e831eee1b543f786610cd21ec430744bf8cf649f4a4686b503de016c7bf94a1097d178679d804d1b4e36ac76085e1035a067c7bb8ef300b6499ca2f82cd28d24b7a2f0cf7d1e763b0402681570bc21a0c7be8ec11e7607842f083b11ede1b8c7b291ff0e171b747ec46e387f63bd2341c3b103c20f241e98f651eee05cc34a94bc8bc33df42f08f6f0cee1b746514677a3fe3d941fd8a388bc3152c24084791efa00d479d8ec1084a178436a86610cd20fe433b8f651346021a33bce331eee)))) (q (q (ReplayFast.packedGroup 6 0x3dbc7b280331cad03767bf81571eee16dc760859100a200c402683f501ba3c5c20c841f1ede3d943438033076a0e14418883710da223492d85dd1c66090c91840dd81ba01420abc15700a200c436180ce82ef167401981a1009e0edca08923681bb00c4112929a819f0dac14140079fde3f940ad83750b3a3e6400381770922033c06e82a91ced055e02881ff00610146018804d1efa01440e8815703763c5c0ed930c837714e40e880951b4e36ac11388ba82fb1cdc647415780a207447f68df700a207447bf8f7d0bee00c402683f51b4e36ac760859703b63c5c0be8ef303420b3c7bb867d037610540ab8f6f296e38ca167cf7f0b7a06847be805103b63c5c015859703a217dc02683191c6608747ab923b0fc60f447b284151ede1a0416743d190663df42cb815b0bee0fd41ba8f9910d2124437a86df20fa3e0218cc167006201346d38dab04520c648b885730af615f40ab827d0d9e14e4a644157845202540ab417d9efa014476081db1e2e02542cb8df703a23dfc018804d07ea369c6d5822502fa3ddc9188157037737dc0dd8f6482fb01440e88f7d03b63c5c04a8031044a072c2be85730ad6059c7bf804d1b4e36ac691927f1c6620bc0cc810500ce37ec3678f6f10a63d940abc41d117501467bf8f7d0bee00c402683f500a23ddc2db867d1abe224444a8ff710da3fbc0ab83d11bee05f42308f172942374432a8e33084a015c11991c488c3304c0f485af0b623e047b287cd008639da0bec0391b4e36ac0be805b1e2e37447198c2f045e4c9c0419253020213c47e643d182ae3dfc02683f51abe22547f7897f1eca00c40fc8fac82af3dfc02683f51abe22547f288911fee40640188ec11aba37dc0ab8f171ba238cc1218ef30346514a121c22f00ae47149df92e082af01341fa8d5f112a3f947608d5d1bee222c44890190cfa059c0ab8ef3034609c4742923b02e60ec40178e331eca025473b805706f6418c88341579d8235746fb8031044a3f0c093c1eb22cd014602891b3006101467be8f7f006201340288df71d82165c1fa8da71b56049c78b81571c6637443f987b528ba51847b7818b87a65234043872f2909055e2cb805725c252341d883cf1ede3d94a308033106a0e12093cec10b2e17dc1fa8da71b5607ac04a85391176082411482251c663bcc2de81271ede1a04a30842925ea2242093c3d324e6015616c808680a33b042cb8f7f006201340288f1700aa3bcca50804f034216f4607818a80ab00ac2cb83f51a4638cc6e887ef0fe63f947f787b502ee51846db8f6f082a3d947cc86fb0e6e3e02028c03103d6014477981a114550146028803180aa47240184001910e222480c8833031600041c24055824e01547b780311e76013476081571eee1a8412181d11d263f1490e841f25363bcc7198f6504120ed487942439d823cec0ab8f77035a01547b78031009a0fd412141579d8200c4093815703a247b20abc04d02ae00c40938f3b07a23bcc0cf83f5083e3d9477a83b120b90f462e1824724a9049e0188157009a049c0e889791b4e36ac74983a58842104417c8e02824f00c48e480551ede00c479d804d07ea3b040938f77035a090e20f90f51ec9049e76080551ede3cec7bf868f024e38cc1218e651de5090ea608156824f3cec7bf803102ae01341fa81271de6067c20f82431eca3c5c77a83b10749090e0fb8a2a824f0154744803102ae01346d38dab24ce17240b2859f006a02449708105078a0f546fd84d30c5a1c742f34055870e00c602a8157211a3df401881270dba3cec7bb8695048500c6093805502ae01347be8f770b163cec34a83f5082a00c41e881d112a63f1490e8ef31c660f9e0d38bc287a3162c79d869507ea0f4477981a70b76158478b81ef14550f4601c8da71b56016c937808300fe04041e183d1031900c67b28f7d1eee3cec01c8f7f00623bcc15a81a70b6e162c34a82491abd00c601c8f7d00b6020c03f83b100620ad60e88fe88063162c6af88951fde045c018412780aa507c0ab40559d823cec0938f77035a01547be8f6f0d3607842cb804d07ea118477985bb056a0f9c7bf8e330a7a3c5c2b0c5f9041645d4a2a453d81564872230cec11e76049c02a86dd1efa3dbc34d815703c2016c230853d040e296229ec5cd0c163f1411e8edf033a0d0433844619e763ddc0d68f6f0d3607842cb804d07ea3dfca3085b70493405444a41279efa3cec02a8f6f0d36013476081e10b2e0fd41248ef3033e0ad47bf83e71c66049c78b85f9041618a444888951fee3f9493280031d09049e093921c87cf1a6c108901704d2409c90c42b5833e07842cb94610426224444a90191fca48dc0008e8484933df479d80551ede1a6c76081e10b2e055c02683f50b92495415a8249047a38cc78b85f91fae3a0a15acf7d1e7601547b7869b1d82078436c8243809a02ac52c40559efa3cec76081e10b2e055c02683f5082a3d9401980551eee1a540d68e850fbe1ed4437945880ab3b040198f7d1e7607842cb85d302d63bcc0cf8e851dea26443ea87df09ae40643da94631efe01541038a2a80ab112c0358da51b5202541218e330422014ca018055030e16fc1de883b10c60ad48ef8f5882d7016ca46415782d647240ab4387883201320b5cf7d02ae37dc79d816b03a2254c1f38f6f070e47ec7e282091de6) (ReplayFast.packedGroup 6 0x1b7c37a849120fa3ce22dfc007009a105c01885be8b8308e417c92868b7f0fd474e8f351e6e17dc33f846103a235ec6be85c0859f07446bd8d7d1a36025416744618b2e487c54b4031800e0f3c0268417082a0fd401887b9013216fc2308ebb1d6a38342fb8595042a174c73f85bd0c2e09b63f187e9203221f441287fd0c4a194c3c5826c8ba7105c0038d470ba61ee2230c0070f72078415482150bc23bb423086168bc3105c00387b903c236842e9cd510b83346c04a8239117516fe3dc8d511a3602542df8d47059d16fe3dc8d511a3602540f08da1059f08fc45d41bb8d7248941248131208500c6003804d07ea10542058417037607441e78030837707441e78d1b012a0b3c6a48d471d763ad42fb85950c5222443da90191006185c3428e7f03763832167c1d1079e346c04a802b278a1f543ef87d720321ed43ff86170d0a0b3c03b8da11b463bb40ddc24904760be40a48e4680ef165ca31404d800e346c02681bb0f7201dc7c885bf1e623a7479a8f371e660eec01585970b7222343df919b00e6037402591611c4116fe7c880990b7e3aec75c8eb70bee162c2db83bb247e221c80c886d0c2e03748b08e0d042a10a432a45bf805607847b48f710776164491f919b111a03743df946d22c20aa203bc7b90daa346c03b8e9d1e6e3cd42cb8f3300d6038c01e80411cba3cbc1dc85b911124d1ca738565a29e447a03bc7b90daa346c04a83cf013201dc75d8eb90b161594706821502e23ad4020836329ca09b4400931b111615ac2dc83b1072d159675d8eb90b16038c0208eb5077248fc44390190c2e458406e40778f72346c0f080771ee105c61dc817080ef16440f080e3007a01047398f61077248fc444888d268e1efc03b43d1877616446ae91bf247d092611d93588377001c02681d103763a7479a8f371e661c042cb8c4f152e1d643ef8f3910de16e41d883b9286a3cba018cf7900623af20ddc007009a1b541e8408f8b8206541998bda809b001c68d8095011e1b6402682490f7235440dd8f311e6a35ec79b86810bee52dc710823f117614cc2a68c168a7b0ec41db949d1ec109260e8853d1e623a7479a8f370d02092229ec04f079e05747bc8f6b1d7a00ac54b87dd106e1efc97480731ec60ec4a4e415d8c2e084c0ae443b87f63cba0ddc007079e023c0dd4387879e06ee36c8a40811f001c68d8095009a023c74e8d7d1e6a35ec79b802b0b2e17dc33f843b070e388410e8f57288210940508565055a06ea1c3cd7b1afa0f1c7978d1b012a01ac11f80e3250e22ec01e92ed068e14dc2998e5d065a043c67085f11a6630a4585408f809a0f1c0038387079e023c29e40999ef2078475e408f879e0f1c1c38a411a36038c01e8009012a19ec04784250be202622b2ce5d026604ec17c8e5e8ac3059c1f0940c8a7b060c29e8e2d139e3de4230923a8a7b1ee40f08ebd0c2e084c230d0190ffa0d8c136408f8f72346c2308f79011e17d411f81ca88c3078475e85f7011d026623c809920ed10ee1e381d1070e3a7479a8f3700564f142cb867f0fbe1ed439b8050870f074421d869903a20e1c21dcf791d76185c015839b27890e1e0e883871d6a3af42ca85f70b7a185c10987e30fd2406443e88250ffa0fae31386530f16099a1c3c1d100610136003804d0f720e1c06ec0dd1cfd013602681d1000e0f4474e8f351e6e19fc12443d194820f3e34c868d1ef1064682d8ce0809b001c68d804d0f720f3c74e8ebb1d7a39fc8b08e0d042a08e42e4927f03324a1c4178baf002a188c0c843cf800e01343dc8d1b063203721c3c0071a360c6611c9280855338840f08e2c81bb3b6c0f08eec809b19ec00381d1009a037415442cf9c4e38847178e2d0b3a518a154cedb1cfe3bb47778e15152e380434240dd800e346c11c80dc84df1d6439b8ebe8493313c3ac81bb8e6e3ce206ec0071a3649fc04a93fd000e0b545228a350f16290a028cf351e6e3ce42fb87590c4d01360e88d1b252e3b6c73f8eed00632a5c3eb87ff06c609ba003c0072392014401880070d6201346d38dab1d8203740dd8df71dba3bcc0d18f770b3e529c82e823187aa1cbc269822b806a45420ddcec10bfe1ac403581a124622b7477985c31a463ea48aa40dd800e0144018804d01ba37dc1158f171dba3bcc76081ff046238cc8f68f770b7606eca0787ce846307fc358823704f903767608007009a08c477980dd1ede013c01583f5083e3d942ce83b7242d08ae0038051006208ac94d423180a2001c018804d0462173433983eb01ba48840cc40dd870e001e0288031009a3df40038f7701ba4014760424383f23fa206ec1571e2e17e41fa81db01ba37dc76e8ef303463b7477985bb02ae3c5c0ed85f90b16413c719823700ae471421d8f6f0d26092431440dd8b160fd46ae87dd0fbe20dc3da897f0c523d9434984151edd001e0288031009a037477985c30d6e3df41fa91b31d82055c78b85f903b60b3c0d08df7048638cc029808d063a1fbc1548033000d062ea2e818a859f46cc76081571e2e076c2e186b7048638cca5487d5152e05cc6fb82a99eca0f3ca1042438d6e08dc73a41578456182c09340dd80a200c435b804d046202ac13e405180a247240288f7f009a3b040ab8f7701ba3bcc20c841f03763dbc7b288370d0e0ed44468270837716441fa8419083e)) (q (ReplayFast.packedGroup 6 0x14468d8e9d0062068476d81af06323cca028c031000e0f3c0288d510312026406e91f5033e3ae475d8d4703161b641378af48133001c02881890132064668d805b006a02540b3807f01064efc24f80e1a0c644aa04cc06b03a2064468d4051800e1ee40558007079e00c40c480e11d76014473f91f51d7247fc75a826d070e0262136d1ff1d6a3aec02b948d01331b6404c8eb680a3001c0c480e11d7a3aec2fb8d471a920f3c68d82711d7216dc1548eb700a2383410a84290caa21b43fe836304d5014604a823b293609247e1805081c3001c1e780311a3606b40cf80e1059e3bac77691ff1dce09b41c3d48d07a60174043914f022e11e49838448859f001c68d8031079e03840d6803500b609c436a8f731c56177c6cf82a91ece10a40418fb915c10aa602d8035097d09c60038d1b0b9208e492a40e1833e06b497080e11dd63bb48ff83d31dce09b636c80991dd106ee0dd8dc303623ae20ddc1ad035637ba0c4c031009a001c68d81891b8606c418c8eb88313001c018804d1a3606b40d583191bdd038604a823b0492526c03081990ae6014619f81ce809b3c0c0d5819f1b9d00c60038031009a3cd479b8ddf0cfe01440e8808f01c21b6479881891c424f242148bea831307440478d7b1afa06ec68d40e183a2023c01a8f351e6e3a742cb8d7b1afa346c04a84150816105c2f38f2f006617842e080e0811f00d40718d1a80a3013400380311bbe1ee40c486d91e6202ac79a8f370cfe3a740288f3323fe3cbc1fd8be480a33cd479b867f0b2e16dc0478f2f00a222247ee85b91e720ec4a1a40519e6a3cdc33f85970fae21f47428051005e3ebc72e4189800e00c40268ddf006a3cd479b867f0bee3a7413681891c4209c436a8f330552016c76d821d2862138c21283b108f50aa62cb8c8b0bfa3cbc1d8860f02e509c61e3816b1e5e0fac76d426d8b2e0fd420a8629158e3cba0c4c031009a377c02b80351e6a3cdc74e859719163cbc0b987df10de062431283b107a616e47994189809a00c40c48dde837702540dd404d800e01341c3409987f62b5a047c3b50dc50136003804d0b7e001c026841507ea0f3c0188d1b012a023c0e88d510132351c75d8eb50b2a179c13882391c1a08242fb8e7f0b7a09b491d42719a3602546a881d11a8e06ee11f85e6813335440e88417081610541e78d1b012a07846d08df11ec200d4019859d0bce026411c80e1855235440e8809501ba3d5c17c940d039a30842b5857b02663f2c9558e3e8133346c04a8d5103a207846d084151ec2105c20583f5037603741678f7101320ec497040998b3a00cc1c293c104e1023e0038389009901de1099236809b001c1e7803100ee3af404c8df3006a0134717808f0daa3dcc1d38eef01c216ec3f187d707f90e9e02d8c8b1ec605cc3ef886f1fea17f2047c3c702d63d8c777817304220e9a026c007006201dc6f98d1b006a026475e8f79079e0134777808f0c4a0ec41e983c91ee63d8c3168270811f00c403b81891be50136026808e80ef001c0188d1b00ee06463dc80e3006a370c0f08df080ef001c1e7803100ee3aec6e185f703223834290821502d60f4c73f9431084a11e48a78086832301dc75d80311b86351c6a48007079e346c0c8808f08c239fa0c8c03100ee06246e1407783a2001c1e78d1b00ee0644290c6d514810ff60b983fd0a420f2489891ef0901148671390171dcd0ff66e78def243636d2133c5b70b7a3baa0c8c3c7063206441338e2d1ec20fae91d839b02e5099e10985bd078e165c1f58173202e389a0c8cee71c2a05cc10a87d70ffe0d8c1334077800e0f3c0188d1b02ce148403b8da31be206441fe8eed08c3084c11f8057012a364c06484370ba615642998c3c87fb015c6d181d11a36025411d824902d603247b884370b22174c299813b090239cc1d883c9005e48fc8df93c4832300c46f8818980ae523436a4077800e346c0188461047e346c1e7808f0b2e029c0e880770a6604ec24083b107fa06447758189247e18b68df817287fb165c1e383d31cda373c9e285bd04260faa03bcd1b079e023c0538077031206461098bb483133b9c6e783c91346440a03bc5970bee346c0b3852103a202540b987d50fbe1f5c80c886d0f6a1ffc03b862707fa1d640c48d5b1b9e364c09281911c8d189602b85fd98fa0202047c09504760924030808e8ba7049417c8e468a434ea468f4191868e0cb40c84461800e0f3c0188d1b0daa0134230823f0ba50fae2fb87d50fbe1f5c43687b50ffe0faa230c3c70b2e17dc0e88521027639b423093c48ba70f1c05381d11a3602540b385fd02e6174c3ef87b500ed17f66f58ee71b260f4c02b8213220623cc83191b08ba7165c2fb81d102e60ff4230c7d50fbe1f5c80c886d0f6a1ffc313875908c206262de82130312099c833865288c3373c167c3d325c1013694b86d48063001c02680310db20b3c1fa8e9d1e6a3cdc79886810bee11840e88d7b1afa346c04a85d30bc2179e29c88ba8bc308fc68d45d39e6a3cdc798868102e916fe04c838981561ee2167c031070e001a0bac2a9279249c2018c04d07ea10540188e9d1e6a3cdc7978597059e3ccc1dc8174859f00c4003804d082e3cdc1fa8e9d1e6a17dc33f8461059e388420a8f2f06ea165c015815b0b7e3b6c2de923b1eae1f8c41988690712) (q (ReplayFast.packedGroup 6 0x22243eb8f8d02e635740178f2f1bbe39741e486f2887717ac35a85f11e620e5c21d470b8342377a37fcedb0deb06a46ef46ed80a631aa352cd1b05ea11da335c16302ce346a23bcd1b0c16341206ec0dd033e069c75c40dd9cfe06b4775400b8062001c06e800b0a72436405580a9014a1ee435284770b7e097c4e54477868a19ac0e684768d4b02ac05491fb08ef3fa468d400b88ee4cbc00544fb948213ec55e46099dd20fec773400b800e00c406e847700161a94336847d0672182434c46a59a361bb4352860905a11a9601f871528664a0a168c2d906761a92005c0070062037423b82410c161c54376832f1a0a24ec0e782d100160b6498a946702fe40948198741223e15a425d8fb28ddb150469586990f32096451a46a595de28940a88a0684173c3c1058ee88d332bbc9a58abc8bc33d4475b82a11cdd16965608787157d11de06e80070b4a11dc82d85be8b4b001c01880dd248217842d246098d321a8c7b445a58b4a177e9fc8fd28b4b19d468d8fdf0b8611dc2df8533229e412c9b4808703761a9223bc6990d3e3dc206ec031000e037423b8667015602a43dc91fb1fd236ca23bc5d30a7202ac05487b90bc211868fd8db303023eb42b4856b1f4619e21c4ca7514e61e245374189a62a35aa023c4ef0dfe011c0c442c5941628243c48a04831313bca1c80390dfd05862308383245d0376018800701ba199c32c816120960cbc68282c5248247e20b0c03101ba001c0b086dd248217ac32c86671a3648040b380950ea21cdc23b416183120584162d0231ad5062635a8665093e196433385470cf6346c9008167012a47ec0508347068204ac05380cb23be05842ef82db02764b949cc41618d6a28f48fc40dd8062001c37a80dd007e05840bf86dc82c3001c01886f501ba4f4c01f835d0cf61ad40b082d508d613bc37f81910cf2082481187410986132426694251fd20aa40e882d9204a4c9c03f832b12b643548508189123e09ac1c487fd24363fdc1624191807e1c2a0b0d04b02c219a423c4161a0961ad41fc80dd0d0600fc16c93152512021c10685592456064453940dda096346c0b08f0101ba08f416c80870b4903760b086dd0bd6456468d860b012a059c900832d01ba421c1f087370dd9169602689ca82c3346c1208d1b0ec211ac0b080950c1213bc1d886b50c1619ec90091fb0cf216940e885690aea42c438384910a6e45042ef8faf1a92495c4cb8d968ec31ad468d860b209611e43349201065a0b6404381bb24551d266d08d9907f6365238ec6790e1715ac81947018a921fe237aca3d0de91bfe98a90b08deb18ec00346e3a1da3eea307c9c313c2277c3c5860e8d0707bc8fd46778dd60a4a339c33f1ac51986996902c8c770d8c319d49f157d177e94482f90bbe351c6d08d9d1a5a35642cb8bc28c1f270c4dd45e18482346a2d2d0a5065a24ea23bc665093e197c32c90970dd90ff60658347127508361068e1d04163852162cf711d063c42106c20d2245058630585cd276503762c09157216900c62f08007006203741fe905b1e6a3cdc23b85a51e660b548128f2f06ea183c894832f0a1214743a6829302822efc79280431e72058437081d10eb20b12307c67f0b7d171e01c92948b4b3cdc33f85a50e6e1cfc99d8f391fe2409472e8759299e343223bcf370cfe338489485090e9a183c23b8bbf19c21c5479c87410eb213cc6888b5f02aa339a23bc51902c61694687874f1ffa171c79784770902110223bc4771e6233b41fd8cfe8c4b2f6c5fa879717f5183e4df89e50f2e276a1fec60f00610f3e1fe83ce8c1f490436a45fd8b7a536206ec0dd0bc300c42e9c03f0b8302ac7f4405f818e017c81745bf95ee2bd43c48aee8b732af457b878b15e916561c18f608a4303e485144e3a4be315a25fd0d500fd02665fd809917e9092604d824888c3332c66343fd9a061e5c3c88d06879f334c66a8789199d0e9e272853723c10e267788ee70926393a06ec38901ba00c400386d5079e00fc9bb83a705b201fc993926900a229c21f5d14f21ba021a1d3c3a7229e338438a84f3239e1d021d3c07f264e49a4028942f17690e2606e941f006109b6041808709e652120c8c19102ea06c47ba419182ea1d640d88f7081bb09b4018800701ba06441c38def034e373a1c3c1b1034a3baa02fc05f018d0b3e25d874084e33fdca29426d806200fc9bb8007079e120c028931503221b541368abd14e22bd419c8af70f1209be8258aee84db2bd49a5878b15de308c57b4191a48200c20c4ce2d1c4e38247188e250eb21bfa0bacdf10eb237d20adcc41187d03761e792410a4102663c48bfc811f172439f888e80a34664107820d1c5d00c60038d1b0062014474e8099011e037476d91f51e66056c79886d91e6a3cdc33f8d7b1afa025405585e70f7208fc0ba415b9af635f40c540dd8132023c0c88006811f014406e8f310db2001c04c808f03a200d479a8f370cfe17dc74e859702b635ec6be803103123b6c8fa85bd1e6647fca2e91511e5e17141ba803307f61d843148891112a159c7f78f99070a1bd41d8905f1e7106260038099006a346c04a80dd1d1201446bd8d7d02ce016c03f8083004a3eac278906325ca03ec160934881bb0264028803101ba3b6c8fa8f33291a015c1c340dd80a202646bd8d7d055102660288ddf000e) (ReplayFast.packedGroup 6 0x6462c881af252235720bac0a7006209dc0e882d1000e011c369867b032210ec0b78bad02b61db4894871502ea099c27783c304563162133c479010601746bb417582de36f42e085f704ce162c329889f113a222c43e87ed0bb20e9c1d8817521d2143c1dc84619bb637446da443b8146029c13b83991a2e176c4d7846108f210ec16383508bb7176c16b85dfa24a0d622edc1651a2e1b8c6b144cf858a01b4235cccb159110ee27781650a9243b416385cf032e06541ee85690e2e19821e2cbf717fe1e445ee43959bb637cc10d8db48323028c053827703a2011c369867b083606443b6854716d21c541e28d3308760e5423584ef01110e5623c84250872159c1ca84771b7a170428785f704ce162c328889f111617641dc8ddb0432373a23bca3f14861e5c51a443b91e62eb46de85c10bee099c2c58653113e2274445887d0bb20e9c31483b108f210ec21c850f0ace310c1c187971871064602386d30836028c053827703a219ec23b8d3303220ec423584ef238a032c031854907ba272c6de8267099e0d4c2e0858b0bb2222443e83a702ea3ebc991853726f5170675c8def03423baa0bac75902ea3afc0d78f74899f13bc16b87192702134a0c8cd330c1e0f3c23c8545087210ec4e5850f099e0d6405f82db09e6373408e90630322332c4e344cf879e1c642b384cf0b6306442944567891234f2287cf5f1bd606a477344cf899e18cc3c58af2899f1e5c319415b82b649645394477858e4982230c16516d2151c23093570e4204146bb84bb110911862e781970e3e53d221dd11908f20e5459485710a6e358c989812501d2050220dd2e108d6512a1e2d261069a26621d3c5f70c4e106c2cb8eb885a30b4401842318892202c23c419182c20e0c6234047808e3de475d819106d63c4c2fd86cf1ed2368c6d0867b074e08241398d83045a3bb41198e2d085251046f8803501060f1411843a784f21b3c7b48da31b42074405383a71dda08645d685f1034211846f843a79a46172492a8e2d1be2012c10ec42926cd06460238ebb0d9e3da47bc867b012a07ac9928d83006a01046f88f61076e064413a882f024e4a1c77685f5074e0684a5b8e2c832337c475d821d044a3bb40d085f1146d011e36782d1008e09dc13a87b903220fe20ccc54d14dd06466c187b90be252741fe83fb0bca06640af819120ae05bc5344191866615345f1404785a2011c0c891290d9e06242f8949c832309e41688047014e028c89486cf079e17942f8949d0e9210ec304819107f63ad47b18d971e1a08645d681a11bd6118604380830e5e1cfca4241919b361cbc39f873703222c7c043443b9d120594617927f03321c64082801500ce0fc421d83fb1ec63c34713821b1d6110ee6cd906085a30dac16843a7865a0312168c227043b07ac13c40478be2011a0b7c21d1dde3b5c10d8e14808f1b3ca4e8047002e05940078167286e09dc13980831226182439b82d0808f1b3c74492d9293a1b3c744804703121cdc0b7421d843a2ef410c8e2e831309cc13a87b9079e0fe41fd83fc82df1b3c74480470bca17ac1f0949d03120e9c13b87b902de0fe41fe83fb14d2087410c81db1d79087678a821d1c390ff675a81db1e190fe678781db1d6d0e9e1e782d1010e4b84892835685a306441fd8eb51ec63c346f581a104322eb20c8cf6b1e1e37b475b8f6d043206843ac8bb683131b3c74480470bca062413b87b91b0606640af4189a93a143c28a8e8904f20f3c05380a30c1249fc0cc8719020a019c830416f9b06146428491c50122031422084cf280d057e73f80a183b63b5a023c60d0fca1d4c2f593d88063416c005c04701420ce4018800700160ff479a8f330d2216fa050c1890063011c00380310016028479a866b0cd219741fe86dd20463ce401f8f330b16127c33d8d7b1afa06441d884ef08e21d049bb84cd0e261c648438eff0b62057c2fc8f2f07ba0dd41548edb0b76176444388890ace20cc370816f1e4a3e3c72e41918ba611e2023c00700163cd40238191074e0ff4799869105a10e9e02380070062002c2ef80a08323011c0c4c0070062002c0508ce10e2a0ff479a803f238613bc2e9818909024e2a0c4cffd09023cbc21d8f30808f001c018800b01420ff40c483a707fa002c0038031014200fc2e086dd07f2011c23581910cf10fe63418f351e66162c36e867b07f20b5416c9263010e3b6c37a8476874f0ff4003803100160e9c0508189807e06242e991f8874f028401f86dd1e6a0e9c29c80ab08c21ee21d3c03f074e011c235871c874f0f3c81283a71e5e05848118c471e720e0c3ac8529999633da23bce211db6226437643fd801600c400392410143346c1208e9d1a363cd423b80a107fa0cbc1a085291e661a4434c4529a3f602ac0e885c324c63b6c2ed86971e62120429483c707620f4c7108f2f1bbe014c0d094268bb7189461e8185153510ee55e83fb193d0ff60508d1b1e6a3f7c2e185cd1e663b6c34891f50131028668d91fb0156029c23b8f3501420cb41fe8f3305aa0b649318edb23ea48aa1fec32f08760b549318edb17ce2f8c3c48ada8143346c8fd80ab08ee3a746bd8d7d0bb619941a383fd01421a9417c8e211e4a04ec8fb8e5d05424b5a2edc67b1a3647ec05580a703a23cd474e8597079e10ec79986dd25123b6c8fa85bb0bb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac93b8a968a2701646e3420d841a226202ac5f100a9114e51f8a371396114c3328a3a8a1f1cbc39f9151218609b220dcb49034e06946f7417d809a1c2c74e4099883602620bbc17702f90fb61f686248a1b089c13c43df89de0f7c82c929c88c3160c2bf898b13061e5c4c3442388fe4c44240441ba9563e845fc43fda652326464b43ed87da1e543cc8bf687db2f643c98bdc84870cbc19a889a81a71b9c7e5814080633234642400b81a602ac0058031019d034e069803f0486002a11bc0f11c7d034e11b80d287b30b648b140d381a600c400583cf845a0a021d3cbb30f262eda069c0d3046f0dac00542259fb228fa069c0310016034c14041a98e02208a0bbc1770f2a1e644ee417793721e4c4e040d381a600c4005848108fa0e8c0bb80068313045439490cc82ef33843369129046635da069c0070062034c34c81771ed21a447b341778d2e1a747b840d38016089c06982350062001c6708e8902ee17bc2f4935f02fb278c4ec8797137905de0bb8f6b0cfe3da20bbc68b0d2e3de2069c031000e05dc0e880d319c205f43368e711ed23d9ca3c86910c4905f6018800702fa002a069c17703a200c4003800b293a33849bf817d046e40ac336856d0b4239c47b68eb71dd23da47878f5d1c5200cc73482ad054639bc0698f5082fb1db410491290a3208cc2228e711dd23dac7b48f0f1c5219fc2de85fb07b237420bbc0310506002a023c0610f7500c6005836b006202ac0058047046a09e20afc0632389011e018804708e217c436940718a92358a023c0310156002c13c822d00e200c405580a9008e020c97091251fd200c429c82d709e6005408b81410a2e1444095948505221ca471f9442808f00c4055800b04f2011c3698415000e1ee4054867b1fd2002c1138233031101c601880ab001609e41168031010e02ac02380a900e23fa40c74071806202ac0058279000e0ee41e240478062002c36780ab015214e413c81a9008e05942e482250bd6339403884230a1a0b5c0474047806206a40be80a9008e01c6a3887372589011e01880ab001609e41d386cf236608cc08680ab001609e410480070f720fd4113815f07f2011c20d807102ed06a601880ab001609e40be83a7000e06a41dcc34f1ac505f601880a90106021c00b80ff00ba05f4018800b0d9e3f9c29c84230a2614341f685eb09e644420edcebd03b63c521d3c00b2366001c01880ab0f72089c2e04189808e05bc0c442d1a6c227ca145cdd11c1908ae2308df2837b01848e241898332057c0c4850f077237c20c4d1db0b62370a0bbcf791d7605dc6f8404787fa3d82018c28b000e00c4023818904ea09dc6c1924704ee1ee435e815707f21adc0de8d83031e00d416c807e8313001c0188189008d085e71581a31c1906f62a68a3e8333157c7b84189a51206240cc84770d6e063c38a8d6b0e8213cc04341998d7a062475086650cce1adc33d81bd289611dc2a381570e2a08ac75b8217033108ae13c80a3006a0e9c168912509e6521404183b1079e52941159448879f29bc2a68f671dd243cc71443a79ab2068c6ce42d180fe358c00b86e2837b1adc0c7847683134a241e281570d6e1af433d818902b6063c01a827903a20b440de9343264e2bb416b842f074e0f3c75b8e7f030a15346548c96879f068c77882ad1c9d0e9e7228f74837b529410b859103463b5c7768e151de202343ac8f9d112222547fb88b1037a493416e8ee5057e0d4a168c3c5031e00d41689343264e162c09283a6878b0f145ef87970f162fe2168c15b079e529410b82d1139608ae0d187390e5208ac6ad8eed1ab2182426983c12869062635b823704e6360c0c482d1006a01fc91380ad224a045c00d9443185638fa168c18f1395062611b815704e61ee420d943704120f3c35b86bd0cf60b448ab870326460622168c209079e19ec2d687050313062416885950a5117066e18df10b63076c6ed458ba5c22654a2542179d1a39fc10b8e0c87f30fe47b444cf9ee63c4410d8e2a874f41bc99142d1988e48ba023c0470517401401841bf89e60b6a0d4c4cf1395063e0d48b4682eb112423c4161832a065c0099292811726bc6774047800e00c402386d30cf60b440ba820904e61ee46c181610eda0d2c1a28233083608b47db815f074e014c01a8c8b015a020c00d808b076214a41fe855f0b160dd42dd90f31d7a3a342fb8653113e22743d888810fda063c36f81bf05160a6475543a78836057c02981a9074e3dc46798eba82bf057c7764161808e09cc6c187b904ea082433d83cf0466106c1168161006a02b4041807f01160ec416b912506aa0b74294815f0c46186431083c50abe16ec2ec81a3110e3a347fb81be8abf3ae40ed8f108a533dc475d90f31dd905861e7852902c214dc27291cd1e3e358c1a482da82c344c40b045298762143c0af8623078a06a62e081a30352370a287cf791ee23aec7898df11dda16449d1417580620dac0ba443b85b248aa20dc2671c5905d6018817504f10e9e0b7826702be0e9c029855f0b1617f47b943a782de099c0af805318d63dcc6f794db1e2105861e783a71ee237c47b083b902c2332c294878b19f10e9e1fe86230b61099e70681db1c3905d616880070062011c369867b03a209dc0ba8f791ee23aec78985b7032237c420d8e2d0876086c77681a31759) (ReplayFast.packedGroup 6 0xdc047926304160b5c16a818d043b0d346b1420b811e00dc93182d50405063600586af0d5617fc04783df08d618ec6ef94dd1e65023e01b822d011d03ee166818c811f023c01b800b01f6016c1188d1704d60e1c21d821d078a0e9c868805b05ae13cc0cd856921624ffc10543a79b3e35f40d68d48870f00dc07d826b043a3382135c23100b6151c5b4834b04164342118c05b24de0b5c868421d806e0f6407dc08f006e059400583a704d61b6c1c391c9083206ec1e2854706964fa438a821d0b9e14643008d770ad208c431f847920760104051906519e203ec16d43878672023c00591c9070d0e9e0478037001617341358667074e0f141ead1c903750e9e01b800b05aa066c0049035070f06ec4e5426b8016023c8e481bb0fb1087668b93e926be14642d4804d0461023e10e8037011e016c0b7c0350835023e10e85f1006e059400586ab1a2e193404786c10d860f14235863302de1ee412e9275083e52720b7c00b043a1b0c360803702ca1aac68b864d011e17c431a82c708d649ac004914d0c7649d2047c35d001608743558d170d821b0c33d80370b9208240b2864d05aa49ac9338009002601244e591c902de34840569249091a023a115c5a315dd087600580370b92167c0b2822b048e345c10e422b801600dc2e4859f02ca0b54935801904564d7c042422ba4d600642e4859f0be613bc0b285ff133648e48439464843b4d7c67041f7883212020b7c1d103ee087413587fd1fee08ac0d5816e857305942e4859f1a1e17ca145c5730c7d083675e8e0d04363a32105c05b09e6520a0f8c60503e216aca09416f9d7a0a2c74640dd966a2ccc3c48b2e80ab4a6c028404d89761334905403780aa00dc02686650cce082ca25800b0d5e1aac8e2806305720f6c06586b1074e037494d833b175a114c0b7420b806e002c02686ab0d620e9c06e80550cce4a6c1068a2c809b0134101c6990bb64d2c2f7416f84163cc2026c36b00aa151c01b800b02de080c1d3841f05b201348688035046e005c4cd850e809b01343ec420382de00dc00594cd0eb60f5c06e8a4082df0154005841924f2002a06ac0d5052102160b785be80ab002c20485ab010a002c01b805507aa080c22183870131102610183d500aa00dc00584090887092c3e3420380aa080c04c43d787ae1a8c34e8f3287af3cc434f8f668407002c22185ab07ae0f54101444387ae0f5402a840981ba02621ebc055001600dc2ff859f0b8641743378fa90c6d0f5600583d7081201541ea8099031e0b64a3381ff006a02b420f8419046d102602a8ce087af015400580370bfe167c3e385c320ba19bc9ea8636840703741c38085807240ca02ac00b00aa080c01b800b0d561ac406e89ca80ab002c2048979001600dc2ff86b10d561abc02a840901ba021420f82d9046f021c86884ef00ba0f5a042c63f0b4e16a42b6803511860b6416a8443010a00547658295046d110e5e28bc70f122f02204c03700161aac35883871395015600591c900a90e960a68d62842f04948ca412786fa0dfc2214055806e002c35586b101ba0f1201bc0370016015438a8ee11c0500de0058055006e049c8244037874a085c02a800b03da049c1d2860509c64d048248639119e0b6404c818f28ce00dc20485392281138e6708127801601548fe8126897f004c8b74127874a049c10bc0dd042d049e02a800b03da18142868275024d0e9602a800b23fa0e9223bc78719110e9600583a520ea01521d2cce1001601541e281f700161b0c92b86050b3e18fc2f285630749118604a9098842f01540059075078905be10b878d02dd10ee01c85ab02c6060491394932385106e2f88082870f106c1c38eda87ab07ec7ff438788360e1a1d3d1c900150e1e1c38dce859f11043c083a922b5015600591c900a908665328a6f0f2e29ca10bcaf90f2605ba0bec55f09c505de16785d082b71e2c578405582b601544e5833b0875033e1d38bb480ab0154026803501ba495c0be850f1ab2067c6a34037806e12fa02ac055001607fc067416f95e62bbc3c38af081c30294070405582de0374026805502b505be1b5815b82b60fb40b7815b043202440059257009a03742cf8035042e523474492e1264e0f540bb8ce12752009407d85c526bd0866106824d1875085e02b9269041a30ea0bec0dd009a495c6bd850e82b705bc0be815b175a085c51a85d929a5056e005816f01ba1b04744859f02fa056c10b82570c66242432642179db63bfc10c8f3682b7056c2f284610c9905f623b816f00160374360817d1e624be477440dd81ba3b6c8fa8f3282fb05bc026824d25c2112c834404d82fa013476d416f801605bc0ff827882df08cc0b785b118762eb400586c90d861704a3c85e90852085c70a45e980161b0c364947902b615346249319088916c62d885e88bdf1e5457845e9801607fc14145db95761e4c55f45b182de002c36185b11c2a38747178e0d1c5616f42fd85910346176c3b683c48bb719ec5f745b18b6211da2ecc797148516c600586c30d92063c01a94790b8210a4139854d124216c456f45c19dde3dcc0d18ebc8b630fc48b2801b0159087679b8eff1c420874798405180a242020ddc1bb1d3a377c0d78f328b430f4c01c92fa8b2b37b46da8ddb1bde08ac6f98c2524b5162e2ac8a108abf29bc3c68a748a53)) (q (ReplayFast.packedGroup 6 0x217c8848a0a8863247c37d843121923592218c6fb221242745a6441b8a6635d42258303019e0ec4960835f0c3a2b6c296841b1aca232442390b915c9106e377813906350f7e1ef835d03f652cc16b948707ae06443c2830308360c8c1aa441b923e1bec204ca5d04c22a0a200d109123d0f7e3ce819107b7282c1ecc14f145105ee0bd8db90542379a1ebc1910f461e7457b43d5868e2bda1dec33f03e107b629984651ae906460c8832303f61e8c3c2830303da0cfc1058a8714920b7e13087db14ed082e2998d7508960cfc275878504160b7c52594570686291a16fc33f0e8a098430e87db05be2a541d3864720824a3454888a5077a229a16fc33f14062a4c72988bf20e60d0ca1f420b867e2a6c3ed8a5904a60d0c53841ed83220c8c0fd84eb0e8a14cc3c2830303da0b5c13e820b288e35d4130861d08960b7c1ea8a1f1812191c50e928d2082229445383bd14350f562758a032582287450d8e53118e22ac35485d714190ef642488c1073e13d49c742df8c3a09840a782df14020e66323913f114a4a3216fca0313fe394c15cd0c1119509ae30d8e5283db064419181fb0f461e1418181ed04d60ae4a5982df0fb609843db42dfa1c2112c16f846908ca0e621c4c6fb10110b7e3a28a4b152a247c323843127c90ae618187a303f60c8c1358785051b511c13087db051727dc0a78a1484d72a6c47681f129662ba20f6c191064607ec3d184eb0a660c0c0f68a871aea4b04501844b180609f4a598a7d14ee29fc48f82e307064a120f6c785150e09f4a5982df142506460fd8303032209ac3b685330a860494482835d0f0a10f4892842f05ae52cc06d80eb01ce1cec1a980bd016e08cc122912103da0094441897084d71e8c1ae853303f606446ba844b024a09ac19384eb0f0a150c181828d05724b04501828b0e3204240a684390ace0e1e3a2891f257a1bec4fe838913fd0a2e501830305160e1c1718c1f11a20f544ff43878a664b04067839885172a3455282e30c360a2c46842b98a6635d42258125070e04241a4814d015e0ef405582b887ab230477b42b985722b4453592a71ded0ae660482b904b629a21dec745077a0f3e5538c0915490ef68208aa71546263c5314387870e0ef4171870f183e01e446988111f2e12b450043bd81560e9e54a8c0915250e1e3a28a8d13f22a9c26f8c0915464104552428d8a6635d409284eb0f0a150c14692c1140629e41c38a770e3204241a4814d0aa610e42b384d32262247c53e8a7f14be0e0c3248dac870f0b8c46888c1234a29fa146ca79051a29dc1a48c1515020ae68a3882706c90a3617188d1118246940558a7e83230d7415c81fb05ae13aca5990e1089609ac193878506060a340c8891f11da28520c8c5330f0a06449608a03070e2c3c1ccc91f15222a4c1cac6fb0713186c4044191870e2c3c54a895711a2064448f4387923e23b4546428d851a280c53c8a7714fe0b8c81c8ef6851b0b7c055828c85bf2a0460482df208229fa16fca7d14ee247c1cf848509ae44ea15cc26b06ba0c9c13e81d103f613ac2998785060635d422582df084a4b0450182b90512287477b88cb105a0d941318a0c85131d140a7812111b6237c4fe89ff1dee22fc46480cd102e41cc41f82e505ce43ac3b982890966129c257870d0c8a051c6e893670fde012c44085d507790b7e18182cd143e30240558a1c859b053c5008c09015627fa15cc9f9029e285a146cb7d18122dea145c8c11ca509f6509814f13e909ae0fd835d0f461db43c2826b05ae2a6ca59827d087a449421780eb01ce1cec1a98245017a02dc11988ed17e24484441427d950e23b465d8b0f173d09ae0fd87a30f0a082c121ca87155a14cc6ba844b024a13ac3a28543140e4af460f891f1536122438c81090692134c0a68a71073a10e405782df15c107b629581ec846310e40af420b8f4607c610581f11605082e0a78a0683f707ec10581390879082e0fd87a30f0a2bd41058219a90e2be2105c2d70606082c1918a5b041b0984870844b06ca209c4149073153a1c3c836877513a613f43218ae3257e11a456c8acd258e100448f420b85ae082c5c78b8712862d92105caaf151251ac54e41fb8f4601540fd8af50f3a0c0c0ffc33f15f22a74a2b834314e507ee02a8a0903f61e743d1878515f2023e557808f11b220b40ff408fa0f242f404741ff86060d949d08349153a307c54441fb8f462bd20f8c14f144907b63a2885a832323047e4418d8a7e1c3c88082e282fb247c5458ab10e8e4d4a067c1390a5d023e54e834914e50156513814f141100de22e8ab4800f001c005c0370906002a028c00d007a490a005c0370016023c1cc400b806e002c0288055031a023c06789af114244a43a686c30cf6345c0b2836b04f208640e881fb0c5e0e5410684cf0b6a06420b0c5690515033e36186c913960e24067827903a207b40fd8595099e06bc10640cf8d8609dc0678395099e06bc8e4820c819f0b1c0b0405580a2023c00581ff04f901460c68d17011e00dc0b2800b00aa033c32683d52536014451640cf9a2e05944e5838900a218140f88d21037617242cf925124fe492c2b18c010026019444281cf0e6a0a3202ac18d1a2e023c01b800b04060154121912900a20ae41ea80ce80ab01540be418d811e00dc931800b031a1ac416a83ce831b) (q (ReplayFast.packedGroup 6 0x5224141828c80b31e7402c8009041a438202cc7a7270e0c0c3c287a700aa1e8c02c800921c211bc23281050646293c16b8abf0c3a10c2082cce719d2332466d8cd709ae12141cf913b01770b5c54d40098f4e002402a89fa80b31e9c9c387a700aa033c004805902fa286202cc19115fd00263ce8009026a07fc08680550a661e9c0678785060613ac12284891bf20414484890d156a29ec560852d0c361da4420826b151e2adc45f871920e6016495a808101762992082c7a300aa1e9c55e4009826a1e8c0ff810d00aa14cc3d380cf0f0a0c0c55e8ab514f6286400492c1156e0f5c3ce8ac08177433405d8104857314ac48f4135821a015429987a7019e1e142a181910f3a13ac15c84891bf2233c8208081002e006402c87250e320c6c09a8d0b08350ae63ce8245821a01543d38785048902ee05d8fa483ff01543d38abe8323410400440558f3a0152047c5431fc501560ff8055011e098c522408f83fe023c02a8785060606445588adb15f20ae477b4243a24a090c23d4289a89644920ffc7a300aa2bda0c8c0ab059a023e3d180550f4e033c1918191011e18f457b8af914ba534430e8a5d0506475c522816d1d45023e3d18323011e438402a80cf00d61e140f69041041a2bdc57c8a5d15ca2b3c48f94d10c3a135c41e85d71489064602a8a8a82fb0d0c89280cf03da512a047c05507b6023c02a8533019e0c0c0048d7507920644505878502fa1ccc6e441918a6601543d1808f019e00241d8832306be0f546ba83c909d61e14545843b02724ab2047caf900ab015404787a70eda0fdc067805503220c8c2768a030a664b0401a8e49015906460c880550f4e1db404783f683231e8c02a80cf21c207fc23d832311461e9c14183b106be18f41e48dcd00fa14cc3c2854306060b5c0c882890c3a0a366c082ed21f907fe0ff828c859b1e9c193428d8f4e4e1a0ffc05521c208340ff83230f461edc16b82890c3a0984191812b21c214cc3d3854308161904176851f05063602144ca87129a2a6a106c4151b9907fe19180550f461e141818a5b05ae06461068af4811f01543b685330f4e033c181912521761e8c0c8808f064e02ac121876d085e4384892855301fa13b43c2854308f601f41e983c325a6082c63081250eda14cc2a18349016e08cc89685710afe160c31b83f30eae147c0ff8daf0c3636c43ed89a883ff07fc4e8408f811e01520c8c0550f4e1db43d190e1224a033c29990bb09da150c047832701560644121c0c318c106463b691250aa603f423d807d07862bd4979820b03220d4c62582810e323614269420b81fa123c0fdc72d09a50646496912c811f449429980cf0686512c960805d8272318a02ac5330f4e1e14181805d011e1e8c27581f10aaa112c02a8191064e09f40e889ed13f20b342128a0325820a220c8c05d011e1e8c02a81f109d614cc06787850a860c0c0a78a1704fa53b460f84891bf20a2c38c8dd505be0202047c05d0a66033c181800909d222a482092c10aaa0f241e1808f032207ec4ff8c09140107ee29984e90aaa0f0c1e492c1208222a42a18b3116a214b40ff8b591b921bbc392906703f641920ffc8ed153604241a4944b1f7506463c2854304860f3c0c888d1118209ac53f94ed183e12246e483a70e4a433a047c0cf001222a402e87851412023c57a405d86460174a23820b03fe1e8c02e83230a66033c3c28303070e07c40a78d75051a098422587190732016450092c110f50e1e10581ff0f4601741918533019e1e1418181f1051a1c6402c887b05bf41049608a1d1812287a105c05d0646511c3d185331aea112c0ff805d0f0a082c0f8827d029e09841cc8a0103da11a41c3420b83fe01743c2830304fa53b44f641ff80aa017619180cf060600241d888a906be017419f878504160b7c543405d819e0024454830315ea1db40ff405980b201747df40098012006443d400990f612fc004801700ae1b8a256c2e304a642fa21ecc67087a3332235c12100f1114e5878c94887b1da464943d7a9d6210448f40cf8f3a1e8c82583d7019e2af21ebd04b07ae1ccc067878502720c6c21e8245860609121ebd04b0e66033c3c2830302720c6c1eb832308a6106a1ebd04b0e6604e418d80cf0f0a0c0c1eb845385ae09121ebc0cf2096293c1eb873302720c6c3c283030861110e6758c7319be33541c48ccc88632b0455f8a8f123e426c29583de883728645608abf15422a3c5878a7a848b2b041228abe8813307c53d43dfa0724f7a1ebc61d157d09163a28a7b123e4d4c4fd41fb82122a6a0c8c745123641b48358a95069229aa067c0cf03221e7454540cf87be0f5c0c8853303f60d743d1878506061e7406782d7296610f489280eb01ce1cec85d8ba9048a33741a9926106ca0c8c41480431182220c51593e517e50916896824502c6220c4bd40cf881202ac20483230f3a06440fd87850606033c0be8a0a819f1024191853303f61e746ba844b07ae06443c28303019e4b043998ecb07022b6c296861b15ca2ac41f291a521960ffa204c35d0a660f7c0fd879d1aea112c27583d703221e14193841b1406102448f8a5d0df64e5446488c710be22ac884915d16aa192c1a18b2a88131e140fd819107ae1e7420d8303081214cc6ba86ef082a3b2a20dc30308362b6c21883b106be10ee48f93e51192) (ReplayFast.packedGroup 6 0x2f3c5e98c1f06762ffa203ca3308a6101a04cc33b0131114e825845315362f345dd8bc909ba3f6430d8b4a88a7412c51f852709ba3f642a7833b10e241cc85e8bc717d22d2a203d04b16122c445898b07161a149c3c9830d0c360cec58b833708a62c12135cf95006300c4135904b06760212018c03120962bc401882d5153a03d416a82d9209609ac0558031155e101c5448c1f06762be2203cb3716662d4c55c8b3d0a4a0cec5b1870f0a1a42f2018c26b0156412c19280f5080e13dc2668389067600c2266d04b05b2133449f833b16b5133682582d5099a2a648258a85183e0cec57944cda0960b6496584cd169e469419d88bf22ee2d7227bc407209603d4555440781560b5407a840715362a3426684f70b170c3453b44f789ba29b454944cd85aa0b644fb440784d602ac825832509ee101c26683890f26168a266c4cd06762bdc2afcc1f150d133626e85270676157c5458a7f0e1e13322afc4dd183e0c345368ada880f13dc82582d9064a101c1c48793061a2cc2203c0ab05b2412c55c84f70a4e0b5419d840716c22cc438790bd050e14368dd88d309524222203c0f506da0dac2ac8337080d13de82582d5064a03d427b8aad0f260cdc1b6836b0b1513de16c80f513f109ae27b904b15e213dc2af850c8063167c135830d006109ae1358cbc8b3f1e1c3c98c89061a32fa27bc4f7064a412c1c480f50b3e2ab42d1c30d150d167e27b832520960e243c985b905b2412c07a8f2889ef412c16c832501ea13dc57a836d15de281c79481510b4a2e0227bc4f720960b642ca44f7a0960b6416a80f50b5216c427b80f5064a0b5416c904b06da16c42cf85370ac6168c7948a850b7f0a1c1868f588b3f03d4055859e8b730c3454245b193ee27b44fa89f9161e282a2d4c36b06da412c16a832501ea0ce400385a909ee162e203858b18661694613458b82a2162a2d4c2d905aa16a420389f68b532c8c1868b24880f09640c284068b4b0c3400345a382a228a45098c1f142d13de27b8a988b3f167c2d18af317163ca22d1c91f1e5205444be8a128b3f2ae42cf8b01165e2cec5878b5c8b3f3ca44fa9013123d1656504855f15e114be3a3852e8ad34adc7d545638fd64684148452f861a4d4a290c74b0e1e1482271c3891eb21fac73b44698e1e2c82203cee31136498c9308f091e9a086c71144019106045c71f431f88020c7ca228e86818f4f74063805f002a302a07ad04b01e9065e0cb927f266a15a438b8c5088030c7c6e5819f1bad0c7e6f294451d5103d6196832b09c60c7c29b832f06520b64502922b080e2bc454c8af314de03d420088b8880f2dd45d18ba117062e745bf8b1b102a4422200c80f0bc61004542431f89c60c7c197832906da0dac05580a705b248ac5118af314de281457893810a5e0e24578875f0eba1d1407a8a851532021456a870f1172061440788131022210c2f187d111a644243bb8469123e190c56f84e50a8a4cd464090330ac608540a384ff080a101c22583810db61cdc76545639c9a39f2297c4e9153106560cb81950aea22ca271c32b065a0b5429784e30abf0544513452f89c6143616c8a0889c7138c27b832f05b2138c286878902a228a2286d22b02a228a42748a1089c70b6427192ff15f9138e16c832f245627b427187891319138e271898c89ef054450a44e393e6138c4f644e9963645ec84d44e381f2538484d44dfa7ee378a26bc01518fd133e30d84f6899b11748dd44cb8aee15f43388e88872b0e5495c44c788b2481a25fc993151512ee33e8f40895f15249309351266911be38b90d688d712246ab44698e1e52ea111c2510445114e1ef924e888700ec645443d8f1e531211dc12723a505c60d88170808f08ec02341bd845e06f221dc4cb1a2910c60049076883717949db43f3860a2c621edc72716390f5e9fd8c5e87ab0c4c684409d898e02721e7c78710810e9e76a8e7a87230e44a4b43998186127c8964395a15e537a005c00b1e750e263c2800a84431164559411f836a1d2c129864920f2234446a88190ff62694110811f22910e1e29c90e686bf4b1496d431b8b9a1b6a16fc23304961b5a166c64f26da33f2146ca0902aa2afa144ca7301862b8a135c7930f123302122c4d51989022e3cd8efd0115090e09086f8841b1874952420b8a7242ac80f41ff81fa40dc4f59312832300246b1417d8242411209ac78704d504164768a9a819f14b406740598b7201642d240098012416a067c38309ae1bec8c1849480bb1bbc81e40598b721e3c3ca8af880ab1e3c60f40098f3a0024a59800921c2112c02c80550f4e1e14181805d0f46033c12182d7032204d408282b903fe05f430d826b123e10f445f90731012426c37d8c5a83ff2de45c88b95072a2e5a082ccb318e2326c2358b98819f017400490e109da015429987a7019e1e142a1807d25820f0c08282d7083506466758cdf18e632745cd8cb50572523a0beccb118de2c3c54d413599a633546348b9308a632aa082c49f224a082c14489092259017600490e100b201543d387850f4604142348abf0646293ca72844b00ba04d40be82b905ae10f448f83831012445437d88d10886426c62d417d85723354634876905ae325209acb9316f22e445ca83891731041602a87a70646293c02c87a329ca18f400490e10a66033c2a1847b00fa)))) (q (q (ReplayFast.packedGroup 6 0x23aa0fdc90d12621e5c49241278b02127c2a292a900460a5406281271d12007c00880ad006213cc245837d0aee15bc00c821f03f6044c99d819b04e628f42698f830e5a1cbc84584010789087e2c0849f0a8a4aa40118295003e004400c91211c7d067600880230b0a0e648924127803e004405680c5093e19b40fb86690a8a4aa42c0802300320a540ce8127224207ec4a4849f0a8a0dec39992b30e6e453c08a911e83ef0c8c0fb41fb89e6127c2a2837b09160df4089811709a61cb4397856483ef127c2a28137027e24120cec24b018b006424f837f06fa007c0fb819d043e03143be8448833b06740fb837d09e6127c2a2848b041603f40fd41f7833a127c2a280110afa122c1be801f0aee15bc0fb820b0996137c33893bf278602ac2f38c630b8a060409c8db289bf067424f84671fce127c0ce89c903ee082c279854525520dec2c0856f239237346318707022e0b642e744cb893e15140ce81f70416137c26584170156049413f832d1209137e24f84671d121ac47f3420b893e137c23390b483ef082c0fb432591e6166401885d704aa24aa105c19d093e0df48af80ab05b209fa0fbc19d043e42d424f8019003e03147d4837d22be13cc8f881f706fe11241be849f22be1514008848b003e15dc2b780ab0bce17140c08db3026e082c16c9472833b160424f85452552008c14a801906f6004400f856f015a37340ce8f83224223e43838031022638fc191947c833b06742e6832509bd17361bd8011003e37340568031093e1514954842f123e24dc49888ff11da24320cec01f002202b401884f3093e1514954837b0916008c1be80190b9a1dac8908083033a17a485a419d893e13cc1bd801f002202b42e6876b229e00c42bb80190a8a4aa40ce848b00460df489080830bb217a607e92b10b9d176600c80110106127c1bf837d003e031422486bd0d6a220c2eac96f12ea054c4b045cfa29e1604011829501fa10bc08e81392116270c1c48361137517368a7837b1b9a00c42c0849f0a8a4aa401182950022007c2b7801909be10bc1a9912106463384383908a8b8b17342ec891f09aa17142eb8a4f14ba1c542ea84f31492173c1a38a4d060a0d3c07e91250a921ee452d832722f21d1c2e885050a72134c5b983a3233917662eb85cf0b8a29742ea8347024a0c9c83745d78b8a297419d85cf8bb2283c2e6815305b2293a2e0d2b70b8117162e685c502a2173c52787b9141e2924199832d0bae292a2e2c9f10b9e293c1698a4b0b9e293c2e2891f23b217a407c87b9149a42f446988110e1e3e5c52445e98b8a247c2e78a4f18f2283a2e7c5cd06ba05540a985e90b9e292a2f4c9f1141e171448f8537067e0c9c2d145cf94b60b8c46888c113e2173429385c5123e4b14377900d0b9d175652785cd02aa27c22e2c5d5149e17340aa89f10bd2283c2ea8a4f085e17143e245e98baa293c0a985cc8bab175416985e88bab17544f8439589aa148c1ca45d58baa17a41998a0e8bd317342f481510bde0cb450745f78e961c3c2fb44278fa203e40908147084e21922fbc0f902424dac6b945ef949629343dc90bd11a2230452d87b91f9229222f4c2d913e1176657d85cc8bab05442e6ca572712173452d8313149117362ea94470b9a17645238a570a66296c3dc8fbd14b2176e48d825b217d17662e68349068627c43dc8a4b1492175e60f8a4c8bab1edc52b45d1a3624eb421745cd8b9a29722e7c42f16cd17369978a568ac7158c2df45c591da296a2e1c121226d170605480e08b730c4c3ed45b18a4e4bf2280cfcf082a14022c5c24f0b16167a1e6c95303aa078c79043c187820f3426945a9a8ee16a476881dd1d3116a60ec81e51e4116960a988e28b4703b48d840fb80ce03ea0e1c167038512ee25d8f3d1e861a047a244bb89761a4c3438f46897712ec79f459f9c0a1a3c34d8f888b171a243508f868ad30774705450d9f5a3012198cca3066113de053935a899b1e9400344778e8e50a2237c2d711b9037e37d80df222d11a65428b0f1555026604c906e88a71d1c186891f01b64f8a203cfc913f10e5630d884f23d10e3e02b90630259073e68081ce864b0df41bf849f27ee4d12162c4ef08dd09de324839484d711dc64240f58c361c3c3b840dd91ba23ec4998c1f120101b6291891e80630c94018827704d60cec092833301ea0b6482587a50ab203745218af115f22a74557874b0e1e282454484dd1636204c40887cb11a61ddca57864315c60b14566806d115e446c48f80db23b90376018826b064a1e9482582d906760ccc07a80dd080e2f045888bd1179a0e3c5fc4407946628c42038a450f12307c51744078b4a2c1a06ec26b00620c943d2855920960b6419d833301ea001c06e85b915550376203858b080e0374229878909d103762d28b3501ba169427489f488a716945454407951a2ac43c484e913f109ae7ca82d9209609ac2ca42c58be2464a135c0310f4a412c16c82d5064a03d413582c4871f307c1868388858b285c4f68a13142a0c34143897d07123d6448f85370ac509ae82582d905aa09ac162815115e62a14555846915310b1616285b084d70b6482582d5067209ac7948a8523162a64537874716d909ae3d2904b05b23ca40a885a513e90266076838f0ad100c607a82d505b2412c018826b015602642038bc5162a) (ReplayFast.packedGroup 6 0x86c16842e1a4de0b82138d01904e1166604a85e71b05161e1c48f7c8b0b04ec99845838b0641e427c8ad28b074a9c90940118022170204cc0110131070e00881c289ef004427b438f80220e3a060c0110181160600891e483ff00440ff408f8022023a167c011059d06a600881a881c300440704561802215822bfc0110e0115f600886e28aef0044a264535802214d22b7c01124911596008908687b700441ed44df802243b226dc01118ed132e0088c74895b00444cf449f80224b62096c01102591276008944e89270044847448b80224842237c01122f9118e008912a88a70044831443b802222da1f0c011212d0f5e008874e87ab00447d543c180220f821bfc0110ea90df60088586804b0044012437b9086100a1b0c3611d92076478d436183ca0774748432383aa36fa18fcebf1d9e078c75342e1a4d61b52152c57b0ada00c431f4283a79a2aea135c493123d08f66c481d31aa508ae7698ec30926392a06bcb3f01ad06761b882da83033ca41858a852312284a072cd4b1a9a147a06ec22b25a2037422b8ad481bb4b44568402387ae37fa010c7150e320d4a007c181001e242200ec8cd20e1003e00e8139001d007607285a501ca055446e801d0506160c2b880170e0e35ac631401d926603940aa846f0eda03944968527001e0c0c1bd826b11f6419c17188ed0dde234446c88c1105a4f7c1b28613049e008c2e283230b4a247c06e801781fa152424484e7258a373408e8c630e520f02007c00f002e26dc1bd826b01ca00744d882e0803b0c140b1816502d20a1c7ac8ee51d561cec7a981a312ed005e007890101ca09ac1bd801d002e03b4229401d86f609ac0b181690339003e1bd826b01ca04ac94c85090e86003c0a98155028225b449c80db06264f8c8378966801f0394135837b25321d0c284812b0282036c00b892d06264f8c007401786fa0392007c343067e0394135837b001e04ac837898513560f544b8400fa5321d0c284823d02560084007801d002e27a418981550282257406d80ed27c62752141c28301ca0a9418f40ab81561712152c2a505070d8448080e502a60604072826b06c224b421d83130a9615fc0b381650af20dfc4b58989068e0a0c3d5867129420c8c19f85c5095a2a6a1bfc0e504d624b421d831302aa0dfc1a3823d12c624e4191825b0b8a187497886ef0df64b144b3437f926603940aa826b125a10ec18985270bb6258c19f898111da419c377837e88770d8448080e502a60d0c471437d82aa23721b0c92d06c209ac072837b02aa0df42938309069e1d1c477843b12aa096c1b288291056230443b8fc90ece3bdc848894f0dde252c24e89468877249c3a383090a4e096c1b2882911823f243b384018dde0f36962891e86ff24f4962898486fb0604072826b06f60c24293854b02c605a43d5837d050e16fc4998eb320ce0ab409c8e6a86fb03940aa88dd05ae23ea1bdc2a506c3238c0a980e4864b06d41838f16863f054c4b242e182aa2562152c0e5085e05544a0428393ce0d1c4da426b81ca1e5c49640e581ca248211ec75125310396997818112120394490823d11c6053c47a80e5124224cc11e8009049e060446e914f05ae1e141358283025641bc47d894d12590a0e4d385b9136d09ae16e8354847b08f4010800f01ea403c13581811f9e1b4447d8349050109ae11e80090a66168c0c082b305b508f6010800f01ea403c09285330012387c87091250da22ea2105c6ef182103960728920840f3a047858e4a8047059c0b1816900450676a1e87331c7d03960b381630012066c29984eb0afe15c42aa90b7083203920cdc2071b6617120c0c36711ea00c42eb857f02ce058c2b8819b06d636cc31c87a502ce058c01885d71b6615c42bf863f083226740c08e93062e15344ee419b86d600c42eb857f02ce058c2b88db315d618e20c0c0310bae059c0b1838906d63a4a093cc8d04d6321a051c0a30b8903d629980092361031619185c4815b42f446888190062175c185828705c206d42ac40238ede3a2c1528e968033136c8f340118022006424f862b12490046011801112190066056801911c102b6056853327e224ac056853309d6127c2a280c5024a450c8978905140615543c2844b068623cc1928937126223fc07a8916818b0044980890c815b004400c93971219008e00c8968803f079475440118062004400f80ad00460cbc196832b0415008e29c8023209600646e988e68047127c2a281250676241200cc0c5024e0d8424f84f3140602ac2e28539033a00442be856f004604ac4d981810c720df400c8141046a36cc11e837a8033127c09380ab0afa15bc06283610a8a008c31c8fe708c600440c089b309e6280c0ce92a90aee00641908ce10f561754141819b01060c7a1bec127015603141b0837f0916127c2a280230a7204ac28f89b309e6280c68b82ed025606740a082330afa15bc31c80110302171424f8545255236cc449837b85b2045c2ea8ce10f560c7a1b0c49f08ce19a47444023802200640118127015641fc2e2857d0ade18e416c818105060c9c6d9421f9d363a9c1528e3c83f70f344a98f0903ba3d2a093c8f906f637342c0856f0e0e049a0fbc3610711049e24f8545003e0044056803106fe122c2bb81270012080409b813f03fa07dc28f8f83087604543bc81fb063e)) (q (ReplayFast.packedGroup 6 0x30ea0dfc1bf0e810e0e48f8ab307062ad2360cc31164a0554619469b8942002434d417d89420c0c0be42a38d82283210fc21f0dbe396c1518e608dbf0a8479542ad9d3239641568f228cb71b9c32d419585820652367cea91cc60ab47a746c380c24752360c0b114691ae60188d6285e30bc48d146b789a6123c1cc46778dce4aaa1f0c00f0cce0f841a2834b0cee1e0a354cf2d1cc51a968bc8b44840f081c7598f5b055a39aa350c0090d42338a351c4a1001200c455d86811556281454c8af30f16307a350c4a1001232bc5a18c9712fa336234fc3990af908861108aba8d3b117434e828288bb2aec22e8abc8d3b1a7429093bf006e3342290c52115791a765778ccf277e148222fca1b08be289222bc0090a4202c41b18457143d1a6e50286810a5e2aaa290cabb08ae2ada1b1c009144602c455d435f851a2bc2172c4a100120c0c0aa891f0c6653ac56042c7951a06d453042af858e0932058c0b105ae0aba058c0b10012054c54c42af829e050c00492ba8163054c0584211879a27e2058c0090162031455582110f0a148405880c509420acc0a1835d001e0024181828702421a043a38b210f2a0d8c172870915de206c9d8880710221d3415b829306be10ec1578a3f034607f479342118012084457845978cce132a108c4a10d36048414380b102860c0c3a38b2113ae0b94388881b103e205c40388110fa222fc15b941700a608441af8f93055e1d94017819f0b2e46e234dc00901620314555452181620314250800906061a6c290815315551a6e004815315e502c60a980b08d2724749f492ee816300249b881430d020d741af80091ac61a6c11883030d262bbc1a280b086bf0d740048d6309421bbc37d835e8163002453784f30c52151c15981430f36247456f80cb04f228fc0cb80b1269d1a6e34084a100122bcc171878b11b220b49b894808d3313948bf46938f2a2a0a343c62927d11a060048af0896b14ac80344a18942002454244a18d020c8425084b50d26284a25ac6810012050c190944281f31c3c07c88d1096a234a341c78d08ae44fc48846818d0e1a0c0a186808d2f0b648c4468785b24624341ca1309421a4c25fca130d0e0cec25f44a18d064b521d4c0ef091211bc2be80630afd06a627284a10e0a1c54244857f07460ea40d493b88d2b0e640104693885e2cb4348c15514f51a1e509842f13ea1a0c53d89a10d061a1c53b833314f51a1e3418a7b151228bc274833714bd1a0e217815513e91a0611880090062510a2cfc60b0399162e2d585c4897712ec2c586950b3d19fe1c48da68cf31c3c8c0466d91a620448db466b891e50b421c857e8cc303d40848fbb01d203bc0488fbf00c600922fbc4f30a92049407e912506a602dc05e845318c604744f593a9004a143c06c87410e26196a25ac4b5073a17da2d2d12523620d4c05e845283a307442d2465d83a2483a2ccc1d10b3117160e8905285df0744177402383a2008a0e1c1c30b8913de27b85c48a1b07442864031806217120b0c1d102c1194e0e8910c81170744045465183a24eba326c1d11b0511860e884608c9707446f045e783a2179a2b0c1d10ac119160e894948c834f1c2e2463f83a2254231ec1d1293118ee0e892868c73074435c463783a2522a021c1d1008518d60e8919c8c5f074461042c383a20b0a315c1d1260518a60e894728c4f0744a3d462583a250320e4c1d1039118860e8941a8c3307448b8460f83a243e2304c1d11f8d17f60e8933681c7074407145f983a249f22f7c1d123f517a60e88ffe8bb307448cb45d783a244722e6c1d1112517060e88fe08abf07446e24205840a1712100c2010b8907be0f785c483e707cc2e241f983f217120fec1fd0b89029e05385c483d307a42e241eb83d6171213cc1d104f1071e0e881c684ff074413f427384e6171227dc6350b890ef60e8863e839b07440e641cb83a2072a193c1d1117508c60e88326838307042e241f195de436c1378aef017608c457b8abd077a2a6c0f88af4877b0ef455e41f1940e07c41a18a7109d22902118caf7155a08c454d80bb0abe281a118c2310176281a118c719157a2bd429984eb0a862a1c297814f123e289424483490212134c6ba82311f7511ae01a803d1be2043c739429f87123c5a0d4c3d708d502ee16c8a87001e2af42ea80bb290e2bd44a68af6820b041455e40e181520382082c105144a0d7438a84f30a8e0d1c1a6834f0ef22a1c007912501fa06a408e803528964ea42e041a9a24a03f409281390fd604ec04e84d3050213ec399829e820b04141ae8ba713ce44943d580f501d6039c1cc82d70b9904161ae876d0f5606a4082912501ea02dc05e800f08a50416543896b0baa04145cf45d580124b146e680ed01321404a1a410585ae04145d245cf8e8a0c4c9f741a985ae06a43b6835d15362ddc3c28a870b9e04ac3d58ba5001223b48378b9e8b9f2a6c543870f171a2e148b48305096106a63b6835d03521736217800f224a15243d5800901ea03ac0738091004a1ccc396828109f64fd49ee829f9af635e414f8d8683530cfc1ae876d224a1524007842f0f56002407a90e109da03ac0738091295a1604012806305960a0427d81a91b0a35ec1828c350c9e32da2e0d0cd04d916e606885b903aa074c6a345b99af607646a045a5807a04cc14790fc85a3) (q (ReplayFast.packedGroup 6 0x24578815b09420b4c1908abb06c60cfc54c82e311b220b4a408253068629ba169c05d0012056c25082d3140a2aac1188c1f06eb0b5454c42d38012056c29b805d15e212840768375064250245558a23161e0b4c54c437581da139c1b182310a920494031c2ed0bad01760048af10eda056c25083030062031455d8aab00c62a64351870f11da01e448f84f900ba4b12031c03106c6056c0848fbb06921524062871906ea0b5c34d891f0a6e13942b392af1822473405580a300c616b41cb930b01910dd638c803106c600240ad81091f7602bc1a48a6f0a92031455d8af10e8a003c25080db0b9e247c2b380ef01d20e742c08adf19fa193c46a884d270e10cc1f28ad482b70dd41bb879102b50dde3b682ef0c660dd6177876d147a0162177c36720961db416c808500620e2425f830b062e0bbc557418183020e2215bc2b706ea0ddc0a9890a86ef0b6415b837502a2237a15bc3750856242c232838b1206191449a842b12160dd44978797056e2464472837706f2449419f8343015e23f433c88f0871710ac4858375125e1e5c29388e5090e237c1c5884b0246230483d84019f9210021c5c645126a24bc215890b056e24641ba88e506ee0de489280af216610b42198123122a243c327838b11e2247c1a488ed11f91916215890b06ea24bc3cb82b7123223941bb8379090e237c89280fd068e0d3c05789030c8a42cc2168915121e13c41c587af123e036c23b88f68c8b191449488e506ea0d1c481842b121624bc3cb8527056e24644258849118221c483d92090dde35ac487464586ea239424388df069e23c489280af0856242c4978797056e24641bc8cf504b6214441694810245121e2158645121510ae49788e508560cec49a442b86ea1e2419988fd065a23dc0568902856f239415b890b067624d421582d911bd10ae1ba833311fa121c1bb84dd01ee24bc29d870f0f1244e484d42b786ea2394215846506ea0d3c478834702460b5c48188fd060a0a1c4748185056e20344138d690f2e24ba215c42b125d19160aa8374885723941ba835d085611960aa88de88570dd4892812305ae030c326864506a50dd649787111252248c382890b0a661e5438e89350e8a0dd448c842b07ff112c6ba4375924614cc6ba871d126a1c4449487051216248c1ba83790896119448a852d0c360ffc42288c728a20c4c47b442b86ee0de432390f108551c7699789228e2328f44914705a096248a326c317062600c4485464591fa149c196890b02aa237c1a3893511da100483344c18aaa358a132c2650912123c01f80f102c6130425b8593284a028c03d845284cb164c10082648b8b0e24760453187123e02191c373000d07661b581d8854b0c5c2ca4297897e0a5c71f41d98062329425f904b06da0b6401881d90272001c18b82a505df0cb42ca42a583b204e4018813b02660a948e4803d01c6001c2dc8c0d1a7e024c80d818106761d5a0efcd5303be36220ecd07503b109ee71f84be83b300c48e483670b7234fc34b864d05de329425f81d904f638fa0ecc2ef001e169c9f08739077a14dc8e683d52035075629881d903aa043c1918dc08a6314c42e2810f1ca917166ec81d31bb514c6720810f1b8507660ef81d92395075671e81d51c75083630e820904fe1c741068f470c9214c2106c20904fe187438e820d0a6314c41018f4b068e1eaa298c0091e6a0c541a38ac0841b1874104827f0e3a1db43c38f4b0f56002479a83150bde2af430e81310012082413f871d068e2b04324820d0a62066c3828f468a6300242a18ca50a6217142d593f90e21171632285c51b090836104820d1e0a19469fc85c48a6b034438e820904fe358455e8203157e3c2410687ab194a194432585390a6a049480d86450c1e233c783891f0df6128477f8347061e2a8229acabf041a2aec2938d61121228644108aa1025614d49f08a7b123e1bec783471d84a6095455e47119e6e0764752470d862e1c2e1858aae8dfb1bf45134705a7f240fa06ec44b01ba3ee419846258c0a3ed2137c54b04dd15a6312851e80d31314260848f00d1099e707826703ca15a21fcc3f90e0a07740f28e8e8e0b3c640ec8ec68ad315a47074619994a066a1b0cf1d1ef2076476641c98c320be404f419986c2066204fc6190392027c0e346978036003460646918d223a4a33bc5a7083e19da213c53b0e1e42f48dd842711ad1a468e481fa897f28f4542869114f612fc3488a7b0d2e412c54246978d221a5c53d47038f2221d2348c35d0d2211062a5844128851c0607485808d2328f45424441885e1a444fa4403a30a217420142cf828200f4071404d923a14643cd86652946110402682ce8de7193486841778e2e05da1cac7930729176e3c585da8b631e242d84051807e0142373d2010335160e3c385828047008c10245fd8dd61c022d1c1650de5106e29b85a282d305a4373837c823f1e3c08f4413834e104a1edc00f0835062639c818885971c941ed41018a2e085c080811d006a020c16594848b93002405180950bfa066a034c069004915ae32e85c10ad6350a18dc5c906351c0617f886689af135c6a08d4f03c6351a26bc4d703be07946c044d79b4207846bd43f19f72135c1f846f988de4cca37ac5fb011a4e9a379c09100c20092371d2af27cd1b864fb8a0b11da282236fcce1068a) (ReplayFast.packedGroup 6 0x192448d88d5115603cc4ff861b07fe1a9a079c0ad13f628240458a0b003a01745028a3d140e4e4c4f9864901560c5413f861d1e6e194479a40ad815a03368258a04815b28242a580310116282c00e89f3015a27e41878583099a281a056c32913ee022c505815b141202b44f6909b11a6204438789f3057a27ba056c0310116282c0ad89f314120ccc4fb909b11a21fd405687a5140e095419680cc815b02b448f808b141628240ad833313ee426c46888c113ea0cb420340ad866627dc0458a0b003a056c504853713ea0cb42b189f88117022c1a680ad116a27ea056c33b01174cbc35c89f3011609444f7408b811602b44fd904b015a27ec1b48a0901e6051e18b89f481e702b419189fa815b0d746b1835d04fe282418a89ed01621e7c60e847325de032c4ff8623280a1b24716408b93da151c4f98a09015a27e409081b5061e090c40e87f7011627ec11881531dfe35ec50285330391022e50489f9061e1d1c4f980cd140e1e84045800b09420cd44fb8cfb13dd022e50489f9061e27cc0da800901163bfa066ca0913f20c3c4f981b50c3a079a056c0ad065e27ea056c75113da28240588315015a1e141c487952252501450390a50d263882056ca09062a02c479d879d24d9027e272857d0d2a0ea202ec35d00ba0c4c220405d86ba11043a2815b00ba027c4fb82e311a223049e8861311b220b446b88770a4e419c377815313da04942a488dd06ba00743b686e129024e0448f824f0a6e13946088ecb239a03a405689ff233e131c05189fd0afa137c1d482c5220a0e64389802103863e3c1bf40ad824a14dc272854901560294467850d05860ea42b2860d0335027e0a9805d13da23743a2801d02b61c644fa809f13fe46f405280db27c6247c27283a8813f007402e938113ea054c4f6834913e604247dd8719024a23740ad87031402452c05f94b113fa033c48f853708de0502031c0570049017616b81530a4e0d742a5805d142a0b8c46888c1288601e4806405d803a106c48f84d501fa1524293874502b610bc189807911da1744838903d0a0a14e427988c90e122a4c43b84d323d64c5c98283a31529011628b851307a90076022805d067e011400e8321032101760228321003a01740318a8f02aa27da031c045013e04c42a4801d09420c0c0ad80ad13f6031455f94eb123e1394031815b003a27ec2508303008a017455f94eb123e03143a280f70262003c06d909b0a4e137446888d311ae23043e4887727a235bc0888623157a01ac55a848b21ee2adc9048ab2815b017400e84a106061db40aa8a090dc2149c833835b123d027e04f801d00ba28640aa89ec813f007402e80b102a227ea00ec04500ba003c181815b0256031404f801d015a289c19f80fd224a2a741a182e905da02bc387939f14e60d94a2b882710562bd4424907310ee17b43ba8ae30c86443c8a5845303fe2b3400c838715b102b616b805d0606128403c9071119620b400e852720ce027c02280c502b628541a18a6104a60d9200ec09f008a0c8402e84a10606056c50c8abf067e01e400e8a8e813f0114190805d09420c0c0ad80b1157e01e483888bf05ae41cc84d8a8e80f31bbc37d83cc808b0174250830302b614fc022820b0e96027c0908079153a149c0a889f701e622fc46480cd20e621dc87587730966129c2558643028e481428180af0852112c1f184451529027e02280ad042227dc50a854904160174250830302b62a74a758155123e2a3c244853700620cdc1638a61013e160c272893f0a1a1e9474c816d1461084602e815b015a011454e820b0a4e03cc4648877142a22fc83990eb094e44943b682d904620d4c0618a95262e05ee0558a92815b082c250830302b6307c85e807911a213e446080ad13da289c079c4a1060610048e340ad8416056c07984a1015a08c2079c20b02b642f446b887711a6204446888c10606128403c84ff09f20a1c387874b008a0174007876d00620814079912506a6082405e80b708a60aec2549173089605ec144920324122bd456685f105bd05ee2508303238e3f240bd40f38062082c0ad90bd11a6204446888c10606128403c84f9050e307c022800f0eda27ec50486e1236e12c48e3891f01e627cc3778fbb017a02dc2378c1084172abc1058045151a0174250830302b6426c46888c120e21bbc37d821084170114546805d02b605540a88aa1142e2abc19b8a6309d228ca022c05d05aa011455082d702aa27e20bdc20b123d011602e804506c60b5416981091f760d2418182d7024a152438c82310eda05541728a6509ca14dc2b3809d0a32359c0bd88d1118241c41adc6ef0d3105ee7dd874b00ba003c250815b0ee641e467e8643157a2adca6380ab229610e4559835b156a0ea422c817a808b0d8c16a82d30692056c18184a105ae27ec4f98045123e0dd47e4404582b60c0c02e874b05a60b541b182d7069227cc4fd8527008a1bbc83d8375919620b46b489ee808b0d244f989fb02123eec007830302b63b2c608804501d227bc2c08d69296a28021b1c2d500ba0d8c50c815105ae27ea1b1c05d0162055416b89ec85a70b4c02e815505ae2822169c2d5157d017625080090606056c578805d05a6247c37d84b5117e41cc1b18aab046242f41ba436385a6247c0048af109420c8455d836311da0cfc54c42d380ba))))) (q (q (q (ReplayFast.packedGroup 6 0x247c16b808b01be29ea106c9090692042419f80d91f76452c29980f5017e35d401e802509d61c6433541298a663ef455e8ab5157e186c2968ac109d6150c0d98243121217541e78a7b01162adc9608129151e307c3b48aa1143204c407a8343194247340748a650b020834051857c825314cc27585551f7a150c12a827308de04a40518ca129de1722122d041156611cc55e853303662b0448484eb0aaa280c2258ab7227e20ec122891f0baa022c4e28a34848b06cc29984eb0aaa112c5018ab715822afc2398abd227e22fc2958ac1157e1d142398abd0366088e53d938f015507569c88d628393424c55b41a988122a8207ccac10e9606cc3879173089642f429d842701f22ada081c0af14ca2adc5478abb158206cc387925d0c9e2ad43ba80ab11aa1fec1118a3481b3006c5508125157624241a6834902122b040d98a65029a1d2c05780d90b022adc2528ab5015606d41668251146903661a681d5004f0b5c045401b853e006c54787ad0206003455081251576242455f82bd01b2009c0a08243069e50b40d481c9048a0b12013cabf151e1eb400a8abb0a7214dc55a891f09aa009c55b80c9069e0aea013cabf0a722ad429b891f15762a84547850909aa0b1c16a812502060af406c87ad018607241a98ab30442003400a8123123a022c04082030902009c08790ee85ab04940818aa1151e0af406c848f001a2aec484830d12fa0a4c1c4808b0e2613cc8bc857f089e08841d18ab6858f1eb4181824314da0d3c55e891d28590b1655f8aa102820c0c118829301561d3455a891d14da2af215ec0151212114c074808b14f625f448f429f802a2a84484834d04862b040d98a7b0e962afc18682d701164d4c48f853701d2139413941c98206123c077c021296102a607780a9156903be0458d6303aa08745478abf03aa2aec26e80ef053e0724053429f824a2aec0a08507014e0d1c3118aa10e8e0c3c1c493d114da2aa44648abd156621dc4569317156d03be0ea80ef14f6247c4be83471541075655d824301522ad4292803f0366137401e80a7006a2afc31181d5151e0af455b844f07ca463c98b41d5957e0cfc1a48aa10c7629940da830f03aa0a7c78986c70a690af65608745157602a455a852503661374387917303662b0422e82211f4e29942748a3485772b04387844f0b610a568de8ab484eb02942374273828247341ea42558e32042c99693390acd089e8bc8ab080ff49a403f40a1a00a02820f3c03f0ca5076e1b081db03ba079474a40a183ce09543cd82d70141079e14a81e70d62095415e80a10ae2169c26d41e784aa0b5c51e81e7044e09cc2d4838904ea0b54050429585ae095651e82751ac60d241a780a08367056c56040a184ea0b6c0d980a0845b13cc021908d023904be09780b70299066612a85c4814309d416d82bd0ada079c13980a10d8e169c2d58631058e1a5c25f829521160aec1c440a184e6164c119822d044e0af42c481e704e609d4104867b04ce17ac0cc82e50b521b441fc84bf05760b140b686ed01410b963c2914f0712095425f42d5868a051e25f8311028d0b1e36486c70ab50b0e0aa805c846f1bcc20f8236857b09d416d8273207e12fc0f382bd058628f41c482c702da3b043998ebf05a701e455f42c784ea28d2161c273207e0af416142c583ce09cc13a8ec10d761b1c366822704660d5475e8eb91d1a099c16e925b184a1bd2161c4bf04ea0b6c0f38273058628f41c48a3d147e2bc40b680791d821ccc75f42c383ce09cc2a58389058a247ca598ec102da0b0a162c54b07120b0c0b68ec10e663afc37d81530366289a161c1530366283215ec4bf057709cc18b831104ea2afa12ac31104170c5c55f41db83b60d820f3c27503ce082c121c01d1581084600e8a28837f003c2b282d7037d079e13982750d0e079c0ff8155003a06cc50541ff803a02c451441e783ce002405881ff1746082e13982750d0d07fe13a80b10012079c181824f17421e2c0ff87db170507fe0048c1a83f712f40df41e783ce07b6004801d15e5079e139827503930d1c11841c382aa022a0d9c233224902860508eec828f0c5c9e740cd819a051c69a82a71a89051e14e829b1a6103ce373860b0bfe066a066cd8d1a8e0a8469b40ad8dfa0c4c8fb408f829e022e05680cd011e282c1dc808a819b023c9978a0a815b023c50583390115023e04789fb006228240a3808f13f6022c195808f13f6022c10480ad0ab227b2056ca09011e27ec01880ad0c3a281c4fc80cd11a2206404582750c261d1400e815b02420b9c0d9836d03f5033604789fb02b642f416a89f6815b02b445f9073011e27ec504874502b60b5483689f6815b023c4fd8a090e8a056c9e880cc811f022c07989f7011e0cf44fc408f9412017450284eb015a280c46e80ad1412017450280f313ee056c51e8a0713ea1c640e481c3123e023c4fe83131402454c3238957073e234446a88c1109a13d49ef41c9941201745028a3d140e02b430e80aa83872824184815b00ba281451e8a07015a14aca2888bf09d641cc8358a03140103ce50482e311aa22ac056805d140a28f4503853303da28043238d750156112c8ae40ad93ea28241898a0902b601745028a3d140e27fc09a88cb105a4bac1b2408b941227cc0458a0b02b602b44fd805d140a28f42998a072726) (ReplayFast.packedGroup 6 0x13cc007873b001208c41a98205016e0b7c05e80c308a60474636872d08f203b403e86b68253128409482b3003504a616b8a8e8233003c1a982e90259044e6a781d71a81042ea748e58802b0314018873b001e0a4c14880d505e215b42ba857b0dd6005424e83e1021647140a6410b85261ba49d841038942002459c8b410d4a2d0a080c1011cce0a9c7564101853a0a6c72140ed88720f0c23c401781da005a069c53901a503e60aa81ec81bf128404c801b069a2862063d3f5228903062a18070817707fc12140a9801e06e408c406784f20284a77406580ce01945b8933480d3098c04c405f82c6059c0cd404585ae031ca438355018e003c8a7872d008a0b5c05d90e109da521c2998543025610c407580e700be02a40e081c504720bec034862e815304ac218811301d614cc004914f0e5a0b5c0078fbd21c213b42a180df014602ac22980c10151037e11680d929de066a06cc4191949031e16b800f0176521c2998009068603f409785a4815302a418093dd09a50306a4382d7042e10c4089914f0e661cb439d85331f7a4384276800918b20bec06080a3014a08b4a7786188183039c075800f08a606e41d680a916520f042e984190b65017e00780090a86024406080c700be14549f540bb8a663ef48a790e1290e002416b873b0e5a1ccc00792c50176011406c80df01f20404081831306b20494a488fc124c21bfc7994103a90e0b5c217835882030864539853301f2521c16b914f1f7a02ec3c28a9d04ee02bc2ef40f9a90e0b5c8a78733258a14cc7de80bb01b2037c3c290e1089603e45e78bff178a2edc95c864928ae235418888ab0d4e02ac80040f9945e4b14a43831301f21bec5e58bb128ae2fca07cc00905023ce206fc2632736096c52f8bab177223b45d840d9a90e0262022c4ed0a6600242a18117006a01140a040a9802a0eac0dc847a806f29ec00dc099265e0b6c547803715420a1c55f830d0e8e13cc04c82d31576149c48480a9146a037c1c480d9100a414406d80f914320d3c07e912500360474148812c81f308c410280990f362afc550830d0e8e1c545478909028604849d88cfb0e9a299421d81fd234d0366406881701b205f450c40d981b2026206fc287061a02648e385c3117e286440680d9869e535453240a9951e00dc5508287157e13cc1698abb0a4e026455e82030b8628641a780fd003629941488a35050212bc0c282591db100de1698abb157e04ac06c906f123e037c55e8203015221cc42188c127ca02ac55a8037099e0e52054c203157a2aec095906f123e13548f4929f156a1a7405586430151037e04c83470ea21c54547879b068a24744d78a6523ee032c51a94d7030a385470d875d0a9a386499e8e1681b30314279809905a62aec55f834701b22af41019395119221dc42f80df01b603b48c8891e81bf2af404c834702561d4455d85470bae247c26a9205006e0a0c29092b7068a4d947d440d981321d442798a8f0a8e1e6c1a2891d14ca065c8fb80cb054609e40c282511c2502a655f8317157a187451a863729de05b479a8f370b163a7204cc1b3158202640548a19048a14cc55a8fbd01be04a455e8a8f157e247c15c861b0e1e1d1484d848511a20dec55992c1156e11440a292cc8153026451e80df013202a4085891e815306cc5608a8f013203d40548abf213623442f1884311ae1d1429984eb0aaa112c04580f70e1e152c0a181590fa628f455e80db0a7e241c15b8485092213642958865092e126406c8ab708aa0e8455986f7208218541f48405156903669608a03070502a6547809901ea00f451e8abd03662b04484912501ce02bc1cc8a6504ee28d204cc09901b202a204cc2431212358c07c891f20de026407684e70a22040207cc1c91576135429181b315822a3c3878abf0e8a0a542d888d1118203e455e8223006d02a655d8255151e06cc560808b01520d0c0d440a981522b045478abb011613743878909020608ec0a58581017e2afc2478ac11576022c26e870f0486242414a85b111a2178c13a8ab508ba08841f7946f296215941c692e684eb24248de827501b60a7c48f423b92123eec11d844b0b622afa081ca6515762a3c0d98ac112122adc081925d0afa029455a4295958206cc84d425595822a3c38781b30486048c20d891f0a46135455f82d30e8a426c2d888d10bc623048c884950ec6036c1fd829481f328f454781b31582090c50c8d6301f2247c0ea8a7b157e2c3c55040f9951e2b0450c8a3d15761c3c0d98243090a148c26a8abf01f2426c2d88aa111a204ac2f1825501b60a7e8c88a7a84ab2aec0a085070a722ad42278221156e4adc967905721f5072606f81c9147a306a06fc0df123e072412a40df8e32242406f80ed053e198406c429f9ac6042e122812881bf139429b87190486242416b814104e62afc288812502164cb46b1824501bd095655f8abd03662b043a2852b04aa2adc3418abb09d614cc1228555156a112c2ab4255983614cc12292c101bd072638c81b31582242408480d9067e0d247dd80f509d628f42998aa114ca02bc048803d157a2afc2aa874b0b0619ac055858103922ad2106d2c51b9a0264a1a40d9867e036206fcab5157a2acc22d8ac10a5a186c06f8ab70c8e257c1cf88bd15760f3c1c140df957a083460d8ab50c362b043a281b30252)) (q (ReplayFast.packedGroup 6 0x34004813c803b010c0048633003a51d4058404382f2010c0388031029a01b42508139027e0ab41b781910d9e076425181d3083e08ac48f404380e200c403684a102f204e409f813706de024c0ec85a727f6037c208841f1a76010c28f40df8cee0762038c139022a080408a81fd00e201b400680df1b96392c087808a81bf03fc071811501be044a07fc11501c6044c03684a10cb61aa206fc115014e028c0068071001e01b425080091ac6196c2be90370d3e168c07f80091ac6050c0a6806d0116043c06f8155021629ba089c205028a01c40a6806d09423c8c7038ed31d3e081c7c58e79152e14a43ea8005009e3fdc77d9265058208249f940e381c6045410040e38dde044c09c815881ab137c7c2407182f201c4018836f0126076420f813900da04fc071817d03a6392c76180d5094609ac76940d583b2106406a803082fb01b425086cf0cee1aa2071c07102f200c41b7809303b2106409c814d00da128415680d5801a1cdc11b4093829a01b484f819121a501c6071865b001200340388179006a04e400784a101aa358c81b813f00c63eec2be82c90146024c00e808b003618a40be4063806a024403140e38352003407141a982f200d409c806700da12841038137029a0ab4367823d0322074c6aa823105e60a3c09f9374833b016c9284191829a01b484f9085236905f60aa8af282b301b425082bf040d05360f98367022b045411841458642045600680090ce6044e00682da81ff37a41508dba81c7519c018800f0012029c648857d1ac5035603684a11b22354c1508d3881a30d742208a84818b105402080e2817711cc0714023814611bc13940158b4e1892006c2d7001a00541749418802b05e400a800d0e6e0b642798023017607f40078009027204dc05380a301564b9401280ff256e047497d8481066238e415140bb804600540fe8205001a1cdc16b82d9001e01b400480c5027204dc05380a301564b9401292b723f20d52011c01509e6003c09c8d6d014e028c89290370d3e0e3a00ac13905b208c4095800d017600542d393fb004614e4147841f00871b949554015802a0b64118806705ae13cc03684a1001218dc3548ce10dbe0ff41f6834516d606148d7401585b2019c006873705ae13cc0368015023a35b407f82e111060a8a00ac00d0e6e01b416c80670dba02ec118872909e6045401a804305d6005474540bb8a92151c05d4043a15209b200ac4a101a204e43b782a10225003616c806d05ae00340628015008642341e581fa802b04e400a40b1803a2be200ac00d018a005403684a1040e13cc007800900ce087c31b84ad01620f1200ac2e9001b01b416b84f3046204e40a28293167e0354148856d0aea15ec389800d037e0054a1583f70a92143a00ac4f30a8e0054269920d0be505160bc84a1027201b410384f3001e05342568144829b01b416b800f0bee0d520a2c009040504f610e82da818300d4230853900da03040a0812b06da144428b816708c6380c8de8d63208214042b585510a261dec38c8354820b17042b440c181820db403340c1806a0254099846102ce0db4036813d0182041426b8145047e15f40ac8d62820b17e41b6813d006a04cc230814d2082041486a808082b314e404a814b081635d20a6c46102ce0db40a684c527520e920a6c539012a179c120814b0b82102c1a286f082970be42b4413d8266118429c84110832380c94d82fb068604f20a2cd5109ae179a09ed31d098104be3d4826e82531b2c23f41199e6a3dc43448f78820b3f3c20a863e820700fc15a803080c3018482b40f98d7e1ab49a6856e81db380c17f828e81af147428885170a160bf431e407580ea3d22064c5c101ae197203ac31f03ca078479c406d86e201d40368190816f151488940b184ba090a04ec77d0d761eaa036c06d048601b403a80f90115022627794b1011101b63cd80090f5601b41a38fbb0462003c05380a309bd01b6036810900ea0672036c139013a02c400487ab068e01d42508785069a1df43508c6d00da1a7408184dd016e153c43985e31182032414684a1060644248d28cac8193247c8848cd2816f32c4673852f19b5027600487ab024a1c542a485370ace1de41a7809c816300243d580750f0a02dc340800915de0d1c064834f123e12840048303221214bc43080b10d8103260048aef09422d5c59d8fc9119620b40048303069e4e3459340b780ea070a058c82d271901f69eb847880eb04a4058873b0f0a02dc03a807d020a03b427980b109421bec0648119027a2324097413d90ee217c94f92c908ae117c1c08dfc825f02c425093e51f92031450b411989421bec05880090606046443988c127ca3f246b280c51711046626a91e9289103260588009144501f63cd80b1042201d603a81390f3613cc89280fd05ae047403e8343023101d6007873b00121eac08283470efa08c41028075019207f425d40c981fa11fc240910f2296114c636407581fa00243d58347046208143be8779069e0d3438a800f09e644942a4873b0502498425d8075023a31b44f583c308fa134c247857680eb0ec4102800f224a03f40928549021a04f407380eb022e02742c0942509a6220c0488daf019236c40248d411a3a01d46bf40b7816e0024a5992da81db02c400492dd174102de00b891e80fb449407e85490f36) (q (ReplayFast.packedGroup 6 0x93c0cd8ebb03563da4347804b1ee20c6403e404b83560f42024c0091d7638b405d8f35033608540248df10356012c7b484290d1e01dc34288010ffa3f94436855d244501de0048f691c5a10a43218a3b088a4f24283851b059d012e0048e2d017601246f88ebb0336012c00480bb1e6a38b40248df1033603147b081711ee23aec0d5807714821cdc00e4077801219ec346863706da3df2025c0091e6a06ac025864300f61f543eb90190ffe01dc3428eed0632046203dc0091aba05cc7b883c71ec1012600480bb1e6a38b475d80dd0cf6020402d8eed033e16f40249017001200d40cd8095181a11cc06085868093002475d80bb1e6a020402d8eed033e012403b87e30fae03c406e867b006a066c04a8e2d042a01ec5948f610b3a05cc606841708e63e8c2c3812918d63dc2040c00901e2037401a80bb033638b479a8ebb291a3dc42db80f901a6020207cc009035a16441d88471079248fc230862d1ec1034e004805f006a0f5479a8ebb035a066c04a802508a639cc972802f01f2413400e80d3181903e60048da11b461f5480c940301fd03c600480dd0176066c79a805f1c5a3aec32186d701e203e486880e18012038207cc0091c5a02ec79a8f690c863aec0cd80dd0dae03c49e4842900b63bb40cf8a3a81e3002433d846102de016c7328eec81bb002401a80bb1e6a38b432180dd1ed210a43478ae11f72111c9e483310756438404040dd801200d405d8f351c5a3aec06e8eed00a6067c03b87e30fae03c40b98f6107922ca404340f180123aec05d8f351dda067c716805300ee1f8c419819b012a017c3218da11b46303431b80c507ea14e42058f61006616740a5838507aa0ec4825842281bb002405d8f351d76190c0b58f71023206b452040bb801238b475d8da11b4602ec6f880f103d63c4c6e887ef0f6203747b480f901ff0aa477640f9801236846d1923b0346062c7b840dd801203c471681eb1e2637443f98825043617ec05d8df10852496c7b880dd0cf6028432a819d0b7a3bb206ec009017637c407881eb1e2638b46e887f3104a496c7b880dd0d161cec7be40dd801238b421481eb1e2637443f98825043617ec32180e30caa16f477680ab22c6011406e40f1801202ec6f880e300cd02ee035800901be37c40048ebb1c5a03c4004806703d63c4c6e887ef1fca357405d40f1801238b407880a100ce00242c3804b03d602ac7899367084a10a48148f6881e300242c38533008a019c14081eb212a0b4478940e380120dcc1f5858681bf00241b9904b0b0d03261e581ee81771cec7b840b1884a19ba037c0090a79013e0d2804f042601ba04bd32f03e1024e00481b103563dc41e58eba80fb0574776407180124cbc3d0858680cb002469f85b903a1005600480650bb20054652860f1a7e16e420886010b09019600780090b4e17640328071002a34fc04b80090bb234fc2d3806500e20df437281d108420ef2038c009091a16e40b3860506f90196004806502c2106423985d9002a3a4c1c485b91a7e15e42b9803d0b4e15942f286db0b96029439c94cb097e15fc1524065801217642d380151a7e16e404b83bd00fa15d42bc80710e4a1cc403280a5012501962bc857500ca03e204bc6010c06161203ec0090bb200542dc8d3f0b4e0ef420885850dca003c1be40718d8a15e40b082cb014a01c200ad29b0c0a169c00a83bd08321044210873300f901c62ba8071012711bc9f0407d88e601f433194b880fb002432e832b0266059c2ec84931b164a2c25f820b071101c60c980f880db002408085e0800316ec00085dc808700240a0401d803a0024036819b00861b5c12085ee80db01b43d2806680db002451e84bf00a2010c00e86d302ae16a41c48311062e2afc2ca832d0e19014616c8066808700240368a3d097e003c36886bd0142007402187412162132c26184c900a2105429c80a50816119c2d983270aca16a40ed861107120f0418b830b186e330c3278cb880a300243a08713097e1c640288a3d09a231740508c0d264a194c04b85a904ce11241c483171f761bf2021c01d00da1b4462e86bd09d613bc02180a50122025c0ba4043803a1394277939d0b6613cc27584b9096e01b436880a100860024285812502560c9c0c085a88087002425c84b700da12fc368807127ae303434b803d04f6010c00484eb0b520e24188831706d62afa038c00909d601b425f86d10142157c2d48389062e1c2c00484eb00da1b44050855f0b520e2425f831709e6139400786bd003a01c41e08e3f032a05da038c00f007a303423380f1285a03542ca406d801200740cd8d5109ae03142d9806d09d613bc038873d0da901c604a859f0bde198c09586690ac201f2036c0090336025426b8d5100da00f4099813b181a4f5c17d810480db002413d806d0d2e066c04a804280db002413d819b012a135c6a8805f0bce14e420585970bfa147c17e806c803b01c400e4075801207da038c36b00cd010e15f82f5053215ec0e6401d80120f2c00e819b0bca17ac04a85611aa21cec021859f0db201b60048095039a15ec13d80c9052e105c34b404387960074004819b05ea09ea00ec0090796066c2f285eb012a158426b80751aa21cec01e80bb026604ec304810506560cf425f82db00f206640b68a42801b00241bf813106b100261b3801d06ce) (ReplayFast.packedGroup 6 0x11cc017802b01ae03b2017c00903be19fa015c009097e17a48458015287900a63a6871a800b0024997879b000d000e004820c8003001451e800900520014825932f0132152c0f884eb000600047bc8da11b4600ac1aa835705661c6410482350496091c120805f1e6a38b47768f1304c2014c04684f7030e134c3f187e70b961fb43e1831d016a17d4058402b80120014825932f0132152c0f88533000600047bc8da11b460b7409586070056082411a824b048e090479a8e2d1dda3c4c13081b700a602343f787f10f621f0ca0180b50b6a02c2015c00900023de46d08da3000a14cc09586070052412c99784eb0cea19c41ac82c90e4500a6004800520964cbc04c854b03e2011404584eb0a66000c0008f791b42368c0a19143024a35d423586070aa638b47dd8109020e49bc77680290cea19c41a984350b6a0be40598f12805300240008f79046a017c79a857d04c2028a001c009000a152c0008f79000600c4014932f03e201a479a8235050100a651e8004800700240028029001200bc015867b000a00047bc825d013200e4097940500061ad47b8402f801200ac0008f7900e2199c0338f3504ba0944532402b800a152c04b8009000a097c014cf352096019a002c0090b0e0db400480011ef2161c00282471dda092c71682351e6a1df43d587330cf61acc7bd8f710b1a0f9a002c00900023de42c380050efa00a479a802b14de29d41618a728057095c015402d9822028c1d4402ba9a6290c1618a44805300240008f79013a161a002c00505ae00da002c099043a00da001c009035a06c40d38df11dda171c75d400180060014004800100523cd2000c003000200ac32183cb0dad00a600480011ed21a3c0178a40800b011c0334003801200047b4802f005607e40f78f351e261a3c00192351c59000e004802b03f200047b4803f005e190c0018df100761b5c99380ab21c20892001c009005607e479a81ef1e26083c0008f690d1e00bc7f582690006001440087bd00e60eec0194001801201240008df100823cd4225802f00960e2451a8a3f02a60554506808b224a106c241891f1dda1354291929f009e21cc014802d2015015e022808a80970024020802f0056190c01f8a3d02fe04645204049801200bc1b685871efa4cbc0ad8a44807300241b6914f0b0d0006004805b1dda012c02b80411e6a0124789820f0bf600ac01c802f0c86344ca4683b107923dc408c8f610b1e000420983f503cd016e0048da11b460aa2025c00900820124789802b00723cd40178e2d011a012c77692fb0b420ec41e48f711ec2163c91f88871fee42341c9404b80123cd4789820f005e190c0c1824d1459012601581ef211a00aa023c009005e0dcc2c38f7d05de4cbc522402f805e0106020802a805f00240158f35005e37c40d880931ee207bc320402f801200ac01f8f35005e38b40b18643008e171c0438eed034e3dc406483d300fe3da41f89362808f00ac8018009023600ac01f91511e6a00bc3218da11b4600ec7b881a71dda016c82382af269100ee004802b007e36846d1850e805f0024015802f1be2002401d8f35008301bc0fc403b801206c4019d2411ee100be004802b005e3cd401d80331ee100ee00481a709063bb2019d241005500be071806703f100ae0048ebb009200ac01780331be2015c0048da11b4652347b881a301fd00ce00481af0356068403b402f801200bc0cd802b009236846d180330082012c776803b014e168a01dc047086e01840fa803b027640da025c009008200cc02480631be2012c9a14063801200bc79a802b1d76185c1cd807a8097002401780330082012402f8f35042616f40cd802b1d7636846d1805700c6512c21284370076105c221813b1ec240dc0b982f5057e1f54a118ec510da17d43b6865680830024017819b047e0122019c009009200bc0cd823f00123aec024802b00823d84019809103363cd46d08da30c42157c2cc905702620cfc9eb85cd0ca61184776846b009e37c201dc09b02920be40e7402f8012012c0178df10056012475d807d006201ec0f587d51e2609c477681bd00120a047e0803a80fb002406f827f0c4e161c239846d0c69012e1198048808310540208652807711b42c3402f8012038c01580491d7636846d18aed00ce39cc017803b0cf60a0411782291dda3c4c138818b0faa41347b8403b80123aec0248aed1ce600bc071806700564b841d883d31ee216442db91c0805700240248ebb0c863da40158df100ae020402580e315da01f40338e731ee23e4401785910b6e41343ef886f0bba0ec41da808300763d82025c0090c8601240158df101023da479a819b0d1e012c00492971dda084c11f8a2c8103002475d80811e6a066c0d6819f1ee24a5c776408180123aec576807d1ee2068c7768165045e4984160812c80fb00246d08da3006a143a03bcf351ee2348c776402b80123aec03b802b00123da43218f711f221644a05402b801201dc0158f3500923aec6918eed00fa07ac789407d8012068413887d52446166c39b8f7a80ef00240158f3500df037c033402b80123da475d8643049e1a3c0d5802b00971b5c520402b8012012c024824f033600ac77682490c720cfc2e6402b8012012c024824f0122066c75d81ab1ed200ac6d08da3077e0edc0378f61083a08fc193404b8012)))) (q (q (ReplayFast.packedGroup 6 0x213445586a7011a02ac05281dd01aa02bca61408d81ea036c01e8a3d15ea14cc02a804f15f224b456c861f0146035405791a915c64b0405f80310df24a3a02ac04f15f224b40058aaf0e960154045804515e2004c00b9125123e148c26a808d153a0144a008209017a0a24070844f15b102360138055809e2be4557874b0016056c496810d029e00cc5138a3d0a6603d46ba8af5007a015454e83492216042453980af0122047c01084eb0cd602ac2c08ad921262b8a02ac00b021a00cc51e8af5009e2be455780551511013e027809301164cbc0058013224a023c49693a9006b00d4892944b01fa0d1c2a3871500f609b2027c0930116023c0468a9d265e002c00284f327422a2400983471cea2abc01c942b050e013a049c00b265e0554578408fa65e002c1a78012811b0d34005932f002500e601c830506262aba042c15101150126650804915b5020e15980368103011404740478a7202ea006c307036a094c0234007800e003203dc00701dd0116003804480ef001c04c406f800e027a01bc007006d0086003802080db001c2a04059800e0162034c00729dd019e003944880cb001c9bf405f800e2a3a02dc0071575015e0038a1880a3001c1a9404d800e032200ed0c7083e007420e804d0936010a026c41f003a01342d686e50e0d0136003841f009a014403380d280a312241328ffa809b107c207841d08e642ac28f8007218e01dc05084bf0a92032c026831123ee34bc0f28d28809b001c8638077003a02842a4806900f602540e581c701922f5a01cd37d151100ce003835e806300c40028acb00a200c41a38aa30062013456680330f320144018815513fa0d3c00b81230072247c7e490ad2901014650d803302a600c4026d32f159100c60188ace8097329429c80d91ae9012630d8000807300cc12d8a66806300e429984eb216e00c43b68d750a962b34019800f0092053c0f88015015611ec53e8a1b062600ac2ed8a668093001c02b8038802b187418a8015000100fe30e8315003500be0558419005d00c65668033147a00c201cc03300622b32019c007156500c61618ac880534494887807d0172114a012c2e301ee19b200dc3df05c5005636280d880274b745784005800e001400982db06961e6c9978015069a1ae200ac0070682051c31580b10189004e00280330f361c54007801309b61d0425686650d56006a009c0050f361cdc00992a30daa14743a6807127c1004e0148737000a00cc3cd932f001e199c01280e701d6004c02d80950bde02ac05491f880271c543cd81170cca197c2a3920b002a1abc23a83d709f6532c7d7886b075e004c8e88584804b001c997879b0052197c32c80330e2a001439b8025241605a400783d708ea199433382d70a8e00e4a3e803109a6057c892403982564a6c02440258cca199c2a384bf001e1b7406b805b025602542f780ab05ea4b9423c80a7019a06e49de802480531cdc019879b0e2a00fc8e1401b87b60bd402d859301350016003800505ae4cbc10e4005800e1e6c0198715001e127c050932f0a8e12fc01c8197009a001402880290156006c02f80ad019651fc7088e1b1c6e3b840d186bd009638d202fc01b00661e6c38a800f093e1d0401c8051005202ac00280a1009a151c0cb932f097e03f48928347024a50640418aed1f5e019432f86bd00be21ac02587b3018d01963cd87150a8e003c5b493f50146114a02fc5470d7a1dfc21f806d02761614072829b1b1d014602880388053001c3cd80330e2a003c24f80390e8240949da85af03d2473c95786e327da35b42ba8029025601ba026c0070e2a247402685150ea20d44a3e80b72249012e0038bd50626290a01cc00705b500ce003932f09e604f200dc007097e4cbc03a801a8063001c462402b8146030c053857c80471ccc025401f800e358a005cabf000f0db4005904b0162001c01882d9065e0cb415280388017040c018801f20960dac005401fa0ea412c00f81d90a7200c4011864b000e04ac8a080810ea2021400f81d90a7200c4003812b0046192c8a080970101008e0188103003e0dac0ec802b08e6001c20c808d0a9a0ca4195802302ca25cc4d68987030a024a011c01f03b211cc0038539228200c4081836b00ca0bdc015812b083202342a6832900460cac318806f0636024c1778c54803f040c1b5805a8017002c00f803300bd007e00f90088017002c00f8f4a812f001c081803105f60dac04b4023a65e0cbc00340098012008a06fc0090a61033600480cc81bb00240c740d7801203ca069c00909ad032600481d4818b002434840c180120c92008c009002102ee00485d08017002400540b5801216fa059c00909c502c60048388813b00240dd409b8012190204bc0091d25024e00483a6811b00244ce408780124e02041c00928790206004932a80ff002470f407d801246c203dc0091ae101de0048d5080e700248de4071801241ba037c00906fd01a60048d4880c70024778406180123d5202fc0091d81016e004819a80a700247a9404f80123c92025c0091e7101260048300808f002477f404180123bca01dc0091e7500e625f812680670784000400786da0024019803100720c3c0034039806600240188a79062e001a019caaf001200c4544830b06da001a017c61d0001007e0f1801e8057002427d8e931b16) (ReplayFast.packedGroup 5 0x1e41438ab1068629d452284af030a01043998062800f008400682b30016006417188d9105a001c013801701160344012948123160d0ca694027923e23b40684007801a002c00c82e311a61f2446885e3004228f402280f503e2022c01e80db01ee00941428007123e121429584d909d6416c0c6803f0222125c1ce83b3014601ac1c0803107ba1cac00780870afd001e07a803d0a6628f46ba800d05661524005848923de1384074800f002a02ac051857d07521a7c03785810e2e1c945108391000d00665798533147a35d42258af70016416c00a8027123e00641898a8a804f03d42998a3d15ee02ac56d861b01b6011404584d9080600c49608ae507ca463437d8a8a8043002c3c5879700b228f457940198a6e04942a4800b147a35d42708af7005e0122009caab0a5e2a12006c01300320d3403b800d003b0554013400d82123eec057834d00ee0d24092800b004200a403a9321155629bc5798309005607c40168621036a094c00680c1059a1b1c56f80010c462b5429c801d1f4500b61a6807715560d245378af306124c8403a81090042003c7dd80ab15aa00b445f88c920e6217c67e8adf017e002448f80330a0a01ec01880cf01a1002629b84e5001100b60558ad5069a01dc1a48a6f15e600ac0f8800f26de1bbc25f86fb123e13940164033869a2bcc1a48a6f0212003c7dd81250a92010c01e80330062022416b80868067036c226918515be1c0448f402b8612246c2c188d10156230409a8ad48053003c2998d75024a04247dd809101ea00f427580450a660d24330866b00fd0066009800b00be2a3447d83090032022c0aa8a99147a14cc54d932f153e01446ba802f1526302430d8a950002012c015401980be002c0098a8d06121d1c092804500e201d454c891f0586135454f8019008e2a4a00cc045153201c448f84d500be002c1848a6d000a2a6a009c00b067e017c00982c3068e2a7a009c33f00be002c54c8a3d0a660d1c1a18d7500b207c454f8a610896096c324891b11aa22ac353915d0c3605ea005c05500160cfc00c8a9c8017002c5138081002500661598055009e2be40ad892d001615241a18a730066011489280fd15e2023456c870315c600a488780b90a0a114c00c84f1219a1b0c5218a890e5a1ca40c28efb00820aac7284019806601540278af900160114578808d15b204ac038891f09aa148c0ad8031274a116400c930928010236019892d00aa0d0c539804f15f21c3c005815b0a7202ac0148a89273e2b8c1889030806724b402a834314e6013c57c870f02b6002c0198a3d0a6603d46ba8af5274200f42258f9f0c9210f446888d50bc6)) (q (ReplayFast.packedGroup 4 0x48403689d6802f0c4c002804500ca01b4011803a8027011403a80068013004c00380010016003c00b80190a8628f4022932f09d6416c045808704fa0f640a7831329d6247c00e8a0d0e661cec7659025013a037403480fb0011007627580450a66150c38c8d668033000416b801e802f001c00587850f2a008482d800515dd004e00e8006801b001c000800b1426289418986fb27ca35940558a1c800f01dc997805b0002015c042808305ae017a000c00d056600dc003932f001600340038017004a004c06d82b3024a152455583090032247c8c587eb01661de43be87330e764c3c95180611d96014c2068aef0cfa000200cc0db0a562a1437d83f2802703d4555830901620acc54280190116004c48f8c1128321ccc05a4025868e001a00bc1c3000e005c00cc07d0a0a0d3c07e84f3006a047200bd125015e005c48f8007069e0d1c005879701b6039c075800f085e00e42c0847723224f8c5318aa710ae13f4002884919ea2ab2003c00d00160084003854b02aa0b0c0458933002e449448f801915b602ac0708073062a02f406d80d1194e4dcc8c84019802e247c26a80fd224a149c2a58019024613cc18980790562216406d803100fa0474282802515ca512c2278343044d00962798189219a1cb406f401981fa0acc09184f30626) (q (ReplayFast.packedGroup 3 0x4005808b00060014006808b0006011400480070002002c54c8af3150a23b4026891e801b022c0018013008a0024000800b001a288c54c846915e500360458003000e0004005800580ba054c51440038026001c000800b002e149c002800d0006003c5128a13142e01e485388cb105a4b0c055400f800e054c00b4003800e003401c8005002e000c48f84d502a600040058a25142e29b450e4003801e000a006c007002e054c002800f0016005c2938013008a00045128a13009a247c26a800d119221dc42f909123d24644018806701b6004200bc005000e00040228a2300122a64009800b150a01e400b8aab0e8e) (ReplayFast.packedGroup 1 0x700160004001814f021a007c51e8a250f2a002414590e320b64cbc00a83d901562874296861b00360c4c5094003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34246 : (runProg 6 (evenMask 217) (s34246,get4 s34246 0) p34246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h84 h90 h92 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1138 70),(R (R Z4744 u8 8) u72 72),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1965 u6 6),(R Z5418 u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2712 113),Z6872,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3769,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z4831 u8 8) u72 72) u90 90),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2101 u72 72),(R (R Z5641 u90 90) u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,Z7405,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4006 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1517,Z4932,Z1517,Z1517⟩,⟨(R u45 Z2311 45),(R Z5830 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2972 u60 60),Z7572,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z934 u90 90),Z4374,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1731,(R Z5243 u90 90),Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z6478,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u95 Z3255 95),Z7796,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1172 u31 31),(R (R Z4778 u8 8) u72 72),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u70 Z1989 70),(R Z5508 u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2753,Z7109,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,(R (R Z4849 u8 8) u72 72),Z1315,Z1315⟩,⟨Z2204,(R Z5685 u126 126),Z2204,Z2204⟩,⟨Z2859,Z7429,Z2859,Z2859⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4030 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u78 Z1548 78),(R Z4964 u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2329,Z5996,Z2329,Z2329⟩,⟨(R u107 Z3044 107),Z7629,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z992,(R (R Z4464 u90 90) u126 126),Z992,Z992⟩,⟨(R u43 Z1801 43),(R Z5305 u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),Z6586,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3299⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3671,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u95 Z1189 95),(R (R (R Z4795 u8 8) u72 72) u84 84),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2043,Z5550,Z2043,Z2043⟩,⟨(R Z2786 u126 126),Z7193,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z345,Z3874,Z345,Z345⟩,⟨(R u92 Z1388 92),(R (R Z4867 u8 8) u72 72),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2232 107),Z5749,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2878,Z7460,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4070 u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1611 95),Z5015,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6302,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3099 124),Z7675,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1070,(R Z4582 u126 126),Z1070,Z1070⟩,⟨Z1867,(R (R Z5347 u84 84) u90 90),Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z6781,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1216,(R (R Z4814 u8 8) u72 72),Z1216,Z1216⟩,⟨(R Z2072 u8 8),(R Z5602 u90 90),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2819,Z7236,Z2819,Z2819⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z3976 u8 8) u72 72),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1487 u31 31),(R (R Z4885 u8 8) u72 72),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u107 Z2269 107),Z5779,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u49 Z2902 49),Z7510,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4192 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1641 16),Z5053,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2495 49),Z6404,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3176,Z7778,Z3176,Z3176⟩⟩,⟨⟨Z1108,Z4708,Z1108,Z1108⟩,⟨Z1889,(R Z5382 u84 84),Z1889,Z1889⟩,⟨(R Z2653 u60 60),Z6823,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R (R Z4749 u8 8) u72 72) u126 126),Z1148,Z1148⟩,⟨(R Z1969 u6 6),(R (R Z5441 u90 90) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2719 113),Z7044,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3794,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1261,(R (R (R (R Z4836 u8 8) u72 72) u90 90) u126 126),Z1261,Z1261⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5646 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,Z7411,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4010 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1523,(R Z4940 u84 84),Z1523,Z1523⟩,⟨(R u109 Z2316 109),(R Z5855 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,Z7577,Z2999,Z2999⟩⟩,⟨⟨Z958,Z4406,Z958,Z958⟩,⟨Z1756,Z5260,Z1756,Z1756⟩,⟨Z2522,Z6490,Z2522,Z2522⟩,⟨Z3267,Z7843,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1177,(R (R Z4783 u8 8) u72 72),Z1177,Z1177⟩,⟨Z2006,(R Z5517 u90 90),Z2006,Z2006⟩,⟨Z2757,Z7139,Z2757,Z2757⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3828,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1325,(R (R Z4853 u8 8) u72 72),Z1325,Z1325⟩,⟨(R u43 Z2214 43),(R Z5707 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2866,Z7433,Z2866,Z2866⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4035 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u95 Z1599 95),Z4975,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 Z2334 45),Z6112,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7639,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z999,Z4482,Z999,Z999⟩,⟨(R u107 Z1827 107),(R (R Z5327 u84 84) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z6599,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3310⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1193,(R (R (R Z4800 u8 8) u72 72) u90 90),Z1193,Z1193⟩,⟨Z2048,Z5567,Z2048,Z2048⟩,⟨Z2796,Z7200,Z2796,Z2796⟩⟩,⟨⟨(R Z349 u72 72),Z3878,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u95 (R u92 Z1392 92) 95),(R (R Z4871 u8 8) u72 72),(R u95 (R u92 Z1392 92) 95),(R u95 (R u92 Z1392 92) 95)⟩,⟨(R u107 Z2236 107),Z5757,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2882,Z7479,Z2882,Z2882⟩⟩,⟨⟨(R u95 Z764 95),Z4088,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1615 95),Z5024,(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6316,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3117 45),Z7683,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1090,(R Z4616 u126 126),Z1090,Z1090⟩,⟨Z1876,(R Z5355 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z6790,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩⟩,⟨⟨⟨Z139,Z3722,Z139,Z139⟩,⟨(R Z1224 u8 8),(R (R Z4818 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2080,(R Z5609 u90 90),Z2080,Z2080⟩,⟨Z2823,Z7246,Z2823,Z2823⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z3987 u8 8) u72 72) u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u95 Z1493 95),(R (R Z4890 u8 8) u72 72),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u107 Z2273 107),Z5785,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2934 113),Z7533,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1653 95),Z5210,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3182,Z7783,Z3182,Z3182⟩⟩,⟨⟨Z1122,(R Z4730 u126 126),Z1122,Z1122⟩,⟨(R u45 Z1904 45),(R Z5396 u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2662 124),Z6838,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R (R Z4770 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u70 Z1979 70),Z5459,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2731,Z7081,Z2731,Z2731⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3810,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1301 u90 90),(R (R Z4840 u8 8) u72 72),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2155,Z5658,Z2155,Z2155⟩,⟨Z2851,Z7418,Z2851,Z2851⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4016 u8 8) u72 72),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1530,(R Z4947 u84 84),Z1530,Z1530⟩,⟨(R u109 Z2321 109),(R Z5864 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3019 43),Z7600,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z979,(R Z4424 u90 90),Z979,Z979⟩,⟨Z1774,Z5268,Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z6530,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1181,Z1181⟩,⟨Z2021,Z5532,Z2021,Z2021⟩,⟨Z2772,Z7143,Z2772,Z2772⟩⟩,⟨⟨Z320,Z3845,Z320,Z320⟩,⟨(R Z1330 u28 28),(R (R Z4858 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2223 43),Z5713,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2870,Z7442,Z2870,Z2870⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 Z1603 95),(R Z4987 u90 90),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u109 Z2357 109),Z6174,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3090 124),Z7654,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z1008,(R Z4506 u126 126),Z1008,Z1008⟩,⟨Z1837,(R Z5334 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6678,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,(R (R Z4804 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2052,Z5577,Z2052,Z2052⟩,⟨Z2808,Z7214,Z2808,Z2808⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u95 Z1397 95),(R (R Z4876 u8 8) u72 72),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2240 107),Z5764,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2886,Z7485,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z784 16),Z4100,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1619 95),Z5032,(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨Z2478,Z6336,Z2478,Z2478⟩,⟨(R u109 Z3147 109),Z7699,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1095,Z4678,Z1095,Z1095⟩,⟨Z1881,(R Z5368 u84 84),Z1881,Z1881⟩,⟨Z2626,Z6800,Z2626,Z2626⟩,Z3465⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3758,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1229,(R (R Z4822 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2087,(R (R Z5615 u90 90) u126 126),Z2087,Z2087⟩,⟨Z2835,Z7260,Z2835,Z2835⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z3995 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1498,(R (R (R Z4896 u8 8) u72 72) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2277 107),Z5792,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2952,Z7537,Z2952,Z2952⟩⟩,⟨⟨Z905,(R Z4290 u84 84),Z905,Z905⟩,⟨(R u92 Z1664 92),Z5217,(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u31 31),Z7787,(R Z3234 u31 31),(R Z3234 u31 31)⟩⟩,⟨⟨Z1128,(R (R Z4736 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u109 Z1931 109),(R Z5404 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2671 124),Z6852,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R (R Z4774 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u70 Z1985 70),Z5494,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2744,Z7091,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z231 65),Z3817,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1306,(R (R Z4844 u8 8) u72 72),Z1306,Z1306⟩,⟨Z2178,Z5668,Z2178,Z2178⟩,⟨Z2855,Z7422,Z2855,Z2855⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4023 u8 8) u72 72),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1540 u14 14),(R Z4953 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2325 109),Z5903,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7619,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4450 u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1781,(R Z5275 u126 126),Z1781,Z1781⟩,⟨(R u49 Z2530 49),Z6578,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u95 Z1185 95),(R (R (R Z4791 u8 8) u72 72) u84 84),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2029,Z5545,Z2029,Z2029⟩,⟨(R Z2782 u126 126),Z7167,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z341,Z3861,Z341,Z341⟩,⟨(R (R Z1382 u28 28) u31 31),(R (R Z4862 u8 8) u72 72),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u107 Z2227 107),(R Z5736 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2874,Z7456,Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4054,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 Z1607 95),Z5002,(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6230,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7658,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z1064,Z4570,Z1064,Z1064⟩,⟨Z1853,(R Z5339 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2577 49),Z6758,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1208,(R (R Z4809 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2060,Z5583,Z2060,Z2060⟩,⟨Z2815,Z7226,Z2815,Z2815⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R (R Z4881 u8 8) u72 72) u126 126),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u43 Z2246 43),Z5774,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2890,Z7501,Z2890,Z2890⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4114 u126 126),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u95 Z1623 95),Z5043,(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R Z2485 u80 80),Z6366,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3169,Z7704,Z3169,Z3169⟩⟩,⟨⟨Z1100,Z4694,Z1100,Z1100⟩,⟨Z1885,(R Z5377 u84 84),Z1885,Z1885⟩,⟨(R Z2649 u60 60),Z6806,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3491⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3763,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4827 u8 8) u72 72) u90 90),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2097 u72 72),(R (R Z5630 u90 90) u126 126),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2839,Z7292,Z2839,Z2839⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4000 u8 8) u72 72) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u95 Z1506 95),(R (R (R Z4903 u8 8) u72 72) u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2301 45),Z5810,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2964,Z7561,Z2964,Z2964⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z4308 u84 84) u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5237 u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2514 113),Z6450,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u95 Z3241 95),Z7791,(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩,⟨⟨(R u70 Z1133 70),(R (R Z4740 u8 8) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1949,(R Z5411 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z6863,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u70 Z1140 70),(R (R Z4745 u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1966 u6 6),(R Z5435 u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2713 113),Z6873,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3773,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z4832 u8 8) u72 72) u90 90),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2102,(R Z5642 u90 90),Z2102,Z2102⟩,⟨Z2844,Z7406,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4007 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,Z4933,Z1519,Z1519⟩,⟨(R u45 Z2312 45),Z5831,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2975 124),Z7574,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z936,Z4382,Z936,Z936⟩,⟨Z1742,Z5253,Z1742,Z1742⟩,⟨(R u113 Z2519 113),Z6480,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3258,Z7833,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3601,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1173 u31 31),(R (R Z4779 u8 8) u72 72),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1990,(R Z5509 u90 90),Z1990,Z1990⟩,⟨Z2754,Z7117,Z2754,Z2754⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3825,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1316,(R (R Z4850 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2206,Z5693,Z2206,Z2206⟩,⟨Z2860,Z7430,Z2860,Z2860⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4031 u8 8) u72 72),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u78 Z1553 78),(R Z4966 u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2330 45),Z6006,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3045 107),Z7632,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z993,(R Z4466 u90 90),Z993,Z993⟩,⟨(R u107 Z1815 107),Z5306,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,(R (R (R (R Z4797 u8 8) u72 72) u84 84) u126 126),Z1190,Z1190⟩,⟨Z2044,Z5554,Z2044,Z2044⟩,⟨Z2787,Z7196,Z2787,Z2787⟩⟩,⟨⟨Z346,Z3875,Z346,Z346⟩,⟨(R u92 Z1389 92),(R (R Z4868 u8 8) u72 72),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2233 107),(R Z5752 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2879,Z7473,Z2879,Z2879⟩⟩,⟨⟨Z724,(R Z4072 u90 90),Z724,Z724⟩,⟨(R u95 Z1612 95),Z5016,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6304,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3105,Z7678,Z3105,Z3105⟩⟩,⟨⟨Z1077,(R Z4584 u126 126),Z1077,Z1077⟩,⟨Z1870,(R (R Z5348 u84 84) u90 90),Z1870,Z1870⟩,⟨(R u113 Z2602 113),Z6784,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1219,(R (R Z4815 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2076,(R (R Z5606 u90 90) u126 126),Z2076,Z2076⟩,⟨Z2820,Z7237,Z2820,Z2820⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z3982 u8 8) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1488 u31 31),(R (R (R Z4887 u8 8) u72 72) u126 126),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u107 Z2270 107),(R Z5781 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2916,Z7511,Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4198,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1645 16),(R Z5056 u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2496 49),Z6406,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3179,Z7779,Z3179,Z3179⟩⟩,⟨⟨Z1110,(R Z4714 u126 126),Z1110,Z1110⟩,⟨Z1890,(R Z5392 u84 84),Z1890,Z1890⟩,⟨(R Z2654 u60 60),Z6824,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1149,(R (R Z4750 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u70 Z1973 70),(R Z5442 u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2720 113),Z7069,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,Z3795,Z194,Z194⟩,⟨Z1267,(R (R (R Z4837 u8 8) u72 72) u90 90),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5648 u90 90) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2848,Z7412,Z2848,Z2848⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4011 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1524,(R Z4943 u84 84),Z1524,Z1524⟩,⟨(R u109 Z2317 109),Z5856,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3011 43),Z7584,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z959,(R Z4414 u126 126),Z959,Z959⟩,⟨Z1768,Z5263,Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z6492,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3268,Z7851,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1178,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1178,Z1178⟩,⟨Z2017,(R (R Z5519 u90 90) u126 126),Z2017,Z2017⟩,⟨Z2759,Z7140,Z2759,Z2759⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3829,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1326,(R (R Z4854 u8 8) u72 72),Z1326,Z1326⟩,⟨(R u43 Z2217 43),Z5709,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2867,Z7435,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4036 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u95 Z1600 95),Z4978,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u45 Z2335 45),Z6118,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3083 124),Z7641,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1001,Z4490,Z1001,Z1001⟩,⟨(R u107 Z1828 107),(R Z5328 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z6600,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u95 Z1194 95),(R (R Z4801 u8 8) u72 72),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2049,(R Z5570 u126 126),Z2049,Z2049⟩,⟨Z2797,Z7201,Z2797,Z2797⟩⟩,⟨⟨(R Z350 u72 72),Z3879,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u95 (R u92 Z1393 92) 95),(R (R Z4872 u8 8) u72 72),(R u95 (R u92 Z1393 92) 95),(R u95 (R u92 Z1393 92) 95)⟩,⟨(R u107 Z2237 107),(R Z5759 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2883,Z7480,Z2883,Z2883⟩⟩,⟨⟨(R u95 Z767 95),Z4090,(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1616 95),(R Z5027 u126 126),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨Z2435,Z6326,Z2435,Z2435⟩,⟨(R u45 Z3121 45),Z7684,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1091,Z4632,Z1091,Z1091⟩,⟨Z1877,(R Z5357 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z6792,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R Z1225 u8 8),(R (R Z4819 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2081,(R Z5611 u90 90),Z2081,Z2081⟩,⟨Z2828,Z7247,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u95 Z1494 95),(R (R (R Z4892 u8 8) u72 72) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5788 u126 126),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u113 Z2937 113),Z7534,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,Z4238,Z883,Z883⟩,⟨(R u95 (R u92 Z1656 92) 95),Z5211,(R u95 (R u92 Z1656 92) 95),(R u95 (R u92 Z1656 92) 95)⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3184,Z7784,Z3184,Z3184⟩⟩,⟨⟨(R u70 Z1124 70),(R Z4732 u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1918 109),(R Z5399 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2665 124),Z6849,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R (R (R Z4771 u8 8) u72 72) u90 90),Z1155,Z1155⟩,⟨Z1981,(R Z5462 u126 126),Z1981,Z1981⟩,⟨Z2734,Z7083,Z2734,Z2734⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3811,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1302 u90 90),(R (R Z4841 u8 8) u72 72),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2175,Z5663,Z2175,Z2175⟩,⟨Z2852,Z7419,Z2852,Z2852⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4018 u8 8) u72 72),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1532,(R Z4948 u84 84),Z1532,Z1532⟩,⟨(R u109 Z2322 109),Z5865,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7601,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z981,(R Z4426 u90 90),Z981,Z981⟩,⟨Z1778,Z5269,Z1778,Z1778⟩,⟨(R u49 Z2527 49),Z6532,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u95 Z1182 95),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2022,Z5537,Z2022,Z2022⟩,⟨Z2773,Z7144,Z2773,Z2773⟩⟩,⟨⟨(R Z321 u8 8),Z3847,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R (R Z4859 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u43 Z2224 43),(R Z5715 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2871,Z7443,Z2871,Z2871⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4046 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u95 Z1604 95),(R (R Z4989 u90 90) u126 126),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6182,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7655,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z1042,(R Z4508 u126 126),Z1042,Z1042⟩,⟨Z1841,(R Z5335 u84 84),Z1841,Z1841⟩,⟨Z2574,Z6690,Z2574,Z2574⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R (R Z4805 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2054,(R Z5579 u126 126),Z2054,Z2054⟩,⟨Z2809,Z7215,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1445 92),(R (R Z4877 u8 8) u72 72),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2241 107),(R Z5766 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2887,Z7488,Z2887,Z2887⟩⟩,⟨⟨(R u16 Z787 16),Z4104,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1620 95),(R Z5034 u126 126),(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨Z2482,Z6346,Z2482,Z2482⟩,⟨(R u109 Z3150 109),Z7700,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1096,(R Z4688 u126 126),Z1096,Z1096⟩,⟨Z1882,(R (R Z5371 u84 84) u126 126),Z1882,Z1882⟩,⟨Z2628,Z6801,Z2628,Z2628⟩,Z3473⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3759,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1231,(R (R (R Z4824 u8 8) u72 72) u126 126),Z1231,Z1231⟩,⟨Z2089,(R Z5616 u90 90),Z2089,Z2089⟩,⟨Z2836,Z7261,Z2836,Z2836⟩⟩,⟨⟨Z512,(R (R Z3996 u8 8) u72 72),Z512,Z512⟩,⟨Z1499,(R (R Z4897 u8 8) u72 72),Z1499,Z1499⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5794 u126 126),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2953,Z7538,Z2953,Z2953⟩⟩,⟨⟨Z906,(R Z4294 u84 84),Z906,Z906⟩,⟨(R u92 Z1669 92),(R Z5220 u126 126),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u31 31),Z7788,(R Z3235 u31 31),(R Z3235 u31 31)⟩⟩,⟨⟨(R u70 Z1129 70),(R (R Z4737 u8 8) u72 72),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1939,(R Z5407 u84 84),Z1939,Z1939⟩,⟨(R Z2677 u84 84),Z6853,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,(R (R Z4775 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1986,Z5499,Z1986,Z1986⟩,⟨Z2748,Z7094,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1312,(R (R Z4845 u8 8) u72 72),Z1312,Z1312⟩,⟨Z2201,(R Z5670 u126 126),Z2201,Z2201⟩,⟨Z2856,Z7423,Z2856,Z2856⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4024 u8 8) u72 72),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1544 u14 14),Z4954,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2326 109),Z5978,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3037 107),Z7623,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4451 u90 90),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1782,Z5276,Z1782,Z1782⟩,⟨(R u49 Z2531 49),Z6580,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1186,Z1186⟩,⟨Z2032,Z5546,Z2032,Z2032⟩,⟨Z2783,Z7189,Z2783,Z2783⟩⟩,⟨⟨Z342,Z3866,Z342,Z342⟩,⟨(R (R Z1383 u28 28) u31 31),(R (R Z4863 u8 8) u72 72),(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨(R u107 Z2228 107),Z5739,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2875,Z7457,Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4056,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1608 95),Z5007,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6232,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7659,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z1065,Z4572,Z1065,Z1065⟩,⟨Z1856,(R (R Z5340 u84 84) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6763,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1210,(R (R (R Z4811 u8 8) u72 72) u126 126),Z1210,Z1210⟩,⟨Z2061,(R Z5588 u90 90),Z2061,Z2061⟩,⟨Z2816,Z7227,Z2816,Z2816⟩⟩,⟨⟨Z459,(R (R Z3973 u8 8) u72 72),Z459,Z459⟩,⟨(R u92 (R (R Z1460 u84 84) u90 90) 92),(R (R Z4882 u8 8) u72 72),(R u92 (R (R Z1460 u84 84) u90 90) 92),(R u92 (R (R Z1460 u84 84) u90 90) 92)⟩,⟨(R u43 Z2247 43),Z5775,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2891,Z7503,Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4116 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1624 95),Z5047,(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R Z2486 u80 80),Z6368,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3171,Z7732,Z3171,Z3171⟩⟩,⟨⟨Z1102,Z4696,Z1102,Z1102⟩,⟨Z1886,(R Z5378 u84 84),Z1886,Z1886⟩,⟨(R Z2650 u60 60),Z6809,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3493⟩⟩,⟨⟨⟨Z176,Z3764,Z176,Z176⟩,⟨(R Z1249 u84 84),(R (R (R Z4828 u8 8) u72 72) u90 90),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2098 u72 72),(R Z5631 u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2840,Z7398,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4002 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u95 Z1507 95),Z4922,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2306 45),(R Z5816 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2965,Z7566,Z2965,Z2965⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z4310 u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5239 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z6458,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u95 Z3244 95),Z7792,(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨Z1134,(R (R Z4741 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1955,(R (R Z5413 u84 84) u126 126),Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z6869,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u70 Z1141 70),(R (R Z4746 u8 8) u72 72),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1967 u6 6),(R Z5438 u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2714 113),Z6875,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3774,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1254,(R (R (R Z4833 u8 8) u72 72) u90 90),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5643 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2845,Z7408,Z2845,Z2845⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4008 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1520,(R Z4938 u84 84),Z1520,Z1520⟩,⟨(R u109 Z2314 109),(R Z5833 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2986 124),Z7575,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z941,Z4398,Z941,Z941⟩,⟨Z1754,Z5254,Z1754,Z1754⟩,⟨(R u113 Z2520 113),Z6482,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3264,Z7834,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1175,(R (R Z4780 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1996,(R Z5510 u90 90),Z1996,Z1996⟩,⟨Z2755,Z7119,Z2755,Z2755⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3826,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1317,(R (R Z4851 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u43 Z2212 43),(R Z5700 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2861,Z7431,Z2861,Z2861⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4032 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1559 78),Z4968,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2331 45),Z6008,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3079 124),Z7634,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z995,(R Z4468 u90 90),Z995,Z995⟩,⟨(R u107 Z1818 107),(R Z5308 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6597,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u95 Z1191 95),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2046,Z5561,Z2046,Z2046⟩,⟨Z2789,Z7197,Z2789,Z2789⟩⟩,⟨⟨(R Z347 u72 72),Z3876,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u92 Z1390 92),(R (R Z4869 u8 8) u72 72),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2234 107),Z5755,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2880,Z7474,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z726 16),Z4076,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u95 Z1613 95),(R Z5019 u126 126),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6306,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3108 45),Z7679,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1082,Z4588,Z1082,Z1082⟩,⟨Z1873,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6787,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1222 u8 8),(R (R Z4816 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2077,(R Z5607 u90 90),Z2077,Z2077⟩,⟨Z2821,Z7239,Z2821,Z2821⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z3983 u8 8) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1489 u31 31),(R (R Z4888 u8 8) u72 72),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5782,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u113 Z2924 113),Z7513,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4202 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1647 u28 28) u31 31),(R (R Z5206 u84 84) u126 126),(R (R Z1647 u28 28) u31 31),(R (R Z1647 u28 28) u31 31)⟩,⟨(R u49 Z2499 49),Z6414,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3180,Z7781,Z3180,Z3180⟩⟩,⟨⟨Z1113,(R Z4716 u126 126),Z1113,Z1113⟩,⟨(R u45 Z1892 45),(R Z5393 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2659 124),Z6828,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1151,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1151,Z1151⟩,⟨Z1975,Z5449,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z7073,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1293,(R (R Z4838 u8 8) u72 72),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5649 u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2849,Z7414,Z2849,Z2849⟩⟩,⟨⟨Z565,(R (R Z4012 u8 8) u72 72),Z565,Z565⟩,⟨Z1526,(R Z4944 u84 84),Z1526,Z1526⟩,⟨(R u109 Z2319 109),(R Z5858 u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3016 43),Z7598,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z960,(R Z4416 u126 126),Z960,Z960⟩,⟨Z1771,Z5264,Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z6498,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u95 Z1179 95),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2018,(R Z5520 u90 90),Z2018,Z2018⟩,⟨Z2763,Z7141,Z2763,Z2763⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3830,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1327,(R (R Z4855 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u43 Z2221 43),Z5711,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2868,Z7438,Z2868,Z2868⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u95 Z1601 95),(R Z4981 u90 90),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u45 Z2337 45),Z6134,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7642,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z1002,Z4494,Z1002,Z1002⟩,⟨(R u107 Z1830 107),(R Z5330 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),Z6642,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,(R (R Z4802 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2050,Z5572,Z2050,Z2050⟩,⟨Z2804,Z7203,Z2804,Z2804⟩⟩,⟨⟨(R Z351 u72 72),Z3880,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u92 Z1394 92),(R (R (R Z4874 u8 8) u72 72) u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2238 107),Z5760,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2884,Z7483,Z2884,Z2884⟩⟩,⟨⟨(R Z772 u80 80),Z4092,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1617 95),Z5028,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u16 Z2455 16),Z6328,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u109 Z3143 109),Z7686,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1093,Z4675,Z1093,Z1093⟩,⟨Z1878,(R Z5358 u84 84),Z1878,Z1878⟩,⟨(R u113 Z2614 113),Z6794,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3439⟩⟩,⟨⟨⟨Z161,Z3735,Z161,Z161⟩,⟨(R Z1226 u8 8),(R (R Z4820 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2083,(R Z5612 u90 90),Z2083,Z2083⟩,⟨Z2833,Z7258,Z2833,Z2833⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z3992 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u95 Z1496 95),(R (R Z4893 u8 8) u72 72),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u107 Z2275 107),Z5789,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2942,Z7535,Z2942,Z2942⟩⟩,⟨⟨Z894,(R Z4246 u126 126),Z894,Z894⟩,⟨(R u95 (R u92 Z1658 92) 95),Z5213,(R u95 (R u92 Z1658 92) 95),(R u95 (R u92 Z1658 92) 95)⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,Z7785,Z3211,Z3211⟩⟩,⟨⟨Z1125,(R (R Z4734 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u109 Z1924 109),(R (R Z5401 u84 84) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,Z6850,Z2666,Z2666⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R (R Z4772 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u70 Z1982 70),Z5473,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2736,Z7086,Z2736,Z2736⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3813,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1304 u90 90),(R (R Z4842 u8 8) u72 72),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,Z5664,Z2176,Z2176⟩,⟨Z2853,Z7420,Z2853,Z2853⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4019 u8 8) u72 72),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1534,(R (R Z4950 u84 84) u126 126),Z1534,Z1534⟩,⟨(R u109 Z2323 109),(R Z5868 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7602,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4428 u90 90),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1779,Z5271,Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6574,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3279⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3635,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u95 Z1183 95),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2025,Z5538,Z2025,Z2025⟩,⟨Z2776,Z7162,Z2776,Z2776⟩⟩,⟨⟨(R Z323 u8 8),Z3848,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1374,(R (R Z4860 u8 8) u72 72),Z1374,Z1374⟩,⟨(R u43 Z2225 43),Z5716,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,Z7454,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4047 u8 8) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u95 Z1605 95),(R Z4990 u90 90),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2360 109),Z6190,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3092 124),Z7656,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1044,Z4538,Z1044,Z1044⟩,⟨Z1849,(R Z5336 u84 84),Z1849,Z1849⟩,⟨Z2575,Z6739,Z2575,Z2575⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1205,(R (R Z4806 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2055,Z5580,Z2055,Z2055⟩,⟨Z2810,Z7218,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z4878 u8 8) u72 72),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u43 Z2243 43),Z5767,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2888,Z7489,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z796 16),Z4106,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1621 95),Z5041,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R Z2483 u80 80),Z6348,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u109 Z3151 109),Z7702,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1097,Z4690,Z1097,Z1097⟩,⟨Z1883,(R Z5374 u84 84),Z1883,Z1883⟩,⟨Z2640,Z6803,Z2640,Z2640⟩,Z3488⟩⟩,⟨⟨⟨Z165,Z3761,Z165,Z165⟩,⟨Z1236,(R (R Z4825 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2092,(R (R Z5623 u90 90) u126 126),Z2092,Z2092⟩,⟨Z2837,Z7263,Z2837,Z2837⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z3998 u8 8) u72 72) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u95 Z1503 95),(R (R (R Z4899 u8 8) u72 72) u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2299 45),Z5798,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2956,Z7552,Z2956,Z2956⟩⟩,⟨⟨Z907,(R Z4296 u84 84),Z907,Z907⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5230,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3236 u31 31),Z7789,(R Z3236 u31 31),(R Z3236 u31 31)⟩⟩,⟨⟨Z1130,(R (R (R Z4738 u8 8) u72 72) u90 90),Z1130,Z1130⟩,⟨Z1943,(R Z5408 u84 84),Z1943,Z1943⟩,⟨Z2681,Z6854,Z2681,Z2681⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R (R Z4776 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u70 Z1987 70),(R Z5501 u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,Z7098,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1313,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1313,Z1313⟩,⟨Z2202,Z5671,Z2202,Z2202⟩,⟨Z2857,Z7425,Z2857,Z2857⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4025 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1545 u14 14),Z4955,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 Z2327 109),Z5982,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3041 107),Z7627,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z988,(R Z4452 u90 90),Z988,Z988⟩,⟨Z1784,Z5298,Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z6582,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3654,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1187,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1187,Z1187⟩,⟨Z2035,Z5547,Z2035,Z2035⟩,⟨(R Z2784 u126 126),Z7190,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨(R (R Z1385 u28 28) u31 31),(R (R Z4864 u8 8) u72 72),(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨(R u107 Z2229 107),Z5743,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2876,Z7458,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z716 78),Z4066,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u95 Z1609 95),(R Z5010 u126 126),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6298,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7673,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z1067,Z4574,Z1067,Z1067⟩,⟨Z1862,(R (R Z5343 u84 84) u90 90),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6779,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1212,(R (R Z4812 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2063,(R Z5593 u90 90),Z2063,Z2063⟩,⟨Z2817,Z7229,Z2817,Z2817⟩⟩,⟨⟨Z469,(R (R Z3974 u8 8) u72 72),Z469,Z469⟩,⟨Z1466,(R (R Z4883 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R Z5777 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2892,Z7506,Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4118,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,Z5050,Z1625,Z1625⟩,⟨(R u49 Z2490 49),Z6398,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3173,Z7776,Z3173,Z3173⟩⟩,⟨⟨Z1104,(R Z4702 u126 126),Z1104,Z1104⟩,⟨Z1887,(R (R Z5380 u84 84) u126 126),Z1887,Z1887⟩,⟨Z2651,Z6812,Z2651,Z2651⟩,Z3495⟩⟩,⟨⟨⟨Z182,Z3765,Z182,Z182⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z4829 u8 8) u72 72) u90 90),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2099 u72 72),(R (R Z5636 u90 90) u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2841,Z7399,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4003 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1509,Z4925,Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z5819,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2968 u60 60),Z7567,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z932 u84 84),Z4350,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5240 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z6460,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u95 Z3246 95),Z7793,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R u70 Z1135 70),(R (R Z4742 u8 8) u72 72),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1960,(R Z5414 u84 84),Z1960,Z1960⟩,⟨(R u49 Z2700 49),Z6870,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,(R (R Z4747 u8 8) u72 72),Z1143,Z1143⟩,⟨(R Z1968 u6 6),(R Z5439 u90 90),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2718 113),Z6883,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3793,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1255,(R (R (R Z4834 u8 8) u72 72) u90 90),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5645 u90 90) u126 126),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2846,Z7410,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4009 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1521,(R (R Z4939 u84 84) u90 90),Z1521,Z1521⟩,⟨(R u109 Z2315 109),(R Z5837 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7576,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z957,Z4402,Z957,Z957⟩,⟨Z1755,(R Z5256 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6486,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3266,Z7837,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u95 Z1176 95),(R (R (R Z4782 u8 8) u72 72) u126 126),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z2003,(R Z5516 u90 90),Z2003,Z2003⟩,⟨Z2756,Z7138,Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3827,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1324,(R (R Z4852 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u43 Z2213 43),Z5701,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2864,Z7432,Z2864,Z2864⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4034 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1567 u90 90) u126 126),Z4974,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2332 45),Z6026,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3080 124),Z7638,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z996,Z4470,Z996,Z996⟩,⟨(R u107 Z1819 107),Z5309,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z6598,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u95 Z1192 95),(R (R Z4799 u8 8) u72 72),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2047,(R Z5564 u126 126),Z2047,Z2047⟩,⟨Z2795,Z7198,Z2795,Z2795⟩⟩,⟨⟨(R Z348 u72 72),Z3877,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u95 (R u92 Z1391 92) 95),(R (R Z4870 u8 8) u72 72),(R u95 (R u92 Z1391 92) 95),(R u95 (R u92 Z1391 92) 95)⟩,⟨(R u107 Z2235 107),Z5756,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2881,Z7475,Z2881,Z2881⟩⟩,⟨⟨(R Z750 u31 31),Z4086,(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u95 Z1614 95),Z5023,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6314,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3115 45),Z7682,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1089,Z4602,Z1089,Z1089⟩,⟨Z1875,(R (R Z5351 u84 84) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6788,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1223,(R (R Z4817 u8 8) u72 72),Z1223,Z1223⟩,⟨Z2078,(R Z5608 u90 90),Z2078,Z2078⟩,⟨Z2822,Z7242,Z2822,Z2822⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z3984 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1490 u31 31),(R (R Z4889 u8 8) u72 72),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2272 107),(R Z5784 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2928 113),Z7532,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4230,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 (R u92 Z1652 92) 95),(R Z5209 u90 90),(R u95 (R u92 Z1652 92) 95),(R u95 (R u92 Z1652 92) 95)⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3181,Z7782,Z3181,Z3181⟩⟩,⟨⟨(R Z1119 u6 6),Z4718,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u45 Z1899 45),(R (R Z5395 u84 84) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,Z6833,Z2660,Z2660⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1152,(R (R Z4769 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u70 Z1976 70),(R Z5452 u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2726 113),Z7078,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1299,(R (R Z4839 u8 8) u72 72),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5652 u90 90) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,Z7417,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4015 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1528,(R Z4946 u84 84),Z1528,Z1528⟩,⟨(R u109 Z2320 109),(R Z5862 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3018 43),Z7599,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z962,(R Z4422 u90 90),Z962,Z962⟩,⟨Z1772,(R Z5266 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6510,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1180,(R (R (R (R Z4786 u8 8) u72 72) u84 84) u90 90),Z1180,Z1180⟩,⟨Z2020,Z5527,Z2020,Z2020⟩,⟨Z2764,Z7142,Z2764,Z2764⟩⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨(R Z1329 u28 28),(R (R (R Z4857 u8 8) u72 72) u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u43 Z2222 43),Z5712,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2869,Z7440,Z2869,Z2869⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 Z1602 95),(R Z4986 u90 90),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2356 109),Z6156,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7653,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z1005,Z4496,Z1005,Z1005⟩,⟨Z1833,(R Z5332 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6674,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R (R Z4803 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2051,Z5573,Z2051,Z2051⟩,⟨Z2807,Z7206,Z2807,Z2807⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R u92 Z1395 92),(R (R Z4875 u8 8) u72 72),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2239 107),Z5763,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2885,Z7484,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z783 16),Z4098,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1618 95),Z5031,(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨Z2456,Z6334,Z2456,Z2456⟩,⟨(R u109 Z3145 109),Z7687,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1094,Z4676,Z1094,Z1094⟩,⟨Z1879,(R (R Z5361 u84 84) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6797,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3460⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1227 u8 8),(R (R Z4821 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2086,(R Z5613 u90 90),Z2086,Z2086⟩,⟨Z2834,Z7259,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z3994 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1497,(R (R Z4894 u8 8) u72 72),Z1497,Z1497⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5790,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2946,Z7536,Z2946,Z2946⟩⟩,⟨⟨Z904,(R Z4276 u84 84),Z904,Z904⟩,⟨(R u92 Z1662 92),Z5216,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2509 113),Z6434,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3232,Z7786,Z3232,Z3232⟩⟩,⟨⟨(R u70 Z1127 70),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1930 109),(R Z5403 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2668 124),Z6851,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,(R (R Z4773 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u70 Z1984 70),Z5483,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2743,Z7089,Z2743,Z2743⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3816,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1305 u90 90),(R (R Z4843 u8 8) u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,Z5667,Z2177,Z2177⟩,⟨Z2854,Z7421,Z2854,Z2854⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4020 u8 8) u72 72),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1537,(R Z4951 u84 84),Z1537,Z1537⟩,⟨(R u109 Z2324 109),(R Z5871 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7604,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4430 u90 90),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1780,Z5273,Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6576,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1184,Z1184⟩,⟨Z2026,(R Z5540 u126 126),Z2026,Z2026⟩,⟨(R Z2781 u126 126),Z7166,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z340,Z3854,Z340,Z340⟩,⟨(R (R Z1381 u28 28) u31 31),(R (R Z4861 u8 8) u72 72),(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨(R u107 Z2226 107),Z5734,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,Z7455,Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4048 u8 8) u72 72),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u95 Z1606 95),(R Z5000 u126 126),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6198,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7657,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z1063,(R Z4546 u126 126),Z1063,Z1063⟩,⟨Z1850,(R (R Z5338 u84 84) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6742,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1206,(R (R Z4808 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2057,(R Z5582 u126 126),Z2057,Z2057⟩,⟨Z2813,Z7223,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z4879 u8 8) u72 72),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u43 Z2244 43),Z5770,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2889,Z7492,Z2889,Z2889⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4108,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u95 Z1622 95),Z5042,(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R Z2484 u80 80),Z6350,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3153 u126 126),Z7703,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1099,Z4692,Z1099,Z1099⟩,⟨Z1884,(R Z5375 u84 84),Z1884,Z1884⟩,⟨Z2647,Z6805,Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3762,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1242,(R (R (R Z4826 u8 8) u72 72) u90 90),Z1242,Z1242⟩,⟨Z2096,(R Z5627 u90 90),Z2096,Z2096⟩,⟨Z2838,Z7264,Z2838,Z2838⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z3999 u8 8) u72 72) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u95 Z1505 95),(R (R Z4900 u8 8) u72 72),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 Z2300 45),(R Z5809 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2963,Z7558,Z2963,Z2963⟩⟩,⟨⟨Z908,(R (R Z4306 u84 84) u126 126),Z908,Z908⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5231,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2513 113),Z6446,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3237 u31 31),Z7790,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u70 Z1131 70),(R (R Z4739 u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1944,(R (R Z5410 u84 84) u126 126),Z1944,Z1944⟩,⟨(R u49 Z2682 49),Z6855,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1169 u31 31),(R (R Z4777 u8 8) u72 72),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u70 Z1988 70),(R Z5504 u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,Z7103,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3821,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1314,(R (R Z4848 u8 8) u72 72),Z1314,Z1314⟩,⟨Z2203,Z5682,Z2203,Z2203⟩,⟨Z2858,Z7428,Z2858,Z2858⟩⟩,⟨⟨Z618,(R (R Z4027 u8 8) u72 72),Z618,Z618⟩,⟨Z1547,Z4961,Z1547,Z1547⟩,⟨(R u109 Z2328 109),Z5994,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3042 107),Z7628,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z990,(R (R Z4462 u90 90) u126 126),Z990,Z990⟩,⟨(R u43 Z1789 43),Z5299,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),Z6584,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3298⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3658,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u95 Z1188 95),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2038,(R Z5549 u126 126),Z2038,Z2038⟩,⟨(R Z2785 u126 126),Z7191,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z344,Z3873,Z344,Z344⟩,⟨(R u95 (R u92 Z1387 92) 95),(R (R (R Z4866 u8 8) u72 72) u126 126),(R u95 (R u92 Z1387 92) 95),(R u95 (R u92 Z1387 92) 95)⟩,⟨(R u107 Z2230 107),Z5746,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2877,Z7459,Z2877,Z2877⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4068,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u95 Z1610 95),Z5012,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6300,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7674,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z1068,Z4576,Z1068,Z1068⟩,⟨Z1866,(R (R Z5346 u84 84) u90 90),Z1866,Z1866⟩,⟨(R u49 Z2590 49),Z6780,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1214,(R (R (R Z4813 u8 8) u72 72) u90 90),Z1214,Z1214⟩,⟨Z2066,(R (R Z5596 u90 90) u126 126),Z2066,Z2066⟩,⟨Z2818,Z7234,Z2818,Z2818⟩⟩,⟨⟨Z475,(R (R Z3975 u8 8) u72 72),Z475,Z475⟩,⟨Z1471,(R (R Z4884 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u43 Z2251 43),Z5778,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2893,Z7507,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4120,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1639 16),(R Z5052 u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2491 49),Z6402,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3174,Z7777,Z3174,Z3174⟩⟩,⟨⟨Z1106,(R Z4704 u126 126),Z1106,Z1106⟩,⟨Z1888,(R Z5381 u84 84),Z1888,Z1888⟩,⟨(R Z2652 u60 60),Z6820,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3767,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1251 u72 72),(R (R (R Z4830 u8 8) u72 72) u90 90),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2100 u72 72),(R Z5638 u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2842,Z7402,Z2842,Z2842⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4004 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,Z4927,Z1510,Z1510⟩,⟨(R u45 Z2310 45),Z5828,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2971,Z7569,Z2971,Z2971⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4352,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5242 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z6474,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u95 Z3252 95),Z7795,(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨(R u70 Z1137 70),(R (R Z4743 u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1964,(R (R Z5417 u84 84) u126 126),Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34246 ok34246)

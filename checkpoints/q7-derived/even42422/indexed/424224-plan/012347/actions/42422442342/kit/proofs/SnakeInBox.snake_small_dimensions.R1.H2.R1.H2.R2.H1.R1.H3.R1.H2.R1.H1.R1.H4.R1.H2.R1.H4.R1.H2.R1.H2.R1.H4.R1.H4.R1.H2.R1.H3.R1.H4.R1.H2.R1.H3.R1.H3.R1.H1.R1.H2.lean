import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31066 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 6886012574026480702) (lf 3589) (lf 3589)) (node (lf 31319216805) (lf 17475986537496) (lf 31319216805) (lf 31319216805)) (node (lf 8740691487) (lf 7895066353897516) (lf 8740691487) (lf 8740691487)) (node (lf 42523) (lf 11289068849166) (lf 42523) (lf 42523))) (node (node (lf 13766479907972) (lf 197939) (lf 13766479907972) (lf 13766479907972)) (node (lf 14914708015) (lf 17068231524376) (lf 14914708015) (lf 14914708015)) (node (lf 50691256) (lf 8950049110786102) (lf 50691256) (lf 50691256)) (node (lf 64346853) (lf 6204153822991396) (lf 64346853) (lf 64346853))) (node (node (lf 9714463336047620) (lf 202083) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 25146779283) (lf 6556821374921758) (lf 25146779283) (lf 25146779283)) (node (lf 8177645701663940) (lf 15349175054344) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 121579) (lf 12666697445414) (lf 121579) (lf 121579))) (node (node (lf 5263726381306497570) (lf 14044987168798) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 16257413687) (lf 15415736559656) (lf 16257413687) (lf 16257413687)) (node (lf 30253882057) (lf 11288263542792) (lf 30253882057) (lf 30253882057)) (node (lf 64349909) (lf 12668290232370) (lf 64349909) (lf 64349909)))) (node (node (node (lf 99975) (lf 199555) (lf 99975) (lf 99975)) (node (lf 5370334616419582986) (lf 12530044393496) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25954186927) (lf 12805191788590) (lf 25954186927) (lf 25954186927)) (node (lf 48719) (lf 13488094214158) (lf 48719) (lf 48719))) (node (node (lf 105099) (lf 212283) (lf 105099) (lf 105099)) (node (lf 23802500751) (lf 17482429013016) (lf 23802500751) (lf 23802500751)) (node (lf 30789702341) (lf 8738943413551162) (lf 30789702341) (lf 30789702341)) (node (lf 61197991) (lf 8385997225615396) (lf 61197991) (lf 61197991))) (node (node (lf 6564361) (lf 209263) (lf 6564361) (lf 6564361)) (node (lf 15717393941) (lf 7261196016713758) (lf 15717393941) (lf 15717393941)) (node (lf 5984586550283113540) (lf 16385203297294) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12885122300288046) (lf 8597104265027626) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 5299825134215644166) (lf 15419380383788) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25952612009) (lf 8738940997632040) (lf 25952612009) (lf 25952612009)) (node (lf 32940337861) (lf 11700580406280) (lf 32940337861) (lf 32940337861)) (node (lf 66973427) (lf 16791476693042) (lf 66973427) (lf 66973427)))) (node (node (node (lf 76421) (lf 211225) (lf 76421) (lf 76421)) (node (lf 16105367754378) (lf 14591904996376) (lf 16105367754378) (lf 16105367754378)) (node (lf 34275683999) (lf 7262022797924398) (lf 34275683999) (lf 34275683999)) (node (lf 54885) (lf 8596276678510612) (lf 54885) (lf 54885))) (node (node (lf 27829018251) (lf 216393) (lf 27829018251) (lf 27829018251)) (node (lf 32123997839) (lf 7892865451577374) (lf 32123997839) (lf 32123997839)) (node (lf 54365831) (lf 7262025213843520) (lf 54365831) (lf 54365831)) (node (lf 61197993) (lf 8597653215539236) (lf 61197993) (lf 61197993))) (node (node (lf 49100435) (lf 213919) (lf 49100435) (lf 49100435)) (node (lf 7664854567) (lf 8951007962242078) (lf 7664854567) (lf 7664854567)) (node (lf 6020685853485732934) (lf 16385210637354) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62773993) (lf 8175853869497386) (lf 62773993) (lf 62773993))) (node (node (lf 6587436581) (lf 13769684058147) (lf 6587436581) (lf 6587436581)) (node (lf 5660817894048293914) (lf 11980288056364) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 111303) (lf 12662653087752) (lf 111303) (lf 111303)) (node (lf 33485089465) (lf 16380765699132) (lf 33485089465) (lf 33485089465)))) (node (node (node (lf 43848327) (lf 197927) (lf 43848327) (lf 43848327)) (node (lf 31855040165) (lf 14043220831256) (lf 31855040165) (lf 31855040165)) (node (lf 17071665) (lf 17480549957684) (lf 17071665) (lf 17071665)) (node (lf 16661580728514) (lf 8597651068055572) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 21258767) (lf 221525) (lf 21258767) (lf 21258767)) (node (lf 25950510765) (lf 6415534129699870) (lf 25950510765) (lf 25950510765)) (node (lf 28104298181) (lf 7895482428857416) (lf 28104298181) (lf 28104298181)) (node (lf 62773995) (lf 8389845516341284) (lf 62773995) (lf 62773995))) (node (node (lf 25443865) (lf 25787400216) (lf 25443865) (lf 25443865)) (node (lf 25683650215) (lf 8948672842192936) (lf 25683650215) (lf 25683650215)) (node (lf 107089) (lf 58523708) (lf 107089) (lf 107089)) (node (lf 124531) (lf 12668021796912) (lf 124531) (lf 124531))) (node (node (lf 7663276553) (lf 17072546181216) (lf 7663276553) (lf 7663276553)) (node (lf 8740173357) (lf 7471616935095340) (lf 8740173357) (lf 8740173357)) (node (lf 31769177) (lf 7331424369671176) (lf 31769177) (lf 31769177)) (node (lf 128699) (lf 16386939738172) (lf 128699) (lf 128699))))) (node (node (node (node (lf 5639) (lf 34290392767) (lf 5639) (lf 5639)) (node (lf 24876765833) (lf 12529507520536) (lf 24876765833) (lf 24876765833)) (node (lf 8471211551) (lf 8739766168229932) (lf 8471211551) (lf 8471211551)) (node (lf 128735) (lf 6204150870201358) (lf 128735) (lf 128735))) (node (node (lf 71179) (lf 211253) (lf 71179) (lf 71179)) (node (lf 14910510631) (lf 14595394670616) (lf 14910510631) (lf 14910510631)) (node (lf 35395) (lf 7895480012938294) (lf 35395) (lf 35395)) (node (lf 64342693) (lf 7330053738222628) (lf 64342693) (lf 64342693))) (node (node (lf 28493292676) (lf 202089) (lf 28493292676) (lf 28493292676)) (node (lf 32528492178) (lf 7471615056047134) (lf 32528492178) (lf 32528492178)) (node (lf 8177645701663880) (lf 15352396292104) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121573) (lf 15965226039334) (lf 121573) (lf 121573))) (node (node (lf 23264053893) (lf 17068644167710) (lf 23264053893) (lf 23264053893)) (node (lf 8739121705) (lf 6767928951204904) (lf 8739121705) (lf 8739121705)) (node (lf 15421268400328) (lf 8385168833792008) (lf 15421268400328) (lf 15421268400328)) (node (lf 64342741) (lf 12668308058162) (lf 64342741) (lf 64342741)))) (node (node (node (lf 13351210519684) (lf 207763) (lf 13351210519684) (lf 13351210519684)) (node (lf 5372024291182003210) (lf 14041878648856) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25954184863) (lf 6767929756511278) (lf 25954184863) (lf 25954184863)) (node (lf 114383) (lf 16374323247118) (lf 114383) (lf 114383))) (node (node (lf 27425576068) (lf 201023) (lf 27425576068) (lf 27425576068)) (node (lf 32124526247) (lf 17072526508056) (lf 32124526247) (lf 32124526247)) (node (lf 7473132551373956) (lf 8739768047278138) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64868007) (lf 12254094320676) (lf 64868007) (lf 64868007))) (node (node (lf 5047131659050690568) (lf 205173) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 7664323093) (lf 8950045889560606) (lf 7664323093) (lf 7664323093)) (node (lf 28105348805) (lf 15348108648484) (lf 28105348805) (lf 28105348805)) (node (lf 62772943) (lf 12667216490538) (lf 62772943) (lf 62772943))) (node (node (lf 31050257063) (lf 26221245492) (lf 31050257063) (lf 31050257063)) (node (lf 25818393768) (lf 7895065817026600) (lf 25818393768) (lf 25818393768)) (node (lf 16796599297220) (lf 8174474916549640) (lf 16796599297220) (lf 16796599297220)) (node (lf 64868023) (lf 15967641958456) (lf 64868023) (lf 64868023)))) (node (node (node (lf 51718789) (lf 218393) (lf 51718789) (lf 51718789)) (node (lf 14642600491) (lf 24441808920) (lf 14642600491) (lf 14642600491)) (node (lf 8950050334534814) (lf 7895891256059950) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 58987) (lf 11702191019028) (lf 58987) (lf 58987))) (node (node (lf 27829026447) (lf 216397) (lf 27829026447) (lf 27829026447)) (node (lf 8386960926004366) (lf 11840970053662) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 14112034373) (lf 8950875086690368) (lf 14112034373) (lf 14112034373)) (node (lf 61197001) (lf 14315683870756) (lf 61197001) (lf 61197001))) (node (node (lf 81439) (lf 215423) (lf 81439) (lf 81439)) (node (lf 8470154775) (lf 8741138678726686) (lf 8470154775) (lf 8470154775)) (node (lf 6020685853350202382) (lf 15971284734000) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62771889) (lf 8177090820087850) (lf 62771889) (lf 62771889))) (node (node (lf 7663276583) (lf 14182435036224) (lf 7663276583) (lf 7663276583)) (node (lf 25684698779) (lf 7259960945171500) (lf 25684698779) (lf 25684698779)) (node (lf 126675) (lf 8316174478635016) (lf 126675) (lf 126675)) (node (lf 17144231350488) (lf 15969252575292) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 52240007) (lf 207143) (lf 52240007) (lf 52240007)) (node (lf 62218925) (lf 17479207775256) (lf 62218925) (lf 62218925)) (node (lf 17331157561) (lf 15420836846644) (lf 17331157561) (lf 17331157561)) (node (lf 27576901) (lf 14313536387092) (lf 27576901) (lf 27576901))) (node (node (lf 41521) (lf 217431) (lf 41521) (lf 41521)) (node (lf 50684591) (lf 7893277768440862) (lf 50684591) (lf 50684591)) (node (lf 28104298121) (lf 7895895282591820) (lf 28104298121) (lf 28104298121)) (node (lf 65920747) (lf 16789597644836) (lf 65920747) (lf 65920747))) (node (node (lf 33305) (lf 26894700568) (lf 33305) (lf 33305)) (node (lf 6697699689188502) (lf 6767379195386920) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 13040393801) (lf 5991119685426184) (lf 13040393801) (lf 13040393801)) (node (lf 64349875) (lf 13492657616944) (lf 64349875) (lf 64349875))) (node (node (lf 23800925861) (lf 11840967949336) (lf 23800925861) (lf 23800925861)) (node (lf 11122667829094444) (lf 6768204365984812) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 31765017) (lf 8316999112361992) (lf 31765017) (lf 31765017)) (node (lf 65922747) (lf 32782739516) (lf 65922747) (lf 65922747))))) (node (node (node (node (lf 34323) (lf 17556546632894) (lf 34323) (lf 34323)) (node (lf 6486041818646664) (lf 14041341775896) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 17062196767) (lf 8739903607184428) (lf 17062196767) (lf 17062196767)) (node (lf 128715) (lf 6274931931766798) (lf 128715) (lf 128715))) (node (node (lf 87691) (lf 210231) (lf 87691) (lf 87691)) (node (lf 8468057615) (lf 14183613110296) (lf 8468057615) (lf 8468057615)) (node (lf 100933) (lf 8951423500331062) (lf 100933) (lf 100933)) (node (lf 27577927) (lf 8596691142857764) (lf 27577927) (lf 27577927))) (node (node (lf 41758355) (lf 200045) (lf 41758355) (lf 41758355)) (node (lf 7664330277) (lf 6768202486936606) (lf 7664330277) (lf 7664330277)) (node (lf 28088907) (lf 28355657736) (lf 28088907) (lf 28088907)) (node (lf 121517) (lf 13079014308902) (lf 121517) (lf 121517))) (node (node (lf 30646816933) (lf 13426111840296) (lf 30646816933) (lf 30646816933)) (node (lf 16255314473) (lf 6768203829113896) (lf 16255314473) (lf 16255314473)) (node (lf 124627) (lf 11425702497288) (lf 124627) (lf 124627)) (node (lf 31780407) (lf 16379155085362) (lf 31780407) (lf 31780407)))) (node (node (node (lf 18092549) (lf 222127) (lf 18092549) (lf 18092549)) (node (lf 25144153739) (lf 17065547159576) (lf 25144153739) (lf 25144153739)) (node (lf 34276212383) (lf 8949635720180782) (lf 34276212383) (lf 34276212383)) (node (lf 33866321) (lf 8319473818849294) (lf 33866321) (lf 33866321))) (node (node (lf 20717063) (lf 198981) (lf 20717063) (lf 20717063)) (node (lf 25681548967) (lf 6133646834028574) (lf 25681548967) (lf 25681548967)) (node (lf 101959) (lf 8952248670928954) (lf 101959) (lf 101959)) (node (lf 16267907625) (lf 8386134664569892) (lf 16267907625) (lf 16267907625))) (node (node (lf 15480331) (lf 213369) (lf 15480331) (lf 15480331)) (node (lf 15719492133) (lf 8739489411272734) (lf 15719492133) (lf 15719492133)) (node (lf 62233291) (lf 15972892200996) (lf 62233291) (lf 62233291)) (node (lf 62770863) (lf 13491852310570) (lf 62770863) (lf 62770863))) (node (node (lf 31052357287) (lf 14182432414774) (lf 31052357287) (lf 31052357287)) (node (lf 17068248624296) (lf 7895340694935592) (lf 17068248624296) (lf 17068248624296)) (node (lf 48729) (lf 12112897269768) (lf 48729) (lf 48729)) (node (lf 17345866345) (lf 24729647160) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 6033927) (lf 217375) (lf 6033927) (lf 6033927)) (node (lf 8200149541) (lf 27400366104) (lf 8200149541) (lf 8200149541)) (node (lf 98881) (lf 12806265531444) (lf 98881) (lf 98881)) (node (lf 124645) (lf 12114507882516) (lf 124645) (lf 124645))) (node (node (lf 14179607584394) (lf 216399) (lf 14179607584394) (lf 14179607584394)) (node (lf 12869165) (lf 7048715393062942) (lf 12869165) (lf 12869165)) (node (lf 10890807817) (lf 8951012525644864) (lf 10890807817) (lf 10890807817)) (node (lf 65393321) (lf 16789594470436) (lf 65393321) (lf 65393321))) (node (node (lf 25677344399) (lf 201089) (lf 25677344399) (lf 25677344399)) (node (lf 24878343847) (lf 6415398032922664) (lf 24878343847) (lf 24878343847)) (node (lf 27836386959) (lf 15972897443896) (lf 27836386959) (lf 27836386959)) (node (lf 62235313) (lf 15965769224234) (lf 62235313) (lf 62235313))) (node (node (lf 14107824679) (lf 17480969944128) (lf 14107824679) (lf 14107824679)) (node (lf 25145726619) (lf 8948810818018348) (lf 25145726619) (lf 25145726619)) (node (lf 102039) (lf 13074970474504) (lf 102039) (lf 102039)) (node (lf 17143959761080) (lf 15970863194172) (lf 17143959761080) (lf 17143959761080)))) (node (node (node (lf 10760713) (lf 203051) (lf 10760713) (lf 10760713)) (node (lf 6589011495) (lf 14593515615256) (lf 6589011495) (lf 6589011495)) (node (lf 17068593) (lf 17488066179124) (lf 17068593) (lf 17068593)) (node (lf 28625445) (lf 13076598389780) (lf 28625445) (lf 28625445))) (node (node (lf 39660179) (lf 207763) (lf 39660179) (lf 39660179)) (node (lf 50684585) (lf 13215362738206) (lf 50684585) (lf 50684585)) (node (lf 28104297097) (lf 8952251355283534) (lf 28104297097) (lf 28104297097)) (node (lf 61707947) (lf 6486041387098150) (lf 61707947) (lf 61707947))) (node (node (lf 18979) (lf 33337176088) (lf 18979) (lf 18979)) (node (lf 8668436978551958) (lf 7893279110618152) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 21273161) (lf 7328125834763272) (lf 21273161) (lf 21273161)) (node (lf 8813030826419378) (lf 16378886649904) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 24876765863) (lf 12803044293656) (lf 24876765863) (lf 24876765863)) (node (lf 97855) (lf 7050091661656108) (lf 97855) (lf 97855)) (node (lf 59093705) (lf 8388192490790920) (lf 59093705) (lf 59093705)) (node (lf 128244) (lf 15968453578814) (lf 128244) (lf 128244))))) (node (node (node (node (lf 75397) (lf 17347428929) (lf 75397) (lf 75397)) (node (lf 8175442375036040) (lf 17065010286616) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 17062190623) (lf 8741140557774892) (lf 17062190623) (lf 17062190623)) (node (lf 25475669) (lf 8386131711779854) (lf 25475669) (lf 25475669))) (node (node (lf 53288587) (lf 220471) (lf 53288587) (lf 53288587)) (node (lf 5444222897855681550) (lf 17482160576536) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 5840188786643076100) (lf 7190831030108218) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27037223) (lf 12116655366180) (lf 27037223) (lf 27037223))) (node (node (lf 48049799) (lf 197999) (lf 48049799) (lf 48049799)) (node (lf 8201201173) (lf 7894102402167838) (lf 8201201173) (lf 8201201173)) (node (lf 54367883) (lf 28357195790) (lf 54367883) (lf 54367883)) (node (lf 17074804303) (lf 12117460672554) (lf 17074804303) (lf 17074804303))) (node (node (lf 85543) (lf 13770112929836) (lf 85543) (lf 85543)) (node (lf 16257413657) (lf 7190828614189096) (lf 16257413657) (lf 16257413657)) (node (lf 6128983214411523140) (lf 8385306272746504) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65400563) (lf 8175854943239218) (lf 65400563) (lf 65400563)))) (node (node (node (lf 70277) (lf 216337) (lf 70277) (lf 70277)) (node (lf 12805221734026) (lf 12805191785496) (lf 12805221734026) (lf 12805221734026)) (node (lf 25684696735) (lf 8738941802938414) (lf 25684696735) (lf 25684696735)) (node (lf 59096280) (lf 6485214337452052) (lf 59096280) (lf 59096280))) (node (node (lf 10615537167) (lf 209221) (lf 10615537167) (lf 10615537167)) (node (lf 32128196267) (lf 7048440515153950) (lf 32128196267) (lf 32128196267)) (node (lf 54366919) (lf 7472856570040384) (lf 54366919) (lf 54366919)) (node (lf 12674634408824872) (lf 6697697108586532) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 95899) (lf 219513) (lf 95899) (lf 95899)) (node (lf 5552520258781471764) (lf 8739764289181726) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 62233285) (lf 29974100006) (lf 62233285) (lf 62233285)) (node (lf 34288293551) (lf 16378081343530) (lf 34288293551) (lf 34288293551))) (node (node (lf 15828877659782) (lf 14594750326842) (lf 15828877659782) (lf 15828877659782)) (node (lf 8471737899) (lf 8740315387177000) (lf 8471737899) (lf 8471737899)) (node (lf 60951) (lf 6486174799520776) (lf 60951) (lf 60951)) (node (lf 6777925770117435480) (lf 13494536666172) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 10235399) (lf 202021) (lf 10235399) (lf 10235399)) (node (lf 23801976485) (lf 34124359704) (lf 23801976485) (lf 23801976485)) (node (lf 17331158589) (lf 13219120837684) (lf 17331158589) (lf 17331158589)) (node (lf 118467) (lf 6908388878345236) (lf 118467) (lf 118467))) (node (node (lf 12852745) (lf 212309) (lf 12852745) (lf 12852745)) (node (lf 12868137) (lf 7893140329486366) (lf 12868137) (lf 12868137)) (node (lf 5912387943877872708) (lf 8741143242129472) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 120427) (lf 8177090014781476) (lf 120427) (lf 120427))) (node (node (lf 15281266961550) (lf 26217568280) (lf 15281266961550) (lf 15281266961550)) (node (lf 25684176535) (lf 7189454224644136) (lf 25684176535) (lf 25684176535)) (node (lf 7825252091006094) (lf 31733897276) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16386971771056) (lf 6486180168229936) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 14105727525) (lf 15420862808142) (lf 14105727525) (lf 14105727525)) (node (lf 17205419664538) (lf 13766999697452) (lf 17205419664538) (lf 17205419664538)) (node (lf 25473621) (lf 16236078462984) (lf 25473621) (lf 25473621)) (node (lf 33355323) (lf 16248963387452) (lf 33355323) (lf 33355323)))) (node (node (node (lf 4758337233296296964) (lf 198961) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8468586023) (lf 14044563013656) (lf 8468586023) (lf 8468586023)) (node (lf 5769115597764849712) (lf 8949636793922614) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 62247653) (lf 11429460593700) (lf 62247653) (lf 62247653))) (node (node (lf 76309) (lf 218465) (lf 76309) (lf 76309)) (node (lf 5514450355327091730) (lf 14589757515806) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31329723081) (lf 14521856968712) (lf 31329723081) (lf 31329723081)) (node (lf 12814616116631596) (lf 8597241167111206) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 84517) (lf 13423693290526) (lf 84517) (lf 84517)) (node (lf 7664855577) (lf 13216704915496) (lf 7664855577) (lf 7664855577)) (node (lf 30253883085) (lf 5851894024521736) (lf 30253883085) (lf 30253883085)) (node (lf 13096848487663668) (lf 13492673349680) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 31321313959) (lf 14177439071256) (lf 31321313959) (lf 31321313959)) (node (lf 17062723131) (lf 7894516598079532) (lf 17062723131) (lf 17062723131)) (node (lf 48733) (lf 8389841758244872) (lf 48733) (lf 48733)) (node (lf 130687) (lf 8319481066606660) (lf 130687) (lf 130687)))))) (node (node (node (node (node (lf 5637) (lf 6886012573489609790) (lf 5637) (lf 5637)) (node (lf 24874666633) (lf 11842310131736) (lf 24874666633) (lf 24874666633)) (node (lf 17062723119) (lf 8739491290320940) (lf 17062723119) (lf 17062723119)) (node (lf 63051) (lf 8314800894396430) (lf 63051) (lf 63051))) (node (node (lf 13766479907972) (lf 199987) (lf 13766479907972) (lf 13766479907972)) (node (lf 14911036943) (lf 17480549957656) (lf 14911036943) (lf 14911036943)) (node (lf 50691248) (lf 8739492632498230) (lf 50691248) (lf 50691248)) (node (lf 62245573) (lf 6274522567693348) (lf 62245573) (lf 62245573))) (node (node (lf 9716666117399556) (lf 207203) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 32664022707) (lf 6767927609027614) (lf 32664022707) (lf 32664022707)) (node (lf 7614145052117128) (lf 28355622920) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248653) (lf 13078997006374) (lf 62248653) (lf 62248653))) (node (node (lf 5263725831013024772) (lf 14182426123294) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 7664849433) (lf 17065010292776) (lf 7664849433) (lf 7664849433)) (node (lf 54893257) (lf 7329637663262728) (lf 54893257) (lf 54893257)) (node (lf 65399525) (lf 8175442626375730) (lf 65399525) (lf 65399525)))) (node (node (node (lf 75403) (lf 201607) (lf 75403) (lf 75403)) (node (lf 5372024291182269986) (lf 12804923349016) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25954186911) (lf 13217510221870) (lf 25954186911) (lf 25954186911)) (node (lf 65119) (lf 14312731080718) (lf 65119) (lf 65119))) (node (node (lf 88709) (lf 198973) (lf 88709) (lf 88709)) (node (lf 32124526251) (lf 15421642156056) (lf 32124526251) (lf 32124526251)) (node (lf 30791799493) (lf 8950049647657018) (lf 30791799493) (lf 30791799493)) (node (lf 64872167) (lf 8597103459721252) (lf 64872167) (lf 64872167))) (node (node (lf 14955029) (lf 218023) (lf 14955029) (lf 14955029)) (node (lf 8202250789) (lf 7472302250819614) (lf 8202250789) (lf 8202250789)) (node (lf 11687544482993220) (lf 12251956012052) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12886153764576302) (lf 12117478498346) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 5299825683971458054) (lf 13426113413166) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33470902967) (lf 8950047231737896) (lf 33470902967) (lf 33470902967)) (node (lf 29181184661) (lf 6696731277808648) (lf 29181184661) (lf 29181184661)) (node (lf 64874167) (lf 13081412925496) (lf 64874167) (lf 64874167)))) (node (node (node (lf 84613) (lf 213273) (lf 84613) (lf 84613)) (node (lf 88621) (lf 15416541862936) (lf 88621) (lf 88621)) (node (lf 34275679903) (lf 7895341500241966) (lf 34275679903) (lf 34275679903)) (node (lf 58981) (lf 11289891981332) (lf 58981) (lf 58981))) (node (node (lf 23529856647) (lf 211277) (lf 23529856647) (lf 23529856647)) (node (lf 32128196239) (lf 8737290388000798) (lf 32128196239) (lf 32128196239)) (node (lf 60657287) (lf 7473131447949376) (lf 60657287) (lf 60657287)) (node (lf 33481412297) (lf 12666429009956) (lf 33481412297) (lf 33481412297))) (node (node (lf 49100427) (lf 210303) (lf 49100427) (lf 49100427)) (node (lf 8470687271) (lf 7895889108576286) (lf 8470687271) (lf 8470687271)) (node (lf 6020121941324106766) (lf 12255710962736) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62773969) (lf 13079551179818) (lf 62773969) (lf 62773969))) (node (node (lf 7661178405) (lf 13769684059712) (lf 7661178405) (lf 7661178405)) (node (lf 5660817894048289818) (lf 6767379732257836) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126681) (lf 6697693350490120) (lf 126681) (lf 126681)) (node (lf 33484559033) (lf 16793084132412) (lf 33484559033) (lf 33484559033)))) (node (node (node (lf 52236935) (lf 200999) (lf 52236935) (lf 52236935)) (node (lf 62216875) (lf 14592978742296) (lf 62216875) (lf 62216875)) (node (lf 17331158577) (lf 15420031537204) (lf 17331158577) (lf 17331158577)) (node (lf 117349) (lf 12664281526292) (lf 117349) (lf 117349))) (node (node (lf 25097) (lf 210263) (lf 25097) (lf 25097)) (node (lf 46489261) (lf 6556271619103774) (lf 46489261) (lf 46489261)) (node (lf 31325523653) (lf 8951013599386696) (lf 31325523653) (lf 31325523653)) (node (lf 65919723) (lf 15964963917860) (lf 65919723) (lf 65919723))) (node (node (lf 33311) (lf 26222821400) (lf 33311) (lf 33311)) (node (lf 24608853655) (lf 11979751185448) (lf 24608853655) (lf 24608853655)) (node (lf 10892384841) (lf 16385215880254) (lf 10892384841) (lf 10892384841)) (node (lf 30729779) (lf 8175442357940272) (lf 30729779) (lf 30729779))) (node (node (lf 14107828777) (lf 17484863044704) (lf 14107828777) (lf 14107828777)) (node (lf 8202775085) (lf 7893829403307052) (lf 8202775085) (lf 8202775085)) (node (lf 25473561) (lf 8175849306094600) (lf 25473561) (lf 25473561)) (node (lf 66975475) (lf 16799258171452) (lf 66975475) (lf 66975475))))) (node (node (node (node (lf 9735) (lf 17557085609182) (lf 9735) (lf 9735)) (node (lf 31321318057) (lf 12804386476056) (lf 31321318057) (lf 31321318057)) (node (lf 17062196791) (lf 8950872402335788) (lf 17062196791) (lf 17062196791)) (node (lf 114331) (lf 11701385712654) (lf 114331) (lf 114331))) (node (node (lf 11279883) (lf 212277) (lf 11279883) (lf 11279883)) (node (lf 8468059663) (lf 15420031537176) (lf 8468059663) (lf 8468059663)) (node (lf 101059) (lf 8739904949361718) (lf 101059) (lf 101059)) (node (lf 60132005) (lf 8174478674646052) (lf 60132005) (lf 60132005))) (node (node (lf 8139287) (lf 207209) (lf 8139287) (lf 8139287)) (node (lf 32529540754) (lf 7893827524258846) (lf 32529540754) (lf 32529540754)) (node (lf 8177645701662856) (lf 15971274248200) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62245581) (lf 16240104994854) (lf 62245581) (lf 62245581))) (node (node (lf 30781297317) (lf 17480961031198) (lf 30781297317) (lf 30781297317)) (node (lf 8739121689) (lf 7893828866436136) (lf 8739121689) (lf 8739121689)) (node (lf 43603) (lf 11288281368584) (lf 43603) (lf 43603)) (node (lf 17075377129684) (lf 13080607619122) (lf 17075377129684) (lf 17075377129684)))) (node (node (node (lf 68101) (lf 209815) (lf 68101) (lf 68101)) (node (lf 25144679083) (lf 14179318126616) (lf 25144679083) (lf 25144679083)) (node (lf 34276212407) (lf 7893829671742510) (lf 34276212407) (lf 34276212407)) (node (lf 130783) (lf 19092502542) (lf 130783) (lf 130783))) (node (node (lf 73231) (lf 209815) (lf 73231) (lf 73231)) (node (lf 25682075279) (lf 17484844941336) (lf 25682075279) (lf 25682075279)) (node (lf 8036082504795268) (lf 7895480549809210) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 60657319) (lf 6697284791723044) (lf 60657319) (lf 60657319))) (node (node (lf 79387) (lf 207221) (lf 79387) (lf 79387)) (node (lf 15718443557) (lf 7191377027829790) (lf 15718443557) (lf 15718443557)) (node (lf 54893259) (lf 15349182394404) (lf 54893259) (lf 54893259)) (node (lf 62772911) (lf 8316179042037802) (lf 62772911) (lf 62772911))) (node (node (lf 24606232199) (lf 26222821428) (lf 24606232199) (lf 24606232199)) (node (lf 17068248624296) (lf 8739490753450024) (lf 17068248624296) (lf 17068248624296)) (node (lf 14872050501780) (lf 8315212405953544) (lf 14872050501780) (lf 14872050501780)) (node (lf 8953906156129462) (lf 16242520913976) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 51726981) (lf 220441) (lf 51726981) (lf 51726981)) (node (lf 8199099941) (lf 24979728408) (lf 8199099941) (lf 8199099941)) (node (lf 8950050334530718) (lf 8741140826210350) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 6381115388755739682) (lf 11702208844820) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 11978432910470) (lf 210255) (lf 11978432910470) (lf 11978432910470)) (node (lf 8386960926002318) (lf 6415396690745374) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 9816541705) (lf 7473268886903872) (lf 9816541705) (lf 9816541705)) (node (lf 61196969) (lf 15964957603876) (lf 61196969) (lf 61196969))) (node (node (lf 16530959) (lf 217471) (lf 16530959) (lf 16530959)) (node (lf 5588619561984091158) (lf 8952244912832542) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 28105873039) (lf 15972895346736) (lf 28105873039) (lf 28105873039)) (node (lf 62759601) (lf 8317828309491754) (lf 62759601) (lf 62759601))) (node (node (lf 6587436553) (lf 14594751899712) (lf 6587436553) (lf 6587436553)) (node (lf 33738815155) (lf 7471067179277356) (lf 33738815155) (lf 33738815155)) (node (lf 108183) (lf 8386543223336968) (lf 108183) (lf 108183)) (node (lf 17144231350456) (lf 16244131530812) (lf 17144231350456) (lf 17144231350456)))) (node (node (node (lf 43855495) (lf 208167) (lf 43855495) (lf 43855495)) (node (lf 62216869) (lf 13219120837656) (lf 62216869) (lf 62216869)) (node (lf 17070641) (lf 15421642156084) (lf 17070641) (lf 17070641)) (node (lf 27576869) (lf 16237689075732) (lf 27576869) (lf 27576869))) (node (node (lf 18702447680520) (lf 218455) (lf 18702447680520) (lf 18702447680520)) (node (lf 25950509737) (lf 8948808938970142) (lf 25950509737) (lf 25950509737)) (node (lf 31325523593) (lf 8740320219015244) (lf 31325523593) (lf 31325523593)) (node (lf 62772939) (lf 6204154091426854) (lf 62772939) (lf 62772939))) (node (node (lf 49689) (lf 27431573528) (lf 49689) (lf 49689)) (node (lf 8668436978558118) (lf 7048854174194728) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 21274185) (lf 6483700898339848) (lf 21274185) (lf 21274185)) (node (lf 65924851) (lf 14317294483504) (lf 65924851) (lf 65924851))) (node (node (lf 24874667685) (lf 11978407427096) (lf 24874667685) (lf 24874667685)) (node (lf 21723960603692) (lf 7049679344792620) (lf 21723960603692) (lf 21723960603692)) (node (lf 59093717) (lf 13487304640520) (lf 59093717) (lf 59093717)) (node (lf 65918651) (lf 7331843934292030) (lf 65918651) (lf 65918651))))) (node (node (node (node (lf 4650039322884967428) (lf 8989227831901374) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8175442375036068) (lf 14178781253656) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 8470158879) (lf 7895890987624492) (lf 8470158879) (lf 8470158879)) (node (lf 104091) (lf 12113702576142) (lf 104091) (lf 104091))) (node (node (lf 104075) (lf 213303) (lf 104075) (lf 104075)) (node (lf 14914706983) (lf 14595931543576) (lf 14914706983) (lf 14914706983)) (node (lf 11428729413) (lf 8741141899952182) (lf 11428729413) (lf 11428729413)) (node (lf 27577895) (lf 11704356328484) (lf 27577895) (lf 27577895))) (node (node (lf 48049811) (lf 203117) (lf 48049811) (lf 48049811)) (node (lf 7664330261) (lf 7049677465744414) (lf 7664330261) (lf 7664330261)) (node (lf 20223499) (lf 29966270472) (lf 20223499) (lf 20223499)) (node (lf 62245581) (lf 8389845784776742) (lf 62245581) (lf 62245581))) (node (node (lf 15691170269828) (lf 14182428744744) (lf 15691170269828) (lf 15691170269828)) (node (lf 16255314457) (lf 7894103744345128) (lf 16255314457) (lf 16255314457)) (node (lf 108179) (lf 7329775102217224) (lf 108179) (lf 108179)) (node (lf 33353331) (lf 16791473518642) (lf 33353331) (lf 33353331)))) (node (node (node (lf 9710085) (lf 206089) (lf 9710085) (lf 9710085)) (node (lf 31590275755) (lf 17477865592856) (lf 31590275755) (lf 31590275755)) (node (lf 25684700847) (lf 7190829419495470) (lf 25684700847) (lf 25684700847)) (node (lf 6345578553394901072) (lf 5992633124538388) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 12336655) (lf 200005) (lf 12336655) (lf 12336655)) (node (lf 23533014671) (lf 11566092144670) (lf 23533014671) (lf 23533014671)) (node (lf 20746823) (lf 8953897938382906) (lf 20746823) (lf 20746823)) (node (lf 12674634408839208) (lf 8597240898675748) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 81563) (lf 214393) (lf 81563) (lf 81563)) (node (lf 15719492117) (lf 8950595645378590) (lf 15719492117) (lf 15719492117)) (node (lf 31864494789) (lf 16247770109988) (lf 31864494789) (lf 31864494789)) (node (lf 66969295) (lf 14316489177130) (lf 66969295) (lf 66969295))) (node (node (lf 31052353159) (lf 15419383005238) (lf 31052353159) (lf 31052353159)) (node (lf 33336423080) (lf 8950871865464872) (lf 33336423080) (lf 33336423080)) (node (lf 45591) (lf 7330462296989704) (lf 45591) (lf 45591)) (node (lf 17345866297) (lf 8316593237949496) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 10228231) (lf 218399) (lf 10228231) (lf 10228231)) (node (lf 14642600485) (lf 28476205080) (lf 14642600485) (lf 14642600485)) (node (lf 8740698681) (lf 13218583964724) (lf 8740698681) (lf 8740698681)) (node (lf 117443) (lf 6486176410133524) (lf 117443) (lf 117443))) (node (node (lf 14179607584390) (lf 218447) (lf 14179607584390) (lf 14179607584390)) (node (lf 12869161) (lf 7189452882466846) (lf 12869161) (lf 12869161)) (node (lf 14116229701) (lf 7895893671979072) (lf 14116229701) (lf 14116229701)) (node (lf 61182633) (lf 22045292580) (lf 61182633) (lf 61182633))) (node (node (lf 15277104901262) (lf 209281) (lf 15277104901262) (lf 15277104901262)) (node (lf 24878343831) (lf 6556135522326568) (lf 24878343831) (lf 24878343831)) (node (lf 32132404879) (lf 28371355708) (lf 32132404879) (lf 32132404879)) (node (lf 61186737) (lf 8390121199556650) (lf 61186737) (lf 61186737))) (node (node (lf 14103629321) (lf 17069324955720) (lf 14103629321) (lf 14103629321)) (node (lf 33737762475) (lf 12530044397612) (lf 33737762475) (lf 33737762475)) (node (lf 126615) (lf 13487288907784) (lf 126615) (lf 126615)) (node (lf 128635) (lf 16245742149692) (lf 128635) (lf 128635)))) (node (node (node (lf 19149321) (lf 204075) (lf 19149321) (lf 19149321)) (node (lf 8468586027) (lf 15418152481816) (lf 8468586027) (lf 8468586027)) (node (lf 17331155505) (lf 6768205708162102) (lf 17331155505) (lf 17331155505)) (node (lf 30722629) (lf 5992772710976548) (lf 30722629) (lf 30722629))) (node (node (lf 47000211) (lf 211297) (lf 47000211) (lf 47000211)) (node (lf 13217941772456) (lf 13765120649246) (lf 13217941772456) (lf 13217941772456)) (node (lf 31329718981) (lf 8741145926484052) (lf 31329718981) (lf 31329718981)) (node (lf 121453) (lf 12116923801638) (lf 121453) (lf 121453))) (node (node (lf 20003) (lf 34142485528) (lf 20003) (lf 20003)) (node (lf 94777) (lf 8737704047041576) (lf 94777) (lf 94777)) (node (lf 25469517) (lf 9776452869128) (lf 25469517) (lf 25469517)) (node (lf 125557) (lf 16791205083184) (lf 125557) (lf 125557))) (node (node (lf 23800925833) (lf 13215362726936) (lf 23800925833) (lf 23800925833)) (node (lf 8740697655) (lf 7190829151060012) (lf 8740697655) (lf 8740697655)) (node (lf 65389273) (lf 8599298724896776) (lf 65389273) (lf 65389273)) (node (lf 128236) (lf 16380770442302) (lf 128236) (lf 128236))))) (node (node (node (node (lf 99973) (lf 17345856065) (lf 99973) (lf 99973)) (node (lf 8175442375035016) (lf 17477328719896) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 5730834862954798110) (lf 8952246791880748) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 25475661) (lf 12663458394126) (lf 25475661) (lf 25475661))) (node (node (lf 44906123) (lf 198969) (lf 44906123) (lf 44906123)) (node (lf 5444222897855679502) (lf 14596199980056) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 5840189336398889988) (lf 7261199774810170) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62771943) (lf 7330466055086116) (lf 62771943) (lf 62771943))) (node (node (lf 12528190825606) (lf 201071) (lf 12528190825606) (lf 12528190825606)) (node (lf 15719492147) (lf 8949633572697118) (lf 15719492147) (lf 15719492147)) (node (lf 8247326714725514) (lf 29967808526) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074789935) (lf 7330466860392490) (lf 17074789935) (lf 17074789935))) (node (node (lf 7394316839) (lf 14182429793324) (lf 7394316839) (lf 7394316839)) (node (lf 16255308313) (lf 7261197358891048) (lf 16255308313) (lf 16255308313)) (node (lf 6128138514200037396) (lf 11425720323080) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66974455) (lf 13080624921650) (lf 66974455) (lf 66974455)))) (node (node (node (lf 39129733) (lf 220433) (lf 39129733) (lf 39129733)) (node (lf 16105367754923) (lf 13217510218776) (lf 16105367754923) (lf 16105367754923)) (node (lf 34275686063) (lf 8950048037044270) (lf 34275686063) (lf 34275686063)) (node (lf 59096272) (lf 11289874155540) (lf 59096272) (lf 59096272))) (node (node (lf 4866635143709463558) (lf 211273) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 32123999887) (lf 7189178004557854) (lf 32123999887) (lf 32123999887)) (node (lf 60658375) (lf 7895069038252096) (lf 60658375) (lf 60658375)) (node (lf 12674634408300584) (lf 8175440747327524) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 41760403) (lf 221561) (lf 41760403) (lf 41760403)) (node (lf 5552519983500118036) (lf 8950870523287582) (lf 5552519983500118036) (lf 5552519983500118036)) (node (lf 16245767640260) (lf 15348110221354) (lf 16245767640260) (lf 16245767640260)) (node (lf 34288291503) (lf 16790399776810) (lf 34288291503) (lf 34288291503))) (node (node (lf 15829951401606) (lf 15419384053818) (lf 15829951401606) (lf 15829951401606)) (node (lf 8202774059) (lf 8741140020903976) (lf 8202774059) (lf 8202774059)) (node (lf 6165082517612825622) (lf 12250336224264) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6777925770117427256) (lf 14319173532732) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 18632199) (lf 204069) (lf 18632199) (lf 18632199)) (node (lf 46488235) (lf 12806265531416) (lf 46488235) (lf 46488235)) (node (lf 8740696625) (lf 15418152481844) (lf 8740696625) (lf 8740696625)) (node (lf 124651) (lf 7330601346556948) (lf 124651) (lf 124651))) (node (node (lf 21241353) (lf 214357) (lf 21241353) (lf 21241353)) (node (lf 17064493) (lf 8737565265909790) (lf 17064493) (lf 17064493)) (node (lf 5911824443228325896) (lf 8952249476235328) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29153899) (lf 8317827504185380) (lf 29153899) (lf 29153899))) (node (node (lf 7824008685366414) (lf 26218093592) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33201943223) (lf 7470929203451944) (lf 33201943223) (lf 33201943223)) (node (lf 8389164252632206) (lf 33596988) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32005791920) (lf 12255704933424) (lf 32005791920) (lf 32005791920))) (node (node (lf 7661177353) (lf 17070130262094) (lf 7661177353) (lf 7661177353)) (node (lf 17205419660442) (lf 15416273430572) (lf 17205419660442) (lf 17205419660442)) (node (lf 23374409) (lf 16373517940744) (lf 23374409) (lf 23374409)) (node (lf 130811) (lf 16386402865212) (lf 130811) (lf 130811)))) (node (node (node (lf 27022135943) (lf 201009) (lf 27022135943) (lf 27022135943)) (node (lf 6589009423) (lf 14182002491416) (lf 6589009423) (lf 6589009423)) (node (lf 25954185905) (lf 7190830493237302) (lf 25954185905) (lf 25954185905)) (node (lf 64344805) (lf 8174203796737060) (lf 64344805) (lf 64344805))) (node (node (lf 11422411283) (lf 220075) (lf 11422411283) (lf 11422411283)) (node (lf 5516420955310679586) (lf 15414394382366) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 29180138121) (lf 15346490689544) (lf 29180138121) (lf 29180138121)) (node (lf 25028547090476) (lf 12666679619622) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 7125357093) (lf 13425303909406) (lf 7125357093) (lf 7125357093)) (node (lf 16255315509) (lf 13766462826536) (lf 16255315509) (lf 16255315509)) (node (lf 54894285) (lf 5992631513925640) (lf 54894285) (lf 54894285)) (node (lf 13096641922902068) (lf 8319478382252080) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 31317118601) (lf 14589757504536) (lf 31317118601) (lf 31317118601)) (node (lf 8740695599) (lf 8738941534502956) (lf 8740695599) (lf 8740695599)) (node (lf 63069) (lf 15961205821448) (lf 63069) (lf 63069)) (node (lf 17347436095) (lf 15969258885188) (lf 17347436095) (lf 17347436095)))))) (node (node (node (node (node (lf 9733) (lf 6885977045520137278) (lf 9733) (lf 9733)) (node (lf 31321313957) (lf 11979749609496) (lf 31321313957) (lf 31321313957)) (node (lf 17062723103) (lf 8950597524426796) (lf 17062723103) (lf 17062723103)) (node (lf 63003) (lf 11426507803662) (lf 63003) (lf 63003))) (node (node (lf 26887656070) (lf 202035) (lf 26887656070) (lf 26887656070)) (node (lf 8468059687) (lf 14045636759576) (lf 8468059687) (lf 8468059687)) (node (lf 25953923248) (lf 7895342573983798) (lf 25953923248) (lf 25953923248)) (node (lf 62245541) (lf 6485628801799204) (lf 62245541) (lf 62245541))) (node (node (lf 55913107) (lf 199017) (lf 55913107) (lf 55913107)) (node (lf 25012299410) (lf 7049402587835422) (lf 25012299410) (lf 25012299410)) (node (lf 8177095005538440) (lf 29966235656) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248621) (lf 13491315439654) (lf 62248621) (lf 62248621))) (node (node (lf 5263726380768838660) (lf 14594742986782) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16255315497) (lf 17477328726056) (lf 16255315497) (lf 16255315497)) (node (lf 59089613) (lf 8174062599686152) (lf 59089613) (lf 59089613)) (node (lf 65399509) (lf 8386548860481586) (lf 65399509) (lf 65399509)))) (node (node (node (lf 99979) (lf 203659) (lf 99979) (lf 99979)) (node (lf 5372023466279846922) (lf 13217241782296) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34276212411) (lf 15416541866030) (lf 34276212411) (lf 34276212411)) (node (lf 48671) (lf 15962004813838) (lf 48671) (lf 48671))) (node (node (lf 105093) (lf 199997) (lf 105093) (lf 105093)) (node (lf 25682075303) (lf 17070915889176) (lf 25682075303) (lf 25682075303)) (node (lf 28641168005) (lf 8739493169369146) (lf 28641168005) (lf 28641168005)) (node (lf 62770887) (lf 12116673191972) (lf 62770887) (lf 62770887))) (node (node (lf 7656974857) (lf 212339) (lf 7656974857) (lf 7656974857)) (node (lf 8202250773) (lf 7894514719031326) (lf 8202250773) (lf 8202250773)) (node (lf 11688645606021706) (lf 15347303339044) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12886153763527726) (lf 12254899627050) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 5299825684776764422) (lf 14182430317614) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33468804777) (lf 7191378370007080) (lf 33468804777) (lf 33468804777)) (node (lf 32940337813) (lf 6907837511914504) (lf 32940337813) (lf 32940337813)) (node (lf 66973415) (lf 13493731358776) (lf 66973415) (lf 66973415)))) (node (node (node (lf 100997) (lf 214297) (lf 100997) (lf 100997)) (node (lf 6588487205) (lf 17065815596056) (lf 6588487205) (lf 6588487205)) (node (lf 6768549873409182) (lf 7895478939196462) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 54887) (lf 6204151675507732) (lf 54887) (lf 54887))) (node (node (lf 27824823943) (lf 212301) (lf 27824823943) (lf 27824823943)) (node (lf 8386960926004390) (lf 8948396622106654) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 8106588688450694) (lf 7895343916161088) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31333388969) (lf 13078728570916) (lf 31333388969) (lf 31333388969))) (node (node (lf 79509) (lf 211867) (lf 79509) (lf 79509)) (node (lf 8470160935) (lf 8740314044999710) (lf 8470160935) (lf 8470160935)) (node (lf 6020685853485732878) (lf 28366108720) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62773937) (lf 7331841249937450) (lf 62773937) (lf 62773937))) (node (node (lf 5513169417) (lf 13770118172736) (lf 5513169417) (lf 5513169417)) (node (lf 5660817893911712794) (lf 7048854711065644) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 111255) (lf 7331012052807688) (lf 111255) (lf 111255)) (node (lf 33484550841) (lf 25534954556) (lf 33484550841) (lf 33484550841)))) (node (node (node (lf 39657095) (lf 202023) (lf 39657095) (lf 39657095)) (node (lf 46488229) (lf 15417615608856) (lf 46488229) (lf 46488229)) (node (lf 8740172337) (lf 17069305270324) (lf 8740172337) (lf 8740172337)) (node (lf 28627557) (lf 13076581087252) (lf 28627557) (lf 28627557))) (node (node (lf 41481) (lf 213335) (lf 41481) (lf 41481)) (node (lf 25950510761) (lf 6767377853209630) (lf 25950510761) (lf 25950510761)) (node (lf 27030030985) (lf 8741144315871304) (lf 27030030985) (lf 27030030985)) (node (lf 62248651) (lf 8390120394250276) (lf 62248651) (lf 62248651))) (node (node (lf 49695) (lf 26862437912) (lf 49695) (lf 49695)) (node (lf 25683644055) (lf 6415535471877160) (lf 25683644055) (lf 25683644055)) (node (lf 13040393805) (lf 31193890920) (lf 13040393805) (lf 13040393805)) (node (lf 6669628066400871474) (lf 8316179847344176) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 14105727497) (lf 17488084270200) (lf 14105727497) (lf 14105727497)) (node (lf 8740170285) (lf 8738254339730476) (lf 8740170285) (lf 8740170285)) (node (lf 31765065) (lf 7331836686534664) (lf 31765065) (lf 31765065)) (node (lf 66975467) (lf 31708993596) (lf 66975467) (lf 66975467))))) (node (node (node (node (lf 9739) (lf 17557085600958) (lf 9739) (lf 9739)) (node (lf 31319216777) (lf 13216704909336) (lf 31319216777) (lf 31319216777)) (node (lf 8471207455) (lf 7473266202549292) (lf 8471207455) (lf 8471207455)) (node (lf 128723) (lf 8174475721856014) (lf 128723) (lf 128723))) (node (node (lf 73355) (lf 219445) (lf 73355) (lf 73355)) (node (lf 14914706987) (lf 17069305270296) (lf 14914706987) (lf 14914706987)) (node (lf 102083) (lf 7895892329801782) (lf 102083) (lf 102083)) (node (lf 118375) (lf 8315216164049956) (lf 118375) (lf 118375))) (node (node (lf 14430743) (lf 209257) (lf 14430743) (lf 14430743)) (node (lf 16655125669522) (lf 8738252460682270) (lf 16655125669522) (lf 16655125669522)) (node (lf 104011) (lf 15972884860936) (lf 104011) (lf 104011)) (node (lf 62245549) (lf 16377544472614) (lf 62245549) (lf 62245549))) (node (node (lf 30780246661) (lf 13423427475496) (lf 30780246661) (lf 30780246661)) (node (lf 16257413685) (lf 8738253802859560) (lf 16257413685) (lf 16257413685)) (node (lf 109267) (lf 6203875186985992) (lf 109267) (lf 109267)) (node (lf 126583) (lf 14317562918962) (lf 126583) (lf 126583)))) (node (node (node (lf 5509637) (lf 218023) (lf 5509637) (lf 5509637)) (node (lf 23533541003) (lf 14591636559896) (lf 23533541003) (lf 23533541003)) (node (lf 25954180767) (lf 6768204634420270) (lf 25954180767) (lf 25954180767)) (node (lf 114335) (lf 6909212706765838) (lf 114335) (lf 114335))) (node (node (lf 20717067) (lf 211265) (lf 20717067) (lf 20717067)) (node (lf 32128197295) (lf 17488066179096) (lf 32128197295) (lf 32128197295)) (node (lf 8036632260609156) (lf 7895892866672698) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8671741968485542) (lf 7330603494040612) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 15482395) (lf 203659) (lf 15482395) (lf 15482395)) (node (lf 15718443541) (lf 7472852006637598) (lf 15718443541) (lf 15718443541)) (node (lf 31863445189) (lf 29973575716) (lf 31863445189) (lf 31863445189)) (node (lf 66969319) (lf 12667234316330) (lf 66969319) (lf 66969319))) (node (node (lf 31052354215) (lf 27700010036) (lf 31052354215) (lf 31052354215)) (node (lf 33336423094) (lf 8950596987555880) (lf 33336423094) (lf 33336423094)) (node (lf 16796599297172) (lf 8385581150655496) (lf 16796599297172) (lf 16796599297172)) (node (lf 127609) (lf 16379960391736) (lf 127609) (lf 127609)))) (node (node (node (lf 69127) (lf 210207) (lf 69127) (lf 69127)) (node (lf 14641550885) (lf 25786607640) (lf 14641550885) (lf 14641550885)) (node (lf 8950050333482142) (lf 8952247060316206) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 118501) (lf 6274932737073172) (lf 118501) (lf 118501))) (node (node (lf 14177456166022) (lf 213327) (lf 14177456166022) (lf 14177456166022)) (node (lf 90673) (lf 6556134180149278) (lf 90673) (lf 90673)) (node (lf 14112034313) (lf 7895481355115584) (lf 14112034313) (lf 14112034313)) (node (lf 31332864681) (lf 16239836559396) (lf 31332864681) (lf 31332864681))) (node (node (lf 5155429569463331854) (lf 219519) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5588619561984085014) (lf 8953894180286494) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 28105870991) (lf 16247773255728) (lf 28105870991) (lf 28105870991)) (node (lf 62247633) (lf 14316501770282) (lf 62247633) (lf 62247633))) (node (node (lf 14105727527) (lf 15419385626688) (lf 14105727527) (lf 14105727527)) (node (lf 25684694683) (lf 7893279647489068) (lf 25684694683) (lf 25684694683)) (node (lf 114375) (lf 8597649457442824) (lf 114375) (lf 114375)) (node (lf 17144231342264) (lf 16381571008572) (lf 17144231342264) (lf 17144231342264)))) (node (node (node (lf 52252295) (lf 197931) (lf 52252295) (lf 52252295)) (node (lf 16241464267940) (lf 13768878748696) (lf 16241464267940) (lf 16241464267940)) (node (lf 17331157553) (lf 17072526508084) (lf 17331157553) (lf 17331157553)) (node (lf 30726757) (lf 16787446986772) (lf 30726757) (lf 30726757))) (node (node (lf 75283) (lf 210267) (lf 75283) (lf 75283)) (node (lf 46488233) (lf 12528165349406) (lf 46488233) (lf 46488233)) (node (lf 29180138181) (lf 8741144852742220) (lf 29180138181) (lf 29180138181)) (node (lf 62772907) (lf 11704606938150) (lf 62772907) (lf 62772907))) (node (node (lf 25461273) (lf 27700010008) (lf 25461273) (lf 25461273)) (node (lf 8668436978558102) (lf 7189591663598632) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 25469519) (lf 9776435043336) (lf 25469519) (lf 25469519)) (node (lf 64874163) (lf 15966568216624) (lf 64874163) (lf 64874163))) (node (node (lf 22726658697) (lf 21220047896) (lf 22726658697) (lf 22726658697)) (node (lf 21723557161004) (lf 7894104281216044) (lf 21723557161004) (lf 21723557161004)) (node (lf 56994505) (lf 8177086256685064) (lf 56994505) (lf 56994505)) (node (lf 65923821) (lf 8176268870715454) (lf 65923821) (lf 65923821))))) (node (node (node (node (lf 69253) (lf 17347441249) (lf 69253) (lf 69253)) (node (lf 8174891678910600) (lf 14591099686936) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17062194735) (lf 8740315924047916) (lf 17062194735) (lf 17062194735)) (node (lf 128667) (lf 7330463102296078) (lf 128667) (lf 128667))) (node (node (lf 40705675) (lf 214327) (lf 40705675) (lf 40705675)) (node (lf 14910508559) (lf 15420568410136) (lf 14910508559) (lf 14910508559)) (node (lf 13578312261) (lf 8952248134058038) (lf 13578312261) (lf 13578312261)) (node (lf 29150759) (lf 6274934884556836) (lf 29150759) (lf 29150759))) (node (node (lf 41758343) (lf 207213) (lf 41758343) (lf 41758343)) (node (lf 15718443571) (lf 7190414955148318) (lf 15718443571) (lf 15718443571)) (node (lf 54368971) (lf 15346492262414) (lf 54368971) (lf 54368971)) (node (lf 62245549) (lf 15965232353318) (lf 62245549) (lf 62245549))) (node (node (lf 30645766788) (lf 15419379335208) (lf 30645766788) (lf 30645766788)) (node (lf 8739115545) (lf 8949634914874408) (lf 8739115545) (lf 8739115545)) (node (lf 109141) (lf 8174200038640648) (lf 109141) (lf 109141)) (node (lf 31254071) (lf 23924340786) (lf 31254071) (lf 31254071)))) (node (node (node (lf 18098693) (lf 208137) (lf 18098693) (lf 18098693)) (node (lf 25144678027) (lf 23367539736) (lf 25144678027) (lf 25144678027)) (node (lf 25684700831) (lf 7261198164197422) (lf 25684700831) (lf 25684700831)) (node (lf 30257295568) (lf 6203739358644244) (lf 30257295568) (lf 30257295568))) (node (node (lf 20725263) (lf 202053) (lf 20725263) (lf 20725263)) (node (lf 32123999911) (lf 6555859302240286) (lf 32123999911) (lf 32123999911)) (node (lf 27041351) (lf 7191381591232576) (lf 27041351) (lf 27041351)) (node (lf 12673603213496360) (lf 12254112146468) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 79507) (lf 215971) (lf 79507) (lf 79507)) (node (lf 15717386773) (lf 7473126884546590) (lf 15717386773) (lf 15717386773)) (node (lf 54893253) (lf 28362997796) (lf 54893253) (lf 54893253)) (node (lf 66969263) (lf 15965762910250) (lf 66969263) (lf 66969263))) (node (node (lf 12530342776454) (lf 13426116558906) (lf 12530342776454) (lf 12530342776454)) (node (lf 95803) (lf 7895478133890088) (lf 95803) (lf 95803)) (node (lf 60999) (lf 8174887233413128) (lf 60999) (lf 60999)) (node (lf 16271069753) (lf 13493747091512) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 18616839) (lf 198949) (lf 18616839) (lf 18616839)) (node (lf 14645748269) (lf 30089963544) (lf 14645748269) (lf 14645748269)) (node (lf 8740698673) (lf 15417615608884) (lf 8740698673) (lf 8740698673)) (node (lf 120551) (lf 12251946837012) (lf 120551) (lf 120551))) (node (node (lf 7259959083209862) (lf 221519) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 17064495) (lf 7259821627168798) (lf 17064495) (lf 17064495)) (node (lf 14112033289) (lf 8740318608402496) (lf 14112033289) (lf 14112033289)) (node (lf 33481396905) (lf 13078745873444) (lf 33481396905) (lf 33481396905))) (node (node (lf 15281266963606) (lf 26213891096) (lf 15281266963606) (lf 15281266963606)) (node (lf 33200369331) (lf 6767241756432424) (lf 33200369331) (lf 33200369331)) (node (lf 32132402831) (lf 31193878588) (lf 32132402831) (lf 32132402831)) (node (lf 32005804240) (lf 16240647133226) (lf 32005804240) (lf 32005804240))) (node (node (lf 7663276581) (lf 15420594372684) (lf 7663276581) (lf 7663276581)) (node (lf 13081846043802) (lf 12804923353132) (lf 13081846043802) (lf 13081846043802)) (node (lf 8670640303869078) (lf 14311925774344) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33355379) (lf 16383181627452) (lf 33355379) (lf 33355379)))) (node (node (node (lf 19157513) (lf 208171) (lf 19157513) (lf 19157513)) (node (lf 6589011471) (lf 17479744648216) (lf 6589011471) (lf 6589011471)) (node (lf 33849913) (lf 7471893155181622) (lf 33849913) (lf 33849913)) (node (lf 30722597) (lf 6203878945082404) (lf 30722597) (lf 30722597))) (node (node (lf 47001235) (lf 213345) (lf 47001235) (lf 47001235)) (node (lf 7933291059) (lf 14039999604766) (lf 7933291059) (lf 7933291059)) (node (lf 29178038921) (lf 8952252160589908) (lf 29178038921) (lf 29178038921)) (node (lf 25028547102796) (lf 8174891259944998) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 22051) (lf 13422887981086) (lf 22051) (lf 22051)) (node (lf 8739122741) (lf 8948810281147432) (lf 8739122741) (lf 8739122741)) (node (lf 25469513) (lf 6484113215203336) (lf 25469513) (lf 25469513)) (node (lf 16271067733) (lf 23655905328) (lf 16271067733) (lf 16271067733))) (node (node (lf 31319216807) (lf 13765120637976) (lf 31319216807) (lf 31319216807)) (node (lf 8740697647) (lf 7261197895761964) (lf 8740697647) (lf 8740697647)) (node (lf 65385161) (lf 14311938367496) (lf 65385161) (lf 65385161)) (node (lf 65661164) (lf 8317831799152708) (lf 65661164) (lf 65661164))))) (node (node (node (node (lf 71303) (lf 26405624660032) (lf 71303) (lf 71303)) (node (lf 87595) (lf 11980286482456) (lf 87595) (lf 87595)) (node (lf 5733016363415923758) (lf 8953896059334700) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 24422989) (lf 8386544028643342) (lf 24422989) (lf 24422989))) (node (node (lf 53302923) (lf 201017) (lf 53302923) (lf 53302923)) (node (lf 23802500775) (lf 15420836846616) (lf 23802500775) (lf 23802500775)) (node (lf 5840189336935760900) (lf 7472306008916026) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64869095) (lf 8174890991509540) (lf 64869095) (lf 64869095))) (node (node (lf 3361483273) (lf 203119) (lf 3361483273) (lf 3361483273)) (node (lf 7126927893) (lf 7050089782607902) (lf 7126927893) (lf 7126927893)) (node (lf 105037) (lf 15349981936654) (lf 105037) (lf 105037)) (node (lf 12886153764588622) (lf 8174891796815914) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 5298136284355380230) (lf 15416273426467) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5622748059043647512) (lf 7472303592996904) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 6128983214411523092) (lf 6204150064894984) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65400551) (lf 8600953629495346) (lf 65400551) (lf 65400551)))) (node (node (node (lf 43324037) (lf 205077) (lf 43324037) (lf 43324037)) (node (lf 16103756617354) (lf 14042147085336) (lf 16103756617354) (lf 16103756617354)) (node (lf 25683648159) (lf 7261747920015406) (lf 25683648159) (lf 25683648159)) (node (lf 30257295568) (lf 6696320571557908) (lf 30257295568) (lf 30257295568))) (node (node (lf 23529856651) (lf 213321) (lf 23529856651) (lf 23529856651)) (node (lf 25681546895) (lf 7259546749259806) (lf 25681546895) (lf 25681546895)) (node (lf 52792967) (lf 8739493974675520) (lf 52792967) (lf 52792967)) (node (lf 65393383) (lf 8316178236731428) (lf 65393383) (lf 65393383))) (node (node (lf 41760395) (lf 199555) (lf 41760395) (lf 41760395)) (node (lf 93751) (lf 7473264323501086) (lf 93751) (lf 93751)) (node (lf 106063) (lf 29975148586) (lf 106063) (lf 106063)) (node (lf 32138698415) (lf 22850598954) (lf 32138698415) (lf 32138698415))) (node (node (lf 15829952974470) (lf 17068651507770) (lf 15829952974470) (lf 15829952974470)) (node (lf 8471209515) (lf 8952246255009832) (lf 8471209515) (lf 8471209515)) (node (lf 111315) (lf 6697281033626632) (lf 111315) (lf 111315)) (node (lf 6777679273082794040) (lf 15968447265852) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 37556871) (lf 207141) (lf 37556871) (lf 37556871)) (node (lf 31856089771) (lf 13218583964696) (lf 31856089771) (lf 31856089771)) (node (lf 17071673) (lf 15418957791284) (lf 17071673) (lf 17071673)) (node (lf 120515) (lf 12251964662804) (lf 120515) (lf 120515))) (node (node (lf 25103) (lf 217429) (lf 25103) (lf 25103)) (node (lf 17064489) (lf 8948671500015646) (lf 17064489) (lf 17064489)) (node (lf 5912387943877872648) (lf 7895344989902920) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28628523) (lf 14315696463908) (lf 28628523) (lf 28628523))) (node (node (lf 15897) (lf 26221245464) (lf 15897) (lf 15897)) (node (lf 24878337687) (lf 7893141671663656) (lf 24878337687) (lf 24878337687)) (node (lf 8389164252630158) (lf 55377980) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32004743344) (lf 7330605104653360) (lf 32004743344) (lf 32004743344))) (node (node (lf 14107824677) (lf 17482447125582) (lf 14107824677) (lf 14107824677)) (node (lf 17205014647962) (lf 17065547163692) (lf 17205014647962) (lf 17205014647962)) (node (lf 31765077) (lf 18287196168) (lf 31765077) (lf 31765077)) (node (lf 128755) (lf 16798721298492) (lf 128755) (lf 128755)))) (node (node (node (lf 22584560772) (lf 203057) (lf 22584560772) (lf 22584560772)) (node (lf 14911036967) (lf 14594320924696) (lf 14911036967) (lf 14911036967)) (node (lf 25953923248) (lf 7894517940256822) (lf 25953923248) (lf 25953923248)) (node (lf 61196997) (lf 8385310030842916) (lf 61196997) (lf 61196997))) (node (node (lf 11422413333) (lf 197987) (lf 11422413333) (lf 11422413333)) (node (lf 5516420680164066322) (lf 17063668115486) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31327621769) (lf 14523467587592) (lf 31327621769) (lf 31327621769)) (node (lf 12814616116631596) (lf 8175441015762982) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 13569905189) (lf 13426109218846) (lf 13569905189) (lf 13569905189)) (node (lf 8739122729) (lf 14041341782056) (lf 8739122729) (lf 8739122729)) (node (lf 54894281) (lf 6203737748031496) (lf 54894281) (lf 54894281)) (node (lf 13096848483985460) (lf 8601228238968880) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 24876765861) (lf 15414394371096) (lf 24876765861) (lf 24876765861)) (node (lf 8740695583) (lf 7191378906877996) (lf 8740695583) (lf 8740695583)) (node (lf 48715) (lf 5992632319232014) (lf 48715) (lf 48715)) (node (lf 6886012574028586078) (lf 8319482677219408) (lf 6886012574028586078) (lf 6886012574028586078)))))) (node (node (node (node (node (lf 34309) (lf 34291441343) (lf 34309) (lf 34309)) (node (lf 31317117577) (lf 22562230296) (lf 31317117577) (lf 31317117577)) (node (lf 8471211567) (lf 7895341231806508) (lf 8471211567) (lf 8471211567)) (node (lf 6237280849675981850) (lf 8385307078052878) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 26887656068) (lf 205107) (lf 26887656068) (lf 26887656068)) (node (lf 6319525391) (lf 14183076237336) (lf 6319525391) (lf 6319525391)) (node (lf 50688176) (lf 8739767510407222) (lf 50688176) (lf 50688176)) (node (lf 64342725) (lf 11704338502692) (lf 64342725) (lf 64342725))) (node (node (lf 55913093) (lf 201065) (lf 55913093) (lf 55913093)) (node (lf 32529542323) (lf 7190140077239326) (lf 32529542323) (lf 32529542323)) (node (lf 8177644761352328) (lf 14527762571272) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248621) (lf 14315952306214) (lf 62248621) (lf 62248621))) (node (node (lf 5263726381305709572) (lf 15419376713758) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16255315481) (lf 6556822717099048) (lf 16255315481) (lf 16255315481)) (node (lf 59089609) (lf 8314800089090056) (lf 59089609) (lf 59089609)) (node (lf 33484557013) (lf 8597655094587442) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 99987) (lf 206083) (lf 99987) (lf 99987)) (node (lf 5372024290913567754) (lf 13766999693336) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25954184879) (lf 6556823522405422) (lf 25954184879) (lf 25954184879)) (node (lf 115423) (lf 16236883769358) (lf 115423) (lf 115423))) (node (node (lf 105133) (lf 203069) (lf 105133) (lf 105133)) (node (lf 23802498703) (lf 17483234322456) (lf 23802498703) (lf 23802498703)) (node (lf 8036632798268098) (lf 7895343110854714) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62770855) (lf 6486178557617188) (lf 62770855) (lf 62770855))) (node (node (lf 14955017) (lf 200053) (lf 14955017) (lf 14955017)) (node (lf 15719494197) (lf 8738939655454750) (lf 15719494197) (lf 15719494197)) (node (lf 11688645606021700) (lf 14523474927652) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 66969323) (lf 12254917452842) (lf 66969323) (lf 66969323))) (node (node (lf 24607806119) (lf 15419380908078) (lf 24607806119) (lf 24607806119)) (node (lf 33470902953) (lf 7261747114709032) (lf 33470902953) (lf 33470902953)) (node (lf 32939281045) (lf 7330049980126216) (lf 32939281045) (lf 32939281045)) (node (lf 66973367) (lf 14318368225336) (lf 66973367) (lf 66973367)))) (node (node (node (lf 43330181) (lf 217369) (lf 43330181) (lf 43330181)) (node (lf 8200149547) (lf 17478134029336) (lf 8200149547) (lf 8200149547)) (node (lf 8950050334534830) (lf 8951010109725742) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 58983) (lf 6274520420209684) (lf 58983) (lf 58983))) (node (node (lf 27829018247) (lf 215373) (lf 27829018247) (lf 27829018247)) (node (lf 8385998717799566) (lf 6133921711937566) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 102985) (lf 8739768852584512) (lf 102985) (lf 102985)) (node (lf 65393381) (lf 13491047004196) (lf 65393381) (lf 65393381))) (node (node (lf 78996) (lf 213375) (lf 78996) (lf 78996)) (node (lf 7395364375) (lf 8951420279105566) (lf 7395364375) (lf 7395364375)) (node (lf 6020685853485730830) (lf 29976721456) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62771921) (lf 8176266186360874) (lf 62771921) (lf 62771921))) (node (node (lf 14103629349) (lf 14044996081728) (lf 14103629349) (lf 14103629349)) (node (lf 25684698795) (lf 7189592200469548) (lf 25684698795) (lf 25684698795)) (node (lf 108231) (lf 8175436989231112) (lf 108231) (lf 108231)) (node (lf 33481405113) (lf 14319978842172) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 43851399) (lf 204071) (lf 43851399) (lf 43851399)) (node (lf 31856089765) (lf 17066889341976) (lf 31856089765) (lf 31856089765)) (node (lf 17070649) (lf 15420568410164) (lf 17070649) (lf 17070649)) (node (lf 30724709) (lf 13488899520532) (lf 30724709) (lf 30724709))) (node (node (lf 21258761) (lf 214359) (lf 21258761) (lf 21258761)) (node (lf 46489257) (lf 7048852832017438) (lf 46489257) (lf 46489257)) (node (lf 31327621831) (lf 8952250549977160) (lf 31327621831) (lf 31327621831)) (node (lf 62248619) (lf 16239841826852) (lf 62248619) (lf 62248619))) (node (node (lf 25461279) (lf 26862454296) (lf 25461279) (lf 25461279)) (node (lf 33201942183) (lf 6556272961281064) (lf 33201942183) (lf 33201942183)) (node (lf 21274189) (lf 31197036648) (lf 21274189) (lf 21274189)) (node (lf 64875251) (lf 12668039622704) (lf 64875251) (lf 64875251))) (node (node (lf 14107824649) (lf 11566088993816) (lf 14107824649) (lf 14107824649)) (node (lf 11122667829094444) (lf 8949360573836332) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 23368217) (lf 8176261622958088) (lf 23368217) (lf 23368217)) (node (lf 66975419) (lf 31977430076) (lf 66975419) (lf 66975419))))) (node (node (node (node (lf 34315) (lf 17557083503806) (lf 34315) (lf 34315)) (node (lf 31321313929) (lf 13766462820376) (lf 31321313929) (lf 31321313929)) (node (lf 17062196783) (lf 7895478670761004) (lf 17062196783) (lf 17062196783)) (node (lf 108187) (lf 8315213211259918) (lf 108187) (lf 108187))) (node (node (lf 79499) (lf 220469) (lf 79499) (lf 79499)) (node (lf 14910510607) (lf 17481623703576) (lf 14910510607) (lf 14910510607)) (node (lf 104131) (lf 8740317266225206) (lf 104131) (lf 104131)) (node (lf 29151847) (lf 8385584908751908) (lf 29151847) (lf 29151847))) (node (node (lf 14433815) (lf 199021) (lf 14433815) (lf 14433815)) (node (lf 8202250803) (lf 8949358694788126) (lf 8202250803) (lf 8202250803)) (node (lf 20748875) (lf 16246152157192) (lf 20748875) (lf 20748875)) (node (lf 121549) (lf 22313728038) (lf 121549) (lf 121549))) (node (node (lf 23129574020) (lf 22566168616) (lf 23129574020) (lf 23129574020)) (node (lf 7664325145) (lf 8949360036965416) (lf 7664325145) (lf 7664325145)) (node (lf 108227) (lf 6485350165793800) (lf 108227) (lf 108227)) (node (lf 33354359) (lf 16241715607602) (lf 33354359) (lf 33354359)))) (node (node (node (lf 9703941) (lf 220075) (lf 9703941) (lf 9703941)) (node (lf 31587130027) (lf 15416273426456) (lf 31587130027) (lf 31587130027)) (node (lf 34276212399) (lf 7894104549651502) (lf 34276212399) (lf 34276212399)) (node (lf 115297) (lf 14312743673870) (lf 115297) (lf 115297))) (node (node (lf 8134151) (lf 222127) (lf 8134151) (lf 8134151)) (node (lf 32124526223) (lf 6063278089326622) (lf 32124526223) (lf 32124526223)) (node (lf 8036632797480068) (lf 8741142436823098) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 119401) (lf 8315765919867940) (lf 119401) (lf 119401))) (node (node (lf 15480339) (lf 211321) (lf 15480339) (lf 15480339)) (node (lf 8201194005) (lf 7895064474849310) (lf 8201194005) (lf 8201194005)) (node (lf 53843653) (lf 15971281588260) (lf 53843653) (lf 53843653)) (node (lf 62770895) (lf 13079533877290) (lf 62770895) (lf 62770895))) (node (node (lf 31048683143) (lf 30115938356) (lf 31048683143) (lf 31048683143)) (node (lf 33334586536) (lf 7262021992618024) (lf 33334586536) (lf 33334586536)) (node (lf 16796195850388) (lf 6486037360566280) (lf 16796195850388) (lf 16796195850388)) (node (lf 17345867369) (lf 16792278825016) (lf 17345867369) (lf 17345867369)))) (node (node (node (lf 3936775) (lf 215327) (lf 3936775) (lf 3936775)) (node (lf 14645746219) (lf 26862446616) (lf 14645746219) (lf 14645746219)) (node (lf 8949980942916766) (lf 8953896327770158) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 120549) (lf 6486038971179028) (lf 120549) (lf 120549))) (node (node (lf 14179603649670) (lf 215375) (lf 14179603649670) (lf 14179603649670)) (node (lf 8737021485) (lf 6767240414255134) (lf 8737021485) (lf 8737021485)) (node (lf 14114132549) (lf 8739906291539008) (lf 14114132549) (lf 14114132549)) (node (lf 65393353) (lf 16377276037156) (lf 65393353) (lf 65393353))) (node (node (lf 25677346447) (lf 221567) (lf 25677346447) (lf 25677346447)) (node (lf 25684176563) (lf 11842312230952) (lf 25684176563) (lf 25684176563)) (node (lf 32132931215) (lf 29977245746) (lf 32132931215) (lf 32132931215)) (node (lf 62247601) (lf 8319477576945706) (lf 62247601) (lf 62247601))) (node (node (lf 7661178377) (lf 17068653080640) (lf 7661178377) (lf 7661178377)) (node (lf 33738815147) (lf 8737704583912492) (lf 33738815147) (lf 33738815147)) (node (lf 126663) (lf 12662670913544) (lf 126663) (lf 126663)) (node (lf 17144228196536) (lf 26340263996) (lf 17144228196536) (lf 17144228196536)))) (node (node (node (lf 70153) (lf 199979) (lf 70153) (lf 70153)) (node (lf 89647) (lf 14043757704216) (lf 89647) (lf 89647)) (node (lf 33849917) (lf 17484844941364) (lf 33849917) (lf 33849917)) (node (lf 28625477) (lf 19897808916) (lf 28625477) (lf 28625477))) (node (node (lf 13380115) (lf 218459) (lf 13380115) (lf 13380115)) (node (lf 50684589) (lf 12803044304926) (lf 50684589) (lf 50684589)) (node (lf 31327621829) (lf 8741145121177678) (lf 31327621829) (lf 31327621829)) (node (lf 65918635) (lf 6274935152992294) (lf 65918635) (lf 65918635))) (node (node (lf 49729) (lf 30115938328) (lf 49729) (lf 49729)) (node (lf 8668024526163094) (lf 7259960408300584) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 13040392777) (lf 6694807132445704) (lf 13040392777) (lf 13040392777)) (node (lf 65922739) (lf 16241447172144) (lf 65922739) (lf 65922739))) (node (node (lf 31317118629) (lf 12528165338136) (lf 31317118629) (lf 31317118629)) (node (lf 21723960600620) (lf 8738529217639468) (lf 21723960600620) (lf 21723960600620)) (node (lf 65385173) (lf 8317823746088968) (lf 65385173) (lf 65385173)) (node (lf 65661164) (lf 8177093504442430) (lf 65661164) (lf 65661164))))) (node (node (node (node (lf 71301) (lf 17347441217) (lf 71301) (lf 71301)) (node (lf 8175441434724488) (lf 15415736553496) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 17062194719) (lf 8951422158153772) (lf 17062194719) (lf 17062194719)) (node (lf 17209720673434) (lf 12113720401934) (lf 17209720673434) (lf 17209720673434))) (node (node (lf 44899979) (lf 219447) (lf 44899979) (lf 44899979)) (node (lf 14914706959) (lf 17069842143256) (lf 14914706959) (lf 14914706959)) (node (lf 11428727301) (lf 7050093540704314) (lf 11428727301) (lf 11428727301)) (node (lf 31247911) (lf 6486041118662692) (lf 31247911) (lf 31247911))) (node (node (lf 48053911) (lf 209261) (lf 48053911) (lf 48053911)) (node (lf 8201201189) (lf 7471889933956126) (lf 8201201189) (lf 8201201189)) (node (lf 61710027) (lf 15347297571854) (lf 61710027) (lf 61710027)) (node (lf 122479) (lf 6486041923969066) (lf 122479) (lf 122479))) (node (node (lf 30646815364) (lf 13426112888876) (lf 30646815364) (lf 30646815364)) (node (lf 16257413673) (lf 7050091124785192) (lf 16257413673) (lf 16257413673)) (node (lf 15725791765) (lf 8314937528044552) (lf 15725791765) (lf 15725791765)) (node (lf 33353271) (lf 6909217538604082) (lf 33353271) (lf 33353271)))) (node (node (node (lf 18106885) (lf 206095) (lf 18106885) (lf 18106885)) (node (lf 31590276779) (lf 12530312829976) (lf 31590276779) (lf 31590276779)) (node (lf 34275686071) (lf 7894516866514990) (lf 34275686071) (lf 34275686071)) (node (lf 30257295568) (lf 6274108103346196) (lf 30257295568) (lf 30257295568))) (node (node (lf 20733455) (lf 206149) (lf 20733455) (lf 20733455)) (node (lf 25681548943) (lf 6766965536346142) (lf 25681548943) (lf 25681548943)) (node (lf 20745735) (lf 7261750335934528) (lf 20745735) (lf 20745735)) (node (lf 6489412817325690920) (lf 12666411184164) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 79499) (lf 217465) (lf 79499) (lf 79499)) (node (lf 5550549658663143444) (lf 7895339352758302) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 62235341) (lf 29973610532) (lf 62235341) (lf 62235341)) (node (lf 62758575) (lf 16240641865770) (lf 62758575) (lf 62758575))) (node (node (lf 15829952975015) (lf 14182433463354) (lf 15829952975015) (lf 15829952975015)) (node (lf 8471737907) (lf 8739903070313512) (lf 8471737907) (lf 8471737907)) (node (lf 36375) (lf 12112915095560) (lf 36375) (lf 36375)) (node (lf 17345860153) (lf 15967648272440) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 10231303) (lf 199973) (lf 10231303) (lf 10231303)) (node (lf 14645746213) (lf 33317480472) (lf 14645746213) (lf 14645746213)) (node (lf 17071677) (lf 17066889342004) (lf 17071677) (lf 17071677)) (node (lf 124647) (lf 6697282644239380) (lf 124647) (lf 124647))) (node (node (lf 7689) (lf 211285) (lf 7689) (lf 7689)) (node (lf 8737020457) (lf 7470927861274654) (lf 8737020457) (lf 8737020457)) (node (lf 14114132489) (lf 8951424842508352) (lf 14114132489) (lf 14114132489)) (node (lf 8741766846058664) (lf 7331840444631076) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 15281266963598) (lf 26216517656) (lf 15281266963598) (lf 15281266963598)) (node (lf 25684176551) (lf 7048716735240232) (lf 25684176551) (lf 25684176551)) (node (lf 8389164252632262) (lf 31730751548) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32005804208) (lf 16378086087722) (lf 32005804208) (lf 32005804208))) (node (node (lf 6587435529) (lf 14596229081166) (lf 6587435529) (lf 6587435529)) (node (lf 17205419664554) (lf 13217241786412) (lf 17205419664554) (lf 17205419664554)) (node (lf 111193) (lf 15961199507464) (lf 111193) (lf 111193)) (node (lf 33355371) (lf 27950882876) (lf 33355371) (lf 33355371)))) (node (node (node (lf 9808654857) (lf 216367) (lf 9808654857) (lf 9808654857)) (node (lf 14911036971) (lf 13769684058136) (lf 14911036971) (lf 14911036971)) (node (lf 33849905) (lf 7894105623393334) (lf 33849905) (lf 33849905)) (node (lf 26511909) (lf 6485353923890212) (lf 26511909) (lf 26511909))) (node (node (lf 47003283) (lf 215393) (lf 47003283) (lf 47003283)) (node (lf 15450532403) (lf 14177439082526) (lf 15450532403) (lf 15450532403)) (node (lf 31325522569) (lf 8953901428043860) (lf 31325522569) (lf 31325522569)) (node (lf 25028547102764) (lf 6486178826052646) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 26147) (lf 13423424854046) (lf 26147) (lf 26147)) (node (lf 7664855593) (lf 12804386482216) (lf 7664855593) (lf 7664855593)) (node (lf 28105874121) (lf 7328538151626760) (lf 28105874121) (lf 28105874121)) (node (lf 16271059509) (lf 13080356486192) (lf 16271059509) (lf 16271059509))) (node (node (lf 24874667657) (lf 14039999593496) (lf 24874667657) (lf 24874667657)) (node (lf 8740697631) (lf 7472304129867820) (lf 8740697631) (lf 8740697631)) (node (lf 17072551995592) (lf 8319473013542920) (lf 17072551995592) (lf 17072551995592)) (node (lf 125164) (lf 14319991431236) (lf 125164) (lf 125164))))) (node (node (node (node (lf 75399) (lf 197891) (lf 75399) (lf 75399)) (node (lf 7931189803) (lf 23099103256) (lf 7931189803) (lf 7931189803)) (node (lf 25954186935) (lf 12530312833070) (lf 25954186935) (lf 25954186935)) (node (lf 49759) (lf 13075775780878) (lf 49759) (lf 49759))) (node (node (lf 88715) (lf 205113) (lf 88715) (lf 88715)) (node (lf 25682075307) (lf 17070110579736) (lf 25682075307) (lf 25682075307)) (node (lf 28642218693) (lf 7894518477127738) (lf 28642218693) (lf 28642218693)) (node (lf 61198023) (lf 8315628480913444) (lf 61198023) (lf 61198023))) (node (node (lf 6565385) (lf 205711) (lf 6565385) (lf 6565385)) (node (lf 15717393957) (lf 7190827272011806) (lf 15717393957) (lf 15717393957)) (node (lf 14651005509) (lf 16247764342798) (lf 14651005509) (lf 14651005509)) (node (lf 12886153764588590) (lf 8315629286219818) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 5299825684777029154) (lf 15416273438252) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5624718865320142888) (lf 7894516061208616) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 6128982939130169364) (lf 6485625043702792) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 65400503) (lf 15966842966066) (lf 65400503) (lf 65400503)))) (node (node (node (lf 51712645) (lf 206101) (lf 51712645) (lf 51712645)) (node (lf 16105367230090) (lf 14179586563096) (lf 16105367230090) (lf 16105367230090)) (node (lf 34275684015) (lf 7895066622332974) (lf 34275684015) (lf 34275684015)) (node (lf 52837) (lf 7329639273875476) (lf 52837) (lf 52837))) (node (node (lf 27824823947) (lf 214345) (lf 27824823947) (lf 27824823947)) (node (lf 32128196263) (lf 7470652983365662) (lf 32128196263) (lf 32128196263)) (node (lf 60661447) (lf 8950600208781376) (lf 60661447) (lf 60661447)) (node (lf 61198025) (lf 8386546981433380) (lf 61198025) (lf 61198025))) (node (node (lf 49102491) (lf 201607) (lf 49102491) (lf 49102491)) (node (lf 8470687283) (lf 7895476791712798) (lf 8470687283) (lf 8470687283)) (node (lf 14919441935) (lf 15349989276714) (lf 14919441935) (lf 14919441935)) (node (lf 8953285932850350) (lf 6909216464862250) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 86569) (lf 17480968371258) (lf 86569) (lf 86569)) (node (lf 5658706694147429402) (lf 8953895522463784) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 114393) (lf 7330599735944200) (lf 114393) (lf 114393)) (node (lf 6777925770114281528) (lf 16243326221372) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 39654023) (lf 208165) (lf 39654023) (lf 39654023)) (node (lf 45438629) (lf 13768341875736) (lf 45438629) (lf 45438629)) (node (lf 17331158585) (lf 17068231524404) (lf 17331158585) (lf 17331158585)) (node (lf 124611) (lf 12664263700500) (lf 124611) (lf 124611))) (node (node (lf 41487) (lf 218453) (lf 41487) (lf 41487)) (node (lf 10700453750265896) (lf 11978409008158) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 5912387943877871624) (lf 8950876160432200) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29152811) (lf 8319476771639332) (lf 29152811) (lf 29152811))) (node (node (lf 17055257) (lf 25786598936) (lf 17055257) (lf 17055257)) (node (lf 33200369319) (lf 8737566608087080) (lf 33200369319) (lf 33200369319)) (node (lf 8389164117101710) (lf 33603132) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31736307888) (lf 8597242509288496) (lf 31736307888) (lf 31736307888))) (node (node (lf 14103628297) (lf 15421668114516) (lf 14103628297) (lf 14103628297)) (node (lf 8740173365) (lf 7049404466883628) (lf 8740173365) (lf 8740173365)) (node (lf 23374361) (lf 6909211901459464) (lf 23374361) (lf 23374361)) (node (lf 128747) (lf 31172120636) (lf 128747) (lf 128747)))) (node (node (node (lf 26879528068) (lf 208177) (lf 26879528068) (lf 26879528068)) (node (lf 8468585999) (lf 15418957791256) (lf 8468585999) (lf 8468585999)) (node (lf 25953923248) (lf 8738942876680246) (lf 25953923248) (lf 25953923248)) (node (lf 61196965) (lf 11429478419492) (lf 61196965) (lf 61196965))) (node (node (lf 11422411269) (lf 200035) (lf 11422411269) (lf 11422411269)) (node (lf 5516420955041973266) (lf 17475986548766) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 31329718921) (lf 15348101308424) (lf 31329718921) (lf 31329718921)) (node (lf 25028545517612) (lf 8316178505166886) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 5262036981152760836) (lf 13770109259806) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8739122713) (lf 14178781259816) (lf 8739122713) (lf 8739122713)) (node (lf 59089615) (lf 6485212726839304) (lf 59089615) (lf 59089615)) (node (lf 65399539) (lf 16241452439600) (lf 65399539) (lf 65399539))) (node (node (lf 23800924809) (lf 17063668104216) (lf 23800924809) (lf 23800924809)) (node (lf 17062723127) (lf 7472853885685804) (lf 17062723127) (lf 17062723127)) (node (lf 42571) (lf 6203738553337870) (lf 42571) (lf 42571)) (node (lf 6886012574028577854) (lf 15970869497936) (lf 6886012574028577854) (lf 6886012574028577854)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba9b4e336c4be84b431b0c68cda852c48684b4cdb0c68efa6d98cda34283220ca84c200c808e6ea9b4e6bb866618c9be66df8ed2184a15a852a141336c31a851831a85c9be684b84be6d39bde3368efa3289baa18d86666df9aee80da006487a15a41090da850617f0258d160ca6173344a14702183290c6c31a12fa1720c69b4e85090da410a16e3be9b668519ba90c6c0860c69b7e0cb8d126f986366ea617b43e833e412d04a432616f1218efa6d980860cb8d0a85b9bdd85dc62618a9aee4529be585cc31a6df8efa85ca08e0f5a0766e261731378efa6d9a0766e283d66c984fa13d9be26b88dda04ba15f12f847981dc61e6ea514b0238aab344832d261c91a0348aaa35289890c6cefa6d9831a6bb808e0798986803832e3288d0a8019bde857a16e45284de856847a81d812e6f084fe6b8616f12a9ba9452c37e16f90f6411914a1f59ba985acdba111615f0c69aee02389860cb8ca28018d126f98efa6d99baa19388aa6e2869e6f049870df8efa6d984862619b4e8579b8a0f5a08e85090da41090f26ea88d616f615f0c69aee85aa0063b48dcb8579be5371cdc63728c2d85ac9866d38efa856a142436904243c9baa121a1670df8efa6d9a16323285bd850c486850615b6d3a15a6d9615f1939ba9856e08e13986c26f061576f088b616f49870c69aee07984c2261a0ee185a1533b78fe9261c4c26ea831612181e6023837e3be9b661e387a61e8845611884666f088aa2618cbe3b480526f9809a1939b8a0f5840a6c99bda13c8d260d0a14f16f90c249e90f1261cefa6d99baa6f088aa3fa83678019bc2079808e6839a1226183664d1c91e30b436733080520d98cc20148f5208c86e1261e006079808e3be9b666839a120f587421a986aa6c9821213c8b4a4d18baa3308986014431b0c69b4e12fa1038478d126f986666ea431b3be9b66840831a124a0e76f7a0b7021a1090c6e0e619ea1028539be61969b8a10e8efa0f5a08e8478ca20c6a0b61848a3a0118151853cd123b4832e00c8611840c43a3be84868409b8a0f5840a8239bda1359bde36e8cca11190da410921e80d614b4369042851d1461f588da6fa60e710e837e3bea0e6121a1026e283d61029b268239bda349833e4319046437a143111a12b36e84d66f761031929ba9839e0e684a9b89839c43a0df8efa6d983d61029b268239bda349833e431904643780860cb8d0a6f78dba12484453bec4ca8399b8a8409aee3bea12b196a12984fd27e4374efb3bea1330f4a13183ec3d214ea13e0c98c9a327a0f984fc02a00b837284eccaa11e613714e847584cc4ca84bc0860c760bf1429b4e1378526148a0bd84adbe6849cd1284761231f384428439145080c2460804efb3be9be634484ca847c0860cb4efb6c984ca3be9bda846c402844606323394493bec4ca8399b8a3da8cce0e88d263be8d65493c9160258d162554efb132a0e66e28f6a333a1026bb920e411924e3be8b2e8186117373847d818dbca41fc0968185053414907d844ccfe0c8610f49e90d9840c4ca023a1026f7a10b342832d841d0c649f9105840c08e132832e344a0ff3798fed83ec37200e847983dcbda2d660f3496916983bced218560e7021a0e583ac53e11c60e70fe831d838c0963458325837c79a30b60db489a0d749690b1834cce2019830d833cde204e847d832cd123b4861600c832d831c1e618560c313d84fa82fdae26f8812e82ecdda11e60b73318d0a6f78dba111a0b337ca0af436927a48760ab182860e00c8ca20cb4c6f2f58c6d426c2ea02b850e0d041a74a29099068c1a200e81a5829db066ea865e6bb5fff7f79ffe22c9fa1828c72e1c0873250448d36ea9bea2349b89827c26a09c8615826c0a63498341632d97a546871663260972df8b7a09b918304e8c2d417cb7e2de812a04c8c2d416c12e37384812dbd26e49c905a417918242489ba2db8251824d246460608f6c99b661389b4d822c39a0e09b09821cc4e820cbe631c607f09982a5813cc52813607b27989c62ea60771e3861632d847581ccdde11e606f1ee8fd73f58fd2330602f80b82b681ac27a0144a173498345282ca162e08a09819c9162d38d0e2576063345832d4fcc4de05993f1375cdd63748c2d4fcd3d605b93f1817c26a09b8051816d1ea35dd28246c4d7335d8c7e35c60572878a45469d05e46960533f084561ed604f25c8ab9812cfce40760473f08fe9810ca2a29d603f6c69b5e0e89b6980ecdda12047af11c847a09c8dde3788c2d1eac7ae30a87a980dcdba37b60333478dbe390602f08882760ad4e2b1608379383ce0e38a8cc180ac27e0aa60271ba87e6808c5ea1a5601f08681fa094601b17a87be19c60172f4870e3dd4bf32fc82de0b196912fcd64e0b299b12d8cb162d88bf22ce58ff09982a962be01662b98fe1bc98bd805d50253386ea52b58af1c586fe62b42476bb82466e26013047812630b600f327808e0cb600b0ba851a1dc8445801c1e618460030b88305) (ReplayFast.packedGroup 6 0x12284415bbcc8236c82826c181e66bb806607a81ee0119b660b89a121838ede3b68ed26f9866a0c290b2496914e5ea9bde82a842a5b196ee62c9b4e36f9be21619bc220482aa55957ab36c8dba5eaa0b71209b4d82ac2826c1866a36ca0aa1209b4e36f8e826f860ab0a09b0601982e2320830a42c925a4538db268498b26d38dbe1229be211085866f08812205901a0aa95fd62cc56e11f9bc21219baa22a87dd5eacdba36d9b4e15d9be15e0c2826c182e219e86a26c983820cf535700f8609425c6a607a8611411cbda2ea4fa303683753bec09281948e30a09b066eaa0a618b86626df9be61a888d73b4a0050a0cefa6d9909623583d66e29baa23282823e883de6f6a0b66d3a16e0df84d66f78dba332a1010bbced2183428382d9b4e3be90468569b7e41588e282d9b4e3be9b661399bc242588d6411835613a9ae213782ee0a098b2214831304681950a0c8e242588d641183560d68efa82da15a6d39b6613a9ae21399bc23e883120c582ee20f9356046828281b48e33be9b6642588d60f588e26e24fa382d9b4e83997813e5cf962e18fa15e0d7826ea401f112801e32552134969211411c8d682d9b4e3be90466d942870a182830a080515e0cefa6d9909623583d66e288ca82d9b4e85b82ee5eba0aa6df87765ea87aa20f8842411978182acefa6d9909623583d66e288ca82d9b4e0baa16e0bba0aa6f084e61dca18a11160ab235a0b66d3a16e0bb8efa6d9a0aa1b0904713b84ea6f89ae2410cd4e0338e29235cefa6d99baa23590960dfa16e82d9b4e6c98efa82390461029bda349a12a86a904243ca16184ae0b66d38dba6f78d0a847a0b684a9b4d839cdba839504782d8efa8239b266d382ea425837e6e2843233fa1568599b7e1a0833e4319046437a11e82d9b4e0ba905685060ab82a97ad859e16687461ab0ba90c24368342004844982ad782213884282a6167425a1563be9b8a82da08e6c99b4e0ba837e859867a0cf90c241090f2425a0b63bea08e85b837e86a61673bea0b6823a1d63be9b8a82da08e85961ab6d988e216f61573be9b8a82da08e6c99b66874a15619e86826dfa1d6436904243ca1aa2329ba9875e0b66d382ea850876a1838ed21358fed86ad09682d8efa823a16e0dfa16316f9b65855d0966c98efa6e2a0b68239b4e0baa16e0df9b6685580120ce90c24109baa43ca161855d0966c98d2a6f88c8a6e2a0b63bea08e6d382ea85b837e6d9844a43690de410904643c90c60ce809a02b9ae2855a1aa82d8efa82382ee6d9858660f88e2611885206561d30218efa425843233f832d873dbe21619ae1872d0e2412909986acefa86a9b65871cfc21ee61c336f9be1859d0da41090f26eaa16e859909540fd03e00961bb14085bd82dc4be82da0c333fa11d82de0c282d90963be843215a8eb9830c4be4258efa8309b260f7812211e8dce3768eb1865c4de86d80ae6f0a1ba0d060b712fa1c2376a19682d61c3425840a3bea0b61da84be3ac8d0a373832e00b847d857ced26f960b7425a15e1028efa82d84c23ac60b7425840a3bea15e82d8eb1857d0961029bda0f59b2634982e685b837e0bb8efa6d9a15e6b880ae13d83424309042451a1c215c9bc26ea88aa1f4615f376812e15da15d870c4be830e16e0bb8efa6d9a0c25e042a30a8819586fc2e6137833e0d0868a02b9bc215b9ae186ecd2a15c9be186dc4de0b986860cf833a34a80ae6f885766b861b33778c2d86bd25a48961ab046a1a706e9ae1868cb2a2cb9bca866c916495ca722574ce72448ce62cb8939296ca5a30b5097021a199418c7721f3505341890953bdcef6081905249561773bd8a3a85d619f33f8329866cefa0ca8cfe3428ebd863c57e6f0618b436904245187cd85dcb2a2cb895e6f26147245895d840cdee16fa00e48860cb0338371803d27e43d4cdb6f89ae217bc12e80e44633509bd90c6cd120c842ef118a14611882ee0c68d123369be66d39baa1dd864e6dfa18a6e244630bb831a1da846217b9b8a85d9b7e8329be6196a18d17bc4628499be617ba1026df45ef1029bda33383d66c98d26118837e0bb831a3be85ee17a86426bb808e0cb8d0a3459bde6f289128039b4e8238dba0cf8c96431927e47f600f80382ee0c6a1971daa193048847d840c4620bb831a1daa102863daee02381e60cb8ca2185618b1da87726f0869e183860a3b481e66f986666bb61876bba1836f9a17b079a0ed118e17a6df84861189ba985ec2ee12f831a6d390571dd9ba937fcdfe372d05648b44630bb831a1ef837e1da8efa6d98dca0799aee199864a6f99b8a3b483d6102860e6c99bda19e869e1184dcb0bb831a1ef837e1da8efa6d9a0ee1829be619e864e6e283d6102869e6c99bda118dbc234984f285e85bd0d9d27a43042ef3be9b660b982ea0bb9b266d39b7e86083d66e28dca0c59baa192864e2329aee6f981e683b8ed21188466115878e1e987a20d94dcb0b99b2686083d66e2a1026bb808e0cb8d123726183)) (q (ReplayFast.packedGroup 6 0x81e805600a9b4e07b876a257801d877c2826c182e2137855a8708445257c2826c182e23a78e8a6f69be22cb8dbe42a927a436844613785122574b2f0a09b0633582e22cb607b0549a0e684a0112cbc30e0c188e22cb4ef72988c2d38ac97628447db42c925a45387d92cbc38e6c9495f6c983e20da4207105a1f907be1de00782826c1820622888f66f09baa38a9bda07b86a26c98b2e6f986622574b2f3b4a0ee8278b2d257c7de879914507bc2826c1860e1828ec23b481da07b81e66f99aee8298cea019895e3bd4e2b6faa1de0a0a07a183860a3b481e66f99aee8298f6238a607b0a09b06335801e0819baa23d9bc287782e219e86a26c98d260e3a1ea42a927a43090da81e834685880ae6d3812e6b861eb0a09b060b8830287a830581ec2826c182e243090da0cfa16213785266d3a03a6f8420787782826c182e2081867a1a786a26f09b2681ea1ea87d9bda3358d260e3830642a927a43083460cf80ae137850a1499ae26d385ee6f861f7007841687da1ff6f9a1fb3e1876587de07a0a09b061989ba987ac2826c180666bb81e683b9baa1989be581ec2061a89b261a79bc21aa86a619ea1de00782826c182e26839a1235b861683b8ca232f8ede6f98cea87a830e0c0805601b80660e39bca6bb9bda81e828a255a1f32978c2d87accb60a09b060b890aa49e90c287a9bda349838e285833e02b84de1429ae26d3a1ef04b848187ad0aa879d27a48c8e923a79be26f79bea34a8db6149a1e33fd8e3d35bc1ee2cbc1e60a34207877801e0a09b060b8860e1828ca232f8ed200c81da0799be66bb8cea019866a0c390ae42d927e48f920e41e82062ca8b2e6f2875a1d4895a3d6837e10583e22639bda6c98d2635b61df007a1d70a09b068639b4e874c4966ea618f6ea82826c184ae86361a312584ae6d3a18f6f781223738f8d85dc0ae0d261631428772111844232280120d2495f0119a0e684a1622579b4d858c4b63e3a0ce86c495f2cb9bca0a09b060b88cea019830e42c925a489895e341a0366f7495f2cb9bca2ca804e00c82826c18cea257a1a228e9bde5bbcdba37e535734e8cc13e3c4b611f4e2b3b082826c182e233a80660c390b648f92523bc401f6d982826c1801e0e09b260df86a20ec9bda350837603580da00f9a0e68486123b68baa3e3875d007db665bb86a2007876a85884de85d9b4e4d5a18e38a9ba9863c2826c18cae3538d426f89bda335a1d54d5c76a03393566b861776d996ee007a162137a1d1858c76a1a882826c1a16285d836a0de83f23539bda6f88cd68759b4e1e39baa6f084a2140a18d875c2826c182e212284ee36f8446438925a42c8306019a0066bb61771a8803e18461631da86a26848cae0de80d60339ae24d59b4e1e387a22389bc20ad84fe0a595bd4d5c2826c182e213a848a0458442438925a42ca161007d6ee1a8801e85d8cae4d5837985dc6a2183615b3fc888d5eaccaa32d837a00f8619007d6ee1a897aa4d5801d5ead6ee1a88cae183401f6d996ee1a8a0b60a09b060b89a120dd83f26f68cd68759b4e122860e1828ec23b481ee07a81e66f99aee019866a0bf90aa42b927a49f90da47e90f60079be215f85826f082b66b881165ea85be1fb87e6576401f36f8d1e0074e2b0a09b0612286a285690aa49e90da85d81166b88e2a15ea1db6f89bc2802cdbe80261d76d996ee1a8a0b6874c2826c185626f09baa128a18f85688aa862d0ae80385bd85dc2826c184a20b8844a5ea8dbe1dca18e6f860b7137a0b685bc03a011837a32b861982dc4de85b837a00f80ce1869ae232d84ea82d616f1378caa35384826f884ee6d356ef6d99b265bb84de13da08e13e84f26b89be26f0812e859cdda1e384815bbdb665bb927a42aa1636eaa15b0a09b060b884a25e09be68569bde33883020c1a0a6015806e0799bca2d38211856ced242582826c182e26839a1234092560bf83068298cee335a0066f29bda1aa89160248b4e81e8959495cd020a09b06015806e0199bca6bb89162d392555e0c2e233a86620c056ef6c99b665e096ed855dbde6f8a14336d8ded5e0d0c20a09b060b8867a5e0869e0ce8c7e6f08002840830642b927e43d9baa22a85bd840c28284a9b055bbdb266d982826c196ee18286123b49be684a82826c18cea1da82e28409b4e1e39bc26ea88aa198a0e60c0610343690c2111844232280120d056ef4369b660a09b060b8804600c804e07681ee0799aee01996ee840860e3288cb63b08ede3b49be633a866a0c290b242d925a48f922641e925285082826c1866a33aa1566f7a17637e61570a09b0619a80666839a120818b2a2cb9bca296895d850c2826c18486122847e6d361030a09b06840a12b1289ba9840c76a0a09b066bb80660b884466d3878e6f09baa82988aa83982fd5bbc2826c181e66bb806643690c26c99b660b88c82322833e0d0801202b9ae25bb876a5ea9b4e1e39bc26eaa0a612888aa0c2a0e742ca0ab49698b345387cd5eac2e2) (ReplayFast.packedGroup 6 0x6801e6e288ba5eb88a71919ba91cedbc2006801e6e2828268487da35b837e1ce842e6ea88a644f82fe42a927a43085e25f4932e1dc9b4e07ba13611c97865ea803a00b812e20686c680b959d1cec37e1f6801a0079b8a0a09b060fa9b261a1a0be44d9bea22f87393b6cdda11d4d6f6f0801a0079b8a0a09b060b88eda0e183ba41e9b266f69b4e2cb9ae214581166ea88a644f877251184421c190de49f915235b4edb6f0801a3b69b4e6ea913e1dc96a53b6c01a0079b8a3b681ee3bc4edb006a0ce1f6801e0a09b06431927e47f940e09181e685e86166f98cb63b08ede3b68cea11d931e0a09b060b89a1214e85421519b266f88ab634a96fe4098c9638c970941ec01a0079b8a0a09b060e183ba6c99bda350907981ec0ce0de513f0a0a1a26c151370b8913644f927a48f90c242d833e0ce8c7e000830941ec53a11c803a0dc4ef304884711f6c01e6e282826c18652195a1851f5c6c235083ea152836d1e8cf663bc473f36f87d9118cd263a49bd9080dbe26b881db36f851e0458449006c73e6c987d6033854e11884b66d384860079b8a0a09b066ea86460bf90b2496914e1e880ce81e84620079b8a0a09b0619182fe42d923e41e90aa49e90da32b8cb20d68d4e6f88dbe076801e0a09b060b8861a1da844e044801a0148082080607b118801e6e282826c186460bf90aa49e90da0dc836a35386c28764b2f1538d420faa0c9118c01e6e282826c1837e0ee84620dc47d71cf9b2612d9b4e6b88b2e145851e6f09be235385da1f54b2f12d9b4e04584860079b8a0a09b060b89baa1918b2e0bf90aa49e90da1128dba36f9bde44ece8a6f842ff0a09b060b882fd2cbc01e6e282826c19baa191873e6c984b66d384860b8837e0ee9bda35087d66f088a61dca121234c0ae14382e2234834231f8c8a0c0a1f620d48d30b890c2431927a49f90aa437830232088350bfc3025e082fe3389be64959bdd1cfc01e6e282826c183861cf9bea121801e6e282826c182e26ea88d219184d26f78ce20c090ae42c927e496913a45387d21da873920ec0ca2ea473f6fa873e19e801e6e282826c1838612188ea20e86f2091895e1da9baa2cb90632359be52cbe0e65e0495f079860920edb8a23a82826c1838617694191cfc01e6e282826c183861759baa191940e0079b8a0a09b066ea86466848c760079b8a0a09b060e182d65c0473b0079b8a1cf873a3d9a1820914837045850e11247db14487d9076c1da07982011f6cd2a86a42030a09b066bb80666e2864608047d715286c20db47a30de86c26f088a641846a70b88386149833d07bc2826c1853a14f9b266f0838686d401f00787a21a987da257869e07b88a26ea86a26c9867a1da87d612d9b4d1f5dbc20a09b060b8a16249e91461f546a71f69a12257869e07b86a600787a280a9bea2289baa1a89b266f0867a1daa0be2cb9b4e81ea00a437927e454883620e82963fd9ae21579be181ed43a56382c231d97992cbc95e1a89b261a79bc282f87da68481ee1a9801e80a9bea1aa87a6406a07a0a59ae21508a5a5e88dda2cb607b56395ba1518b2f3fd9be1296c12e87a47db00787a26ea82826c1848612b84966f79b4e0488dce17484791e8dbaa25786a26c9869e6f081ee19e801e0a09b061e88a5a6d387da12184ae6f78122373847a151a07922bd27a42a83091f6c2828299baa1da87da0a09b066bb806682982e222b4a5b0a09b066bb80668299baa0b88496858927a42a88af2cb830d1e8c01e22b84d222b9baa07b82826c19a0e684a20e6f287a26d384966849a0e00781ee22ba20e6f287a26d3895e1a89b261a79bc282f9baa19e876a0a09b060b8a16249e90aa296a1fe2cbcb2e33a9bda0819be5296c2826c182e200184424378a7249f915285447a302487a21e98a5a8198fe187fdbaa0a09b060b8830e0c18b2e198837e87f9bd9883c8ae6ea895e1a89b261a79bc219e801e0a09b060b8806e8839b4e125a21642a927a858d0c2436a161885cb2e884ce9e6f6600b0a09b0612582e280284426f881161579ae1883c8ae07b9a0e68487a21e98ef6020a15d22bc8ae6f7620b322834922bc95e07b869e1a9801e6ea88ae881c4b6880c2723f087b522bc2826c184ae6f09a1280a88ae56782ba512615f0488151854c082054811a6b888ae35bc29620d495f0a09b062579bde35b84ae6ea4d6f2578d6e87e82826c1a15e0199aee854a005857cd6e880a15e6ea62030a09b0635ba1fa6f98cea07b876a0b8830e42c925a453a2026d3878e6ea9bc222b87d1880d0b249692262579bde0a09b0635ba1fa6f98cea80d61f784390a9257c1ee87d827225761fb3b4861187dcd6e3b78611257da0e6848ef6257516f478916d87ac54211e495f00784d2257615f0a09b06198a15e184495f6839a122578dce87a918211e61eb07b9baa1e3801e14e854681e9b25879c36642a607b6f89bc20a09b066848e9e17485ce6f69bea812838e22c8ff65d1495f0a09b066d3a1d2))) (q (q (ReplayFast.packedGroup 6 0x6f88d1e6f685d211042fb0be9be215484626c942fb323800e6f084de0069b7e0a09b060b88d2a6c9853a1539b4e6b8877a0458452438925a442829700785f5080c2026f782fa0a59be10bec00e6f084de0069b7e0a09b060b88546154855e6d39b266b882fe1a280ae438904a0d242970809bde0039bc2137801a6df82826c182e20be927e43782fe6d3854214e9ae26c980ae1a2834a432925a48e82950bfc2e21de849a85a42fb0039bc213792360a5e1e26fa42034958e9e6f69baa0039bc20069b7e0a09b060b8862e08084966d3854214e9ae26c980ae1a2838e285a1e60c242030069b7e0a09b0618b800e6f0876e13782e20c390aa49e90c243684461b19b4e6c985421a2a1766b841130d28012114400f0a09b060449b4e874800d044c2960a09b0614f85626d983826c9400f0a582826c182e2003925a43881126d983826c9857e15e8201003c2960df84de0069b7e0a09b060b890b243292020be82fe15285561569b266b89be20e1838e02b8dbe34a9b8a6f6834a23d867a00384426f9400f0b8863e3b1800e0c344433e187550bfc2fa44290b20a582826c182e26d983aa0e09b8a6c9857e15e9be26b881da43a915648ba1560069b7e0a09b060b882fe6f9863e3b1830e00284410bfc2826c182e249588e20c342fb44282960069b7e0a09b060b88c860be82fe6bb81de110d05617f42ff0a09b0633a9be63389bde33b9bca0248a7281942970069b7e0a09b060b882fe6c9854a158857e15e9b666d39be26b8848a07690e249690b20a542ff6ea82fe6d3801a6df82826c1862e12582fe6d382826c18ede23490aa6b8927a161873e6f8400f0038c950bfc01a6df82826c1853e15c9b666f88d2a86f90c249e90aa84a801a6df82826c182973b7801f18b9ba9006c2826c182e20079b8a0069b660ea82961f6850211090aa49e90c21e59b260bf84fe6f087a26d3856e8659ae11e8c4fe6f082fe1e59b260a587da140844242a927a0079b8a0a09b060069b660ea873e234a1cd0bfc01e6e282826c1801a6d983aa1e584220bfa08e0a587da5b142ff1e89ae21e59b260a587da140844242a927a48c90c20079b8a0a09b060069b660ea82e20bf812e6f0848280e8db26f884fa34a87a60cf8e3e228867a85647a31e59b260a587da140844242a927a430801e6e282826c1801a6d983aa0b884f623480ae6d3834234a9be2048a0391e5c2961f6850211090b648f925242a927a436801a6d9801e6e282826c182e213f9bc21b0a0b61f597aa85b87961209ae26d38116076844a6f88c823248d4e0de803e1868ed26fa87a26f947d713f9bc20a587da140844242a927a43682826c182e2158857e15e82026d34797033879210d8369140c01a8409b6513fc01e6e2801a6d988b60a587da0a09b060ea82e21e584de1409b4e1f39bde33884a616f84fe0c047cf3738122131847d140c796137801e6e2801a6d988b60a587da0a09b060ea848a14047970079b8a0069b6622d82961f682826c183aa0bf9b4e12284e614042ff0079b8a0069b6622d82fe04882961f6801e6e282826c1801a6d983aa1e547a70a587da0079b8a0a09b060069b660ea812e1e5c4721218503862844113fe00e42b42ff0a5801a6d9850213f8cd90a5c01e6e282826c1801a6d9876a0a59bc222d9baa19184a283982fd1a9c68634a86a51e4cd4281e473b43d85bd110c01e6e282826c1801a6d983aa3b742ff0079b8a0a09b060069b660ea86460bf42971da878e0079b8a0a09b066ea86460069b666d3848a23283aa83982fd015cdce11d401b006a1d60159ba9091c12283a4113156a1c20a09b060b884de155844a0459ae1015c01e1ce801a1f682fe42c925a4539b8a23387dd006c73a015801a0079b8a0a09b060b8876a1e39b4e6ea864612582fe42a90b249e925a436922687782966f78ce236e844e04481166b8824628e8df90a5c0561e39b4e0a09b066ea84961da801e6e286461ce82fe42a927a436a1de1e4879600682e26839a123bd8296110811204582466b8473b015801e6e282826c183860ee9b261f59bd90a5da1268380561e587923bd878e6d3801a00784de0a5803a0469ae2147850e6f89b2635386c20de429713782826c19baa12582460a59ae1091db8a054802a020819621182468184297147913907bc12211e40571ce82960a09b066839a1209c9baa12b84966f79b4e1e98ef60a5801a0079b8a0a09b060b881226ea815219184ae015808a6f79bca3738cee11e853a07b9b26430838622b42970079b8a0a09b0622982951b1c4de14ea00a6d342971ce8d6e22e88a21da9bc2006801e6e282826c19a1209c9baa1f3914e49690b23b783860ee9b266f686c62cb9ae20ad82965644d6f22e873a409837e228876a35b8ede42c925a62c9ba935bc01e6e2828235b9b05409c8ba00690260079b8a0a09b0635b969d409c01e6e282826c183860ee9b266f68d42174836d3b7c2fe6ea4d6f19486564189aed22ec2826c19bc2) (ReplayFast.packedGroup 6 0x3df925e4a1d28a31192863ff569f3ec8c462058f2e3ff559f1c28f223df41133168882044555f46591752cdcb162cd54073138c71413c96626e4b5b2f78b593e6cf363e6402700991e2413532f3f0887649442fb31582f94c7c3ce6c54fa325c8fa1423e09242351bf47d91bd41dd15e41d531b6fc9b120e39b31465d28a465525b03880ea51351b720a91b5494cc564944b5b2c68b59324cb1a32452573588bca03a89662b589b9494ce6a407523f3878fdd48dcc2e3f790a63878a3548bcf3a35e8f912d4c9462d452033158f364064b5b3c28b5947ccc5a80a51c777a83ce80f51b70cd869946ccafa81350ef49190ed433d0ce3dd51a3316822e09f82b545ec5d223f515b3b98fed1b5ca2a30b46d31b48ba61b550b742d8f71285cf4e21bcc5628545fb31685f90bec86e0be51532a781a11e5c79655782ba50150cf35d92611e5c79643090cd453c71a451ceee3dd51432c6a0f544fc69644ec78244991374a0914144ccb162498b3144ac07205451234a2912139cce7244050e704680511e5d12a5ae96a21e596be3138c72501870e2f896ae439810a039875e6e7512b0b59405443c7de497510b25991074a291c62dd51033d08f4a33050e750190e60ae955d439d0e65ae8c4e31c8b8a31d826681f828e04680822c28151439d0ce1e596be40a96c23ed8ee20b2955d3b8cc563b888622e9901931acc4e2c38be231a50df4a590db49191a1433d6aa0b49405432cf221bda02111bcfd611b50c309988c942ccb2230b446f21987b21ed860611b47a305e80511e5c7961e88f964c68d7a42c8fba3f850b72da89b942ccd8e33090a73808fbe3f75093316884680a508b30a8fe1234c66275a47a31e8940682196ba2f187465a8821a23496c23cb969e1b987964c690263fb8fe25a98e1e3808e123ee881617a96b2330869630d8f3a35e91223e4928a2f78bea46b96b65ab8b1607e89262cd508749a912941ed26a42250633ce90573cc8cc1409cfc23f8446311892853e8ce662ab4edf31588624068c2a0aa48d3501a0862348ede5ae48d32348c6e5aa4ee3315886263f4edf0b0955d3b1cfca3f18cc139dcb223f18ee135bc51e7b84cdb2c68b59324c93e2d44c8f2c68b51321d1f647c4c83315a081234cc560b788d1043cc562218e6a408410b042802a04348ab39c8e7633047d33cd8c563bf8f063ed88a91e5c7965b08c561f488d382096b91f4c8d255787d21e596c231bcf363158862285cfb640648e317a9f15234c2c250148ab40587a73938e5a330479722a8f0a5ad8ee61e996a65a787962c58c5a099a0820a396ba07c8bb22ce91b24a091260b796aa23296a217a8f2e205940608688cf1bc8695232cc5a214822e0aa48bb457913122bcbea3678f9d17dc5f646c47a71e988ab557a0860b296b9229cdce11e47df4a292851f6cfc21f5ce1e3f947a73168fc23bfa0825ae87a621187d30b796a91e9c27e316a02a1ec822208b861111bc46e33047a35aaa0860b796b91e5cc3282196b91d5c972284473f17a86711b1c9be1a2d1b219fd28245e45ff49a91b517ec86a08ba02917dd2824a345f346c9282421455f3bf8f06330450347d90a513fd1f247d9271118d28a45644473138c6d0c1c06e0c144432f68b550d2c12215aa0b90bfcd563548ba90becfce044cf4e406402387e8ed20138cc1007cd563e8401732a800f0308371002c2826c180226d9a12a0089b6600782fe0039bc26ea88aa0059b2604484de0069b7e0a09b060b8834a00287d2451927a43684460be400b0b88c8232480090d2c0226d9801e0039bc26ea88aa044a0aa44242ff007800e6f080226d99baa22a811283942fb6d38566869429747d9091007c01a6df82820079b05005c0226d982826c183820069b7e0039bc21a2811213782e23b790aa49e90c2440833a00585f1002c30e00285fd080d0b2496922637b41130039bc200682fe6df40230039bc2137801a6df82826c182e20809be618f8cea3b180221da877a6d3854214e85466b89b266f880ae1a28d2a0d290c2431927a49f90aa44185fa002a18e0c340230069b7e0809be63b182826c18cea18f84de0b882966d381126c9855215382fa6f89ae20458452438925a42c910a48085fe00280220c38c961268d1e11041130a59b4e0069b7e0809be63b182826c1863e0039bc213782e21a285f6443923e43390e61189ae21579be236f8d2a044446304580ae88284510a5c01a6df82026f98ec60a09b0618f800e6f084de0b8854214e85466b89b266f8868a02b8d2a17da1060d242030a09b060a582023388cd6110e2126f742970039bc2137801a6df82826c182e232282fa6c9868a0a59be2151855e6d39ae21de80ae0d290c649f90de8029ba90a5c01a6df800e6f082960bfc76e6ea429713782826c182e20be9b26322801a6df800e6f0868a36f9b4e1509ae202b834a431927e4418c920a542fb14e85528709b4d080c00e6f0801a6df82020be867a1a2867e6c99b8a15483e2)) (q (ReplayFast.packedGroup 6 0x8a5c2c258744ff3dd84fe30f62933c78f22534628f3c78f2264a628b8a293fe0b295518a2c2d60ae96918a1c2724098fc223587b181cc7b281c87a95a6cfc28a1555b55682ba5a662871eea27e3f962832bf8c7589fc4c6229627b18b9f4189dc2ba5a244671198cc14a7c08208451bf22e929d446d1be44662732c28c7589bc816432626b30a828d899c9722be8a11110c94a0838441898cdca37c625f39a9021896ce1e5fd6257402a25338b8ead893c7463cf88ad4a1d286479505762c922e415624b3878a75891c70e5656243350837988fc02e03f623b21388fd88dccf23fb62333a88c7988bcfb22078ffd88ae2123fb62270cc8431888d122420621f39ba21b2bd8ab5885c0c25eb62133a78f95883cae62ba97f9882c612011803205461ff1d0a1f717888fd87ac9923de61e33998aad14cc77614c61df3c78f75366c34e1094d8b3628d9a33061db3ed8fe1875cd023c561d336a8f9d873e1ce5168bc660961cf2ef8bb251761c345c90bd86fcda23e561b73c886f63de61af05aa06186acb32869e04a29361a330ea0568128b31499d26629261974739291863cd0e25361873848955860c6f63dd617725c8aad85bd01685acfe65bfce125bf616328791d1856c08a25461573ed87d5848c08a34389594a9c9664a960430ad817b05e8186014559f358959d5fdcaf681050b703a8d6242d57f33cd8f9d5fbcfb65facf3640557e7345a1455f8caca4a9570b0308425512d44a5fca1228218c6a5fd97e25018c760398bd62b08b0a5fb97e630e970a5fa57f35128bc62f497f282197f5854c0ba05280fd84dcc9a32b8f151b1c92630e86c62cd612b4338b39848d44a0b597f1841c08282a610308686f209460fb0228955802c11a05457eb2c28afe5f997ea24989668028b3183dcd762ce607b2bea07983ac22e6c960e70d68f5235660d301f80fd82fc0ba03f4b732dc8f7582ecb9e3e760b73018ff982ae0120544b772dda09226e60a7330a09b28b8e522ab608f36d8cca35a8df2822d21a48349bf01d80fd1a2c9be1a28b3140fd03e42a608301c815200e80fd81fcfb23c7902a3ff4aa73758aa628d607b25c8ab181dd22e819d6ba3f860632598a8508cc07e254422708c8225816cac231d604f8168b312a0d0de2a04a432498b36290a04b46491b980fd12243250032a390de40048f330e892623c8b35303cc0e4a6602f088805180ac2a609f888d808cb8a6c9601f3438955006e076006601b2f98c79805ccd6800600f09c828d802c68a26d51df00991dd6facfb23ff5be733e89556f8ce666f2cfb640556c75ea90154a9ca1e2a0528b02489554a0c972280527f01d807e2d5527b0318ba9089c226014526b2908a82499d1964614b6f2f38b6d46dcf2e46d524b347a1e1491c6ea80652432efa01d48cc6665b14fa32be8fa10c1ccee0c15223332a141091c4b609148370b9883547dc396822515f0e9a099319c2e2834433b0b983390d0c2e60d0433f0b9833d112c2ea112444f0ba844d114c2ea1144933244893124dc91224d493b24489392cfcb162cf43030b883010c3c2e20c34a873108a852cecb162ce4b332c58b3130fcc3e3194fff3118ffd0a6cc4a0a6500331190013fecc463fe500b31190092a4cc422a44a8f3108a8d2a0cc422a04a8b3108a890c2c2e20c2511f457911d303d1f630351d747d91d5476d27e476516749f916542bd27e42b521b49f9221464d24646450734919071473d26a473520749a92653b2d2823b2518b4a09189445d28244551d34a291d1455d1564a951ff4559241478d1564865173455917141bd1e241b50674789065325d27a325503f49e903d47ed27a48c4ecb4928ec9325d1fa32551df4818c95476d1fe3254c0f4778c0d474d1da3034b774748b75473d1ce2dd51d74758b75472d1ca2dd5b7f34983470b983456d9c78e11d8cb611c804618550973b49095324cbda324500731190056cccf2280552533ed9251110cb1a1104c733158c71339c06a33941db0ba81d96c9cc5a81f5b07315a049253c916253495b245895931dcc4e31d4b5f2c68b5d2d5cb1a2d54a372478a35254c916254495724589552accc522ac4c7b3138c79262c91a2624ab73148ab52abcc522ab4abb3148ab92afcc522af50173159015407cc5640742830a09b05006c01a6df42b331682b10a9cc5a0a942ab31682a9406cc5640650233159021468c86a46852033ed92013d0c8562854e773d08e756c4c4b283e5aef01f80f90adcc5a0ad58ff31698fd6b8c9762ea5a1300f8211683d55e26d58b32fa8d9e3e442af31682ad5f4d10e3dd57af01c80f92d4cb1a3c48b515eacf123c087a55e1cfb6044570b3bb97ad5bfce0244056c7196866a75b56c32758ba95afc86a08b86d945ae1ae45a467f259a05626d867e46249b30cd9e1d23cc68a26c446311888f13dfcd623df56bb3ef8fba33056b730a8fe945fd26a45f56b3330855e3cc8f915abce123808cc15aacac660356a73ed888649456a3) (ReplayFast.packedGroup 6 0x2fe8eee2ee95da1b98d3e46b91c2448911e50190ca89b873e2e187e2204886e24185d656e415f2fe95da05742570879699057ceee2ee8b163c8828e31d8c6a0958c2a2b08fe63f88de63408a6e3c58ec253793ea4b292ce5428c4a087881230e90ca449912e448918a35d8502475925e2938a4a34f829a86d892e24a8a2228981f60578d2247754df31d8ac23bb8bba2c58f2263a93ee312821e20490ca44b91d6259a2825484bfb2ee95da80386e60a38c7631a8c2a2b08fe63f88de629b8ee65778bfa53698ea5374bfb2ee8f2207e821a0ae962658a89962fe991d577d5de0ae9495583c26a28d8c2d529c8ba57694a631d94062e1960e5a3961b3ed90163a18fe5583c8ba57694a64fd874280394be5338c6a5968c762b0821a2f4962e57c85ea3c88c4689b912e46985e28a0a27259e966a0a38966287826a4758a8618281ba6a154a752988ba803960e0ae94e1583d4be08794ce3c886e617a825a204869644b85020a682ba05aa28254d54cf22e95da1d3a2761d3874222e94be53395da8ac54cf57694cd582c26a0a354cf80394060a38c7631a8bae30a826a2b08fe63f8860a3798d0229b8ee625394ce54698ea54b54cf07e94ce654990a65254cf07e85ea72ca2ea24982ba59854bf1d0874e52f94ce22e95da0ae961952fc74222e95da52fa29d576c2660a354bf1d094be57682ba52454bf3bb8bba22e87420a38c7631a8c2a2b08fe63798a6e52f81fa0ae960a583990b30e89268698d3d52fd4be53098eb30e892686a58d702a903d5a6c81243254a70ae94a5584cb8a501555b3ee8f15531c48a12984a279b5277125849a7b751d30788235414c02a6844d8b36288322079601362d5c2208984d22ec5e222e4d3b55582ba5a54b6300b80460844a438768fb621b8fe63b3a1d522ec8ba2414a1b8c194e1258e2a25a348bb5a6874e1d086e623da152217885a22e8a42258899b2f08d89258d90e3b987e22d889622868d3a266a306656499b07c91d289ea2d9265cb1626591ae4708d76441905249882522668f79474d9620b0963534eca1a07c8b6234e91d20ae821a07c95f643291268c58d765978d3e5568b0659b51d363599ea5a1a2b617a8fb2096912644591361cf86761e298260bc843a38884d934ec21a0b08d3a8b2968e40aa30934ecc328ae8b3a40a91ae80f95fd286c1f22d88d3a286821e4fd940289e93f934ed4e6538a27a53a4a1b07c8a1a52a954643291264458d761cf8d3e517814e54a4a1b8af902a52c954e4328c3283d9125258c1f22d88d3a474896253294925318a1a53451d357696165848a1a5874d3b62898ee63a98f2286ceee89e496308587e207c82c20969366646992a62a8fb23bb8082084803e078896264287d63878d3a3afa2e62c180fd258cb163128c3a34f91ae06987de44191d20a6900a2588a1a287815638b8abe6444b633c8a2928a38f1e8a54a4385488f61d3990e8c78a423f948bb854885a21788f61d0874e1b98b6249da28a5018bae22e990f3fb8a43020a1e922ee27631d8ac289c8b0e1f881f23b9a31a8c78fe6379a1ea01d808e10a833222e99166438a1e29048bb8c0a2ee1a688ba34f631f31da31a89c8b0e3f68eae8b980828bda08215c84d98c6cd963a6a3133c58fba3f9630f01d821200f80fd8b9ceae15fa311556cda63af8e1e384955a282807687ac212011a2c1556c09285152778a0a2892d8d55a3cba2e5265cb162d88b3e26582524209052441927687a499726589aa8c363172c5912644b8d760a58b622cf825226591d58c4c42a023a2f58c3d1064978f798c2c21a0b090ca5a390864a4969d8c1c2c258b6303087821a4ff4d8b2ee8bd25514d3f30e8b3934ecfbe3ee8c12306a23636296ba2fb8d3e34e8ba98bfcc322ce473f1f1873d2f1d54a2f199e5528d5ea0ae94a18bed49e0ae95e58bde2d23f98fee3eea2f33448f1589de27655262ef54ba2eb0ae9671812d18a292591f30e8a4a8128b39290d9066478a4264362e758682ba533629f8a796118b1d5b60b0946188dccf688d627b40aa2b9854c08223d87425a6874e084803e011826a078a2c63088fba3ef8fb6120889e0a9a2c285442eb0ba848a0c15dd312584a279148d3774a27a2349f2989ec63618f9da5774ddd289e9fd18b0ce1e8b062e30b594ad4a1d28630f61533fba2e23c58c9a3448cf6343819e0de842a29d8aee85462d3342a2d18b8cfee3c58d1213681518b1c2121d0969a8b162df53282ba58562db58c82ba53948bb22e91c18b5d12289b62d3135832d8b3d5f60ae94a98b2d4a60b095f18b1cb263f9826a8b28ef6011a2c58b2cc5a315889d8b1cfe68b0ce2205462bf8a48f7649787de8ae954e5a794c58aecc3284a62b7551991a8a9c21a4324a4330e8a415a6c272020821201181e68a988425a662b352b82ba57e62af2eea2ab3bb8c3a84a62a7020821207982723f087b12cdc9262cd62a30b0954d8a7c2ba53157d35f48ffd8a6d4c60b09611648cf1e3c89921)))) (q (q (q (ReplayFast.packedGroup 6 0x80fc122120602f01f8cfa27b89557d0df421bb86f250c5f4352b87065c15f3f7cf95521bc99257cfc6f61c994c959ecf1e59e5c8f3ed9c8e3f95f3b1518479723cfb6723901d7c4df1275d9cf60e79b097c4df120e183b66ca5f136e3838a77e52af4ca82d64ab5b1b3418d0e3fb590f64383b20e683ca6bc590f64383be0e39b19643d90e6be5f077c19e6a765848a7b65f077c1848e1289d157c1dd3a1259e3972ccdda07b5caf3998b123af5c8f3a289056fac38e0e69d316a1cfb63f95a470cd8795684de061459c09302e2da0b58c09656c15e1d7595314c875d652c5463b6590f0e99ce91dfc3fe0c742570968256204877d52cd4b27c49f423da9f3d52cd4b27ce8f667c154b33db8f627c351cf34283211dfd12644d877d14cd7d214c874e64394ae47393da1d0949217889063c88bc21b9885a211886251a949652c902a5a792924818f763b990a63fb8e2250f847610f85a279159233848f123f7591b1788905645cda6899591307c828d643d7d20b58531642cf1e6fa58d330d8c3d062c18a05f8051633cb12631cebe2a78ead62dc08e0258b55473d7d20b28531428cb063878ebd427e04a47a4bff42890da4278c4a05a89664738bfe2a157d305796c72f59405439d2ce63f8266083822a43982ad533ce0e3f947a34b394ce63f82660ab820e08a87a15a6c352356567b3dd910e3fe55df2f68a1114cd4aa5778531596c82a2a05657020808a2d555df0ae95f62cfc0825764a8338d89662878a8240245331d098aa1d398da05785322cf54df5ae8fe544ecfb687689bf26f8fe541edb3a0909c8926fcfb65bf96c514cd4aa0868f222f486e60ae95f6537884621682661f888f621898b6612828e63781f20828fb214c81c6094908244887de44e869914cd8de52a82ba57d94de1f8821a3c8935e14c805204f812204697b610f9c1206f816e06b9e366349b3a2be89bd14ccfb208a9b26055818a6348e3640292924a5908643b85321a54b3f52a874262a821a1d398da3c88bd24d7815e1b98b3e1f888f60ae95f62188846216826663798b6612828e3ec81f208295de014822a6c9815606298d238d900a4a4929641e90da09481c603981ca6319ed62a28b0628798cd577c13e04897b6168843e78c4b3f52a8b3e537d35e4b394d2046805208a98fd534d2ce0ac82ae08aa069477d102408496b25a91dd533d8fe4b382662e2822a0ab8b56046808a01454b7021a2d1446c11a0674e734068e724074d2335a88bb47890bd172c846241415f05785ca34894aa22e95da0b293d9362cfb24a14d2322e85ca05782d65768b3f0ae95f5290e26a3f8496309f82ad212cb8a2e88a0d172c5ca0b58b3d172d11a2588b3e2128d223bb815e26688ba1d387421b98a42576890617294de30294ce52d8d8a5344c0b0b293e1258d11a23d87e22cf884a3488eee057899a22e87421b982d6258a29252d94de3dd94ce49794ea06991221f790063ff8e2e3028fa65768fe622793e21f3821e0a6869a055833216354df40a95da0b29401533e2923bb8f7649791221f782565a795da50054b78a494d252d902a3ec97d1258c74222e8b3e0b5886225882ca4f74a1b32d8f15258c2ca4f885ea4f889623ed828e3f9826a388860a4f487c67ca49634f892aa3188fb60a38fe609a96fe388860a40593d23a187c67c6484b0578d222cf88ba1d38742537899a258884a218885e8768fb63f98d023c58ece405a29a28694ce0b593f5533c2c2470948205c8e6654d496353395da25854cf648902a1b9a00e576828e30a8fe23b98f768a6925e53391224fd825653854df3488b3e22e874e1d0a00e5768a428a6896240a94ce4fd94e208794bd533d02a0b0821a58b94bf5a791be89b54a3021a2f54b3c27608882a9348c74e22e95da057a2892fedd521229e492cfc15e22e874e2cf95da8a24b3f22e95da0578b3e55182ba5a14b3f22ea00e34892ce1d0815e26694a222e828e30a826a1828fe61f3a2de07e85ea72386e63c881fa3bb821a17a9a462659caa0df87724328bfa449912e4489c9a4458d760a5925e19d8d3e2cfa10286d8cd601782ea529e1c224c54a3057a2d94b3c8ba57652cb792848a7ad4d230578eee44694e61d094ca3c8899a22e874e1b995da4fe82564709122059816a497948654e8f7a1728d5e348885e2904d2309695563ec8e6e3488eae1f18e2251751c3204821e095825a44b85020a6511b22ea00d1cfcb3a446873d44ec4fa402511f2878a89442ce223f94edf08aa02d348c5ea204913a0954bfb0fe88f671e9cca2ddc62e72b4a4f5018b862e28edd292c8624064a273ee860d288cc42442486f31089662dd415f22e95da53394a62ee815e21b828e31d8c6a30a8ac23f98fe23798ee663aa2f921bd5da0a38c7630a8fe629b94a1057c7421d388ba52f94ce5298bfa3c895da1b98eee17a815e07e821a21b8bba803828e31d8c6a30a826a3f9860a29b9a4626582ba595486f52f874e22e94ce529815e08681fa) (ReplayFast.packedGroup 6 0x904914511ac27220f8fc211aa371909c83e09c90263f08fe61ec8e121818f15908c976356641f1b98f75906c81e4a1570b5c280fd72bdcae3ab63738dc8fe5905c5d2241616f3998fb685b64131b991798f4cafa8f463bb09998fe0ab811a8ee640f0d88d59860cf22860640b0308101813cade249a04e30f64074938b5d900c12212d81518ffceee2ce631f2179c8d527c71a1cc949d63cc7fa1fb98f1587e31e58796358fec02a00b81958fdc20a083805178fc87e285529f4a7828d707dd3e49d9e3d701dc4e701849670763f311f8c9e0cb63ef2468b1e2ea560f0118b2658363eb52d8435587c7ee58763e72848a0633ea1458f8c0ba8f7c07204063db3ed8e6a40551472ee91458f5c2c60b795f51e0d28e44d87818f4ce6e85d63cf49787de8a163cb40190de44750cf2f28c3a2498eee43352375018b860434a1b30b891e28d92363278a198aacbd207ea2a911acfc281487b611a81518f1c22e21e98fd8f0c2c64f44b3730e8b358eec22a0788051587c7e61fc961d8c5c2c60b793f98b9c3b28b9425717a82551b1cbb61b148f32ed88f189ec7fe8c562770eea275088c2220a9465b196a27949dc48a49d4bc72668bc5490c6f2490628740ba2858e1cc328e161a7343a1a58e6c3e6885636b02f91d17cecdda7ce477f01e877d3e8cc563e843070b883058b5cbd62d54b532f68b518a1cfb21fc9e273c78ffd411cb1a41150cf4338b312a9cc2e04c8aa549aca1e49a5cfb4ac93420b092ed643cbd6323531b643931a0e983be73e51130ff832519cc2ca19c9111770cea231d511300d804a0a38c2a444467300d8cba32f804e32c8ca608496c619c5bf330a8fe5643dbf2789838a77051f7643a39a47d9cf60eb9b2975fcb1e2468f8a3e08ba94d7c91683d8036013935e3f98c2a084828d4d7c036012a2c14cacae263a467319c804e00d832a89b8616245a0f6012932a38885de136890e120875e21389054cad3764f0935e4ca872200d804e01280424d0a36a1f182f67439d6e754877a10f875e75f9d8989bc0360128fc2444e2c23f948438e0890519cc5e2245a0f64f0935e2c7804e24680424b7872624387424d98612086a3ba07c88424dd85ea19c87c64d08e226908fee3f98ee62d28fb64f18f5689b8baa4498236445890619d885a0bc8bfb80f84d919cd35e4dd85ea7ad8bfa3888fee3f98ee63ed86724f1a2d64444bfb00d804e01280420cb93428da8bf9210c04a3f0a3ae09ca2861ee9a4221084798efcfc23f963bb57682ba4c363b7178890d8ecc5de24363af2478b1e8eac2723f08c2d8e9ded271084ea79863a32bda24b245891e892639f3ed8c564f2c91e2c7826630b53a34e8903640c93c94e8d39e40a93a1878c91e246a1e18e6d90e6da9d3a0e29de98e5cbde2d55f231ec9f0b8e087b975fc84e4d35d637589f0a75f862e7d65f0b188861e7675d637589f0a1919f218e4c842241638f4e389264e5638b129849a7b09e523e3c1223e363872ec8c3d4a0cafa4a061a72d3895969ecd363748cc169dc12e376a1a5696c2ba5175a4b69d9a5a69e84a26925a5b1239a5969dda8e694849669d6383048a27f89f88421f3636700a9a9b00e8151699e36669984a212b9a99699da5212a9a65866c08a341a1998dfd98a8decae265d63773988e5633041ab3148c5a00a802e06a587361b987640a98716b1c51e6b163731eda36f048a27d67fc57e10c515f0b9915d67dd9f667f48bb22e8d658dac47e32e8051696c48a69663676ac9a8e1299a598d8c2be56c635f8d693d20b695b18d6c2be0b3945d8d2c6ae8cbcd420db5aa38798339698ccfe103807a0c95a570fda349680e32e6809a55686d1fa4825a0368083be6a859f767d9a1a0eb9a6167dc3b267d5a9727e810167fda5267f83be6a5635735083758d4d64624996398c1e306594634f20898e58d2cd4203083758d1cdba11259f70f299f582be0ae0766343353836d8cfc0ce0da633b20c994561ac16a61a633736d8df18ccca7e80c5a736969a8e0e09a718cbe32e0f383b6698632f68683ba67d632b350a3198c9c0c20da5a833508371690cc12442556355896e20b0940955ec16e059957968bda4268b852e6a05a431468516690632387991c98c7c80a1ff87f2580631b0dc8042330631720b8816588630b029a2c98c1c812651630335383718bdc6860cf434702983458bbc9ae35a62eb36f84498b9ccd63478d220c062db3478d69472c0ae14aa2c93b2ceca47262d35b396ea20895618b2cd2a0d062bf5d4974e2b297498aec11a06662b70d0a2b335aa2a347890d58a7c0ba066629b8a595820b593cd8a5c2ca0ae942d8a4cd4e832627b192865276862770ec83be6d741072fa8105899c12e159847987ac05e80040db03680ce2ac44bb37384ba29661b78368df186ac9e249361a715d847931fcc7e3228df1729e1a6729865e75361a718c862e71c6153194862674a60f72f78f0a323606b397897e2ab58eb2ed98e9812ccf23408f91)) (q (ReplayFast.packedGroup 6 0x8ffceee86063d330ca3fd2cccc322cc621f16d85ba1e5621b3698a0128aca2a88646d731486d5875ca2a8f4418f28aa21d060c18206359230d885955fdd16648357ab28a8aee85d4e172bd8a2a81a8c5225ca09a5ea8e1625097f55eaccc23f590b1215cf4e2159021460d0268eba4763f997aa3848cae2c88ed2460a06d5eacfe68758fe139dc97e2ea47a73ed99225ea8e761e964d7341a1451cdc736506872252647371c987365bc64d3460813611e61a70178ce20c2584f024a1a51fec7fa61364cf47f90d52d5cb568078cd95a8cf1e5a8408f023831d1cbc71a1cb873250358f320298f1932c3968c264c76c6a145930c08e42d523f3ed923d92fc0ce0dd64bb3418d02323508f094908e41364b7206987592cc2f675b483b0348839567cbca56744531478451613c8026134a378048a3592bc0ce065646f249a46e4a9cac64a94b7347f90bd13fcbc213f4b672d98b7192ac7021c68732524634f20ba34d91be46e92a648b287a48992acbba30e8b31622ce6639a9889897d1ae46e87de464a25e3ff64a73d49ae1928c4be857649b121a0a9253cd06253646b3a08fdd05cc172926a46951fc16651f649b0b1a49951fc16a51f649f287816a922649b0aea49a53d96c653ea49e30e8ace287892686b919a4628a45927cc6a53b649b0ae8a3a31a8afe53b84462b894fa249a15a7fb64970d38429924cde228d648f2b3a055922cace2a161af2b88a1e86b58a71c9870e62964735aea471921c13e08964833d3901591fc48a769518346087ad91ecf221c08f7585acfb685aa3d926fcfc226f902591dcfb6442646b0a4a46a05c82ba53f64733f98fe23c08e0d91bd0da46e646b0afa315919df5e1979d81729dca675b9f0218e9cbd918c2fe0dd645f03a8ae235886c5913c70a62a612b2eea129907c02a0545bd70469bd5897cc062915f3f132877d6f5c0ba06557e7217a25d303c6e21b48f4618541739138c0e05c550f057a41d509c0965f9541707ca00d303cc0e28e8c761778ea23f98c2a0a380822d88151303cf5a0ae940624389062e18bae2f886e6057a45e1f88a3a8568c768a0961a3034c4b3a19015303c10a31294165099bd65369512303950d6f5cd6203aa4626f5892653854277cf951e03a9bd5505cc4a50a94165099436303cb1630e825a3ec8a1e3039e25918cf1e3ec88225a8645f803a426656645b2139959915c08e0ca64273f0827220fa4264a745f717d8d3d914c08e842644f5b181730a48171912c1665216447692a011910cfbe11f643f0da836e03582fd49fc9e249f895590ec13a12064371289dcd90ccbda323642f2e18b8a1b75be72779be5909c1e61ec641f175890d901c84e12062ab02e80f97cfd54e249951d0c8cd1213283211e1cf5a7cf878652a61ff343808a851528f3d390214a1cb7e30b47871c398a9110ce3605b911d05cc2ca05c41a72b298d105cc78611082ba05c90263f08fe609c8f2219e81f23d694aa7cfa2ae551820a87e9f2105cc21e07c94e6204825a4a192de44ea1da723a16e217899a5518ee654e948634f817246b81a60a6528755594be52a47870b2878519dd11619d478711082ba53287863d095551e1c786539883e3d694aa4098fc2909a1fe3c48fe62c6820e50b832a388945e0bd9a6e8aa478752a8fb22089e264a685024a492064a391360968f1e1e1945e1778e223fb8ee6241884e52181660a68b66907890d42dcd120ca4b5f2d7882220c985d2d7d9622069899110c44242d92864fea00e2d762ab804a2c12d7c70e4c38f222d7913a5a1a2aa57d4b5f58c96965a792924818b5d4a1d0b6110a00e4a15143450a40590ade7a79184a274963732608abd4a1c21e3c8867a3d682ba4b794e652a88127cf90ca52f9122555925e44e91465514b5f2d79b3142dc44242d928658558eb1368fbe80f52874fe928680396314a1d5f61c98bd228e8f425a58f1e3eca2aa5a192861f89e264a492063dd8ee6450a3714a1e1fe56080e24a193df17789054a1d5f656c87c616c82f66ee9eea45ec77e76950b711082ba53290b680394e542dd4aa3d095560968fb22089e264a391361e1945e388a26a3f947871f19f8a1e1884e10f94852d7cee62904a2737998e9063c18e014444328e8c362f0844219e8f220b282d64f686f62d793ea2b7846a30f93f647b92063dd8ee62894b5f2f08b5e49c8c8645e4b5f3dd91463b990b5289cb5e4938fe24098a26234517b2b998d142dd1424fd4f7f1778eb5110c4420b282d64f78bc230d93ea2b78c3e47b917e48191e61f78f425008f1e42d93e23eca22e4a193d61f8917a87f86e63df93cd42dc83e409a1fe3b990b64f363733fb8b5e813ce1283e570b5c2843511acbc230d8eee81344430b282d64f7a37211091423b993da3d094023c78bc230d8a3a11a8ae64f88c3e3ec91ee4a192061f88f7687f87224f363734f68f425008c363d693f690993e22b9a371904c43e79e63733ec8f1e2f08c3e4a191ee1f8881e48193d6) (ReplayFast.packedGroup 6 0x4b3527703385660da4a3730ea12904cc13206747fb1fe8a3658087ea5704a371f987f657147fb1fb87f9262ca3630b40c727480c6262527361695ca2049851420cf1e4514f675e6a2723d9978a50e4f67821979d18dc636531927678c463774c9d9a1249d0d175c5d6617883e3d99896183df2280345d71759856214927257445d71da8f66625863623d867a420889e3c28efe612860e17a85d65b886ee7c087c65e695da521905205180e203e9b71175cf66625863661285ea1da867a3bf860e23d85d65e687c67c086f252152730ae94853d9cf6662690834d3a5753d9cf1e5218bd296786363b985e217796e203882ba5748846214985e615821a3d9821a21188f61f895da07c914a091825242091221a686960e39d6e1dd9d093d9cf1e2f48f7a49c8296094864307c95d909ec27a0a9463f18f8f6e3d99fb918fdfd23da9fbd18dc8f6612863696b864218f92335e39232919463f18fa5a5190d4b63fb463718f989661288f618d94861c98fee133979a846a45296894b27d7864272f463761288f6760a5aa18d864e753c662753463f61288f63e5a5965e685d65b8863e814a5b252165b718d9d8196cc71e038a5b218d9b9a94a9d8196cdf0e6dc866294a9d4d814e05252182ba5748846214860d18fd84a23d863e965979a1338fed96ad84a23d862a96c659723d8f966128486968a11a18fe5aa96ca59696b862b18f862a1959d5118fdd6e18f9f01965c8f69659cbd96cc8f6612a5aa7369d8296be05296665ab19692327d765a31f190266176053177979a814a5a261787c661265a33b49025814ced2968a052969d896967d84a1c885e25b8605362588f61f8859a8149f5e3d8a59e7d465a323d8ed288a659f3a78fed966c1e6801883e185659752186f261588520ae95d1964c4ba3fb468b2b889261a2658f394a17501dc076104a2a9962c4fa39063bb020a3b9909e426803658720f89017c8c2723f0a3be4098efe8019f21960c3ea6a06417216a41595fc84e905657b94d929d1e0c5ea1e0969d95dcfb63f9a5735bf8e8a6f260537d89eea23d9f8931cc27e21ca0512a9c2663138c722de8b862e28aa66c9656f0fd810195acb222ea656708b98fd958cfc209c8ef68ef655f7f29da61269e79956c1e2084655733c8f95872c5be43e904a47248378728835638c566350a0c9256ccfa25656c328f89a224c401f2e286ba0074c6712b8c65113cdba11340d727f96c1007c01e0dd80d62ea58df63898c240d98dd8c8e3220c2602b80a8899733c03a00b80f901ac06a019806e733406b71d806a76365531af9a55953c9fe042577f33a866a01983095ddccd60c2577343590ea112c34200484495dbcc2a0ad57572f88c79561d5865dba54e8a09775561d5869549755561d4320b4974295397760ae9586293977e430971a3cb821a3118bce03989669559106420a55a5dc92425c1655b95396c65dd655795397762c596c65dc65539538c6a5dd654f0b59431952c0ba44656ef12696ed2a9cfb62a990158f0c2d28f063d78f595e20b298b98c5d4aa0b7949975ac2d25125cbb8c593e60b294fd721e54a72e9c8618c9d6972ec65e18b9cb9952dda6737863a7ca65476ee89aa7e7654325d8a0d94fc04a00d815194ecd0e83e653700f8046067653385f832a33f8a0d94bc43610980c20de5e230cd9e2194ac07a867652704b84714cbc5328ed429b096821e204829926fd32e26f62f709990e757692ce43962ef3328d268bb5f27334915e24c91664315cc333b90ae4599cc20c25da30e4a2f5563d58e5e65d837609d667c986467c35d837609da21889f5d760c61e18b9d817c2c2727c253cb31693c9401d1961f79005948c26680282a514dc33614d4d8f3ce8f32330855e3634ab739997ed260caae2ad8982065651f02b84f60d0651b74b9d760e69ced945c2660ab62ff228a4aa62b4477377847582dc5c68dd8ead654d9521d650e7439929d401ca8e2a28b6a82d42fb0be8f4e1208dde4054a9340190de2a45cc307e893571cc9aa24c44c3130a1095e5c60a183803e32b83795e4c74e8ed578f72f9cc21989c715e2cbd25e3940631a8bd65e2a2825e58926039979230e867d11ecde211e558f0b2958d723c862723607309c8142053a071656c7d248f58f36568759587d8f25874b372eca2fd2cccbb22cc42772ed8b35088c276088643b378a439265cbce2654bff2b58bfd2a0cac62a0565b3cb96591a2cbb61a2467f2b1867d944cf365f9650f38b9009942cf0a32460bb2e0a0b988ec74688e401b0069b89941c04e00d8211940cd863e764ff452a4523fa63d303997553e6cf363e68f923688751460c70646d4d8f3638f9526fc2723ed8c568eb89be46059232f0a3d1629d8a652686f652e4867219992211b64fb7da89aa7db64f3364a4f193dc08692858e720698e593ccd7e33053472c7934593bc97e5ae64eb2b6996d939dfc679d84927b964e33298cbe3c564df3878b0629d64db2c88f156ccdb328609499))) (q (q (ReplayFast.packedGroup 6 0x82180ed140c502512882e2b490325194ad3517882f75a850320b8502258c2d6221c2ca4f4482f14080ee1d182561e5a4160b5943a4ac944250f882e0cd944617aa2f657688f625785a6777a33e0da822a6c9469783d8f0a6c6a075140c0ee1d197c660d850256c8696205882e5f6469760d850256c80ee1d197c6517821a3cb97b609587961b9905620b97da17a869644b829622180e2094482f3f0884609f87b61ec909225889061e8d096964478b21687a1140c0ee1d1850218397d9140c0ee1d197c620b945e0868f2e5ed88a23d686e63ec85ea0968696449912e421913614092921e2829a40281da43a915640e4a4b0dba3423d29bc9285c2b20ab8ba630a8a4921bc36e8cf836a32c802a53447d3174a3911adcafa85d421f510821e4f442c30b0945d03bc0ee095875d1a7d5a256a8d6221b468b099a52210ec0820a34217249810a6f340ef1a790c23d0843a1f48a1610e82561e580ee50f944e5178d625b1945a89c8eee514925a30e868903bc69e43080ee0ae959103bc43a1a790c23d080ee07e82ba56b96c61ad40ef1a790c23d0843a2b4843a285869e4308f4209587961b98c760858ac23bb82ba2f495ba5688f1e35880ee2db8f79085cc762b096c62f482561e586e65ff95ae35880ee085908e8a098192b4da5a1ad4a1710e869e3d090c231a86b669687d30b0902a19b46b756e902a56c469f095876510ec2561d9843a51845f317c825119bc2ba56e443b0ae90c256d4257095843a1d0874a512866e285869e40ba56656e469f95995b519bc25610e87421d2944a19b8a160af946519bd44a40ba5d510ec66e821843a0958fb64068f4e480866f1a7875910ec69e51282561b9a5d21d2843a0b6944a974843a0df933e4ce98365f197b64158c463cb87fe08688861ad97da1efa02617a8fb2449912e44f91160a58c020978262491866e84091d633a805e635a1e91add44a8d695b209f8fc21f690261ec8efe882469f09599190b0d46240a9465095c2560b0869e14c874205797d21ad87d260c89830b594611f4c7d24098fc23c08fe63f087da8829f091f4c8f613787e222787d251797c65f6a28e60d8bd208685ea432912e42182964a495da55a81f2257981e84081ca03981c67ae8afa60047d340a87a70b594651adc86273e91391a7c2c21d687d251282c2095869e1ad898240b9d6a50f92b25198c6a6f89bca513945638b87a65168eee91ba272514498351297ba51896c660a81fa260983a31a98062b48c75260c8822604ad32bf8b0a608981238d9e891f4d44a0b0a5d23ed87d2044a36297647d31d682c31d3874a0b0a08610ed2b2512945e40c94666568fb65fb8f361f4945238b8e663e698b230d94562f7944e2b4945a259892649a8de63f742c31d3874a09584de0b08ff2223889a3f0827e409a3be8db8efe1eea00680342c31d3874a82182c2512843a2ad923d10ed44a10e82da607443b5aa97ee38b84395aad44a48fc2da60d443b51296aa48f84395aac2da4d087d110ecf365128f9a62c84392b4d79e2b496a95e7d8022b297f910ec43a0b6980110ecbde0b690566039e8a60942c3512a0860b697b5095c25682182561d3944a0b0843a563dd6a51748875178bce873980283d8f0a25190a6221505707c81fa2d69825221d45e4d08bae2f3a1ce6008f0a415443b512903210e88770b6946510ece6a5fb42c33d982da50e42570958f665e78c5e40d902a51297a2723958d095e5ce8b182c2512a5d240d887e22188765ed93425f195b25f685ce39aa3da1ef91c25bf82560558eae10e83f216342c3216885e0b0a5e3517a5df0ae95b10b0d02a51982c256e62c760ca5de512885a8b165df60ca5d222182ce56d636340da36251765d3974983a40d9835974d02e40c9831973d7d2512a5ce40ba5d2976d5b6975c2be51865d321e8759973c8a21d6887a21f94660af95b9260c2be56d412b0a7812a26081a1972ca6a6f94cfb33ea0f98c0cd260e880ae1439b4d092c5528c0405b092805a03c65c72ea86be918509b3499099970cd1e35a920a0d98512457509b35aa2a242661f3022a1f282a65bf47e8e418acc3a68ac65bb5ea81518accd2626a8cde8ac915d96cc0be03e62b70e38d2602ba2b596bc9e203f5cc34839216730906603c65ab3499b4d444c07a44465a701fa185968c98e03f55330b49531967c54e92b65972fa8f3e1d2a1d1870e1c20c1657701c80fd7a2de8a09d64670b494a9914cede2ea612b2598ad62a357eb30697e9400ce364006053046a2c12a4ce362598a1e2a45fbb40c902e6365f5f41c81d57c8c0ba5eb5e8b46b91964a94dab36a8831562c26621190e555ac81e38d8fb240248332fa8a11206c832206881e562483355a88325ca5daf5b882d65025c733349c71112cd2a36f85121125cbf79a9e121439c496d3c3428a88d65614de8a26a9b4d5e6c9aa76b578f388a3bd5e2c93e29d56037f39e7a1449e1d570c71a3c7902e3bba12914dc5a614d54b305e856e) (ReplayFast.packedGroup 6 0x2dbcdce8994af305a988d2a3d89a1fa99612a0ce463228e49293d0a632389163304a1b47f90e9265c4b2444470310190b5094c2528a08266094870258482a51fddb621cfc1ba6b64703216a53609496c64a74297046a41e4464253211885a0948a1a61742531c08846214885a21887e2576873e62685d62439856521821a625870e2f48fb23cb808207c984a257875e17a88ce44b90860a59292094900a07181ae0398e2e708987e0468da68b08ead1cfd5da211885221687e21cf8fb225789960b5948a51a8bc240a9e2617a92927ca92061f1a1821fd9439265c2d651b473f216886226547031c0873e211885a286c2d651c473f5e48846214885a0b5946e502946a57686961bb81f22d89482020a2c230c8bb23fb8fe63b9a4c23ef873e120943a17784d9265c2d652346971a5882f245a0f51fdce224564703216870252147a33688ead1c0c846216985e214985661288626268f2e175934e1f888ce44b8296243874e5b880e249098921a5cbde1a5469f7ba839a787466f6c0839673c42ef0559b250b0c42289084350abc27e3f0909221182ae24087b21ed87a2172429b205823f3cb8a1a5a7421f087823e0a6944a5018b8a1a28c762bc94062e296c65769b2663f885a41491190a6e086317829a3d987f60b4946289c8a8e2a994650a6e0860a686fe1c094610a6d2360a682c289c96c60bb82d251842ef03b82d2514945a433943d0a6cf2e3c8983908fc66e08f944a0b4944108fc21e19ba08629397ce31197ca3c797a65f296c65f082c25108c6a03b8eee07e872663c8996731823e414a5766e7421f19ba3c251294062eb8b7a31da0860b08c4e1a794624f494420878f220bb8af29589456511816a0a6469f31d8ac25018bae5b182c226380ee03982ba3e695b656b95963c88b16086a28289c869e85695a61e589265f49f6919bca8219b8fb60448f4220b466f2db944a430866e5194b6f0b494652a0ca823d78b6e0ae8f5f8f182c24f48bce5018bd656ba28289c95aa5698f4b039867f30e867d303c3867b14a9330b8a5682a4a832a08a9282194612a4ca9251290c24f48b6f89c82ed2a4cc5e3d988062a3cf1e03b8c6a513a28289c9456514816e2a44a830b48a823178f66512a0865b1a4262a382ba56d4a8f5b182ba3c780ee56495ae5668726420910e88b4a830b490c25124a1b46f88cf08685ea23342c331a944e0b09d6926de1e687a42c331a82c10bbcc5e03b9452821817251842c3513a086601933203b82ba5688a4e430958a60297be5f5821a52f97b103bc2c203b8fde31a8b0a51394062e2868a0ae8c0d03bc0ee0b08c760bb94062e2a2728a0868a0ae95a90bbc2c22bf945503bcb6e3d282c231780ee26d82ee415946640b8f1e5128fde24389021748ea21f88f663f98fa62a049b781682c10bbc2ba03989662db8bca2a3919e436917e4a5925626e89b61e58f5e43282c25b18b6e3d280ee0bb892660b902e8ed94490bbc2c289c94062e298fe1f89b260998b7a5b18a7a2db8f5a3d28c4e0bb98164028fa64178a19432c2c25b195ae249a2725694a8f2598b6e3d282c231780ee2a395ba40b944a243a27217495a63d98e364a94a8f0b094062e29b260558a862a38a1e0bbcb6e3d282c231780ee89c981640b8e3651282ee3d9508f3d8a1a1415c2c25148b0a3f74b6f2db94620b48b6e0b08c6a60182c231780ee423944a0bb8f662dba2726048f4a60e8ae24158b8a42497de3ec90c28a097ca5969821423cb6e0b095b642396c660a508f0b094065188c6a8a08c762eba27260198222b09812039896686b89266834bff220928d0a6cbfe0a6505750182c1406d8b62aa4fdf31d82c13e6d5b689193d13d2c2c25018b865868c75303cc6a5684b6f82182c1242cb9e3cca0a521dc54294946db3ce8d7a3e746436d79b1e0e09afd0bbc5d221689090b0c2c256382c25128b6e40c88750b0c2c203b890224386da2db85e2174a22a1e5a12e3c282ee60d945e5ed8f66609821a1c180e219091b50bbc79619e82d650e943e0cd86ee0b293d221182ee5119ca617a90520da9ded190e22249042c303b890e1b68b6e0b082d6178879608685d260d97b660c8f662f49a5a038918256c912e0a5864284046db1b68f4a300c2d651046db3d28c0231b80ee214822e96192ce24282b230380ce15386da17883711b6ccae3d486161b64f4b30097c643095b1300c2ca6964b6f300944a72389622db4c6f0b593d1300c2de2dbd45e9789c8e75a4ad30189c7108dc04201382368fb485f77e83b2778482f8f094491acdde6709850e78c467f249867d140cc568d097ea90f42572c98b1a307929d03bc50203b97ee3ed82563e1a469095c0ee140a0863ed82561d181128d79449095c25603b85021ac879648097ee20b885e1d4a12e47d8c6e3ed8f363159be2393a156876960e2b480be08d46b35fb920223d8e8a3ed87521ac8fde2b4d7ee3968e4e3158f063bf9d7e330485f1aba34120bc87e2178751140c502)) (q (ReplayFast.packedGroup 6 0x751b71fe9271456c0627c94c0f01b8c0d285c862285513f33796c1437cce25bb493b33b89391ccc4921cc4c671978c6528bca2e96350cb107a54d427c3f28d2508315ca1651c0c07a1c0505f132a119415c4d6473413b04ea49111ec13a11e4fff878804d3f3e3a20134f7f16a85a25124f5f91e9b313c6c4ae8e247372eea3fd1cbc72e1cd4d63202a34d24ec06e24e4cbf437a12932ec8c686e4c0f33b94a60c1424b03082492f9c88e094889d004c0120019aa28004a0f022a19a29c95de861485f160a29120bcce2800473313a81168d146734879226843a0d68d180060c345ef75d83a673b45c317085ee47183c60f09b2917bc5c26c79de20f29df9170c5c217b83960e69b8d17bc5c26d783a67b145c30e483a20e79b690ddc5c20dda51a0e483a274e45c3170885e0ea83ba77a45c373b9cea0f19cf50ddc3820e38c0d0b3cce287a42c315d85ed085cfb6407410f2e78831013c04e043821619c905508fd78e4d0410f0438fc22f9804e0af82ce4b7421720b810d069cb866f2410f04381a601382164da41a719c804f06993ca3ed810e0b0823e4dd9612069810e08f82c24dd804e4ae83764da87324df902e4f28fa663f87e2789929248189162f48f1e3dd8ee6643937242093510ddc1a6043823e0b085c24dd42c33d781a508fc376069c04e283810e4bd823e4c38ada0b0930e2f0902a8ef87da37993022878c3642781a5283c10e20b92f5085c2be4ae404f32e8a0e04393760858f1a2ca804d32ee0860854ca71d1a5852c7c3c60ee9af90b0c2c24c54a0f0dd810e0b2a26e4bd43773d7810e0dd461b2fa8a0d0ddc2d64ae42c33f38c560dd4217043937a20b8215013c272013929d085d2e20b593c1043c10e19c82164d782c24c442ef3c78bc23ec902a9064217043867200d8b1e0858c568558fb691da0a9085c2c2043935e18692aa08582d64c342174aa891632c8ca60bb96c689c890e4bf930a4c097d203992ea36b8d62085461b4c592aa043876a08f803632e804a32c804217785e217480fa11f92ee4ba92f239f80e210f8e366d642c30438cba32ca39e9058e7e0b086192f8de6678d84a2744461b8928036012a2c23dfa53d0b0e39e32c8cba043a41639f876a0128482576891600d891e32990ca94582528b082c2937a53e177890e1368eae102a4550b0c10e00d804a8b08fee90590ca945804232c90c20dea39e32e8e7e1da95da417804e32f861a4d7823e2c480fe053914a0b08eae17888f62f892ae4c68e362f242c300d804203f8cb232e876a01284823298dae3a982c23ff8531432c04a010819d417c10e170c0425018b8a1704fff00d8ca60cb8ffe4d082d64ac4fff1f186352f8d36643293c52f2c2d64b9410f0438bca46f905e0bbc91600d891a0108be244f8b0e46d410f2f2915a47582ee04382d20b192a9043c04a01094062e18b8a0438ffd0bbe2724d7823e0b4896631792d64b892e62b58a1e40ba28605c92964aa90da5018a862e282ed475cbca0b492d146fc2de2f2515b2f282de456518379e9eea1249fc9456cbca417c2d24b74bcb4d7823e245803632c8ca6010939e2f29322456905e460938a0408dae2b58d6203a9bda6f391be4e6a39e4e851bf2c296c68e35183456a39e46051b703e8a05460d05e4d793a231a9399417d0ce2f293224d7939e2458cb23298c6a501938a36b905e2f58d628e39ff5456d15a4be51578b5914a6434bcb4d7939e08f90ce44f938a2f28ad6455814e38894064e38fee2f58ee64e5a38e868515b0ae92c5455c036012905e05450cf433939944fc9162468be22c3a2192a2c16e2a2513708b82b144bc882044822e5db51172fa874e874510f160819d433c2d64b150cb08f8cba0128cb20108252216816e38d8e7e067837a70c9c3a1a09c0d424dd824249d4e18a5093760864e18a50570b293993ffc19e6c94f9b0389bb93c6c91683d93bd392c9162478a7508fc23e43293b92f9cc4e0ddc2724d1423f4b683764e490923e692da0dd93923d7936e1fc8be64d8823e4d64be74338be64978f9a4b683764e4891608b8e4a4ed87323c78bd23dd8ee664393ae4209359392cf3e4154be74338f9a0dd93921f7910e4c18f5e4db8fb21fca2865a78ffe4ed93623c68be63924f5f3f08f5d443d2da0dd82be4e450cf4b6837643393913e6d2da0dd93923e690cf0b693b13e6c3764e490ca4ee902e3e650cb4b683764e4a39e424c2be4c1505f2c2a2493e6e0864ed4f5f316827e4d143770dd8fc24f28f9920bcc4e8eb45c363f9b2621691190ddd35a4db83764eb85c24179361170c82e4ed86724c19c8e4ee8f5e40a96c64ec43770138cbe185936e20b93b600d8cb232980422ca8eee938905e4d886f617a9f0e05793260dd832a77c9d660cd83820bd934a7af85c24cd505f4308f99415cc4e2f9a3ed3f7c40e94a482f20b804e00d821219c95da4c14f9b19c93053d7c81608f92d9392cc5a08ba3ed391cc1a3048ba9311cdb63388dee836a1e9) (ReplayFast.packedGroup 2 0x48c864e1969c761959cd918ad09218a9d81424e5b6424464f48c865a191864e72052370c1882e7e5479f1e7a0dd092c3e609251f73d19355475c99e30340c725d89ca0318a75471d1c68a0804d473c9aa6f751c74d382d64ad510f0468a9e033910d46fccca34792228228d69007cba6))))) (ReplayFast.packedGroup 0 0x65b222a482225464f))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(3,15828877659785),(4,923311602715141622283),(5,16172475043465),(6,7331012052806152),(7,4151137043749097111),(8,8636282449259699),(9,7298155903778819076),(19,105667),(21,16311526185131),(22,4758338403678032390),(26,13491067975685),(29,12736898866825),(35,23129574037),(49,4258660143545552521),(53,4439755275991592073),(54,14321487269511),(59,45154860),(65,8775843361131652),(66,52514953),(67,8777913554014856),(68,34291150495),(74,4294759101666768527),(76,14183504092806),(78,27702433451),(87,28504847017),(92,8812358572575),(94,6837815472627332),(96,7296520127323780),(98,7296517979840132),(99,27836898958),(104,27694546063),(105,66968793),(106,29976239749),(118,20493313791503),(123,31452649643),(128,20149464254508),(129,16867594957489),(133,66968766),(135,59070508),(136,41756302),(137,13356179985540),(140,14595962014345),(141,8670640299928734),(143,15419384315948),(145,25684435627),(146,32124522121),(148,25954172462),(149,211),(157,23376050819604),(158,21380013195),(160,14311925762056),(161,13356717902980),(165,14183638325391),(166,4512334934207001),(168,6732192562353286),(169,21381065870),(170,25543128214),(171,50689695),(172,25543126158),(173,13078081645710),(176,32126883471),(179,10281332988987913),(186,10278584881795109),(187,2292092597885236783),(190,8988394725660298),(191,8142874722520726),(192,10280715588489253),(193,20075359784997),(194,10280715587439108),(195,10280715588487684),(196,23395376774),(198,32928518309),(200,32929829029),(206,10347922430381574),(207,10351222040580135),(208,10351220965264902),(209,10351222039006729),(210,32123213479),(217,199463),(221,8175442374248489),(270,78981),(272,11760318409382447),(273,59091664),(274,5378642594998538279),(275,10492441101620746),(276,5372203513187933706),(280,6904022703862214704),(281,4367592539003116203),(282,2310106995454415413),(283,4151347050742374042),(285,17273598859435),(286,27291900075),(302,31856088719),(304,31854512772),(319,1182775522677467684920),(320,4602447396448325799),(332,25952604724),(333,5444222898795205134),(343,17144094510274),(368,8175442374234153),(370,25953132703),(373,4042028999159365678),(379,2143142813759340562441),(380,6146009968129091592),(381,13483597802805780),(382,49114783),(383,215893),(387,33470903990),(390,8776878598490248),(394,16792295131189),(397,8315629300906029),(399,16798722586681),(400,1700276840812976820744),(403,16792291452981),(406,4511986727751605406),(411,2996169743511343652),(412,3368497884906333951525),(413,7516089421033654292),(415,3102076522762760),(418,27425586838),(421,127701),(423,6203874128197673),(425,10351841726713381),(428,3176526907431739439),(429,31998186697),(433,1876493624525727752),(436,13081444705446),(437,17208109275802),(438,33480880312),(448,32931924617),(459,25813905977),(460,20493046666767),(461,13238136261078581),(462,13796678494083112),(463,9776435061256),(469,8177645703238280),(479,23801711241),(480,605636477998175472085530),(481,15417622183993),(482,14663337467551),(484,16036111404687),(485,23129511976),(487,7825388855981739),(488,17143155482793),(489,17477865620012),(490,25550480554),(491,7825385092896394),(499,62223531),(500,50689711),(501,128205),(502,105147),(503,211839),(509,12113722505224),(510,6556823548625471),(518,4582213080711978536),(523,10281332988987908),(524,8776879538801800),(525,1913118077396995599),(526,8670640303840903),(528,31860285611),(530,15969947823752),(533,34288009911),(535,32122162831),(537,1126029653132766202377358),(539,6697561039654559),(541,12805624387215),(545,11840981850136),(553,16309915047562),(554,8988677133927599),(555,33484804792),(558,10317281478887464),(562,25952075418),(563,5588619562386745881),(564,16791486136373),(565,32931145365),(568,3429002803709505077),(572,1876493624525753364),(578,4494291604902878914),(588,11406618723912196),(589,11406619797654020),(590,22276404709925),(595,16315023724741),(596,14595962014340),(597,15695473642116),(598,16040144767620),(599,25012299413),(600,23126917676),(602,141381929718867677401198365700),(608,17065547186732),(609,32130567823),(610,4511848054402947226),(613,15691842144905),(614,30120407641),(620,5849409927274025),(621,10386267629963785),(623,66973883),(642,15970888681608),(643,8354667072948872),(645,34276195982),(646,188203),(648,7444104398663094806),(649,8346679073872457),(650,31998188174),(651,31595798217),(653,1182775522675853127700),(656,125076),(658,17547939893415),(659,8601647833002197),(662,16104159270543),(672,25168269057070),(673,11757088458443790),(674,11759150178276399),(675,2346778278894571127359),(676,4511425017161004164),(681,34284607647),(682,32928516740),(683,16383207118022),(684,14321487285390),(685,66974415),(686,16383207115918),(687,16383071587470),(692,22279223282185),(700,4582917176171183631),(711,3176313734648058376),(715,31319215759),(716,23380216818244),(717,23380216818196),(718,11970670340647444),(719,81541),(724,60140233),(725,7614489052653700),(726,65383060),(727,4583551325958077983),(728,55650955),(729,13238136269205527),(731,16309646347919),(732,188197),(733,1755652461492973095444),(753,17072550621780),(754,34142485601),(760,3753199043803634218),(761,8949980942916654),(764,17072545414264),(766,4259643996797229732),(767,34288004767),(768,12530055670828),(770,30113610810),(771,2678969353654309),(783,12393708111573072),(785,3912961640909321),(786,17557085608657),(793,20080732949013),(794,115401),(795,11840981850142),(796,25144679071),(797,115408),(798,59093200),(799,25028546304044),(800,66974433),(801,220001),(803,32805857988),(804,32805067465),(805,7011619336587609122),(809,33470903991),(814,5480923567212484648),(815,26334344286734),(822,32805857940),(825,22280833894933),(830,31326310597),(840,10316250283544616),(846,17484853345376),(847,11970669802986004),(856,6768205724679711),(859,4293623424367744527),(860,24755145314344),(861,213845),(866,605636407174237379394619),(867,17144362927288),(870,4185826977996690084),(874,8775229331034760),(881,16318115456154),(882,208749),(885,16455554409626),(895,27983483017260),(899,16661983364269),(901,7297279543834266),(906,8178677569393288),(913,17281662946454),(914,31730014915),(924,8989225404431535),(925,4439684908055109270),(945,17557215627458),(946,295536211217073629822477334),(950,16448965138603),(951,13352958760068),(952,34291155615),(956,25010198699),(957,8812409389685402),(958,32936921749),(966,4221926203455461925),(976,66945719),(978,3102076522762777),(983,6780178051370102839),(985,11980299590700),(991,25814917679),(995,31455797931),(997,33484296376),(998,9363044454937),(1000,34279888073),(1011,105155),(1013,17279518606523),(1015,61164169),(1022,13449243308649582),(1023,66953411),(1024,605636478632801317969422),(1025,7444458926201937422),(1026,13449173917031486),(1029,34291182830),(1030,16865318754469),(1031,34291178686),(1032,34290130110),(1033,125115),(1039,5280543270716836868),(1040,32125832847),(1041,8670639898856598),(1042,203559),(1043,5912387943879447048),(1044,55650951),(1045,62214309),(1046,16311526184591),(1047,61170341),(1048,17144362944706),(1049,207625),(1051,207631),(1052,217873),(1053,221969),(1054,3176525669672703001),(1055,51730597),(1056,16449637537418),(1057,215863),(1058,125083),(1059,610303198920563813554756),(1061,32931931799),(1062,1895035234288684559),(1063,16037322251431),(1064,31192355504),(1065,125163),(1067,201509),(1068,17212542391450),(1069,32927468164),(1072,50687647),(1074,31329710729),(1075,30115987520),(1078,217935),(1079,25028539209253),(1081,26088128154),(1083,217903),(1088,17556679805122),(1089,7444104811786046486),(1090,128173),(1091,32132910735),(1092,15691842407049),(1093,17144220058281),(1094,27694538374),(1095,11759150178277902),(1096,211767),(1098,27425576073),(1099,34273574542),(1100,6128983214411520585),(1101,25549422222),(1102,66955970),(1103,11407237869474308),(1104,16796194261652),(1105,6777925770109284405),(1106,32928516757),(1107,3470297994296363876917),(1108,16452052139151),(1109,15490522110117),(1110,1894190812849786377),(1111,20217631100425),(1113,201541),(1114,187205),(1115,207685),(1116,208709),(1118,6239472031135780),(1119,215881),(1120,8315629291468845),(1122,213837),(1124,217933),(1125,211791),(1128,25146769038),(1129,219983),(1132,31998186126),(1133,3465321337369165358),(1135,3912969836582952),(1136,4261370867760654),(1137,51207214),(1138,20218434833935),(1139,2180467588098120782405),(1140,12528190827142),(1141,1894367009587613733),(1142,7083676930625537058),(1143,8988401584932030),(1144,208745),(1148,25550470806),(1149,8706651596096695),(1150,199535),(1151,208751),(1152,66974398),(1153,215929),(1156,203625),(1158,201581),(1160,25028816327212),(1163,33484295896),(1165,2697482933075846384132),(1170,6597816280586419758),(1171,27432946341),(1172,66944175),(1173,22556249461289),(1177,11794198722288202),(1181,12529940123279),(1182,4439367835568378503),(1183,4114897349886708361),(1184,15971963998916),(1185,17209049584794),(1186,15695473642133),(1187,34288008375),(1191,55653522),(1195,30115975208),(1202,3212767074552666661),(1203,49888915),(1223,2959155240359973412),(1226,7985977137737),(1227,50680372),(1256,8953899163648609),(1271,50691245),(1276,14177430941711),(1281,115416),(1285,95765),(1289,28507736741),(1298,25814925356),(1311,14179574231055),(1319,13760154599993),(1320,65120421),(1324,6837817086647940),(1325,121509),(1329,16240626391589),(1331,17212410266797),(1332,13357121608836),(1335,31735793858),(1347,28504840873),(1356,17482160576577),(1366,17281938999508),(1367,171849),(1368,7893279126871080),(1370,13449173369910831),(1374,7259546741133327),(1377,33330098216),(1378,26088928927),(1379,15418977730604),(1383,13238136257932841),(1392,2292092253344393748),(1398,81556),(1408,8385585181915183),(1410,75923),(1412,115351),(1415,8949636802314815),(1429,56732293),(1438,1182883750152165175352),(1446,4439931887864602281),(1447,26268053304887),(1448,1182883750150548782136),(1449,66936479),(1451,32542936258),(1452,4493834345778360514),(1453,64084123),(1454,33749059778),(1455,8668230820127903),(1457,115413),(1471,34290391746),(1474,4186389996668012676),(1493,59089097),(1500,3746602165178009931815),(1501,10281059184822788),(1503,20081801185813),(1504,10281885027553317),(1505,66940575),(1506,8318177032639689),(1507,95917),(1508,65372841),(1509,12806297312423),(1510,1921997983236976035849),(1514,31998188233),(1515,44110470),(1524,30249677481),(1528,11759152459979334),(1529,34290107055),(1531,66974446),(1532,17556947710136),(1533,185157),(1555,32935873173),(1556,1921998196476869644842),(1562,3717733458185305615),(1564,2347211962708339753006),(1570,8988468927568942),(1577,13218598912057),(1579,17068247806009),(1580,33484826825),(1585,16248989376655),(1586,8739493974675513),(1587,2180903036841078382735),(1588,12393708110520397),(1591,4584398364652928052),(1592,16034633436815),(1593,1774244517161117179423),(1594,4529930343183637156),(1596,33341665974),(1599,49888918),(1602,13449243308358715),(1604,78869),(1605,14871242822280),(1607,1071859813390835029012),(1608,11971014608316948),(1618,16448965925035),(1620,33334586420),(1661,8178122433302569),(1663,2208571990145612206728),(1664,8178123507044393),(1668,3428586088799426086),(1670,188265),(1675,8389227854724655),(1680,114349),(1681,6063264265689127),(1682,15348110280749),(1685,31320526473),(1688,31317904009),(1689,16247773284397),(1692,7858231926880297),(1693,32123213455),(1694,8847939646900418),(1696,16035036089990),(1697,130796),(1701,8212343651896452),(1702,27425574532),(1713,4295286025266943503),(1720,4439684908055106198),(1723,26485002886),(1729,34288008379),(1732,23801450149),(1734,117445),(1737,41757838),(1747,1108699751950153960966),(1753,13149490731179),(1759,10351428197436934),(1778,66972910),(1781,23395376777),(1785,16039743163012),(1786,6203733590430247),(1788,120987),(1793,4257390680574286350),(1799,4257602202076471341),(1825,12254117429301),(1827,66945695),(1833,6486178581737525),(1835,4601991104767824048),(1836,32123738283),(1838,30115183640),(1839,4185333223974271023),(1840,1705439627506012945386500),(1843,44111497),(1880,8386548874665013),(1882,25814915097),(1896,5299826304731077671),(1899,15416560737320),(1904,62243505),(1908,6204148994562597),(1928,3428585126997286441),(1929,13449243308651070),(1935,66940591),(1985,8174891812573229),(1988,4185825808144715817),(1992,44113545),(1998,16447756654218),(1999,46484105),(2000,17065010295351),(2007,29216527621128),(2030,8741134788231732),(2047,8177093504442433),(2048,10280714513697284),(2050,27425578628),(2051,95892),(2052,33612735627),(2053,10281058111080964),(2054,65389264),(2055,16863704746628),(2056,56966798),(2058,4582425770742852750),(2059,31326309001),(2060,12885122159762475),(2061,25028545501227),(2062,16448965138058),(2063,31455796395),(2064,1792763079078849356932),(2065,64084155),(2066,17144229513944),(2067,31863181509),(2068,62201476),(2069,11687544483519044),(2071,26078940292),(2072,11757088458445326),(2073,32809535682),(2074,31058927306),(2075,4151347050741060762),(2076,14113043211438),(2078,27836125838),(2079,13449173777284155),(2080,27432933513),(2081,127713),(2083,1025761566907089049640),(2084,217929),(2085,33611404939),(2086,31595798214),(2087,63530651),(2088,12529525097017),(2089,4367592540887420098),(2090,8811376985331844),(2091,25097518732815),(2092,10527631930857516),(2093,4367803924678794925),(2094,33481133752),(2095,26881102468),(2096,61167781),(2097,32529540757),(2098,15828877659791),(2099,27295045803),(2100,26895258246),(2101,203557),(2104,26486067365),(2105,8389854532038313),(2106,48053902),(2107,32932193938),(2108,203589),(2109,65383108),(2110,30655221957),(2111,125037),(2113,8811376985331861),(2114,31854774916),(2115,199467),(2116,31317905573),(2117,16311525660298),(2118,31319218341),(2119,59857061),(2120,32939020485),(2121,64313509),(2122,22967089926670),(2123,45174949),(2124,46485157),(2125,33350340308),(2126,15897598187146),(2127,201515),(2128,25028816324652),(2129,15696548432516),(2130,44124717),(2131,10383794401466408),(2132,3212766661833941013),(2133,130765),(2134,28507738309),(2135,27425592964),(2136,3811453721503374023194),(2138,66946223),(2139,66952898),(2140,64311461),(2141,16383207118025),(2142,32932193941),(2143,51728549),(2144,6777925769841634869),(2145,16313948932740),(2146,10313425657288744),(2147,16864779538629),(2148,31455795371),(2149,6903672856501586966),(2150,62236869),(2151,31316855428),(2152,2092772303757417028),(2153,10281334062729737),(2154,14389802781321),(2155,22962928652831),(2156,8283611403474586),(2157,10316525698324524),(2159,33484271785),(2160,22343102517285),(2161,25145463962),(2162,1024948944796731330063),(2165,27836912303),(2167,6777926182836940856),(2169,151333),(2170,10280714513697289),(2171,16105367754383),(2172,8811376983496858),(2173,25953923241),(2174,32931145362),(2175,32939022533),(2176,49903274),(2177,25550480045),(2178,16657541588652),(2179,7191378912387628),(2180,17143961055409),(2181,44125833),(2183,23129522737),(2185,8175442375020583),(2186,33484271793),(2188,31868694705),(2189,119525),(2190,17137101791407),(2191,26880053894),(2195,33473004215),(2196,31736291439),(2197,3527587691012792314942),(2198,54368964),(2199,1611509854265965989365822),(2200,14327544116451372),(2202,128660),(2204,115405),(2205,6486037373407781),(2206,6768202503454263),(2207,16312470165130),(2208,115407),(2209,26267917517371),(2210,33344797816),(2213,30108831775),(2214,30108892200),(2215,14177456166025),(2216,185127),(2217,5588725115503012377),(2218,22586135172),(2219,1182775520544470100500),(2220,3842321375841801),(2221,1895035234691074575),(2222,27690344070),(2223,2069753493726794387496),(2224,62198916),(2226,10351839440555526),(2227,30106239028),(2228,2346093309130715192360),(2230,12674015933009960),(2231,15417631883318),(2232,33317503540),(2233,2003297548416342053),(2234,10492576929961482),(2235,6489025786398395913),(2236,17075377121445),(2237,50953375),(2238,26885001268),(2239,33333740089),(2240,2165429059816541711),(2241,2346201817042747686455),(2242,10351839440555529),(2243,28506663561),(2244,17075375556820),(2245,30115129368),(2246,4367733418490417319),(2247,66945711),(2248,1025597568283200200196),(2249,12530342776457),(2250,4367733624648847527),(2251,16036111405223),(2252,6597182546201040399),(2253,12814753958238252),(2254,2346201810574659575327),(2255,12530342776463),(2257,10492439491008010),(2260,1958964517782580133918),(2261,16036109831814),(2265,53565575),(2266,12528190827145),(2267,62217387),(2268,16383071558791),(2269,16662251275439),(2270,4042275347587439168),(2271,4042416647720444480),(2272,31860293291),(2273,24206461151824),(2277,33476151444),(2278,46485129),(2281,3537026258733922351),(2282,29851489467),(2284,50688173),(2285,50688169),(2286,26088128149),(2287,121019),(2289,48062111),(2290,605636407630808374082574),(2291,25924320133691),(2292,4474619265758016009),(2293,30115183668),(2295,26887656070),(2296,26887659145),(2297,1996074744839839223940),(2298,8354663845941896),(2300,6556135953077380),(2301,14663325914246),(2302,23395376773),(2304,27426903684),(2305,4222172985464542858),(2306,13766487773828),(2307,4439931887864606383),(2308,5990147416677933),(2309,50683551),(2312,8671741968487078),(2313,28504848055),(2314,6204153843964458),(2315,14936870577318),(2316,32805065412),(2317,4257177095864869421),(2318,27295046827),(2319,4006810749039628455),(2320,17273598334602),(2321,4511000462997132845),(2322,7893269429891087),(2323,4041637149800687657),(2324,1163753641890543205946500),(2326,8740318761284271),(2327,4263160532193812),(2328,2051487103507484191878),(2329,30089970228),(2331,2183831177381321289),(2332,15836137227437),(2333,130733),(2335,5779041181522475),(2337,13356185759364),(2338,22962928651278),(2339,22827235056196),(2341,4185791312452470920),(2342,8811376985311277),(2343,22962928651295),(2344,27425327748),(2345,4169151857939541654),(2346,24459379257),(2347,11979644804746),(2348,3320423693465967145),(2349,2346201392622937601567),(2350,31869743317),(2351,15829951401615),(2353,28507736708),(2354,10351839844781577),(2355,188199),(2356,4511848054394542251),(2357,16315023723140),(2358,17075373451475),(2359,27567690436),(2361,4403828865601927213),(2362,3718016174550978624),(2363,17279244668610),(2364,16661581501122),(2365,53565093),(2366,4186249252711985161),(2367,33599605397),(2368,8777844702417592),(2369,55674517),(2370,33476156105),(2371,13456871170567230),(2372,34290893487),(2373,49888910),(2375,10351221367918095),(2377,12805221734031),(2379,2143972110662565974692),(2380,3898195765886259332),(2381,27694540431),(2382,32936923333),(2383,53577388),(2384,8178677567555720),(2385,6905499985678908),(2386,27694538377),(2388,17005032066697),(2389,17143961078456),(2390,28493818500),(2391,8315216169302061),(2393,49901215),(2394,8672084219759766),(2395,8211725042388100),(2396,34287748273),(2397,52499078),(2398,14596223612047),(2399,50687663),(2400,16035440316038),(2402,6597182617747481127),(2405,33472999081),(2406,16656067552917),(2407,12185803234954),(2408,18423023689),(2409,16313948932745),(2410,2165429058339360262),(2411,14388847512708),(2412,22588232324),(2414,8388132511749252),(2415,13694362858331182),(2416,1025689331325168799241),(2417,1050361397559950229449862),(2418,31327619716),(2423,7893140329486361)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31066,get4 s31066 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31066 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63b83365c9583b3da9ed960cc8061fc95c5289cee6289446711987b550dc0e603a943519cc49a19c40c725c80c560bcd2a96247833ec87813b3cd463b3558722895854efcc9a4ef582b332a335007cb9600758230e9a2ed4c8c05e4c8513f018913d607c08a9724a2f2be8a2d393ce5a3938e660138cc12add7ee3938e5a2ad804e157581b0199cc1605c3a6970490b3ce89095cac4f6872478320587812a3d72a2a35813335a2b5602c51e8cc412b3098129601cd1e8234b9f3d48b9e3d1a0a5600ca7e14a9231455d07e45556fb38d96f95ffd0326594e773148f5239d472b28787295fee5723a88ffd39cc91a24796a922ac8aa39c57eb10f98315f7df5a794851e70d50a75ae91091c5c71662a472b2b1a0611bec72a1be4b5b15a8e7d024e0f62458b5a3c290a602487a15f5ce967eb571780f8fc92accab2013472b1bf872a5c557cf35e8eb95f2d962626843e60d57c3388910a17698e95efc9267e74c43310a1615eec8e67d157b31ff87f263b57a716e85aa5b857a37e89d920e39e0d5e7c59a894576f36797672fa92815cac8061fc985d58ad6262499629598c92659848f32598ac623c48b77e288b67d85713176971135bdc2635b9e315c7e172136571b52a86ea53246fb53286fa50b57133868d963af570f5e3821d2b5cad66655707679902e67a56fb05ba1295bdc97639f56ef057a1f55b3cc223f850a336985e2428556b2bda25a6c6939d32fd56a38d816e32f56cb00b848159ed6ba1f5566b59e966a40a99a95b0c64a199a1dd5aacabe013567b40c966923ec15e23e566b66b903667b5527549966a0b599d159ad52659e82ba59a567b59e95265aa90c25018b8a3d698f28ec86895aac2d2661567b82199d5043cb06043565b0e39b1d222c13a1e741330348b8e30b888a04c561b8708939583c08686755df6ee9da60ef9fbd56ec55e3fb55af08b82a5561d5ae424548f561948e56954136379fba62e902a62f46f31bc87161ba94111bcd7121bc941956bc72e1c5871250c55ab56a903640c989d56ad89a40b989552bc72e62b50931cb94ae42498bd569d7425cf902a5d1548f40d902e5de5483651993e40a99414ecd3b20e0838a56550135349ee61229e753d5dc6a1999d452b7d7025bd8ade5be4be32f88f5612594813d5d48e7644ecf4048ece3d540933848e1e83d906202498b286155a3021959b8428aaa3fb55976d884966ce52cb559863a4b25567728848a72454d312584a21979c89531cb822e18d5952fde721419c15529d3b65ab548f2f8848e74d5483799848a7b5547390a947291f9ee951cddd21239d4951bc91a2478aae013463718d946e51c848e12a9d1951cdd3e1279d0151bc63653184ae707546736094dd502c1224f2c7ce9108fe54efccae35e8f153b6d38e3b64aa330e8aa14eed38e80e4d373ad8d363af53b73ee8f023f853b34ec9dda1229de54ecc4a21259dd54e3ce6e013a3752d7d38e2d795d220796954ebcd825ae539f308a06a5ae539713d9dd94e4c07a842538f2d7963105ec17a534537f48f9405406d07e406537b01e83da0c7501b4068c8d4dcd372610881660f5373207882a628536f2b997654dad36a4db9c9e18e9eb14dbc6521889c994dadd2e8549c694d8cd7a157535f01e831d069c1a6501535b55982ba50353575b182114d4cbc286046577d19d8a4d486561949f8685e9cc94d4df4676286227c5481b206a2d14d3d34a5b296ce20596e94d2d34a207880e5c7534b5c3882a5ca500f308900e2af43c34d283b60f09d394d2dec60eb9d754d1c16e400410f22b8d9e04351b70b295c52fdcf1e2f084fe2fd967937ed16a37e482772e88260b582ba59248270b49cb91fec7fa46d93462038826588534763996054cfc22e21ea0412e4cb9237590614cec57602e8a9e4cdc12e067470f1c3941a82894311c3d3365c4870e5d053371bfa0a25c65333671816a59953273fd88be640532333583be800531b65a99ba40c99bd477cbde2ea4bc70ae94690a8c0ca0a8499b2f1899a2ec8bbe5544fcb136863603b48ab3f18fca22a91dd4c5cd2620d5313193a0c618a530b7e29f2a1de9e794bdd2f66c846e30d686e14c1c0ae34984f66d352f74bd9e11410d0427875303743862279252ff143851e78652fb6d883a67b652f70ef9cf14bcc5ea7c052ef15ba5250cfc4fa0cf423327882310e4c4fa0e452eb4ba83b20eb9a154bad9f20f29a5d4aac39a4aa44f313c9da14b9cb1a2e38b7a935894e01f8a11333cd1e33383c63da8d650c3ccea0c352db1ab857a8cf52d7353857e0de52d30f6800d0e4c3921a0833f34a833d4b1c4ee8ba4c7f45b922a4858c7e35a52bb5fd8d694adc40a86752ab349a51d4a9c07e935526b335838e49a5287307828d49cc98e042526b3498d69496c4fa932515b26a9159491cb7a88c524301c80c20fd9a95322cc8a37b523f2de928548ccd2a472a4ce3904d23348a00144cd53266450931ca97052a8cbb644c488b3148b8e2a88c2d) (ReplayFast.packedGroup 6 0x91885c66a646fb0228ce26ee82ce42f8dca2b9a4021be8df126cdda63389bba2688a3e44f8c0e45b95de48aa3363a49fcd21dc4ea1389c5678783da217480f0ffa17d1f9c48641f44cf34284ce4444783121a1091c5c99e24c46ff01e80ba631840e04046fb36e9e791a7c9ae2689fbe33e9f9d1a1c6866df45bb2bf8199169c11a715450304887ad139de1e36d92310cdd7d2243425b52798c905fc98e2c4411305f811108ad71a1bf871502dcd3202d8341064d2aa787417f6ae9ac23f0a00e5e3a10505ad98a669892665d411305a8266044940631d8c6a2e28bd62bf828e63f9b26020a0be6eea57a15581c67ba411305a817e8f1817e137811205a822a7ba83361f99f8a1398192161856e15e9fce79e825a78744e7715822a0dec1ba7ba433790593e9096cdbe34a85ba16d81d207197727eb9bba4788b1226389e227e9f9e7ef8cd28b6424f121815108ac5c617385d208a86fa5224247038850108ad73e53f80e26ee9cce44a417f044816a05f9eea09681d20719fae6ee80ba01c869e446417f05a81120cd822a2a382460b4952a53995563ec824e05f880e1768876285424f05589b2139953905fd4e605f8a2e2be84827eb9e7a072843e6ee837a517422b091822a43099b6662993e2078fb253f85a609399761e080e61769675169c15666689b2139d84a2da9001093d93e05f8a2e2be84827eb9e7a072824e6ee837b1769f210cdc16a044825b83a8229091c22a4308f9908ac25a0919eea24182524109e7a08a905a0b08eae7f38792169422b715822a6c9424709685de1788246949a33e79e9e1e5f2837a0cd9a465f1437b61785d661588167e242476ae9ac27159b269458b8a094a43e787850e445411305a82464309e3e220912e2ff81127e28e660b08fc679e8e4e0de84e67eb8e963a19eea46097a616a8f660c584d9139c4e61fa88636538ace65544e76218ace622437b61b998a66684e62b397d67ba424705a96a605a8862091837a7ba85aa3e6500f0719bb908ac22a14184f67f392d678749b3072a54a6ee437b21882460de8f9a0b494e626c85da9498a17904945d26cd4ca8cf89b250b480f042942e4089bb90dec8627159b269458f9a2e88ba60de8e6640390150dec2d205b9539091d86e0919eea41081c606e9e7a6ee9c5687b82c202e8caa7f3837a169c4fa787424761b993e63e880e7e2824628585da94985a5285d8fa61ba33e26c973d091dc5605b81ae6669bba39982468e69601218c26628588620a38906020811a177815152ae5467ef548b1d49f611f9d7b265887e664a53eb64f98fa53f99b60a698b9096c88e7e28a8e096987661b51170919e793e6d86e0b49485096d96264a880e626416b05a825934ed4ee03a9419227d3ee2b893e9215c8560599869215d64205b95c91e0c10a3f59bb9169c24e79e425b2098c6a5b1a0868569f9e0969662628425b5b1a15a7e782c60b493f5093d86e10f944905ac16a1698856174824e821a23a3028d3a09682ba1e04857093a0862d79f8a227a24e5e49115093e08658c969609385d288e961662593f9093e0862d79f8a2278746893890e09393f9169c16a16994068a08bd6215948a174890e9168905215cc6a5018bd68569f9e2eb8c768a0962e52a962a3ec88561749eea24389061b997d21f8810a5a89bba95183ca55c48577e793f60689c5606e9eea178824e3a9810a7e29fbe951881e57345a705a85a61749eea07481ba0719fae7159bba02e811a01c819a1a7cafa82f45a76038b5e7e2889e5a495d27e285a656087428ed45a71699eea23d9f621c895f505ac856821885605a8f99140c0e65d4416b9448f365e48c0a8a5816a8b788127e2911622b8d9e2fa88f67ef85021a751178a5810a6ee82ba408c0ea5454f9b21596724fe966e3cda5123e68da21d3911617897f272b965e2f7894e5ef96853e6d5825a28f99215c856408a2825018b865f9948b0689c560ae93f252250238a08c6a50196c68568b8631d9f9e5f993f60689c5606e9eea3a59022093c5e223d810a7d8824e6ee48578c7885691d97ea3bc81725c99e79215e31e91d95b26a1416b2159e3e39981a205a9c5559cc85678f8e66574967e06896715a2d58258595d28c989b159cc16e71556630ae98c158bd672598968958ad62a58b58c353c8172540568f07e8bbe34f56778209bb9522d47a05c948952ad6765a389265994783532878252a58970a695f5410c4e213a84ee410580f63081728a257eb3bc97ea79e57275c9980d5fad95e5fa989556cd5d258c95b2015a411630c2ba54a53f74fb93f624993e962fc2ba53c58b790ea1b1628e35258f5893121a0463faa44218d570b01c9709623dd9a1889f1d2bcc1662bc4fd703980e25cb44673f5846561dc81e20a98ed181cf4618196bd612ce362b3816e8f2584305581d5238c88e61d98c2640994620388e11b8cf521b843570d58429410dfce4109c5505ac16605a988960fc3429338e3d5c9d88610f994d0cdc43e)) (q (ReplayFast.packedGroup 6 0x8b6446f11b80d63afa0c2016446f7f2805a6ee9eea0078a3a29a9f9e33780d68309fbe0f2a54631f8ad1044deea22d88fe512406336e8cde86d405b6ee801e0189eea29b8059018deea6ee805a0078a3a7ba9fca7698ce21299bba01783ae20b90be37290ba45b8a6a7e78ad20189fbd035c14e00740633a38df236d9fcd007c11200780d6134806201c8152046846e7eb81be715446f3a880d752d80620359fae7ba807211b815204684e70709c5511bc06204f83090f1c3b21388cd6349926a482920e0d990ae0d08002800430b01ca2c10bac2ea42a8366843844a0769e1e71583f68f840d77699eea01c8c5e0c2a15e035430b31784c6035de7a0358e9a7ef8cd60ec830a26389e28b69f9e48390ae0ba430b13b8e9a7ef83b22c4a5a629e9f9e80c8b720ba406352d9da60f19fbe33595de0c29fae6ee80621349aba6b0a53e11b8a0a0228d06283a0aa25d96b911bc9ae8138e8a7e79fce3478d6a48391662b98ad10f1ce9e018430b3a8806352d80627ba805a6ee40636ee9eea76983ae0178e9a7ef8cd6018898e0f193220c2848651ca15e94f81228dba11600c808209c9cde72186525df9f627f4a1fa3408ed21a886aa11b938e90843c733583ae42f91e28b680d73a19fcd018dda63359bba7ba83ae3a19fce8139f9e951a2da482920e0d990ae0c181b212194727158b6e4969e1d007c11200780627cf9fca76980d60f184e67ef838e787824a3aa44e776983c67eb837e01ca40279e849a3388dba80b9f9e01b8a3e139898e37e8931139e02e7e78a3e01ca40279e8dba8f88e927158df282b9fcd0f1cea67ef838e8e69e1d03cc6be2ea40d77f280729009e7a1268ce20359fae24d9fbe03c898e3aa824a787926a483921a80d40f37ef9fae7f280729009e7a36ea20e1768eaa8f8824a1a79c55035c0729009e7a1268ce236e8ea67ef80d626389e27e78e960c19fce42f91e28b640d73a99fbe01ca40279e8e967f38d1e035a3e20409c56030883678740d701ca40279e83e61769e1e054883616940630079fca0448c5e7ba806203580f20749fad03cc37e01c9aba6b0a4a279e80f27ef839a0f19e1e7d880c2064e5b204089d227da5c503ccdba27e89c62c4a3e20308e8e29e9c567879fce1cc8a1a60b40d731780d601ca4a279e8ebe7eb9eea7f2a02e1039f9e28f8eb621d8ada5b68e6e5d740d77ba80729289182035898e27e80f206e9c55035c0729289e7a7ba9fca2c48a7a1bf9c5603587327ef8eae4388e5e39b904a4b48191035c40e69889c63a384be0309fce58084e5018deea0079aba6b09da6018837e0ea83b20e09f627ef9e1e0309a5695486ba035a3dd271c0726a540637f29eea76984a60078112018898e2719fae2739f9e80b8ebd273ca3e30349c726384a633889e227e9f9e7ef830642f8dca4788c8a35a40637f29eea76984a60189fae3af8937338a02e7e7830628f837b37f90bd018cc5e2c49fca01c9eea7698a7a01898ce0de9c55018c4a680b8e8e7e79fce0c18db642a91fa60b9e1e030a56d007c01e24d806126cc37e0c749376ee9fca4179fbe1328086900815279e811a715a132787850e8ac86fb41f9f9d1a7d316787406300780866ee81127ba80620df83ca8679fbd018c0620cac48602891810b3c48683040a38ef9409018cc5e0188ebe7ba9bba028898e1a780f37f29fbe3329eea021811a05484be79e8dba02a9e1e4438ead02ac4e23498d6a4789771028deea1be9bb9018deea6ee9fca0169eea3179bba02889f2273898e6079f9e01880863a39fce02a9e1e0f7a53102ac0a649690d241982d603c40a333f80862c48e8e29e9fce36d809e78783de0ca409f496a4ce60b401f6ee9fca0449da6338801e7ba83ae12982ce42f91e2027898e06c9c560289fbe8b6926a7f39e1e4438ebd028c05a12983ae028409f6ee81120078c5e02780aa7ba86fb2c498c61a7c1b271540ab7699eea0eb9fca129809e028ce8e3119fcd027deea016c1ce7eb401f7699bba7f29aba6b0801e121849a79e8122016838a02a405b7f29da6007849a79e81221219f3a7f38ce26ee805a26380a27eba402020808a7379f9e3a99fbe212a2da483981a42b809e029a1a67159e1e721a59e1509b6663f40a31269e7a1218ac202881b671540ab787853a1eb40a30489f3a2968542378a1760a5405b7f281227ce9fce36d8ce201782e23179ab66af805a7eba4022c480820228ea629e9cde7e79fbe24486fa26a8d1e482920e6068c9647e90ae45980a202a8e3a869977e24d8f263ea863a2ec8ec9016c1227ce8ac20169f9e33e8ea9016c69e7f28ac228f913e5d291723aa906a900805a0209cdd007dda63389bba0079fae27182ce26c90be0228dca900a03679e49c73a995dd26cdf9e7eb8ce26ee830642f91e21be405b0fa84167879f6202980591becea63a59fbe7f389aa8b6401f7699bba6ae9ac22b089b27e7808a1be837e577838a0ed8cfa27989c67879f628f98d4200790461afa43e) (ReplayFast.packedGroup 6 0x4859269044ccd628e8a6e29c9fae7e7806e1c5405b7f380b27ef8d1e7698cd6005800e0078a3a0169e7a29b8a727eb9f9e01b899e24c916245b91fa485980a35a9c5604495dd016c05a00540b30058e9e003405b003853a8db40170039fca0058486016808e79e849a45e408f12180a1016c0161219fce7f2800e0078a3a6ee805a02c9e7a021905e7ef8cca0a189b202342874179fbe8388a6a0f49fae78781ef26b981502cdbba7f28db6003801e28e9b1278781ee7ef8cca0e9808e6ae9ac202c41ef846800d016dbba00584867f39fca36d800e0078a3a6ae9ac27698ce21269e7a0169e1e0e281ee7ef808e02cca6a02c9fae6009c5507bdfca005849a79e848600381ee71581b63a99fad07bc00e6b09aba02cc542140405b7f28016769849a79e81221218059023dbba1a79f9d016c00e14e9aba6b087ad005dfce7f2800e0078a3a0169fbe60a921e489a10e83c801602c9bba0ff807a07b83fe26584b23448d167f49f9e339808e73741ef79e81da8aa9c5502cc0167f3801e28e982a489a0f2484921e0d9800e6ae9ac22b49f9e07b9e1e0e9982245791ca7eb84de58085267158a5212c80b27e241ef00383d2132a0e1005dfce0078a3a60a9226835921e84383660039da64c89bba0059e7a0769c560449e1e0e38449044c54e0f980ba44697aa8f840170078a3a60a92268359da64c89bba484921e0d98016787838e49a91ca0c1898e7159f9e02ea0d1005dda64c89bba00383e614e8016035c4b607b405b016905e003405b7f29fce003801e0169bba1069da63388db628e80d679e8112715a0b20764113338a3e226389ee7e7a33601b916a24c40d77698ce236d8a3a6ae9ac212d81221eb84de150853a7159e1e34a8ea67eba33629fa5be487405b7698ce27f3800e007805a79e80d67879602029838a34a89b60d040d728e8b2e71581da43a8dca437405b338800e6ae9ac212d805a787838a87a879642a84160d99f628c291ca1a984de7159f8a11e80b31e7a525016c12200384b600783ea14e879611ca32e0ed9f621ab86a281c400f0078a3a7ba805a00380b27eb80d60a1807a34281127ef832a12183260df83da787834a29c9f9d0d2cd26334899e35a920a483836645992aa24c9c560009a761af432b02c9fae0449fbe0a180d6003805a0079eea28e8a724159f9e0df83da1018cd22679e1e0ca8d2679e8d6a21d82eb482920e0d991660d0800224c428703580b27eb800e0079da60449fbe0a1848651c834a69d8a728db9e1e7159f9e137899e60442877699eea0449fbe0ec80b27eb800e0078a3a0de41130038e82035c0b27eb800e016801e51b80d612193927f39eea28e9aba6b09da651c8a727e7806e33b81127ef83b226785a624c411329887ce1e7a36e01c806216580ba0a18fc23bd406333ca36e0309a5601882e9035c0b27eb9eea7f3800e016801e04480d67ef846e79e8dbe29c90567e7837e0f6899e33480aa787446f044800e016807a130411302c9fae0039eea0078a3a76981127ef83b20deca724759f9d044dda602c9fae7ba811213942eb01c87ce0a18865044deea7f3800e016801e28e837a787838229c81127e79e7a303898e0ba4113131a36e1e5856e10781110dec0b251b800e016801e6ae9ac20fd9a5601c811a8f8822627589fe2ea8e063d1a4f102cc6aa00340630fd98e1003c37a3af837a003805a0079fca7ef8cca7ba807a28e9aba6b08a6a7e780b2018848646081220d29a7672c8dda7879c5611f839a4aa930609c90c62a491663f4846e1c084060239fd23399cdd11bdf6218f82e7344938d018ccca7ba8a3a0b99e1e0e68d260189e7a12f832a10187950cac4be72c857204442e701e80c20f68b0604040b37e79fca7ef9eea6ad9abe7f380fa787832a13e839a0b98d1e36d8912332980660a89a6264921e4898dca0d991fa325921243f833e0d08e3e3ca8faa35985be1ff80b28659e2503ec07a03083da03e437b00380d73f7805902dc0ba040406336e84e28989771003c00e0188ebd003dfca7ba80627eb801e76984a63388a3a0039e1e0e080b67f381c271580d679e8dba1388df24879226843a0d68d1800620b40d70359a7502dc3821298ce28cd84fa48792260d9a0d68b2800220b400f7f29eea76984a6338805a0078a3a35083f600380b6217856a7159e7a36ea0b21cc40b73ad80637f29eea76984a6338805a0078a3a29a9f9e01b80627ef83b20de882d018dda601b9fca7ba84a63388d5e4909e1e0e0882e303961a42a90be2ed8366372a3367f380b60189e7902dcac20379ab66af81224ce9c5613d80ae94780b60ce8d2e26e917644186921a39f8a4209f29016c46e52d80591afc3421389e791aaca6e007446f7f2805a6ee9eea11b848646086be7eb86aa72c834a1379e1e8309fbe457a2a260846ab7f3907e1aa46bf6ee801e28e8a6a7e786aa7f39cb20d284de787915a8309fbd1aadf9e3379bba0078a3a8309fbe0f2869f9518ad2169d7f6))) (q (q (ReplayFast.packedGroup 6 0x8ef9716344a4f63ee9a8627994de69e8d363538e5e3518d4a2c489a61a9860527bd5aa61c46bf1af95a5269c29626984e261c46a70df898e6a189e60218fe63048c1a121813e5288bda41189b21a984e224d95aa21549e74e891c616a9399274df1a764863a73449cf7e89e0e7e38cd296a49b78878f7e16c96d1269c5b603b40972fa89a60258bea950807a26946db2faa54210186d926ccc5a91449a742d922d265cede6c94993945882513ac4be72c42b73b782b5105c4163f244e313a9c161389c0924ddc4a7059c4e7028dba33280a923bd9fe23f48b7161890513ac4ea4e5487f6b684ea6d0441715c8905070c4166ea81c26b648771098d4e94b48671af97325ce972e5d0a46e5cd482f3768d4e2d647ff5c284351e4ce8e31d470f1219599027c4be502401702780163ab86fb368960d027c09e0058eae58384fb102890d027ceae3ad80160278af613e814e84444fb0138cfe3609679027c0163ab809e00384fa102860513eceae33f8eb67b79ee236d9ec213e8b0e4939ed233786fa36b810a3468d426d89de60e7870e19e8346431921a844848637b46fb3ad84fa2bf804e1be8ead13eceae33f8eb67b79ee236d87923f9a1126078fba3ef848612f9ed213e8b1278c8cde36b8a7a80d8d1a350921e77991fa1448e411e4ceae33f8d826a1877f537873f4e893c64e6902e4f0473b34a983d027c0161c5809d1cccf3e1d4471705395a11bfc87e4a346fb33f94651bdcbbe3d246bf23197b9027c09e3ab466f31a8109165c55e4188f9e2e08d59027c09e3f78015027c596005800e027866e1aa9bae0e69b211aac3ca0e59e1119bc00e005859619b809d1a9c0ca066409f021809e8678ead027ceae33f809e39c9465027c09e3ab469f5b194a11a4c9aa46f468f2e08f91027c09e02192b5027ceae046890e02744fb2be804e93c444b8438449027c0869288152121809e1a3a19d027c8e66e09f5a7d59df67948db613e8d2a5dc809e3728dee37d8cde2b39f4a6f99f4d1a3c0860548cfe3ad8d82368a476537804e4e88afe4e6466f021837e86745970058596181463f071873d181c08642d8fed169db426ec87326b645970f78ead141db8206c9c3511cd4be13b84ea714423f6eb81b271240173ad859608f80160df84727799bea1419ed911cc23e1659a8a6a39d32005837e11c81927b683ba7b0459708f9b62003823e3f29d32005838a77983be7b6837e63884e706b9c2508fc0160df823e13985a673c9bea1659d95169c23e005837e88544e7005837e0ec83821399e12165ceb6141c9fa04244e711c8ead064c0c201c819111cd2423ad434b01c837e8aa43270c99b020f29d950c9c3b20eb9bad08fc3260d2823e6c0434b0c980160eb873d0c9c0160be800e0df8fca048856611c9276033837208b8caa120886a47c42fb19b83ae0e09b21005c00e0d28eb60c980166d89ee274c82fa7098eae60792427b485a677942fb0c980166d880ba01c9ede74c8ce296b9ed20c190be37282f9005c0163ad44cf3088fe50fcc3ee243437b3db9f59005c00e0d2800e1338015007c4fa8b24017005801e06e9c51007c3260059bb602e800e3f281220de9d9e3ab981e2719f9a10783067d690ae23990f616f84de007a3be120401700383263f2801603ba15e01c9b021299bb1005c00e0c984860059b020fc9c023ab924227e9cf25ca88e675b841e04243f30c980166c081461398ead005c48600383263f280163ab981e0fc85061659c4e7e585a7472a1e60c145976078ce2165830606e9c41141de0a702830614190ae43d88ee16f43f360792426e99ada0c1850642b90f632e85be6e888e6158909e6e040170fc83266ec80ba121800e3f28eae005981e2719e167e5841e13e83067d590ae23987390fcc3260fc8ead165cdb608043f360781460fc9ba6139c9fa82f43f33388db612182020c140173ab84860488d42159847203398e21e483f20678da23658015133c14e03b434b1218349130c91a5aa44b3263895511cc56692b446f28f9ed1105c1ce06c9c450dedfc21299d9d0c9c00e3f280a212181c60c9434b0288fc90c9c32674c432b88d94dd0c9dede3119ee10c0cf863fb42fb7b7a1427b8423f06c9c01005c2fa2bf8016007cdde3f9401780f886a18188fe33093a208f400f005800e3a2801d044cbaa016c07296c40570158fc2934401f005800e0079fca0169fbe0449da613283021df9bb90c0c11276984ca28e83027878e967eb982248391662b486f90c0c3d22179c5606d97d5044c0b279e8dba28e849a0449bba0929e1e0e3824a7878d2602c9e7a1268dba33288367158df248792260d9a0d6484882e0c08d6600080666df9cde1bd80767d841133328a3a86d932102cc54637680d5016c0163a4800d005c00e0079fce005805a1339bba02c9fbe0449e1e0e98d1e6ee8a3a29c9f9e9518cd20a1d2ba2b44113003801601683d2415405b005801e76980b27ef805a7878a6e29c81127eb9f9e45b899e) (ReplayFast.packedGroup 6 0x29e8a5a75b4a7b1cb95861c79501296df520ef9b81286dfb679a851e712484b1be86da13e4207004800e0ac85c63f98fba3ef9a868ef8fee6fca2368ca8ea651b85c63e3813e4d889ee13e850a22382a20a3a17a21282061b7484b51b91f50ace3be50280ee3f98fba3ef9bf294f85e60aca2363a9a4f24e7884a22d810a2864a2f75b8f1a7d54a1b06b81be002484b179a36694f811a15590e606642b3179a53e3f98fbe3088fee3aa8a1a15382b23c295ba87f8d568e686190acc0ee8ef940a179854a294854e94f8fe63089a865238a2e8ee82b28e68ba208b8abe1d88b1229e884928bda8652380ee8ef940a22d8a2e2964a7b94f8fba0229b1a05496ba011836250486127589ca61bb9325296d4122fc872292c4a2f3f98c12306819228b4a537979d8a1269f7d28bda86523a3d606b82f66c04a1b8d9a53e3f98fbe6a18fee285948e3c1869f1a795b9285d7ae1be49f30e8838e75b49e727983be6ed9ada14b9ba1279dd9e700852e76246fb1be92f5269c746893a0ba2af8b11255c36a0db803a84e42270899e1524ddd961269e69245dfb2766981278546fb1be838e0e99b0123bdfc27ec9d9a79b9bb27858cd660548e7430836a94584fa09448c71af86fa0e883a66e048bb10e815122ddc4e21fdc021269c15219ccd60ef88ba4c847936d09bb61479ad91dfc5126c846fb7659bae0e29e11149cb1a477450b1be8526786850a79c46fb7979f821449e051b6e3e22bea5491afde1273c83ba77d4527149851a77646a733589aa029981a35a461b2af861a2c4469f4188d5a25d85d725f8b1116fcc6217545a77839b2206d9c0913ec4fa7869dda1479c0913ec4fa4bf851271444fb79c852a70544eb6208ada6214417763849a79842e7799849a764423f2b98ace67041978d98c22446811a0658aae2e88689089dcf21269dd9005d14a0a34013027801200380161e48ebe2c28fe61e49eda31a8fba3f08fee7b7822634482e61a78f5a3c2823e181422708984de7b78cca3f29d3215a85765b1a15a7799c267b49bea34980ae604806e0d089aa4319b6242ba082121a00108fc37e33284ea8479e32121a036489921235c8d662638d268489de67b483da26a9b61027c23e02780160ddce56105409f0038016004823e13e9ede7b68cca0dd8f5a0218fee3c2959a1818486053837e02794264899ed24848d7235989aa3468d266d892d2779450702ba5a913ec01608f800e1be83773f2837637684173988e6e01395b90e0dbea96a43370e29b6108fc00e0cd80160e0823e181841508fc336004800e00583821378e6239b8e6a1dfa3be88d860608f82c27b68ebe74c856a709940a7799812053817d0e0c336005800e18183778ef82250cdc012005800e0cd83760e0841613e9de67b79eda3328ebe137850678c85a629a9ed28ac9b621019ec23db88fe8c0858670945a739b837e2c4898e22d909a70945070dd8e6e0138e6215c96ee3fb8f1253744fb0f683d623b446f06d9c250e0ce6e0138e6236594dd0ddce6e0138e626fc8fee8ef94de3448fca15c8576048940a05182b62094337004801600383766a19a8a6a39bf28ef8dd608984fa0cd8e7e3468d4e0e043378ef82263fb8d1213e8ebe7b69a8e6a29bf23758e5e2be98c62bd94de0cd924e47186b27b483da0f59b627b089aa26943b318e9ca10ddda860049ede00380163fba3be0898fe634483761cf94de3468d4e39783837799eda3afa3be0898fee0df8382053a1250e0dede3328fe63ee8fee8ef82263448b122638d6a483921a02784863b69e324268296709409f8ef9ede80d809e78c43773ee8e8e69e9ed62458fce4e8846e4ea423f08f8fed0ced0b65b2971d0cdcfe68ef96ba012848108fcfca5c7a12d089cfca3769715004c0160038fee004814e028a1263f240130048fee8ef8fe63ee8f0608986063c2a1265438fee004a3be3f98fba3c1822693d86063688ebe3c294260b98dd26a1823e39786da8218b1108fcda23af95ba39f91c66318afa138a3a60f683d608f850621f89aa2399389089cfca04893b9004cfe63eea3be3fb82260b98fca004940a15c93dd077c1de0e0839a76541df73c83b278440130898e6e01384de3f98fba3fb8ee66a1a3be6fc8e2e3f2940a0b0812215c856a4e3848605182b6331a2366c68f1200481de31a810a1d982fa21941df1d983761af40133f98fba8ef837e109842a2098c6a03f875a00f809a414867a185806a0cd90fa16f88c67629e067c59cca7dc82e28008012077891240f4337835904a48d833a73c42273f98dd28ef97161a986060cd8fe6374a3be5c580865668fe6374a3be5c586a613e8ebe0df88a2021a4f63048c1a6a1848604f94a2255804e2c48e7e2638bda3538d4635289b22ea915208989361388be616f88fe43c840684381b216949573af8fee3f98dd28ef97163448e5e6318afa537895601091c603f84e221fa3a608f83d626a8506269cf6e4e946a73f98dd28ef97161a78fee3f98dd2)) (q (ReplayFast.packedGroup 6 0x10588b62b489aa45b922a0ac83be0a142b35b5816e5d342877669d0e36e8de9036c09e1a4809e00480b217485e2003814e03b81420288fee0c880da3aa8a6a0428a3a1be828619540db3fb87d63089bf23a9837902cc01202780da3a58e4a02c8d4e154834102cc012053814a56680121b4809e0368e961f58c2229d89425e28fba3ef8fee39280b23a4800e05380ee4e385e655682b21048d8e22b42b32fa8f5a0df82e636a82b264580d244646db35383431f59a863ef956a39f401700583411b4c09e03686933a580121f58fee6fc8c220deca76613828d036c0120368b063aa8d7e3648e4a53740db003801205380ee0508a3a02786263aa8a6a036837e17386920f483e20f98656028829210582a226a8ad245b921635a8d7234783791a4c0121c586911afdb421df9bb51a4c09e03685ce0df80121898eaa2bd86929528412003814e03b80a21af88b602b82251afc00e05380ee1f587da0288fbe28b829208984fa3db82a296a469302780da173837e00486263aa8a6a003814e03b814228e865602882870a4822610582a234989aa0a1451b1af851a7d4838676540db004814e02785e61898eaa2bd804e050814a036854a153882609982b5036c012042814e02785e613786263aa8a6a00380ee0288fee0c880da10546576829a061eb8175189c012052809e3a984ce29d895a3fb9bf22d3828d14bdd9e1269e71148c9e67ed9c4a14b9f79145c0ce44640db0a4822603688ee26a9bb1036e2b20369b01105c4167e5450f17885de84b45070059f920d0c9ae6e9406b8af801726789a26eb4013003801200580690acc2260a482a222d824a14142a33328cd6766429324d9fb1092c22622d850e06d9b41016dfa276483be6ea40176fc8fee01684ca005405b8ef805a17780ee6528e960b985d217880ee16f88b68d997ae06d81776c09bb2036c49a6d0405b3f98fba3749a868ef8fee3a580b201685da03ba53e036824a35383e25ae95ba28b8f125048176046815200c808218581970449d521899c7505dc2e622d81960548032020861605d419701186162d8817704481b66c04113188865272a40db01685da17380b23f98dd26fc8e923a582b203b82260b9a53e0df8fe66a1a3be3fb88b602b80da27b8f063c295ba4e7a1fe34684ea20983420a490d241b81120459e6e28f9e61044cace05d40db08988b602b9cbe1a4850e1488d263359e6e294888e19e9b7e43591e235a9822263a0826d0405b3f98dd23089a863a5819617180da065813e05185c63f98c123069a868ef8fee6fc8e923a5805a0448f0a87f85161be8a0a2a489860a8828e85e86563e28f829568ba9195c6d24d29f761958add0a8c88e0a8828e3cfa17a2ea8f8a1b745178f897669524113523a2aa1be405b06585c602c9a868ef9bf23a4805a14581122a486da4d2913620646db70f9e061439e5d044c0b23a486fa0449cbe1a4838e6849dd9044cfee3c18fe63748c123069bf24718b9256e8d4a1b68f8a04446db22b8109145da868ef9bf222395ae225405b52389ee1be9cbe1a4805a0e39dda702851678182a622546937439cf21439c01146c9f21af40db3538e7e0368371065cfe63749a863a485e694fa3661548e6256e8a16523406b004800e3fb806a0c885e24178eaa3fb84ca0c883d2173869101acfe63ee8c22304a3be3fb8012003806a17885de17480ee11da3660658eaa16f88e6146836a0dc89a63268d523558abe2c486da24086ba4118f151b6cc1230688f61b282fe27d869f296a299146c5de1748fe68ef847616f8fbe6a19bf214645bf8d9811a0c48b3e054451b177851a8d985d217888b623985be2948a1620645bf08985de8d985d217888f628b828e02085be040898e24595620e8893516fc8c6558419717780ee3f9a3be17484768d9a53e1789a866fca2363a99a824e7819614688e60b984ea16f8a522b98b5d0b9c2e67e9406b3f98fbe6a1a3be6fc8012003806a17685ce03b847694f82063aa86920f88a2e1a795ba0d6888e5e58a5222f88e24dc8ff6758469f17680ee0f885ce1a782b222d469f27b8a2e1a78a5222386c25049d6214793011a7c52e1459e711a4e53e3f9a3be11d8fbe6a19bf214689ee56e869e3ce8d5a25f8295146c4fa0acc11a22e420788d93ad01ac01200382063aa82b217184863f98fba3ef8c223069a868ef8fee3e3814604f884a3d68f063c2a1fe1b6a39a8c68cb23468f3a355861a8cfa59e26c8f8a2968a921a488ea8ee806a48d90be3728a9a2199fb679a851a7de4a9b6ec9bb64889bad23ac6c223a46937669d9e7659b021a49d8d23aca9a23a88667ed8c467ec48eb6dd862223a96f12a6df522199b81296ca5a7659b020f39d6d296ca5a0ed83ba6eb46db3fba3be6a18fe60ac85c63aa8fbe3e3814604f884a3c28c1a6fc869e1b686fa2a4850a22388960a8828e3cf92ae85e90521b7911a3e28a9a26c4a935b496ea40c96e11a7cfee3c18e721a7484b52389ee212a39a5048766) (ReplayFast.packedGroup 6 0x70427f00ea23d070c2b2070827e004802e38884230a8842909fc01209f802e0048e220a881c20ac81de00b948e1a58eba0048e2294f8dce38490621f3a19a14690261578f8a356a54217542b3004802e373843a004802e3738422004802e07082b21a58f5a12e8ea2388a36e0a8a19a137853e1be818e07b85a66ea80a627342b337382b210ec5ce03542b337382b2108c5d203542b3388948e0a886f9070c01252d81c109fc27e00b41c307080123888e1e00b82a30489129070c1c200b80123738e9a51b8cf20be427f1f387d28db41c30048e9e070884200b41c3004802e1cf8e9a3a782a25238d8208180121cf96ae3f894123b48e2238787ce8dba15e09c80821ec83b215b81c106ac2b277982b21aa9b2102bd4b6004409b021a05100bc01252d8012387801200b8e226f2a53e5bf402f004809a02b81aa3878e2210880ee8d9a53e00b9a4a095a0aa3f682061098eba10a815e96ba43203f41ab09f80ae02680123878e2238481aa03ba36694f802e0469a4a095a0aa0cd8fda08196ba27b842a3ce98b203f427f004809a02b858e046827e108ce1e388a2c294f807210a842236094a6057427f02b858e04681ab02b809a0048e1e388a2c294f80ee020807210a8d823688e9a08196ae2f88fe23b494120ec92ca0739b0104ac68e35640af02b827e0048ea23a7809a17385da046946e3878e02384a2c2418829606aa3fa4e782663f88132356855d02bc27e046809a0048ea217385e202b850a04a843a8b0427f0048ea23a7809a17385da17884fa02b97ee13e946e0048e1e146874a2648be6226902609f8efe882a1c502bd7fa27b409b02680a33888011026c0ae028809a0049dae0cd8e1e16f409b02680ae028858a1378559189cd02955455b094a299028c0ae026855a02845975fe8329156c5de174807215684fa8f8a54a046a5b9028c09a02b80123a880a2156c5d276b40a302881ca1af451b3e58d02380859502bc09a0048e1e3808e2238480ae69c82a2077a53e8d9807281781028b08d7e93c81265ae90b102bce223878e9e3a885d2146855a5e888f61428216318989a06f8ff616f9c3d026c09a18980ae0048e1e3808e22384a53e19e97ee2a48f7e18f467b52391020c740af004809a0778e9a51b8cf21898e0202b833619e86935bf9bc919ed46e0be89ed18fdde678c85127b84627026858e189811a0048e1e3808e22384a2c294f80ee022808201ca16a52382fa7c1863e8879de674c9ee27b49b627288d2a1a9463f5cf828e0b2826655b42fb35e936281941df0779de66fa9ed90a8c2a20be9de5189c012026858e02bce1e38880ee046912a0a893b273c409b004809a02b4107157a065026c09a15584de0048e9e3a8810638792525238f5a06381ee7e89e0e7648cd696a9f220299ba907bce1e07b97621a58ae22b397525da897220c8bea4a9928107bd0324db418f5cf97325d18ae67dd8ff67ea41070048e9e7c886f9026c09a00480af38885e5026c4fa39c80123a78ea217180ae68d9c0a68c9c167149c027119c4a34a8cd60e3818e18981ee6b6807218f8ff240b948e96a8e1e3808e12026906282a8106195cfda3e4463f5fe9779189d03240d8ada2a09a1a359418f18f973d02bc0123a88e9e13e862619580ae7869fb67679faa6048aea2b88e1e5d840af13e818e7839d927999fa202b8dbe335a5aa40b8739063ca7e19e976a06391b25d88ae25d4467b29f903240d8aea2a0923a484904a35c91ca784465713e973e18f9e0e7649e667e880ae335a5aa40a9faa36f873918fcae62b6973228a9735189c0123a78ea206f97a1156de1a7ed838e767447311c8d6d0c9c32674c9b620ef9ed911bc1c211b9b610f7c3de27e807a902452320799b513dca5a1ab8521139cf4e29244e33e28fed105c4161fd446f11b9ed50ecdeb60ec9d31105c63e139439733280ae3db852a96a437b0729fa502fc0be49e434313da14e4aa433713886b10cad6e65b8902a5ba431f6f2948d0acd2fa0e683966eb42a30be833674c4287664998a40a998d092cb123aa42275fb855a480410f2fa88321d596f5036e09e0a340c741497ad02cde527d5849a75b40a37839e661449fa9027c0ce4cd401302880120368b06392809e02c85d20a186da3aa40a3004809e02c85e2053814a0c7801205380a2027801205280b217885d20368b060a1810e3aa8b0639287d6308a4de03189ea0d08d4696c8e45043c00e004814e03b82260a1829234982a20368b063aa82e6392898e02780b2174814228286561be8a5e250893e35a920a0d9915e0d1824a19e810e3e88e5a0688ec63b8410f004814e00380ee02780b203685d217887d61f68fee3ee934e29488f60438f150a1c0120368d7e2c18e4a0ca40db02780b21788012052814e0c7801202780b217880da174814e18982863bc895620fa0721a889010a1c14e050800e03b814a178a40a17486560a18e9621782e606d88b50a1c2920a885d21788a3a3aa8af629a8516)))) (q (q (q (ReplayFast.packedGroup 6 0x1a58eba03ba19a00b911a2be84f9024c016016802221780921bf8012415857a159806a026948e0c98e223a680ee2f894120bd9d327679d8a16b8ff631899b5026c01602483620048e1e3888e02384a53e041409300480224158016016857a159806a21780ce92fa3563268cb2354832622a831e1a58e2286680ee00b842613e406b005805a008890e4b68905008c022005805a004806303383120468b3e8b0405f14181c1008c05a004830a00583520d3805a15e8582159805e018806a0f5805a04680120858e123888e028b0873e03b80825ae8fe250480220ec92ca1ea9d5216d9d0e762877a520406b0168016160857a01780620d48566004806a10d8cf23a6811a51b88aa388a2c25ab820603b80823f894120288be23b481ce4da406b004809a016406300583520168012046a2c23848e0200d8105017c016016857a241405b005805a8e68016016a216017806200480ae39c869201a809227b40af0048e1201680160f68d4e3a182b25ae8e2238782a201c843901ac05a0fc8015017c01601680c25eb8016016806200483f60f683ee0178e723808d8e0be405f03083f60fb8f960f68dc23538876157a59600d80fd016c06200580120638e1e388805e07b8e9e3a285e63a8a36e415a3660dc836a4308d562ae8a0e282805a13d80ae55e806a711405b3a78ea2282859601685060d084e907bc05e0048e023888e1e384818e018801607b905694fa3666a083720c98d4e19e41ef01780123888e1e0638062005a36e415a3666a083720da83263538f4211c8329017c18e0188016004837e8db84160fa8e8a0f483e23a897fa17889ee1e48a1a0cd97de335805e3db81ee3468d560d68d66283920e28280ae42b89aa5dd997a1ba990507bc0123878e2294f8e125ab96ba2c88fe25048ed218881126a781ab0208509063c06200580123878e221a580ee063a36e415a3668669a820dc836a35381de06a85e623987461a741ab00b84720c996d68938a91063c0123808e223878e120188016368818e94f90620418d4e0d697ee10583e23e78b8a80a98fe209418f3688696178815e8fa40938db8471018c016024a39a004809217390563a88382005855201897fa387818e52382860168ae22b38ae606a91b2678999a40b99dd06ad9ca673902e65d418f00480923878e0238480165fe85ce4158ea20e0855239c854a0188696041a19a3558a0a2ae818e016850608f9319063ca0a0048e1e06384fa07b81aa7ff438317480930248382005443b388a2c203b81260479a4a0958c2d03cc6ba03c40930058352024801210583da0fb8e123878e2210e80ee11b88fe1cf96ae5ae8b2201c82a2692850911bce2203b8e1215f856239c9a4a09596ba01c850910ece6a39c8691108c62641888ad024c0160248383885841500bc0a27c189aa00b4093018801602483da0fb83f20be8ba66c988250bec8ae1ff4093004801601883520be8eba39c8e123878e0202483825ac8b822fa894e18642fb00583520048e860ac8439018c0160048d4233c84223a78e823a68e720be8dae11b90560189a5627f89d616486ca1b38e225ab80ee2c89a4a2ea42fb0048e8239c82f9108c01600483ea0fd8e9a11b40a30289b610beccf238082f90e0c55e5b3434361f8aca61e43377679c021479d0d077c4e66f240af7e69c421479e61028db421229b0100bdd8e1089ed1005c01600b8e6639a80a2004911a046802a8b040a300b80123a08e8a02b81de0058e6a8db8e663a1833602896e25b78ada7b59c467e89d922f89e0e0588cd60d090360e040a3004802e3a2801602b8e8210a807202882563848e863ff8e5a3158ec6142ce1e82a44bb2b38ae666641eb07a8609109cbea95041c37e881ab6ea89aa7e340170048e2200481aa4e481aa01c802e0048e823a280ee0058e12387a2c20a8811a049811e69282568ea833630b8fba4e39cce10987422f9890506ac0ae0058012387802e3a08e8a10a81aa03b8e868d981c216fa36e0cd8be25b88ae65b641c30048e8a39ba416043e2ba10540170048e2207080120c2802e12e801203b81c269d94b63a28e8206a8e863709f062f8842a5238e1e043a04e00584fb5cb975a40c975112ec1c212e84c3004830b046830912ec0ae004802e3a28e8206a8e6e0138e62370842a5238e1204141c300494b6004802e3a182b207044231229e610acc91a2478ab1070c01200b8e823a281c210a8dc20aca36e38880ee3848336692825627b906201c8e22387a0828b098b2049811e3f68c2d0acc01200b8e823a281c20ac8e2238784210acc02e0048e823a281c20ac842910ece1237081050acc0123878e2203b8e8a0959a4a3988e125ae807282a41c300b80123a08e8a07781c28db8e6e01380123848dc25238e6204141c3004802e3a08e8a0778e125238dc20cd8a9239b8e62013810500bc01200b81c21a48e22085804a24784c215b88a5015cdce01541c300494b607042870a1913240b903267641c30048e1e) (ReplayFast.packedGroup 6 0x6bd46eb3d59d311b7c6f21bb87121c794b903bc09619e80ed1b6c1c292d96511b4c72e5619741077c03607746cf68b9a7e6b19a391b2c00e1afcc0a1f186bb8b382ca1acc2d64f646ab2f7a3962d589ca14946a700d838215746a33cd8f3e223469f388821d18de476087414f053821d118d02e1ef871a118a285065d23e31e41130448195136c4da18d821d1a4c49e757413f04f821d102cf2e102447700da2f5054cfc211d404f0049f89012cf6a7be4037013a28200d809643382d21a4403700d804a3f381511a4c2de4b7468f2679bc5182c4ae75245df237801116bc5ae5719862202985916bc5ae200a33916bd636201962114dc7ee1fa95d5087c5ae03bc0ee08787a672386a506fcfb62ad8fe103bc21e0b5821e0b293d214d944a09988ca51080ee4ac81be1a3958a511969e4a68c8650f878a50e821e177945230d8ae630f82ee2eb94624068f0a18288d1177c5365128266232944203b92b206f868e56294465a79292481943e08785de5138c923b993529429461177c1be1a385365128266232944203b92b256294465a795da082820e4a590da1e2943a5be9456062814226541bf06f85af51285370b7821d0fdcf1e45341bf1a781be4308c6e08741bf08782ca14d83f647b920616b81be03b85de1a495b514dc2ae06f43f708782d60fd81be03b821e8e182720878ae62b692b25139452385945506fc21e06f82d651141bf16b8f2e0878bb230c80ee2058d8a2b6821e0b594560878c322ec8f2e03b88163628ae60b583f6514944e0878c322ec8f2e03b881636281be0b5969e4a590ee5ea8e2e875943a14d90a21e545af300821d0fdc21e0b583f6221821d0fdc5ae228821e2ec8c322ca80ee09988ca1a894422ba8c3e47991ee1f792065a7959e51187960fd884623e46a30b5821d16bc21e0b586a21a9826623288a20878bb230c80ee5108aea30f91e61f7969e51185ca1f488465e483f650e886e16b46a7258821d1a8c982087469f0b2821d1a4c736564421f087958e5178692430a5dd1a4d7b65f1945e1a497da03b829a60d9c8e97746935179d6a4d0958a977468f1a3821e609468f0b5945919fc636136944919ee55e19e9dce1279d2519ec49612b9ea919ddbf60e29e29196da6e6b383be689460f1279bf9044dca6044864a1879c6d025c0968ec45eb5ae94cd177cca6183456309c87b5142c146921440b20a9849041c10663686ee64943d762d84810cec33a2fe43832fa856108dcf3a2faa50104cddc67db83b66fd41071c8a44d025c09604f814608d82560418e223fb410709995da3c28f8a3e08f064a7a506041899626ca53693b813108dc09657681f2051813e72390c25e386e61778e2244293de9058fee3ef8fba1f88ee61208bfa5c782f210283168bc85325f48ebe3ab8b4a2b08e2e3b382360e092de4dd93664f0a2a617a867644943832f283d60b592e108dcc1a5ae8d4a26c40975e385de388910a6908fee3ef8fba05383821d1874e8218f863e28f823c18ebe3ab82364e385161578bfa0258b110e0d10a3888fee0538fa6177a4765e386e619e815e1d085325f48f12196867e58c96965a493fa4c396163c7838214296b919fcee60b5867d196d78e388910a3fb8fba19e874214c97d20578f120b282ba53995524b794ca5ae865a360a0b519fd3fe4fb94023c7902a2b984ff30d84fd19ece223fb85de1d7971e4428fbe5e3813e90193dd19ccc3630c9525196d1c20aea44918fdb6e06e9ae5182c95e582860918ec0127ef450b36088ce3ab908614246233c78f79186df361dd9e85184c0127ca45d72ef8b3916bc82a78845a7762863a7c545971848629160e36e29d457f24a8eea2cc41072168105158cf3a6b8455b5029471146cafa28245173978e5256e450b4a4a50d141d50240a95050d0cb7e0d043ef0df8a79064c3ee06444fb01fa5ad0f1c48a0f1425b228825913dd78e5f043f30fc87d513ad27e08c44e792a98a5081e2fe08141131918111130c48626d4473332a2d911bcce219c409f159809d10ec54e145442729ca04d0fdc79617894490fccfce55a41332e681310f5d02a2fd43b30049ee9085cfb619682150e0c81620896150dccada66043633538eb9070c7f207043532ba8ae665a43432de87ae11da0950cdc2d2546423f08f94990cacbb619f43270e39b350c7d6c666b40af58780ad0c2cf1e32f42fb054a0aa0468b966c942b339e969909fc80a60c4043469929a8a1402b00a804295d402b95d827e00a80ba265423f0ae95e1081d8a662b41ef535969e52e41df3b798fd070c82220795c9063d56e0ae941905ed8be58f40af02ba30664040af35880ad041d2ce05e40af89e9605028c2c60b493d9026cc3a57040930b4940101ae02231e40630b482c64f3405b0b482c64ff402f03880ea54640238f49431005d4365d6400f00380130048022005805a1538061008c0221308059008c016008805a024a0ca35480ce6a0806a217801207790568db83260c78e22)) (q (ReplayFast.packedGroup 6 0x61146871a785da1e8467f24297ad08ecbce08e412b3ce81290fdd02e0fd45bf16f809517de03e13645b70e88685118c7f2118439b3b483b502ac39a02a43372498c3a923431f39788d50c2cfba1e4405b0c2902e82180590c2d6c60b1a2720098c6a0b4889e85693f67e79fee0c28fc24f887be4f6430b2268fe616d8ea27bc42771e482631c58fe5016c02601640432d887f5009c25e00995da020a2725b194068a08b8a6c98156245826209d830a0b4a27254995362a9970e1ca954e01094e10c2d6c609d8c6a09780260b4951109de27209d825e00995da02094062e29b26245826231aa2720c282d2542430b09994062e282aa1f88bae57681f20c2902e1a7889a3fb8fa63b985f6789430b31aa2720b48aa6547427709882665018b8a0aa87e289c95da0209b26245815631d8ac28a0825e00981f20c282762498c3a46b91ba46587de464872a2918c060cd902e0b4831d0cdc2d2789831f18d95410c2e2720c2902e18d95310c2c2665018b8a0aa87e26c9815631d8ac22eba28289c82d254889662a9869e2268fee54c8fa63b99002789947a4a4a3c64818f5e530426389c8c6a821825e009a2825b194062e29b26055826257681f20cd830a0b4952d0c2c27646b91961ca82d254f42630b49549097e27202596121a240278218c6a009997a89c998e8a096c6540999e1bd99a9009c0260978f1e576808231a826689c94068a096c62e28bae27394fa549999665c9b260aa80e62598a1e05589161f88a861a7889a46791aa4368fa645f90764a589ba075900a357979d097e2722a9831d009cc6a89c8026097a2728a08aa654199a21bd9991097caa665f40272ee8b16576808207c8c6a89c830a65a93864e08c3a501a28231d8b8a65b8ac26c98a1e05589161a7970e2268fee64b8fa63b98d3e868991e46b892e24a9196310a48a447825e098896e38c802648a8ded0c2cf1e576808207c8c6a099a2725018c768a08b8a2b09b260aa89161f8830a66089ee09da45e1b1869e22691ae5cd8d5e3e987de176a2550c2c2665018b8a0aa87e26c98c762b08b2a576808207ca08689c88f21a7970e64c830a619874a15594a219f48f33c78bba30e827624988f2423a25d27bd96e03994f5279d85a05b9935275d5966be49cf2b59971272dada1279ad126dd3f251f93d50d8cd420d849b33f58d3902cc0b226c9d0a12b9e5526cc4961279d79269d89e575817254c4997925875a10d46d31b49091235c97e1e0cd82839432f0cb8782235445336f8116114499304680ce014498759a99a51b4c3ee1b4445f1178589260c7523e543ab0ea9b69258c6da16b495b0f0895a0ef9d2d13ad28a27a84e9256c3ca0f049572b9a379250c54214fa51524fc2d652449372b68e362a240d30838b1a1c887f603487fd11fcdda11f480b20280950a9c77a0a945271e98525235ccfe3ac4487235a1c506ac48606a491f12193c9246c48686445031218501054c48605442fb12182f9087e206087403700d821d0cec33a0874803200821d025c0960874917121a009156c48615643431218341242c4868d9405712180550a8c4860a845bf12185bd23fc4864554467119821d1f4c7d208744f713d821d23ed71e08748ef5c4821d23ac4864d748e71219409238c48684948df1219379234c4863bc48cb12192ed0a5c4860a548c7121a1f11a2c4861a248bf5e3821d0c6c4860c648bb31c821d22dc48691047471d1821d11ec48611e48ab121a4fd229c4862aa489b442821d221c4868574877121a3f121bc4866984867690821d217c486452484b121a081211c4866d94843121a0cd1bec6fa08744d7135821d0cbc4860cb44bf12f821d132c4ca08744d3134821d131c4c60874147051821d12dc4b6087445f117821d116c45a08745e712185e51ebce0a08745db176821d171c5c6087447f121847d0c5c31608745ff386821d17ac4861eb4457115821d0cac5ea087423b2b1892630e8b160caa056461918e28885fe08e827520fdbf2289908920cc0127d848231218ef278c481f2b3984a2da934509ec27a014481b6248122136480b12195a100bc4961989e41008c02e008404b012880a127a4e660e9ec1202de4278b8f6a78e4807025a12d112c366112450b0049fc900dc036142480300da47117ac03617a418300d8181062c036062451700d8515108c03610847ff00d89b11fdc03626542b700d82b5119c03611947ef00d8b9d1f4c03642947b700d93611ecc0364e747a700d90611e5c0364cf479300d96ad1e2c036242477f00d91391dec0363b7474b00d94b11d1c03682d474300d8d8d1cfc03693c473b00da1691cdc03685b472f00da3b91c8c0368fd471f00d96fd1c5c0365ae455f00d855d1c4c03681746ff00da06d1bec03638343b700d8cc1014c036014404b7bd804a7b2439f6bd9ce60e79d090e1c4ae0ed9b920e19b2d0edc3b60e29dfd1bcc6f276f84967a746f312b849e745413304c86f20ee83be6e746f34c79d851bbc48e) (ReplayFast.packedGroup 6 0x12b9d71002c5be17185ce00280af38787da0c88fed002c5be02b80261838e123a88e9e5a98c5a17185d2173867e099800a28292e6283a19a2318b8225d93b63f68a4d002c00a26c89560a19b9d183c5c61738fee8ef83230c888e602c45cb002895617298f6664881664c40af16f873a17485ce09480ae22485ca31a8825172c10a26c9b8516fc5d217386de012400b04289b200245630d4a37d0e9ddc673f83a66c5455b3e487323e543cf2baa4e90e8c3a20f39af114cc76a257450f7ec915a7e544eb048853e4079b0622d448b31a8021121dc62712849e706443f00a8a6e31d41130449ca50fdcfde1c08f9d0e7c10a068885626c9ad90d0ce1e0d0438702e80510b9e3ce0fd42531f6902609ca00e22f872a12142431f18049084e3be1f6802906ad66a5c18985049d2860218b1a2c98211028c2e6079802f18a804900ac02a095802d00ac096242834200a88f63168c4e3048c16314800e1caa2ba1588e8a174804a1b387c646d985d00bc09600b808201193560d0802e02581aa3f0802a23d8096003872e1af402f025839e00ac04a028834200b802a1d38696031402b02580a20d094b6241a38251c824200487c6692825600b808209485ca214802a63c824e24581aa2f68b520498fda323a07a13a8be23188861094c096004a3820959a4a06a8fc21af402f01280a200b82430208096011935500bc096028808222194b60959a4a09381268ea80a202580460a2929e4ed94b60208886003824224182560939a4a8048dc624586be094868a2e28ba23f68c8e92ea0fa0ed8d7e2848e8600b81c67409bfe1479d4100bc4a200b424327584a214340a3028a00e1f340a329080a201c94b60259a4a0e140a329094b6025825601182423f6a00e10fa0865b180a110fc09610f800d028c0960158c6a31d80a24df951a54b954a2b0883d10fc04a83b94d2106863274a848e741424302594b6122843e1068242143c6ee6be448b143848a0909565122d5961229b41143dc760909b0110fc4a21259079106dc6a1239c650d0c3424098fe23ee841a4c48049106e3b6415434324380960d0839f576a00e3a88c761b2434302580820d083873f6825692643433f680962df8c5a3138b9a305828e22a80823be8e9e8ed8ea22428a020409a028a6431b0f38b1d0b9c64e0124293281841a280425f6fb9bae1279b5108ec476302416f22d8c2d04edc0621f84ae04e41670b9816612784ae74441677a5849676d415f6bd849e6c3413b1839c05041dea67f0849677240ef2bc968205b95d5028cc4e3088c2606a828d015c09689c8056240890e174940631d8ea63a880a204180b203b8f6e04dc6f20a441071ca879a0d040a3015850e243405731d80560288ea23fb40a3015902683f8c7601580a23a68fed028d6c6057866e097805631aa272025a14a422855a0a3872a0209f062458f6204d40575b1815e31aa2720258c4e3b980a2097a2825018c7619b8b7a01581063798ea23f68e9a7c1a012242819a04dc13616c813a0ef959504edbfe06b9af904dc13650782ba55c413704d932a50882ba55d413750a82ba55f41076fc81060a34057501a28289c805604e884e241a27e3f6813648f40a3025831a23f815d015c5d20258c4e234a3be4918055012c0a2025804a4cba149012c0a20128c6a0e1a272313823a025890a208825e821a28231d82561b1911a0599952212890e1d5888a234438702883862414167059816e57b438701280a208e85e2821875e24040470118032093404b01286b90dae36e0abc1523f9404b028809690582ae23480a208e836a01299528ed404b0da804a028a4160958c5a08e80961d795da387890e02081aa1a2890a16f8ea23a78fda2e28ba25eb80422838c8d0dac04a02880965768e1e1a581070208b62093404b01280a20ab823a02584da178810619e80120da82d662a97021c180b223d84750dac0a213685e290586c608e8096503949610f95da11d869623d9052031836a0e1839d041c0a201284da178823a025875e02c810624f82d67d0870a50341070419701012c0a2025a4161b185a220185e214c979252d82ce238804a8b898d908ec0a243086ba31a823a1d286c605980a202585a289c86b25b1a2825018c76068a4260d094a221287566ff9c261259c111d5c0a202585e23a89c068be935a03a89c91d2e57e02846b382186b908ec6b257da0861ac95f657e874a08e95fd1d2cf42028423b4f6a27257a8f1e5b18c6a57c95e608ea28257b423f5db8d9e2be8bea1d5807e1a583f293140a3028874a62e802608f4363227830a35e8e620d88129227cefe3c182764e397cd213c08e02547a332a87a1208c5d2821890e241884e65447f30ef9a690c2cfe20c28fed028c8a21d280a291947a332d82751b8c69e3fb8fe63c18efe3ef87b61d143171b88d9a0c583b5157ce5e394855d167c59e1f0843e20840a300980a11d2cc5e0b5a3151b1cbc656f95da51a872e09486c51cac28e02088851b1c2d2))) (q (q (ReplayFast.packedGroup 6 0x80b61039fb203e9e160309ede01d9e6e13b8dbe007898e27880a902dc0fa78580c202e80667b7807679b84ee36f800201e801e02d89c626389e27ec80ab7e58cd20ba80aa28e825103ec0fa00040c3019807679b800201e9ede0079c4e04580c278583da90283de26389e27ec9f96334a2da482a10e23792c5030dc4e7b79e6e36f801e0008e2e0cc8d2a947858e20d90d6130886e47884067ec9f5633388e27f1407700084be000807a0199ede21b9fb2347807610183da7d59e160309c4e0409fc6333920a0d984f20e49f7e7c7878e23241031ac8001030c0024aa90d64788cce2299fc501dc8ea000406700080661c0a4f5019de6e01d8065027c0221324077000808601b9bb210083d2785851206b9c4e04684ca09381da28e850d01bc0020ff866d019c06e000401f000801e6ec837e0199ede01bc70613240670df83ca5839fb1007c37e19b4003766806e04080020079bb202e837e6ab9ab22719fb20e383ba0309e15007c3be0eb838a0c1400301984da040806e6ab9ab204b80020079e1601d814626440770278a960c480764b3401f000812e01b81926ec801e6f541930199ede0409d9a496a1e6064401f019800201b9ede0079f7e13681026ab9ab29528a9601d401f1f881c66ec83864b39bd5000c12e01984da7b7806e76684de159856e1159e167df88c20719bb20e192ce8539ede23081c66ec8d2a025833e13c801e7d58002079956e1079fb2862a015079c2ba20494d504bc06e01984da7b7810204b856e079829f0719bb1079c0ba0e182a201c92ce8ae8aee82f412f1369aae6ac850101dc12e0a7879e0f5406707980666ec810201b9d9a0b8819212d90aa79b844a785807610e42e3142a2722bf8295079c4de0199bb201b854e785a30a040854243591fe79b8dbe1559f7e7f2924a3a99fb1076ca6a0228915019c06e01981d901dcafe1424067766806e01d9cd601982e21838102079898e27e9fb23358d1e34841e7104a3e1040c06e7669fa60de9bb202e81e60d284520b8807610483e61839cd67ec80663358d1e80590be4788d6a263899e040807e7e5445338b837a6ec81e63ac83e743286f27f243077b79fb22cb9e15079c06e0de9bb2076df560129d9a623865273581e60e141cf0739fa5064d3220c19fb26079f9501bc06e7b780d706e9c4d030c1927d5406f1c29bb201b80c27e985da1428b0e04240c301b9c4e12d9e6e07690ea47f851e36f870a6ec8a7e6029fb20028e420308d2a785406f1c29bb20b89c4e008806e0df83e67e99e166008db236f9e6e00280d50b8c5e219b406f1c29bb27139d9a0b88ea6008860e7ec837e0f99f563358d1e78591ca431a13e1c482a2011890a79b84fa36f84527e5876a244806e476a3223b0861662347130df9c4e78591ca43191667d59d9a28e8a6a7e5806e24c893a8c8898e2ca86528c39cd51c2c0de71381ae6ec466f19b85091c1c02210f85091c0e27214246f331e80111bbcc76142428b3878fda217825617b812291141970a28195172c5ca27446df76e9fae1259e99010c08224580410bacd260ba8d6917bc08209343a30e885ed18bc95a18b45ef7c485ee5969afd17bc3be17b438701c811a0e140c3030a5811b3d38e1e9969a0ed46cb01680ed122c13e1c885bd10fe08610f8fee5b186ca8c440570258056122866e05746cb1b28e2600a46cb02596c66fc929e89c80451b1cea211146bb5e682811a3c68e6f09fd626a9fdd1a3c68e6ef89ae7f6468f268868d05bc84205b46b301e88a51a2da1e12a9a0519fc7e62824313033831119ac66a728464f0b582de50644bb12e99890e8df120ee83a118bdb8e89d9afd148ca8e61b852264f462b00fa3c64468221183c41200845e715c82b5174cb1a936450714194fd173c18a1fd432f021832d117c87a11745cb1729cb61979d59172c63218b9c7d008c00a179401726c802240b8015070c5ae1b687ea07089a5171de7e6d189aa7a0418364f82ca5884053060a37201445bf0a396561c4452f26c805a005c01650d80e254742530218915002c5ce171a14a0024107041825212784ae7474113044804913acfc222d417714b8285002c5d205d88268f1800905dc4ea17385c689c890a5eb80261748c6a31d8ea22bfa2ba16f813a05789b201694364cc415f05d815e12b84966d545bf31d8ea23f985c689c8c2a1ca45972e18b8290344eb17185d21738e6a78f8c821d894ae13a9dc202c40a30288596012453f004853d152ca6a022a40114fdfca18e9f9e787a2b26ee452f2b38ae612e99de40b99e1002c5d2173875200244230049da50c8c7da0fc9935094c52e04142278b080b1002c5c617385be852800a02380b102be3be247400b002a22a3bf8f064e385ce17185be02b804a08985d23a78ea2380879282ea01a1d0842220c8d5a1f2853a152a202172400b0948ea200285be1718c761838831094c00a16f85c6173a14a17180b214f92520c88942094961d183c7ca01243237d19f66) (ReplayFast.packedGroup 6 0x148c0126ee80123a981cb0729fad147c51e5ff995d147d02e40d9961143c03a0468221141c06200984a913ec4fa14144ab12a84060b4942d142dbae06b9c49052c9aa7b440630188149141ded60729b6113ec1d20719ba909bc26e021827221d44f36ed9f9a26a9fb509edb2278289aa784405f282805e035422308882790c3c6620c344ef26a80d513ac97203544e75d580d5130cc6a03544bf1da85f500ac02a183406700a806512ec02a158417b00a817912bc02a14844ab00a864d129c02a141417700a8175005c02a005439f00a839d060c02a06041ab00a81a9128c02a279448f00a94ad11fc02a26c445700a86d1114c02a265444b00a86d910fc02a16b443b00a84e5081c02a08141ef00a81ed0fbc02a0fb428700a8285107c02a215416b00a8169106c02a520441300a948d103c02a1fe440700a973d008c02a00843f300a87510f9c02a4b043df00a92bd0f6c02a58f43cf00a99890f2c02a53d43bb00a99350ebc02a590439300a99990e3c02a64e438b00a94f90e1c02a669437b00a94f10ddc02a540437300a94fd0d8c02a541435300a94190d2c02a64c434300a94d50cfc02a64f433300a87650cbc02a225432300a888d0c4c02a616430700a986d0bdc02a51d42eb00a964d0b9c02a59242e300a96450b6c02a58842c300a96510afc02a4f942b700a87610acc02a66c42a300a99b50a7c02a651427700a98f9070c02a01788961a381c222c8961089c02a1d6411f29c823a1f984da089811e29a827211f8eb508ec7e6089800a3058c1e08e425b5318e29095cd821c542271f9822629c8256136812213a42570898c1a304800a08ec50202d42270958a72297a2721b58c2e00a87e6699800a0128c5a06882261f2885668f84ae68a42270049ac1085ccda04f80d1084c01252a41df00a852d073c2c237685e612041971a79bf1063c02a3f98fc20b5897e3978fee3b99bf232b8c9a11d828e3c593be1a8888e07c94fa3ab8d5a0d68b3616689b27d791b9035c1ce08594da077818e08480d60654217077818e084804a06f825a1ef802a06f80d65e1875a20c421300a821206381ce077962618d873a0859a865738e8a16742130b181dd063c23a077951e0af82120a7818d073c1de073823a09d951e089829f08e8026599427732089bd08ec1de084805a06342270af81dd084c2de07741e700a83ce0fc8351077c02a077818e0b594ed077c02a53b80260ae9639035da863ed80d62a941cf0b7818d065c2da063c02a0639975064d7fa6a1418f0b4951504bc91a13640c30e686fd02ec0ba1b8a14a1b8a086002805603080ba1b8812e012a08600487ca1f185b200a818d030c02a1b8804a82180121f287c602e812e03082f6063e00e5c840c300286e204b80c20638d0282180120129a526939c6a192863274b9d2a3e18f8a3e08ed2425938e8278baa3ae8a6e38087923f6897e262418f1b8800a02340c3821881a012819206380c1064c04a01b8012128848e06486660639d21064c06e00484a2106818f40987cd04bc6e2002812e35e818e0c2412f1b8800a04b818f0a2808f02384d904bc0ba0c28e6204b414b00a818d050c02a156412f00a922e165898102ec0ba04b8e86002836104bc37602e411709982b5041c56a13640bb368800a3ab80ba82ea1be1898da23808efe1b340bb0028da23ab810602e8f8a2e0969a0c241073cc8f3a1e440bb0028da23aba04a3e48eba041a0861f58e023bf82761b380ba25d8b11041c00a36886563ab410300a84ba2b9837103fcbba0b940330d6a42e185803e00c80fe10b84ca10c40b30fda36a02740ab00a8825025c5f2175405701b809500ac02a084810500ac80a045880a02aa3be00aa0865f4805502ac34210f80a9025c0b204080967694103040a43502cc3b20409efd02ae3be00a4097129800100ac096239812e025880a02d802a19e8fe60048fba050847657688f696680b202a8049050c09620280b600a867a1af801104bc10620284da045c0b600a41072398095040c4aa18240fb7e89e921259db1035d5da29b8a6206540b71f58fc2035804a02da1560538e1e19ea27200280121f287c60c8993e651985a2b68e360598e9604140d738784d9030c6ea40494d219a40bb25f82b102dc43e387814e136867a0048fee05281421f58c2a3f0828e85e804a1f180aa08988f608e40ab18786461a49d05027c09e1699cc9027c09e71e8632755409f1978b7501ec03e088911a08885564b3407700985b901bd4721f390260a2a00d007c10a21285d9000c01e7b780d61bb801e7b780027f08a9e01b95da1cb81c6161a54a6ec406f1bb80027f08a9e0079ede046a29e0a740670fe809d007c0027f08e961bb4003007806e019800238b832d01bc06e6ec801e0de406700084ca0078e2e0199bb23ac8fde000406700084ca7b781ce007c01e6ec80660719edd007c0667b780d638b8002007809601e8386046825282f97aa8a7a53621681dd007c00201e80c282f8066)) (q (ReplayFast.packedGroup 6 0x21284ba8398aea08a808d006c0220f8802a03b80661f284b9005c0123fb869e52d830a01b8d7a0088e8a88483e204a4013005804a06f80ba1778696004869e2198fee1338f063bf814e04f81468ef8fe60ca87a287f8c1a3ce8d7a0108046079809e02a87fe13884760c88032042847e0ce801a2c48e962af8156063409f005804a06f80ba00488661a78fee8ef8f063bf832a1a5814e87f8fe63068d7a011897e3528249011cf3a051813e2fa838295080361de81ea8da83f60c8840e027404300580121a78fee3c18efe0ca8d7a3ce8fe63068696053a1fe8ef886602e81be01284ae010832e0118bea0e0a54200d81ea02c404700581be02e80121a7a3be010832e3d685de40e92a248686960e184ae05383ce04f8fee3c187a21208efe0ca8d7a87f8ee6035816a4ca9fda79f8cca80d404317780161a58386004814e0f3869e3fb8f063bf832a35e8fe630687a2051813e3b984ce219877a1a980d605a84ba2ed8aa286891ba0e49072157897e1a18eae2af847e1669841004c0161a585de00483860b58389004c0463f880163f98de63b987d6177804a00483ce4ca80d608f81020e4837228781fa2ef991d004c0120118fe63f887d6005869617780c20b2a00e01083d9030cde63b98ae64ca80d608f80c20b583c9030cbb2287941664740130118fe63798fe23b987d601280121f180161a585de02e81be0cf838e0c4829e0d28c322b9932a035823e0ee8a1e4998935011c0123f0801602e815230a804a1f18696177828e02081821c380b60104017005a3be4098d0217488be1f681763808d0209c8fc2803872a011898a0a280c21ee8b9a0088e8a1e0a1f905dc0168ef902634085d222f82723f087da3148c2e28c80d317ba00d005c01200582420349a863808fb63f88d021dfa15600581921ce87361c7828a01285de84d831204084a2312839a16885ca0949c29034c01600480d20908419034c01600487c2147401717786360058ac21a784ce0348c9a327a2366c688ee3af8eaa002814e39f84ba81e9f2214640d32b0869e3f9814e1ec8175005c5de005869e3fb819604f86363f98fba06a832a1d180aa0a384760c88f523c58b4a03441ab065828e07c808206d8636106869e3fb8fe605382863e98ee61338f1201281aa30e8bba2ce91ae46e91221f7907212990524a782d607882a202a82223c7847605587e240288ce38b82763ab862a16685da1ad824607541b70ac82d60dd40171a78fee3f98fba3ef86361cf8cf60ca82563508412181801604283321159b8a3a98641066c62e0c683c20ea9b0905bc36e1ab86c200b415f614849e4739fe904edbee2689ff104dc9ae2679bd21279b49029c0a6112843d025cbbe025410f08b8321029c27e14d843d023e4fa6e740673618259017c08e04d810e417805e00883d20df806604e80a62c39b827d284ee7d44137057808e04d853a0da415f023810e057805e04d8212023810e0178122002816e14f8c4e2c385ea09b80d5057c08e00883ea0df844504dc16e04d810e0238002057849a79e8012066827a139419b004819a06ccb0e035419b3a981c904dc16e04d808e6c08ea6764867a06d80120529c0104dc10e763816e6c0805e04d89aa0358b0e108416f043808e3a88e9e017413b0df83d20fe8139043c08e08e87e6043413b0298831043c08a2458886043815e06b8139043c08e0438ea23a78a0d043e19a109808e25e8972270800a1b1911a0049c567eb81b66ee408f023810e1098c6a00494b601b410f04384f9052c11a89ca282009890a066410f0238a6e3a6810e05280d62c381b1023c16e0239a8a071868905bc10e6a3408f023800205b829610581c60b3808e09484fa076814a0358b020ec416f02384fa93d8a5605b42976d884926d0427b79889a2799426f6819aa626a9aa905be3aa048826e05b410f09ea2728a08026242810d09ec01240341b300483b26ee805606c825271542131378ea26a1827a084a2822c38026077829603585226b64213137827a2428ea23a580120849e1e7f3867a035852a0488afa0679c5509ecb0689c8212035414b6d8814a7b641cb79a89aa79840ef01785da08e80ee022a1868078fed03bc05e176823a03ba19a87f8fed03bcbda2848b9a38a805e25289462c685da08e824e1c5a011029c0ee02980120729bb9029c0ee00484461b9800a3a88e9618e9bba78780027f380a63498cca09e85da10b839611c98164829e7a0d9834616d86827e288461844397263821208e924d09ec0020049bba00884ca3118421077e2821b2841d03be28289c84461b9800a0098c6a06880d609e924e10b839e01683966a181de03b9ad90e5e2721b1894d09ec00a068844601794aa09e8ea23a5800213c839603989b6148dc4a26a9c410e5dbae0e59ad9111c00a3a78ea63a48522000a2821119b226ed9baa36d98026b6802606844473a79a863a9844689c800a14b8da63fb80d686380e68a0802626d81a271189a2710452f31a81dd) (ReplayFast.packedGroup 6 0x28805202f8d0e40940530368076053817e00d80fa04f80be32785fe17d808a39b81020a3820a0358051040cc2609a8051036c10e0168076004810a15280be0408ca283180d9043c0760048ea6176803602880be34392728038b46050833204c84a9042c0763a9800a176801200d80be3268d0e05b927201b84a903ecd0e02fc08a04240a3022814e02f407729a808a5b180bd00be3be6fc83d5006c01a18f4007007807613280060199b91001c1226cf807600785da0029b8203e9b9a6bf866233a8dba80d810e487922611b8006843a0d611397821dc9b8600b9b1e0e885123a49b9500bc02e1b0816e32b80a103ec07600784d2007807613280f900dc07a00d40fb0489b3e6bf80fa6e39b92332801e6e0a0368ef9226016a0d61dd8c660499b71048c01e12d807503ec0fa048412785e9ae903ec0763a98c7501ddb826d7807635780fa6e2812a0499b9e00488da01a9a8688d82623b98d8235ea28289c802604b83ca0ae83ad04bc96604b83520de83760af9256557a49d04bcbce0ae904e0ba82c2824926e188412b03e9b8a3a6807503ec1d26d7407701d9b5e0749b8901dc06604b8076170806a3448eae35380f901dc12a04884326d781ba6b5811a033807504ac12a048412f10d819a141412b0098061049c1b2048c0126e7411f6e889aa7dc41034c2810218687721db9e4d044c5fa01640d73088fe901cc0d6016403b01ca5a200e824d043cce2080830d040c7aa016c10e04082d6016410f043805a00982ba0b6410f0b4805b0d0810e0d0805a03194e9043c2de040410b05384b102ec0b613a80b9040c33e0b494e503ec01e1f440f700784f503bc01e087402b0228029035c01e22e40d3007813d031c01e18d40c32638bed02fc98e25440bb28080d502dcafa03540b327780d502bc9e203540ab27080d5027cda6035409335f80d5023cd92035408727680d501fcbda035407b007814d01bc3a619d83be0c94057007889900fcace1104037509869600784d600f822601594264938bda3458126007880200da4a5015cc123058fea3be828d00fd24e00f8da685f403f0159426345803e007880201b8fe23049426450924e2f6812685f84320d68d520d782fe08591d101bd24e345942600788022f6805600f8efa85f84320d785bd015c01e132403f019807e00fa146343895227a8232015a02e01b8b620318c7a02aa0465ad801e1768eb207384d901bc06601f803e8518d0e5ad828d00fc05601f806a3bea01e3c28b4201b9aee0cc803e044a00e83b406f00780f6122406b3fb8067007869d015c01e135924e015a17e03d8efa5098bda16f4057203924e345a1aa509812680b801e3fa8c121c580563518eb1015cbda02f8489007c01e0158fe63fb8fbe3f088e204b405701194b600780120154023299a4d5007c01e04880220198a6e02b40670078022002823a11e8581008c01e04880ae007812203487cd007c01e01b8022019809e008801e01e806a021975621240873a7801e01b808631a8425021c05e03e8a0a035985212586b901ace9e8218c4e317802204983fe0218252023a49a01a80d64938fb63f0800a070407b007806e059807a02483fe02380d649380b1027c022007806e027806702d84020ff806603594b602487e602cc15e017409f004809e2458012007806e00886de71782f20ff81ae0a0409f007806e02186dd007cea2007402b29aa145007c00a3a9a3be6a18fee00a801231aa272009814a07780d694e80a60cb801e6b7848626a9c5900acfee0028029024de927fe849e7e8407b417816501bc07a01b80d60088ac2387823a0028a7611e809202d407b01b80d62b88aea01184ba00282c601e966d024c4020ff805e04d825e04e89a21279e8d01bc06e2b0802201980b6024809e02c80c22808b7e02e40c301b8ac201980b600880920278b9a02ec00a14040b33698021027cb7a2e38291024c11e01b40671f98065023d05e19f406f002806e01ec266316828e020872e09382fa1438fb63f0810d01bcc6a02a406700883fe1008a09011c02631d8066011805a02482c6011c04631a94062f580d6009a28201b807a0ae83c901ee1ae466918a0ae83360e2406f03582be0b886f60eb404731d8066009a27201140676a18e86069404705e805a54c40437cb9b7a26a9f3100cc0120a8833e0dc829a09d401b07181ae70b40170058f0a3c18efe01281be02e801a00c886601080660c08ebe3ab8516053a3be3f9832a87f8b123068045019c04200c801a00580ba3bf8f06053a3be1e8832a0ce8d3608d86861458b11010c032219801a00580ba06f804a3bf8f063c2801217684b613280b687fa3be3f987a20ca8c1a1ed8046042804204c8505010c03200685da13883f20058f0a00c8f060069bf23bf832a3f98c1a00d8e764a7807a02a4033006801602e801200ac8e20ab8679006c01638087b63c187a63bf8792387869e02e804a3c2801252da1fe8db806e0088e8a3a886de00688ae82e80d6))))) (q (ReplayFast.packedGroup 6 0x7e968e35d926200982b21c98b66025400f004804600080220ac80ce01e806a3c3801e051813e0058c52001877a006a3961aa800e1e24023007814604f801600480463d680da099828e006c20a1734017031807a008804a00480460e483ce01a8ee6000800a0a880260ac8bd21c98f1e3dd925e465801a00f801601c8305006e566014801201187e221e88820a88fb20064017012804600480c600c40070118016004804603680020ac8bd201a8ee600280c60a8804a1c9a1de49787de0018042002990a044400701180120ac800a01a8ee603182a20008bd20128726877925e4488f1e00780da09d8032089821a01c80060c180e6038882a101869a176809e8894023004804600a401b01e8012011800a0c183ce0a8881e0e440130b48003009802e004807a002802e0008bae00d837a2b998d247987de00e801a008a07e010c7e211d402301e800a00b80022eb80360de8ae663491e6465803a3c780660078b86009801a01c80aa0bd8ee600f84fe0f286e608180ae05180a60218189004c2de0dd400301e801e009803a00b801a099800a00080360de837630d8ae62f08f1e30f91e647b919648180123b98f123c0a1de3dc86e6115820635780220bd803e0bb83ca014831e02c402308b85da4e3887a0d3845e0c5401301e802e00d837a30d800a00983762f08ae630f91e61f7800200e801a0168cda0bb80ca1cb887a0bd400300b82de01e802247b920647a8d7647987de4658046009899a019801e012803a00b801a002837a0f983de0e283762b9857e3bb8f1e451992210e846a2cc8f720fb96c207f81f608b8922000801246f83ca3fe90065f8815a3eb8faa0588969008c07a0118026266802e19c800a30f8ae6008403b00d80c60d840370b7802f011801600b80465548372006a3c65e18112521955616a8462012402f01e802e011955254a8372006826600780c655580360a380d211d81f202082a601d804e551809a012403701e804653280c655595523c8878654a801a002807201694863b9840a54e807a011952a0068266002828e03481f202085ce28d820a551402f00682662e282aa011802e01f9546554803601183720068882014955603f804900dc07a011802e01f9546554952a006826600294ca1e18f2201299128ab402f00682660a38046030837200682661cb8b4a083820a012802e00d803a52185aa01087be016404301183b100ed5520dc871a1e5806e532822614c87be4bc403701285da00e805d00bc0465548372012871a50b92720cc80ea001402b00580d9004cc5202e80b613a808e024a09a1fb8011009c04600540230b78379006c04602f82de0b282bd004e56a0ed400b00484c2009a28231d96c600780a200b802a3a98ea200285da0689272142801a008811d00ac01e051801282196c61308066015806a00a94a23ee8fbe89a84be3c5905233da5a2114803500bc012015a26a3ee806a00b8042007814682196c613094a23c5905203d8cf6968845100bc04200484c20078c76009927200b8e9a135808a0668061022c012821833100bc01282196c600b805601aa236556402f010801e00b80373ab80121309272007a0865b1806a528833223e803617080d500bc01204f94062de8c4e01a802e23e404300484c25b1801e0288c760098ea63a884b600285da49c806a0158022006802a89a85c61dd808a010403b01e8039036c0da0b9405f1f2805d036c07a00483ce05c82b1035c57615c845a051811601840cf0ae82e500cc76a00c405b4098059032c76a07b40b3119805902bd6be01640ab8118059029d1a2016408b1daa179021c60201640771da832101bc872016405321a8059013c186122400f01481b20034037154810500ae3be01640238ef9a860cb401b1f89a8603b80a5003c06e12a800e01480b202b808600d802200682261768356122401b00d805202b80b200680b617681be136842a20b8ead008c05202c80ae00d85da10d400f00d800e006802a3438c9e008a04617d402301b85da12a401b01480b602280222c6800e00d805202180ae02a80b23418a663a88012022802200681a231687ae131811a099819e26280ce032883a10a85263b586fa3d482b61239e027db9d8679683c67b3401b0048019003c05200380b202b804e00284c63ab404f004854615d8019003c036036800a003801201480ae006400f00d805202180ae136a19a02c800e013857a10a848a01b81868a6404f046801216280ce1c8804e7bb9ce27f89fe60359da9003c00e00d8076036c00a3a184d901dc0761f88012002803601480b21368592162813e86680ce1c89e467499eae7259ea2035c65e8b940771f880d501bc01201480b202b803601d806d035c772880805901dc0d600d805202180ae02a80b2004800a01d40d701480b202b80360358036014808602b80aa02c99f606680f20df83f1035d2ea6a49a4e0ef99f901dc37e01d40bf4fe82c60dc407704c865a01d9aca1fc9a2101dc0f290f4053) (ReplayFast.packedGroup 1 0x82d601e8006037801201183ce01a8ee6000800a012800e0e18c3a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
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
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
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
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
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
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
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
  have Z1077:=zu 20 1 [21,28,52] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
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
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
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
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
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
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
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
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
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
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  intro h8 h16 h70 h72 h76 h78 h81 h90 h94 h120 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31066 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zl 62 0 [63,60,54,46,30] (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1028,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1028,Z1028⟩,⟨Z1580,(zp true [21,35,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨(R Z190 u72 72),(zb 24 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1157,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z1157,Z1157⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(zp true [26,31,62] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z480 u14 14),(zb 48 2 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1292,(zp true [14,26,28] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z1884,(zp false [3,27] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [18,27,63] [] 0 0 (by decide)) u128 128),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z905,(zp true [14,37] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1420,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1420,Z1420⟩,⟨Z2086,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2086,Z2086⟩,⟨(R u126 Z2978 126),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(m.conC 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1063,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z1063,Z1063⟩,⟨Z1600,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1600,Z1600⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 28 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1177,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z1769,(zp true [28,31,59] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.2.1.1,(zp false [17,23,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 Z576 16),(zb 54 5 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1317,(zp true [14,31,38] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z1964,(zp false [6,54] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R Z2810 u56 56),(zp false [20,23,57] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z959,(zp true [21,47] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1444,(zp true [19,31,59] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨Z2195,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2195,Z2195⟩,⟨bk107.2.2.2.1.1,(R (zp false [24,57,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 11 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R Z1094 u81 81),(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1617,(zp true [22,37,38] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.1.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z342,(zb 35 3 (by decide)),Z342,Z342⟩,⟨Z1193,(zp true [14,19,47] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,37,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2661 120),(zp false [17,27,57] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(m.conC 7 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1362,(zp true [14,38,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2017,(zp false [20,54] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2867 120),(zp false [20,30,51] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z990,(zp true [31,35] [16] 0 0 (by decide)),Z990,Z990⟩,⟨Z1489,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1489,Z1489⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3082,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3082,Z3082⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1128,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z1128,Z1128⟩,⟨(R u16 Z1633 16),(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [9,27,57] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u8 Z363 8),(zb 41 5 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1229,(zp true [14,22,26] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z1864,(zp true [35,38,47] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.2.1.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [11,31] [32] 0 0 (by decide)) u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1397,(zp true [19,21,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2049,(R (R (zp false [29,63] [46] 0 1 (by decide)) u94 94) u128 128),Z2049,Z2049⟩,⟨Z2893,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z1006,(zp true [47,59] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1521,(zp true [21,26,41] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 62 1 [58,54,30] (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1032,(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),Z1032,Z1032⟩,⟨Z1584,(zp true [21,37,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z194,(zb 25 0 (by decide)),Z194,Z194⟩,⟨Z1161,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,38,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zb 51 2 (by decide)),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [14,26,41] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1888,(zp false [3,39] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z921,(zp true [14,59] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1424,(zp true [19,26,31] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨(R Z2097 u72 72),(zp false [3,17,54] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u126 Z2989 126),(R (zp false [24,27,63] [] 0 0 (by decide)) u128 128),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(m.conC 4 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1068,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z1068,Z1068⟩,⟨Z1604,(zp true [22,26,31] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 30 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1181,(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨Z1779,(zp true [28,37,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z589,(zb 57 3 (by decide)),Z589,Z589⟩,⟨Z1321,(zp true [14,31,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z1970,(zp false [17,23] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨(R u120 Z2816 120),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z969,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),Z969,Z969⟩,⟨(R (R Z1460 u76 76) u90 90),(zp true [19,35,47] [] 0 0 (by decide)),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R Z2202 u110 110),(zp false [3,20,51] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 11 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1099,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90),Z1099,Z1099⟩,⟨Z1621,(zp true [22,41,47] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z346,(zb 37 3 (by decide)),Z346,Z346⟩,⟨Z1198,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1198,Z1198⟩,⟨Z1840,(zp true [31,37,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u120 Z2666 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z724,(zb 62 2 (by decide)),Z724,Z724⟩,⟨Z1377,(zp true [14,47,59] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨Z2022,(zp false [23,51] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2873 120),(zp false [20,39,51] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z994,(zp true [31,38] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1504,(zp true [21,22,38] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,27,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3099 u128 128),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 18 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u70 Z1137 70),(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1638,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1638,Z1638⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 42 3 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u120 Z1236 120),(zp true [14,22,47] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1870,(zp true [37,41,47] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1407,(zp true [19,22,31] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2054,(zp false [3,6,20] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z1016,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1016,Z1016⟩,⟨(R Z1541 u62 62),(zp true [21,28,31] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk43.2.2.1.1.1,(zp false [3,33,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u94 94) u128 128),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1036,(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),Z1036,Z1036⟩,⟨Z1588,(zp true [21,38,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.1.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 26 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1165,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨Z1731,(zp true [26,41,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 53 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1309,(zp true [14,28,31] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [3,63] [40] 1 0 (by decide)) u128 128),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp false [18,30,63] [] 0 0 (by decide)) u128 128),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(zp true [19,31] [32] 0 1 (by decide)),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1428,(zp true [19,28,31] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 11 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1076,(R (zp true [11,21,59] [] 0 0 (by decide)) u76 76),Z1076,Z1076⟩,⟨Z1608,(zp true [22,28,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u16 Z2455 16),(zp false [6,51,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u8 Z307 8),(zb 33 0 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1185,(zp true [14,19,22] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1784,(zp true [28,47,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2648,(zp false [17,24,54] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zb 59 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1325,(zp true [14,35,59] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u70 Z1979 70),(zp false [17,51] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2820 120),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z980,(zp true [26,38] [32] 0 1 (by decide)),Z980,Z980⟩,⟨(R Z1464 u76 76),(zp true [19,37,47] [] 0 0 (by decide)),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3063,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3063,Z3063⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 14 3 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1106,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),Z1106,Z1106⟩,⟨Z1625,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z350 u72 72),(zb 38 3 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1204 8),(zp true [14,21,35] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1850,(zp true [31,38,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2672 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z767,(zb 63 1 (by decide)),Z767,Z767⟩,⟨Z1388,(zp true [19,21,26] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2035,(zp false [27,51] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨(R u120 Z2882 120),(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z998,(zp true [31,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1509,(zp true [21,22,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3104 u128 128),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 20 2 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1149,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨(R u16 Z1642 16),(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u128 128),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u120 Z1245 120),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1876,(zp true [38,47,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1411,(zp true [19,22,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u8 Z2062 8),(zp false [3,6,39] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2942,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z1020,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1020,Z1020⟩,⟨Z1572,(zp true [21,31,35] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (zp false [30,51,63] [] 0 0 (by decide)) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 0 [62,47,31] (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1040,(R (zp true [11,19,59] [] 0 0 (by decide)) u76 76),Z1040,Z1040⟩,⟨Z1592,(zp true [21,47,59] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 26 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1172,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1172,Z1172⟩,⟨Z1754,(zp true [28,31,37] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.1.1.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 54 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1313,(zp true [14,28,47] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2801,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z936,(zp true [21,35] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1432,(zp true [19,31,37] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2176,(zp false [3,18,54] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.1.1,(zp false [24,30,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 7 3 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R Z1089 u81 81),(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1612,(zp true [22,31,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(zp false [9,17,27] [] 0 0 (by decide)),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z320,(zb 33 5 (by decide)),Z320,Z320⟩,⟨Z1189,(zp true [14,19,35] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2653 u56 56),(zp false [17,27,30] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 59 4 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1330,(zp true [14,37,59] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨(R u70 Z1988 70),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2828,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z985 u81 81),(zp true [28,41] [32] 0 1 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1468,(zp true [19,41,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,24,27] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3073,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 17 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1122,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),Z1122,Z1122⟩,⟨Z1629,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1629,Z1629⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,24,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z359 8),(zb 41 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1213 8),(zp true [14,21,47] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1858,(zp true [31,47,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2681,(zp false [17,39,51] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1392,(zp true [19,21,37] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2044,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2044,Z2044⟩,⟨(R u120 Z2889 120),(zp false [23,24,27] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z1002,(zp true [38,47] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨(R Z1515 u94 94),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z165,(zb 23 0 (by decide)),Z165,Z165⟩,⟨Z1153,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z1647,(zp true [26,28,62] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z459,(zb 47 4 (by decide)),Z459,Z459⟩,⟨Z1275,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1275,Z1275⟩,⟨Z1880,(zp false [3,17] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2757 u56 56),(zp false [18,24,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z883,(zp true [14,22] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1416,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1416,Z1416⟩,⟨Z2077,(zp false [3,17,18] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2968 u62 62),(R (zp false [23,33,63] [] 0 0 (by decide)) u128 128),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z1024,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1024,Z1024⟩,⟨Z1576,(zp true [21,31,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3211,(zp false [33,51,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zl 62 0 [63,58,54,46,30] (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1029,(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76),Z1029,Z1029⟩,⟨Z1581,(zp true [21,35,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨(R Z191 u76 76),(zb 24 1 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1158,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(zp true [26,35,59] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z484 u14 14),(zb 48 4 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1293,(zp true [14,26,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z1885,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1885,Z1885⟩,⟨(R u120 Z2763 120),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z906,(zp true [14,38] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1421,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1421,Z1421⟩,⟨(R u120 Z2087 120),(zp false [3,17,39] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u126 Z2983 126),(zp false [24,27,51] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1064,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z1064,Z1064⟩,⟨Z1601,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1601,Z1601⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 29 0 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1178,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z1771,(zp true [28,31,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u16 Z577 16),(m.conC 9 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1318,(zp true [14,31,41] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨(R Z1965 u6 6),(zp false [9,24] [46] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2811 u56 56),(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z960,(zp true [22,31] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1446,(zp true [19,31,62] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨Z2196,(zp false [3,20,30] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 11 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1095,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨Z1618,(zp true [22,37,47] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u128 128),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z343,(zb 37 0 (by decide)),Z343,Z343⟩,⟨Z1194,(zp true [14,19,59] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk107.1.2.1.1.1,(zp true [31,37,41] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2662,(R (zp false [17,27,63] [] 0 0 (by decide)) u128 128),Z2662,Z2662⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zb 62 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1365,(zp true [14,41,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2018,(zp false [23,24] [40] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2869 120),(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z991,(zp true [31,35] [32] 0 0 (by decide)),Z991,Z991⟩,⟨Z1490,(zp true [21,22,31] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.1.1.1,(zp false [3,27,30] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3093,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u70 Z1131 70),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1634,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1634,Z1634⟩,⟨Z2522,(R (zp false [9,27,63] [] 0 0 (by decide)) u128 128),Z2522,Z2522⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 42 0 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u120 Z1231 120),(zp true [14,22,28] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1866,(zp true [35,38,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1400,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1400,Z1400⟩,⟨Z2050,(zp false [30,54] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨bk49.2.2.2.1.1,(zp false [23,27,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z1007,(zp true [47,62] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1524,(zp true [21,26,47] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,30,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1033,(R (zp true [11,19,28] [] 0 0 (by decide)) u76 76),Z1033,Z1033⟩,⟨Z1585,(zp true [21,37,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 25 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1162,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1162,Z1162⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [26,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 51 4 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [14,26,47] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z1889,(zp false [3,51] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2772 120),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z922,(zp true [14,62] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1425,(zp true [19,26,47] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2996 u90 90),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 5 (by decide)),Z35,Z35⟩,⟨Z1070,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1070,Z1070⟩,⟨Z1605,(zp true [22,26,47] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z300,(m.conC 5 (by decide)),Z300,Z300⟩,⟨Z1182,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨Z1780,(zp true [28,38,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z618,(zb 57 4 (by decide)),Z618,Z618⟩,⟨Z1322,(zp true [14,35,37] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u70 Z1973 70),(zp false [17,27] [46] 0 1 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2817 120),(zp false [20,27,53] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z970,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),Z970,Z970⟩,⟨(R Z1461 u90 90),(zp true [19,35,59] [] 0 0 (by decide)),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R Z2203 u110 110),(zp false [3,20,53] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3047,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 11 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1100,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),Z1100,Z1100⟩,⟨Z1622,(zp true [22,47,59] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R u49 Z2505 49),(R (zp false [9,20,63] [] 0 0 (by decide)) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z347 u72 72),(zb 38 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1199,(zp true [14,21,26] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1841,(zp true [31,38,41] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u120 Z2667 120),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u16 Z732 16),(zb 62 3 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1383,(zp true [14,47,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2026,(zp false [23,51] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R u120 Z2876 120),(zp false [20,39,53] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z995,(zp true [31,41] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1505,(zp true [21,22,41] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk107.1.2.2.1.1,(zp false [3,27,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3100 u128 128),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 18 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u70 Z1140 70),(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u16 Z1639 16),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.1.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zb 42 4 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1238,(zp true [14,22,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z1873,(zp true [37,41,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1408,(zp true [19,22,35] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R u8 Z2056 8),(zp false [3,6,27] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z1017,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1017,Z1017⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [21,28,35] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,33,63] [] 0 0 (by decide)) u128 128),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [30,33,39] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zl 62 1 [60,58,54,46,30] (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,(R (zp true [11,19,38] [] 0 0 (by decide)) u76 76),Z1037,Z1037⟩,⟨Z1589,(zp true [21,41,47] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 26 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1166,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨Z1742,(zp true [26,47,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 53 2 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1310,(zp true [14,28,35] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [3,63] [46] 0 1 (by decide)) u128 128),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u126 Z2777 126),(zp false [18,51,54] [] 0 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z932 u81 81),(zp true [19,38] [32] 0 1 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1429,(zp true [19,28,47] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.1.1,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1077,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1077,Z1077⟩,⟨Z1609,(zp true [22,31,37] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2456,(zp false [9,17,20] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨(R u8 Z308 8),(zb 33 1 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1186,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1186,Z1186⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,59,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2650 u56 56),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 59 2 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1326,(zp true [14,35,62] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z1981,(zp false [17,53] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨(R u120 Z2821 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z982,(zp true [26,47] [32] 0 1 (by decide)),Z982,Z982⟩,⟨(R (R Z1465 u76 76) u90 90),(zp true [19,37,62] [] 0 0 (by decide)),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3065,(zp false [27,30,53] [] 0 0 (by decide)),Z3065,Z3065⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 14 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1108,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),Z1108,Z1108⟩,⟨Z1626,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1626,Z1626⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,24,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z351 u72 72),(zb 38 4 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u8 Z1207 8),(zp true [14,21,37] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1851,(zp true [31,41,47] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨(R u120 Z2673 120),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z772 u80 80),(zb 63 5 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1389,(zp true [19,21,28] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2038,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2038,Z2038⟩,⟨(R u120 Z2885 120),(zp false [20,53,54] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z999,(zp true [35,59] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1510,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1510,Z1510⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3105,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 20 3 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1150,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z1643,(zp true [26,28,31] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 47 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1248 u72 72),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1877,(zp true [41,47,59] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2734,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1413,(zp true [19,22,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u8 Z2064 8),(R (zp false [3,6,63] [] 0 0 (by decide)) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2946,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z1021,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1021,Z1021⟩,⟨Z1573,(zp true [21,31,37] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (zp false [30,54,63] [] 0 0 (by decide)) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 63 0 [59,47,31] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1041,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z1041,Z1041⟩,⟨Z1593,(zp true [21,47,62] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 27 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1173,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1173,Z1173⟩,⟨Z1755,(zp true [28,31,38] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z559 u76 76),(zb 54 1 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1314,(zp true [14,28,62] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z1939,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1939,Z1939⟩,⟨Z2807,(zp false [20,23,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z941,(zp true [21,38] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1433,(zp true [19,31,38] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨Z2177,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z2177,Z2177⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 7 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1090 u81 81),(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1613,(zp true [22,31,62] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z326,(zb 35 0 (by decide)),Z326,Z326⟩,⟨Z1190,(zp true [14,19,37] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2654 u56 56),(zp false [17,27,51] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zb 59 5 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1331,(zp true [14,37,62] [] 0 0 (by decide)),Z1331,Z1331⟩,⟨(R Z1990 u110 110),(zp false [20,23] [46] 0 1 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2831,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R Z986 u81 81),(zp true [28,47] [32] 0 1 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1471,(zp true [19,47,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u43 Z2225 43),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3075,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 17 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u70 Z1124 70),(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1630,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1630,Z1630⟩,⟨bk113.1.2.1.1.1,(zp false [9,24,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u8 Z360 8),(zb 41 2 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1215 8),(zp true [14,21,59] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1859,(zp true [31,47,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z776,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),Z776,Z776⟩,⟨Z1393,(zp true [19,21,41] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2046,(R (R (zp false [29,63] [40] 0 0 (by decide)) u94 94) u128 128),Z2046,Z2046⟩,⟨(R (R u120 Z2890 120) u128 128),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z1003,(zp true [38,59] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨(R Z1516 u94 94),(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩,⟨⟨⟨Z177,(zb 23 1 (by decide)),Z177,Z177⟩,⟨Z1154,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z1656,(zp true [26,31,37] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z469,(m.conC 10 (by decide)),Z469,Z469⟩,⟨Z1276,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨Z1881,(zp false [3,17] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z894,(zp true [14,28] [32] 0 1 (by decide)),Z894,Z894⟩,⟨Z1417,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1417,Z1417⟩,⟨(R u120 Z2078 120),(zp false [3,17,20] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R Z2971 u62 62),(zp false [23,51,53] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z1025,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1025,Z1025⟩,⟨Z1577,(zp true [21,31,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3220,(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zl 62 0 [60,58,54,46,30] (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1030,(R (zp true [11,19,22] [] 0 0 (by decide)) u76 76),Z1030,Z1030⟩,⟨Z1582,(zp true [21,35,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(zb 24 2 (by decide)),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1159,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨(R (R Z1676 u80 80) u128 128),(zp true [26,37,47] [] 0 0 (by decide)),(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z492 78),(zb 51 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [14,26,35] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1886,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1886,Z1886⟩,⟨(R u120 Z2764 120),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z907,(zp true [14,41] [32] 0 1 (by decide)),Z907,Z907⟩,⟨Z1422,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1422,Z1422⟩,⟨(R u120 Z2089 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u126 Z2984 126),(zp false [24,27,54] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1065,(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),Z1065,Z1065⟩,⟨Z1602,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1602,Z1602⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 29 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1179,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨Z1772,(zp true [28,35,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,23,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z579,(zb 56 1 (by decide)),Z579,Z579⟩,⟨Z1319,(zp true [14,31,47] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R Z1967 u6 6),(zp false [17,20] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2812 u56 56),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z962,(zp true [22,38] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1448,(zp true [19,35,37] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨Z2197,(zp false [3,20,33] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 11 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1096,(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),Z1096,Z1096⟩,⟨Z1619,(zp true [22,38,47] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z344,(zb 37 1 (by decide)),Z344,Z344⟩,⟨Z1196,(zp true [14,19,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1833,(zp true [31,37,47] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2664,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(m.conC 6 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1371,(zp true [14,41,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2020,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨(R u120 Z2870 120),(zp false [20,33,39] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z992,(zp true [31,35] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1492,(zp true [21,22,35] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3094,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 18 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u70 Z1133 70),(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1636,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1636,Z1636⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 42 1 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1232,(zp true [14,22,31] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z1867,(zp true [35,47,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [11,35] [16] 0 0 (by decide)) u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1403,(zp true [19,22,26] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2051,(R (zp false [51,63] [40] 1 0 (by decide)) u128 128),Z2051,Z2051⟩,⟨Z2916,(zp false [23,27,53] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨Z1008,(zp true [59,62] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1530,(zp true [21,26,59] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u94 94) u128 128),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1034,(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),Z1034,Z1034⟩,⟨Z1586,(zp true [21,38,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.1.2.2.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 25 4 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1163,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2575,(zp false [17,20,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 51 5 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1306 u81 81),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1890,(zp false [3,51] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2773 120),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z925,(zp true [19,21] [32] 0 1 (by decide)),Z925,Z925⟩,⟨Z1426,(zp true [19,26,59] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 9 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1071,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1071,Z1071⟩,⟨Z1606,(zp true [22,28,31] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,30,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨(R u8 Z304 8),(zb 31 0 (by decide)),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1183,(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨Z1781,(zp true [28,41,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2626,(zp false [17,24,39] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(m.conC 2 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1323,(zp true [14,35,41] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z1975,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1975,Z1975⟩,⟨(R u120 Z2818 120),(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z971,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z971,Z971⟩,⟨(R (R Z1462 u76 76) u90 90),(zp true [19,35,62] [] 0 0 (by decide)),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R Z2204 u110 110),(zp false [3,20,54] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3052,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z88,(zb 14 0 (by decide)),Z88,Z88⟩,⟨Z1102,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u76 76) u90 90),Z1102,Z1102⟩,⟨Z1623,(zp true [22,47,62] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.1.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 38 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1201,(zp true [14,21,28] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1847,(zp true [31,38,47] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2670,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z750,(zb 62 4 (by decide)),Z750,Z750⟩,⟨Z1385,(zp true [14,59,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2029,(zp false [23,53] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨(R u120 Z2878 120),(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z996,(zp true [31,47] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1506,(zp true [21,22,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3101 u128 128),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 20 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1143 u94 94),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1640,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),Z1640,Z1640⟩,⟨bk49.1.2.2.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z406,(zb 44 0 (by decide)),Z406,Z406⟩,⟨(R u120 Z1240 120),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1874,(zp true [37,47,59] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1409,(zp true [19,22,37] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨(R u8 Z2058 8),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z1018,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),Z1018,Z1018⟩,⟨(R (R Z1544 u14 14) u62 62),(zp true [21,28,47] [] 0 0 (by decide)),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u126 Z3189 126),(zp false [30,33,51] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 63 0 [62,59,47] (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1038,(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),Z1038,Z1038⟩,⟨Z1590,(zp true [21,41,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk109.2.1.2.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 26 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1167,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨Z1748,(zp true [26,47,62] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 53 4 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1311,(zp true [14,28,37] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk109.1.1.2.1.1,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u126 Z2778 126),(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(zp true [19,47] [32] 0 1 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1430,(zp true [19,28,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨Z2155,(zp false [3,18,51] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.1.2.2.2,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 3 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1082,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u90 90),Z1082,Z1082⟩,⟨Z1610,(zp true [22,31,38] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [9,17,23] [] 0 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R u8 Z309 8),(zb 33 2 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1187,(zp true [14,19,28] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨bk43.1.1.2.2.2.2,(zp true [31,35,37] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R Z2651 u56 56),(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(m.conC 8 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1327,(zp true [14,37,41] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u70 Z1982 70),(R (zp false [17,63] [40] 1 0 (by decide)) u128 128),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2822 120),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z983 u81 81),(zp true [28,31] [32] 0 1 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1466,(zp true [19,38,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3067,(R (zp false [27,33,63] [] 0 0 (by decide)) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 17 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1110,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),Z1110,Z1110⟩,⟨Z1627,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1627,Z1627⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z352,(zb 38 5 (by decide)),Z352,Z352⟩,⟨(R u8 Z1209 8),(zp true [14,21,38] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1853,(zp true [31,41,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2674,(R (zp false [17,30,63] [] 0 0 (by decide)) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1390,(zp true [19,21,31] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2041,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2041,Z2041⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z1000,(zp true [37,47] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨(R Z1513 u94 94),(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 20 5 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1151,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨(R u16 Z1644 16),(zp true [26,28,41] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 47 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1255,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1255,Z1255⟩,⟨Z1878,(zp true [41,47,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R (R Z2755 u56 56) u62 62),(zp false [18,23,51] [] 0 0 (by decide)),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,19] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1414,(zp true [19,22,62] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R u8 Z2067 8),(zp false [3,9,27] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2960,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z1022,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1022,Z1022⟩,⟨Z1574,(zp true [21,31,38] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(zp false [33,39,53] [] 0 0 (by decide)),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zl 63 0 [61,59,55,47,31] (by decide)) u56 56) u62 62),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1042,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1594,(zp true [21,59,62] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk45.2.1.2.2.1,(zp false [6,27,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 27 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1175,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨Z1756,(zp true [28,31,41] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z567,(zb 54 2 (by decide)),Z567,Z567⟩,⟨Z1315,(zp true [14,31,35] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z1943,(zp false [6,30] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R Z2808 u56 56),(zp false [20,23,51] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z957,(zp true [21,47] [16] 0 0 (by decide)),Z957,Z957⟩,⟨Z1434,(zp true [19,31,41] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨Z2178,(zp false [3,20,23] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.1.2.2,(zp false [24,51,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 9 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1091 u81 81),(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1615,(zp true [22,35,38] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R (R Z2486 u80 80) u128 128),(zp false [9,17,30] [] 0 0 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z340,(zb 35 1 (by decide)),Z340,Z340⟩,⟨Z1191,(zp true [14,19,38] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨bk107.1.1.2.2.1.1,(zp true [31,35,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2659 120),(zp false [17,27,53] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(m.conC 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1360,(zp true [14,38,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z1996,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1996,Z1996⟩,⟨Z2832,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2832,Z2832⟩⟩,⟨⟨(R Z988 u81 81),(zp true [28,59] [32] 0 1 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1477,(zp true [19,47,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3076,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1125,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1125,Z1125⟩,⟨(R u16 Z1631 16),(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u128 128),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 41 3 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1218 8),(zp true [14,21,62] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1862,(zp true [35,37,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1394,(zp true [19,21,47] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2047,(R (R (zp false [29,63] [40] 1 0 (by decide)) u94 94) u128 128),Z2047,Z2047⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [23,24,39] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z1004,(zp true [38,62] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨(R Z1517 u94 94),(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(zb 23 2 (by decide)),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1155,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [26,31,47] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z475,(zb 48 0 (by decide)),Z475,Z475⟩,⟨Z1278,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1278,Z1278⟩,⟨Z1882,(zp false [3,23] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2759 u62 62),(zp false [18,27,51] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z898,(zp true [14,31] [32] 0 1 (by decide)),Z898,Z898⟩,⟨Z1418,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1418,Z1418⟩,⟨(R u120 Z2081 120),(zp false [3,17,23] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2972 u62 62),(zp false [23,53,57] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z1026,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1026,Z1026⟩,⟨Z1578,(zp true [21,35,37] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.2.1.1.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩,⟨Z3232,(zp false [39,51,53] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zu 62 1 [60,54,30] (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1031,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u90 90),Z1031,Z1031⟩,⟨Z1583,(zp true [21,37,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u45 Z2312 45),(zp false [6,18,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(zb 24 3 (by decide)),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1160,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(zp true [26,37,59] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z503 78),(zb 51 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1302 u81 81) u90 90),(zp true [14,26,37] [] 0 0 (by decide)),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z1887,(zp false [3,39] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u126 Z2769 126),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z908,(zp true [14,47] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1423,(zp true [19,26,28] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u120 Z2092 120),(zp false [3,17,53] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2986,(zp false [24,27,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 0 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1067,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1067,Z1067⟩,⟨Z1603,(zp true [22,26,28] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 29 2 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1180,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨Z1778,(zp true [28,37,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,24,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u16 Z582 16),(zb 57 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1320,(zp true [14,31,59] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨(R Z1969 u6 6),(zp false [17,23] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2815 120),(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z967,(zp true [22,47] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1457,(zp true [19,35,38] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨Z2201,(zp false [3,20,39] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 11 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1097,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1097,Z1097⟩,⟨Z1620,(zp true [22,38,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z345,(zb 37 2 (by decide)),Z345,Z345⟩,⟨Z1197,(zp true [14,21,22] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1837,(zp true [31,37,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2665 120),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(zb 62 1 (by decide)),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1374,(zp true [14,41,62] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨Z2021,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2021,Z2021⟩,⟨(R u120 Z2872 120),(zp false [20,33,51] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z993,(zp true [31,37] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1503,(zp true [21,22,37] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3098,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 18 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1134,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1134,Z1134⟩,⟨(R u16 Z1637 16),(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.1.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u8 Z372 8),(zb 42 2 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u120 Z1234 120),(zp true [14,22,35] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1869,(zp true [35,47,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [11,35] [32] 0 0 (by decide)) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1404,(zp true [19,22,28] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u8 Z2053 8),(R (zp false [51,63] [46] 0 1 (by decide)) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [23,27,63] [] 0 0 (by decide)) u128 128),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z1009,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z1009,Z1009⟩,⟨(R Z1540 u14 14),(zp true [21,26,62] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1035,(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76),Z1035,Z1035⟩,⟨Z1587,(zp true [21,38,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 25 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1164,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,41,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 53 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1308,(zp true [14,26,62] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk45.1.1.2.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1427,(zp true [19,26,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,18,27] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 10 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1072,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z1072,Z1072⟩,⟨Z1607,(zp true [22,28,47] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨Z2435,(R (zp false [6,39,63] [] 0 0 (by decide)) u128 128),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z305 8),(m.conC 11 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1184,(zp true [14,19,21] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1782,(zp true [28,47,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2628,(zp false [17,24,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zb 59 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1324,(zp true [14,35,47] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u70 Z1976 70),(zp false [17,51] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2819 120),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z972,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z972,Z972⟩,⟨(R (R Z1463 u76 76) u90 90),(zp true [19,37,38] [] 0 0 (by decide)),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R Z2206 u110 110),(zp false [3,23,27] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3057,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3057,Z3057⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 14 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1104,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1104,Z1104⟩,⟨Z1624,(zp true [22,59,62] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,23,27] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 38 2 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1203,(zp true [14,21,31] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1849,(zp true [31,38,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2671 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z764,(zb 62 5 (by decide)),Z764,Z764⟩,⟨Z1387,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1387,Z1387⟩,⟨Z2032,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R u120 Z2879 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z997,(zp true [31,59] [32] 0 1 (by decide)),Z997,Z997⟩,⟨Z1507,(zp true [21,22,59] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3103 u128 128),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z141,(zb 20 1 (by decide)),Z141,Z141⟩,⟨Z1148,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨(R u16 Z1641 16),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 44 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u120 Z1242 120),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1875,(zp true [38,47,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,23,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1410,(zp true [19,22,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2060,(zp false [3,6,30] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z1019,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1019,Z1019⟩,⟨(R (R Z1545 u14 14) u62 62),(zp true [21,28,59] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(zp false [30,39,51] [] 0 0 (by decide)),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 63 0 [62,59,31] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1039,(R (zp true [11,19,47] [] 0 0 (by decide)) u76 76),Z1039,Z1039⟩,⟨Z1591,(zp true [21,41,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [6,23,63] [] 0 0 (by decide)) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 26 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1168,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1168,Z1168⟩,⟨Z1749,(zp true [28,31,35] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 53 5 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1312,(zp true [14,28,41] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2787,(zp false [20,23,27] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(zp true [21,31] [32] 0 1 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1431,(zp true [19,31,35] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨Z2175,(zp false [3,18,53] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk43.2.2.2.2.2.1,(zp false [24,30,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 6 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1083,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1083,Z1083⟩,⟨Z1611,(zp true [22,31,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [9,17,24] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u8 Z310 8),(zb 33 4 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1188,(zp true [14,19,31] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk43.1.1.2.2.2.1,(zp true [31,35,38] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2652,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zb 59 3 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1328,(zp true [14,37,47] [] 0 0 (by decide)),Z1328,Z1328⟩,⟨(R u70 Z1985 70),(R (zp false [17,63] [46] 0 1 (by decide)) u128 128),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2823 120),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z984 u81 81),(zp true [28,38] [32] 0 1 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1467,(zp true [19,38,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u128 128),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3070,(R (zp false [27,51,63] [] 0 0 (by decide)) u128 128),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1113,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u90 90),Z1113,Z1113⟩,⟨(R u16 Z1628 16),(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 41 0 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1212,(zp true [14,21,41] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1856,(zp true [31,41,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2678,(zp false [17,33,39] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1391,(zp true [19,21,35] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2043,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [20,54,63] [] 0 0 (by decide)) u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z1001,(zp true [38,41] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨(R Z1514 u94 94),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,⟨bk45.2.2.2.2.2.1,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z161,(zb 22 3 (by decide)),Z161,Z161⟩,⟨Z1152,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨(R u16 Z1645 16),(zp true [26,28,47] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,18,27] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 47 2 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1261,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1261,Z1261⟩,⟨Z1879,(zp true [41,59,62] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [18,24,27] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,21] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1415,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1415,Z1415⟩,⟨Z2076,(zp false [3,9,39] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2962,(R (zp false [23,30,63] [] 0 0 (by decide)) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z1023,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1023,Z1023⟩,⟨Z1575,(zp true [21,31,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2294 u76 76),(zp false [3,51,53] [] 0 0 (by decide)),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 0 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1044,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u76 76) u90 90),Z1044,Z1044⟩,⟨Z1599,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1599,Z1599⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 27 3 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1176,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨Z1768,(zp true [28,31,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z570 16),(m.conC 3 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1316,(zp true [14,31,37] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z1955,(zp false [6,53] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R Z2809 u56 56),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z958,(zp true [21,47] [32] 0 0 (by decide)),Z958,Z958⟩,⟨Z1435,(zp true [19,31,47] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨Z2179,(zp false [3,20,27] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [24,51,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 9 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1093 u81 81),(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1616,(zp true [22,35,47] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z341,(zb 35 2 (by decide)),Z341,Z341⟩,⟨Z1192,(zp true [14,19,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,35,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2660 120),(zp false [17,27,54] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(m.conC 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1361,(zp true [14,38,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2006,(zp false [20,30] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2839,(zp false [20,30,33] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z989,(zp true [28,62] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1487,(zp true [19,59,62] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3077,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 17 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u70 Z1127 70),(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1632,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1632,Z1632⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 41 4 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1223 u56 56),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1863,(zp true [35,37,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,31] [16] 0 0 (by decide)) u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1395,(zp true [19,21,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨Z2048,(R (R (zp false [29,63] [46] 0 0 (by decide)) u94 94) u128 128),Z2048,Z2048⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [23,24,57] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z1005,(zp true [41,47] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1520,(zp true [21,26,35] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk43.2.1.2.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 23 5 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1156,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1156,Z1156⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [26,31,59] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z479,(zb 48 1 (by decide)),Z479,Z479⟩,⟨Z1279,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1279,Z1279⟩,⟨Z1883,(zp false [3,23] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [18,27,53] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z904,(zp true [14,35] [32] 0 1 (by decide)),Z904,Z904⟩,⟨Z1419,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1419,Z1419⟩,⟨(R u120 Z2083 120),(zp false [3,17,27] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u126 Z2973 126),(R (zp false [23,53,63] [] 0 0 (by decide)) u128 128),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z1027,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z1027,Z1027⟩,⟨Z1579,(zp true [21,35,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.1.2.2.1.1,(zp false [6,17,23] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3234,(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),Z3234,Z3234⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s29879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 79173158928400) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 8855365009061525962828) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 9445588753031174275132) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454789) (lf 3408207) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971407) (lf 819738699360550936) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480331) (lf 1153037515835310142) (lf 15906480331) (lf 15906480331)) (lf 1080994218402152652)) (node (node (lf 139279) (lf 819744752043212816) (lf 139279) (lf 139279)) (node (lf 103915996995733) (lf 116553870213148) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704738771093) (lf 9445579720543152078862) (lf 134704738771093) (lf 134704738771093)) (lf 1153054011731837160)) (node (node (lf 10671579275) (lf 95668450885678) (lf 10671579275) (lf 10671579275)) (node (lf 16845791403) (lf 9371846801737359360040) (lf 16845791403) (lf 16845791403)) (node (lf 2056347) (lf 9445804912619148918820) (lf 2056347) (lf 2056347)) (lf 141303956283625))) (node (node (node (lf 1335435) (lf 3260687) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 9150368766067990708240) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 950352989795991572) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 9003074060844199149628) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1269899) (lf 3408225) (lf 1269899) (lf 1269899)) (node (lf 7583686697) (lf 900806791724777500) (lf 7583686697) (lf 7583686697)) (node (lf 131405666967695) (lf 7674584199774221926408) (lf 131405666967695) (lf 131405666967695)) (lf 110621361578709332299202606)) (node (node (lf 1220629) (lf 107212585271320) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 1080977167783411740) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777875) (lf 8560136008302017871892) (lf 1777875) (lf 1777875)) (lf 68727597867109)) (node (node (lf 253981) (lf 109964249595968) (lf 253981) (lf 253981)) (node (lf 1564735) (lf 1144009971319963694) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 9445579733737291612198) (lf 1826975) (lf 1826975)) (lf 70926889558125))) (node (node (node (lf 1351813) (lf 3309863) (lf 1351813) (lf 1351813)) (node (lf 10994736874783047434250) (lf 9372026932528314974224) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035271) (lf 1004406082137194534) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 9445795942803289505896) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 17043571204103) (lf 3244399) (lf 17043571204103) (lf 17043571204103)) (node (lf 11289920812058490978322) (lf 1116985074618007580) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5436448841) (lf 936823494652919816) (lf 5436448841) (lf 5436448841)) (lf 9372026984762366017710)) (node (node (lf 954846693886673028) (lf 109964249595932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 756691607138664478) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385289) (lf 801730897383931940) (lf 5973385289) (lf 5973385289)) (lf 1117027414004498612)) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 918844280247222336) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 9445615764733333897258) (lf 1892515) (lf 1892515)) (lf 141304358953151))) (node (node (node (lf 13356032135) (lf 3162431) (lf 13356032135) (lf 13356032135)) (node (lf 7449468971) (lf 711652308303462424) (lf 7449468971) (lf 7449468971)) (node (lf 5302231115) (lf 129757338239032) (lf 5302231115) (lf 5302231115)) (lf 16040943787)) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661834773) (lf 918833285130780700) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178546321) (lf 8781587002582412951560) (lf 132505178546321) (lf 132505178546321)) (lf 7584194641)) (node (node (lf 12282159239) (lf 810737553727979550) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 8855220874082240544808) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007699) (lf 8781496945983028166692) (lf 1007699) (lf 1007699)) (lf 17114783927)) (node (node (lf 88858040197222780681601030) (lf 1144050657881211000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 532541) (lf 1144027563506122816) (lf 532541) (lf 532541)) (node (lf 7852564549) (lf 9445831941913494585394) (lf 7852564549) (lf 7852564549)) (lf 8658083953)))) (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 6420223621556246741008) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 9372063014101892137072) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 8781532987974186729532) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001391241) (lf 3375445) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458745999) (lf 927825091357048856) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906513101) (lf 1153051261139943532) (lf 15906513101) (lf 15906513101)) (lf 1957999)) (node (node (lf 663569) (lf 1116999919636250640) (lf 663569) (lf 663569)) (node (lf 134702322573461) (lf 139646432968732) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 6936714443421567451156) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011597586640)) (node (node (lf 4093878293) (lf 1080971124630487086) (lf 4093878293) (lf 4093878293)) (node (lf 1126004373065121946) (lf 1080956277868068904) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1024093) (lf 846767993437749286) (lf 1024093) (lf 1024093)) (lf 9445854497302812360920))) (node (node (node (lf 1089541) (lf 3293461) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 819734301314039824) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1004396186398179364) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 8707800055974254477374) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 532521) (lf 1080950779503951900) (lf 532521) (lf 532521)) (node (lf 8781650092566125297806) (lf 6936723444023752441864) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 92369915805724) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 1080980466318344220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 8707800032884510294036) (lf 1777815) (lf 1777815)) (lf 68727329169461)) (node (node (lf 1946361873) (lf 113262784528448) (lf 1946361873) (lf 1946361873)) (node (lf 69823350956079) (lf 819754092523339828) (lf 69823350956079) (lf 69823350956079)) (node (lf 843877) (lf 9445804913718660546598) (lf 843877) (lf 843877)) (lf 114852675792889672658419804))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (node (lf 352293) (lf 783709901133414424) (lf 352293) (lf 352293)) (node (lf 114912455598217) (lf 950362886877184042) (lf 114912455598217) (lf 114912455598217)) (lf 9150634525732254580904)) (node (node (lf 81605370723237347941498886) (lf 3482023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 819750793317302300) (lf 12148170899) (lf 12148170899)) (node (lf 5436416017) (lf 7231970428395444469768) (lf 5436416017) (lf 5436416017)) (lf 9372022478413690945710)) (node (node (lf 954862087250813060) (lf 113262784528412) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524816023607) (lf 819741997895434270) (lf 66524816023607) (lf 66524816023607)) (node (lf 729113) (lf 9445534696641506197540) (lf 729113) (lf 729113)) (lf 1117027413064843444)) (node (node (lf 1466531) (lf 927853686511222860) (lf 1466531) (lf 1466531)) (node (lf 140200551833759) (lf 1117002666804314176) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 8707908131370195288106) (lf 1990851) (lf 1990851)) (lf 9445881521099733975230))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243471) (lf 6641584554839210524696) (lf 4228243471) (lf 4228243471)) (node (lf 13758980235) (lf 950373883201585212) (lf 13758980235) (lf 13758980235)) (lf 1941613)) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 33538930286629) (lf 1144013269854748700) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360086160) (lf 6936642382528994508814) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 111225898279995991999184976)) (node (node (lf 31337759285257) (lf 107212987432990) (lf 31337759285257) (lf 31337759285257)) (node (lf 94300641405253634983526424) (lf 810740296198815784) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810643) (lf 9445588739837034741796) (lf 1810643) (lf 1810643)) (lf 70926621122665)) (node (node (lf 100617059377319) (lf 6198790635077291409424) (lf 100617059377319) (lf 100617059377319)) (node (lf 1056833) (lf 1144030862041055296) (lf 1056833) (lf 1056833)) (node (lf 16443580645) (lf 1044938474622779448) (lf 16443580645) (lf 16443580645)) (lf 70926889590849)))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 7600815242275805528080) (lf 2751782921) (lf 2751782921)) (node (lf 8412634141899923931268) (lf 950352988990685192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 8707800054874742849596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6198790635083801870468) (lf 3490133) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176664260750) (lf 83571205734424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 7674485120582419595272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826572574767)) (node (node (lf 14026940553) (lf 878294296514854936) (lf 14026940553) (lf 14026940553)) (node (lf 134702322458773) (lf 1080973869248479260) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 9445480644649884631060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846332147)) (node (node (lf 4228112399) (lf 100066497396790) (lf 4228112399) (lf 4228112399)) (node (lf 4362575925) (lf 810743594733699118) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1153012772662345766) (lf 6241820701) (lf 6241820701)) (lf 1153058410315186392))) (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 927820693310537744) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 1004417077119418404) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803301) (lf 8707908152260916215888) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9664807044) (lf 3178857) (lf 9664807044) (lf 9664807044)) (node (lf 925761) (lf 783718697226534940) (lf 925761) (lf 925761)) (node (lf 44535523156041) (lf 6936741458422261956616) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735727)) (node (node (lf 99516071190675) (lf 98966985670684) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 1117024657037197340) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827015) (lf 8560036937906308562980) (lf 1827015) (lf 1827015)) (lf 136905641320661)) (node (node (lf 532509) (lf 131948912074816) (lf 532509) (lf 532509)) (node (lf 69823216672799) (lf 1144013269854847028) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 7674692304856976687146) (lf 1892581) (lf 1892581)) (lf 114852675792886373586534460))) (node (node (node (lf 9597689991) (lf 3195187) (lf 9597689991) (lf 9597689991)) (node (lf 7315365931) (lf 900803493189877784) (lf 7315365931) (lf 7315365931)) (node (lf 128107668906121) (lf 950373881993625642) (lf 128107668906121) (lf 128107668906121)) (lf 7449976939)) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 927837185984806940) (lf 16308953267) (lf 16308953267)) (node (lf 132505178595533) (lf 8781496930589865377800) (lf 132505178595533) (lf 132505178595533)) (lf 7584211053)) (node (node (lf 10268893331) (lf 131954482479132) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542185) (lf 954849988058808350) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711885013) (lf 1071946878650089508) (lf 16711885013) (lf 16711885013)) (lf 8523800631)) (node (node (lf 125906229469349) (lf 116561319788628) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592317) (lf 954875276826345536) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 1062947375842525234) (lf 1876069) (lf 1876069)) (lf 2105473))) (node (node (node (lf 79791760605869320014209028) (lf 3342661) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026049810471) (lf 9150341748868272947224) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1062965523153518652) (lf 59928820162629) (lf 59928820162629)) (lf 7584194637)) (node (node (lf 7600770206283894702214) (lf 3441023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864357) (lf 927841584031383580) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 8707610878401625505806) (lf 1728707) (lf 1728707)) (lf 141303419363561)) (node (node (lf 972861642219094152) (lf 107212987924510) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685041835) (lf 900812289283194920) (lf 12685041835) (lf 12685041835)) (node (lf 1827019) (lf 9445615761434799013924) (lf 1827019) (lf 1827019)) (lf 113643749955258445950943320)) (node (node (lf 127005875314855) (lf 783705503086903312) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 136347764326464) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1153024867290284088) (lf 15906676933) (lf 15906676933)) (lf 8658034801)))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 6715398548333900709904) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 950373879711924232) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 8781695117560772362300) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 385041) (lf 783713199668314140) (lf 385041) (lf 385041)) (node (lf 12322785372643846045710) (lf 6272631650169745866760) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 69826438094895)) (node (node (lf 10403094675) (lf 107212584779800) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 927853678659469340) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 6936777493816350752788) (lf 974937) (lf 974937)) (lf 2007157)) (node (node (lf 999903581552459918) (lf 954870335600754742) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 954858784151830574) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 8560136018197622521894) (lf 14832804045) (lf 14832804045)) (lf 17114816747))) (node (node (node (lf 10000343173) (lf 3162407) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580068) (lf 79173159223312) (lf 127554691580068) (lf 127554691580068)) (node (lf 57729796874249) (lf 1153037514090479652) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 9003074071839315427408) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13691338884) (lf 3309929) (lf 13691338884) (lf 13691338884)) (node (lf 11216124835161132302352) (lf 918826688060915740) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 5436465225) (lf 8707628889501600137224) (lf 5436465225) (lf 5436465225)) (lf 140203773452495)) (node (node (lf 117108257235077) (lf 10939269148) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 1144050653250650140) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1630359) (lf 7674611236765148987428) (lf 1630359) (lf 1630359)) (lf 136905641205941)) (node (node (lf 10625612833327407104016) (lf 10939760704) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 11732696719620923834398) (lf 954863182198341686) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1876131) (lf 9002857878166480322602) (lf 1876131) (lf 1876131)) (lf 14093889002893577470014))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1080947480969052184) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 1098994318964588586) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091)) (node (node (lf 113809185431687) (lf 3449251) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579237) (lf 95665833492508) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595473) (lf 7674728314962298044424) (lf 132505178595473) (lf 132505178595473)) (lf 7584211025)) (node (node (lf 10671546515) (lf 13087244316) (lf 10671546515) (lf 10671546515)) (node (lf 66524279119913) (lf 1144001175226941470) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711884953) (lf 7231970443788607258660) (lf 16711884953) (lf 16711884953)) (lf 16712130743)) (node (node (lf 8412526037914533249156) (lf 131952335093872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532543) (lf 954876376337989696) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 8707709977384637136946) (lf 7047258149) (lf 7047258149)) (lf 70927023841345))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (node (lf 96218744414351) (lf 810731500105793560) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285802504260) (lf 1153024867290472508) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507057873101)) (node (node (lf 7600842271574514024582) (lf 89619861569552) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64325524299797) (lf 1144014369366392860) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 7674692289463813898254) (lf 64327135043605) (lf 64327135043605)) (lf 132507057856721)) (node (node (lf 118757524668552) (lf 900812295390167080) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819259547) (lf 1116985074618204200) (lf 12819259547) (lf 12819259547)) (node (lf 2056403) (lf 8707908128071660404772) (lf 2056403) (lf 2056403)) (lf 113643749955257345633878072)) (node (node (lf 127005338427527) (lf 900799095143366672) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 8855355999663247949896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 7674701321951836094524) (lf 15369543845) (lf 15369543845)) (lf 17249059064))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 1143993478645252112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 1144026463994871884) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 7674728343549600366652) (lf 16577798375) (lf 16577798375))) (node (node (lf 110510650499205) (lf 3440975) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105872015) (lf 9150404799263056248856) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 1153044112905076798) (lf 130306155323589) (lf 130306155323589)) (lf 131957302051020)) (node (node (lf 5435957263) (lf 89619861864464) (lf 5435957263) (lf 5435957263)) (node (lf 134702859460787) (lf 131948912050204) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206597) (lf 8781713106670514438158) (lf 134705007206597) (lf 134705007206597)) (lf 1085498367919587536)) (node (node (lf 1302683) (lf 107214061174830) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 8855355982071061905448) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9224371956932425629850) (lf 9445831934216913190948) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956283609))) (node (node (node (lf 1597579) (lf 3293455) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 783705508321542160) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 950362885400789012) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487591464) (lf 9445795918614033694780) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1400971) (lf 3440993) (lf 1400971) (lf 1400971)) (node (lf 4362461201) (lf 918821190502694940) (lf 4362461201) (lf 4362461201)) (node (lf 131405532684431) (lf 8560027915313891016712) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735787)) (node (node (lf 29139004497941) (lf 1144021517937393688) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170178103) (lf 1117005965339246620) (lf 65425170178103) (lf 65425170178103)) (node (lf 1827033) (lf 8707709960891962720276) (lf 1827033) (lf 1827033)) (lf 68727597867093)) (node (node (lf 253977) (lf 112161125400640) (lf 253977) (lf 253977)) (node (lf 35738356211759) (lf 1080959576402952238) (lf 35738356211759) (lf 35738356211759)) (node (lf 729169) (lf 9445588740936546369574) (lf 729169) (lf 729169)) (lf 70926889558077))) (node (node (node (lf 1613957) (lf 3326247) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 1116971880747565072) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 950357389318963242) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 9445831971600308535400) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43433863553039) (lf 3285391) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282405043) (lf 92367298560028) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 1044909887320424456) (lf 7583965261) (lf 7583965261)) (lf 8855513644349823500462)) (node (node (lf 954862087250813074) (lf 112161125400604) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279136309) (lf 783713200876404766) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901717) (lf 6936777502612443775012) (lf 8120901717) (lf 8120901717)) (lf 1117027414004367540)) (node (node (lf 1351843) (lf 927851487487967304) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 927851479636181056) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 8560226092389193351210) (lf 1990891) (lf 1990891)) (lf 141304358887615))) (node (node (node (lf 7305658333200028598407) (lf 3211583) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228243495) (lf 7379409281792660979736) (lf 4228243495) (lf 4228243495)) (node (lf 7181295691) (lf 140752454680632) (lf 7181295691) (lf 7181295691)) (lf 16846250155)) (node (node (lf 113810124955787) (lf 3391869) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299827) (lf 927840484519739420) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080978823360118984) (lf 9002947931467330224136) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8657969257)) (node (node (lf 1253401) (lf 86865713848350) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 9150368779262130241576) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007691) (lf 9002857874867945439268) (lf 1007691) (lf 1007691)) (lf 16577781943)) (node (node (lf 88859811120685952419553314) (lf 139651063988348) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8657575997) (lf 1080980466318344256) (lf 8657575997) (lf 8657575997)) (node (lf 7852564517) (lf 855787287454646328) (lf 7852564517) (lf 7852564517)) (lf 8658083905)))) (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 6715371526736136437776) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840311429) (lf 1144046255204171888) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 9002893916859104002108) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 3391829) (lf 110511187435657) (lf 110511187435657)) (node (lf 855780147877691534) (lf 954846689523925016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832738501) (lf 1153051261945249900) (lf 14832738501) (lf 14832738501)) (lf 69826572574827)) (node (node (lf 9731956873) (lf 107212048400400) (lf 9731956873) (lf 9731956873)) (node (lf 103915996881045) (lf 918844280247222300) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 9002749779680795328532) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1990771)) (node (node (lf 1302559) (lf 95668451377198) (lf 1302559) (lf 1302559)) (node (lf 1126003272882405530) (lf 1116985074887098408) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 761885) (lf 1044926379994841126) (lf 761885) (lf 761885)) (lf 1153058410315284712))) (node (node (node (lf 1409359877) (lf 3326229) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 9150404794865009737744) (lf 7046766601) (lf 7046766601)) (node (lf 44535120453701) (lf 122606552809508) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404841) (lf 8707800059272789360708) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3228003) (lf 13624500363) (lf 13624500363)) (node (lf 335889) (lf 1116979577059786780) (lf 335889) (lf 335889)) (node (lf 8781650092566125265038) (lf 7674593206973476683784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192058063)) (node (node (lf 83417800140907063963435012) (lf 107213658325020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841255) (lf 1117009263874179100) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 6272640672762163413028) (lf 1728711) (lf 1728711)) (lf 112434676557187077582389300)) (node (node (lf 4362313753) (lf 116561319460928) (lf 4362313753) (lf 4362313753)) (node (lf 69823350956063) (lf 9150404814656219037748) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 846770192461004842) (lf 876647) (lf 876647)) (lf 114852675792889672658419772))) (node (node (node (lf 1006706695) (lf 3244337) (lf 1006706695) (lf 1006706695)) (node (lf 499755) (lf 810731499300290584) (lf 499755) (lf 499755)) (node (lf 128106595131529) (lf 1004406082405629994) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579047833768)) (node (node (lf 81605370723245044590043146) (lf 3178869) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 16308936883) (lf 95661806960668) (lf 16308936883) (lf 16308936883)) (node (lf 7583965201) (lf 7674692286165279014920) (lf 7583965201) (lf 7583965201)) (lf 1974385)) (node (node (lf 1237015) (lf 116559171977244) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 900806791725056030) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901705) (lf 846766893926121508) (lf 8120901705) (lf 8120901705)) (lf 2023543)) (node (node (lf 1351717) (lf 1080976073842098252) (lf 1351717) (lf 1351717)) (node (lf 140200551768223) (lf 109959484866624) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990819) (lf 9003074050948594499626) (lf 1990819) (lf 1990819)) (lf 9445881521099197104318))) (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 6715371531134182948888) (lf 7449600047) (lf 7449600047)) (node (lf 15772278987) (lf 1004417078730031164) (lf 15772278987) (lf 15772278987)) (lf 68726792478797)) (node (node (lf 113811198697607) (lf 3359103) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538930286613) (lf 100059853537308) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823225868432) (lf 6936714440123032567822) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 132507192107241)) (node (node (lf 3825410057) (lf 918841536971112478) (lf 3825410057) (lf 3825410057)) (node (lf 94300641436780481642561560) (lf 9150395800859894513704) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1810635) (lf 7674728330355460833316) (lf 1810635) (lf 1810635)) (lf 70926621122617)) (node (node (lf 96218610196615) (lf 684626312492679184) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 1117024657037197376) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1062952873400696888) (lf 15638241477) (lf 15638241477)) (lf 8658067569)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 8855193839290336739344) (lf 7046766631) (lf 7046766631)) (node (lf 8412670170696942895236) (lf 122604673761288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 8781587031169715273788) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176664227982) (lf 1143997876692058136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695823) (lf 6936642379230459625480) (lf 1695823) (lf 1695823)) (lf 62129856700463)) (node (node (lf 114358941237384) (lf 878297595049787416) (lf 114358941237384) (lf 114358941237384)) (node (lf 846776247694688404) (lf 1117002666804314140) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9003002017000365523092) (lf 6936741465019331723284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662515)) (node (node (lf 105014032031887) (lf 107214598045750) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 819750793988456494) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369933) (lf 7010609516003201613862) (lf 8389369933) (lf 8389369933)) (lf 1153058410180968664))) (node (node (node (lf 4630683653) (lf 3260709) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 954842291477413904) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1044957720103157796) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 8781695128555888640080) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112159850840196) (lf 3211625) (lf 112159850840196) (lf 112159850840196)) (node (lf 925713) (lf 810740295393411100) (lf 925713) (lf 925713)) (node (lf 5436465229) (lf 7231889363602151653384) (lf 5436465229) (lf 5436465229)) (lf 132507191861423)) (node (node (lf 117108257235091) (lf 100066497314844) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 131949717749788) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023647) (lf 9445480653445977653284) (lf 2023647) (lf 2023647)) (lf 136905641320629)) (node (node (lf 204817) (lf 131954482479168) (lf 204817) (lf 204817)) (node (lf 69823216607263) (lf 9150539922645040398388) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925349) (lf 8560136020396645777450) (lf 1925349) (lf 1925349)) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3277107) (lf 10134560903) (lf 10134560903)) (node (lf 499749) (lf 918817891967795224) (lf 499749) (lf 499749)) (node (lf 8560262142083443769540) (lf 1044951123436044330) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960491)) (node (node (lf 113809185431691) (lf 3375481) (lf 113809185431691) (lf 113809185431691)) (node (lf 8929043885775664726162) (lf 954858784151683100) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858316945) (lf 9002857859474782650376) (lf 114912858316945) (lf 114912858316945)) (lf 62129856913489)) (node (node (lf 10671562903) (lf 136350381572124) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542169) (lf 1080950779504230430) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 1098968476816965668) (lf 14564368537) (lf 14564368537)) (lf 16712130803)) (node (node (lf 810740302977712260) (lf 1144030864524427348) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4362592317) (lf 1080976068271767616) (lf 4362592317) (lf 4362592317)) (node (lf 7315726437) (lf 1071954575231483954) (lf 7315726437) (lf 7315726437)) (lf 70927023841401))) (node (node (node (lf 84122371432583) (lf 3424585) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810447) (lf 783709902341521432) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 1062972120223285308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68726792429645)) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 954863182198259740) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 6936741461720796839950) (lf 1990867) (lf 1990867)) (lf 132507192074449)) (node (node (lf 118757524684948) (lf 819747502097350696) (lf 118757524684948) (lf 118757524684948)) (node (lf 12684976283) (lf 927833887450071080) (lf 12684976283) (lf 12684976283)) (node (lf 2056415) (lf 8560226089090658467876) (lf 2056415) (lf 2056415)) (lf 113643749955258445950943288)) (node (node (lf 127004935774343) (lf 810727101253779472) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 1144050653250650176) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1062953972912341048) (lf 15906676901) (lf 15906676901)) (lf 8658034753)))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 783705504295010320) (lf 3825541157) (lf 3825541157)) (node (lf 13893181639) (lf 1004417075240370184) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 9003056046445689634876) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454317793767399556) (lf 3490139) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 925743) (lf 810734797835190300) (lf 925743) (lf 925743)) (node (lf 12322920481182758551566) (lf 738665109437841416) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 110621361578709332567834670)) (node (node (lf 12013707411) (lf 900827138058944536) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930803) (lf 954875276826345500) (lf 34638441930803) (lf 34638441930803)) (node (lf 729111) (lf 9445534687845413175316) (lf 729111) (lf 729111)) (lf 68727597867123)) (node (node (lf 999903581552427150) (lf 107214598537270) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570810909) (lf 1080959575597252654) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832795852) (lf 8707709970787567370278) (lf 14832795852) (lf 14832795852)) (lf 2089211))) (node (node (node (lf 11074084997) (lf 3211559) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 1143993478645547024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 1153044111160246308) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803273) (lf 9445795929609149972560) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13691388036) (lf 3342697) (lf 13691388036) (lf 13691388036)) (node (lf 11289650596080848748562) (lf 927833887449874460) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 62127843434569) (lf 9445498652451324379144) (lf 62127843434569) (lf 62127843434569)) (lf 140203773452463)) (node (node (lf 117110136316053) (lf 4496818204) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 139646433460252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 8560054952304818077732) (lf 2023575) (lf 2023575)) (lf 136905641074869)) (node (node (lf 303139) (lf 13087244352) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 1080963973643763766) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 9445579735936314867754) (lf 1925351) (lf 1925351)) (lf 14093889002893577404478))) (node (node (node (lf 11208351879) (lf 3178809) (lf 11208351879) (lf 11208351879)) (node (lf 3154468903) (lf 1116976278524887064) (lf 3154468903) (lf 3154468903)) (node (lf 8560262142083443769480) (lf 1153037514493132842) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059)) (node (node (lf 96217938927759) (lf 3506553) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579221) (lf 1144009971319816220) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579145) (lf 8707745983091911983112) (lf 132505178579145) (lf 132505178579145)) (lf 62129722695761)) (node (node (lf 12282159251) (lf 139648916504604) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 9371864810638310735902) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117012018828214424) (lf 7674692301558441803812) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 17114783987)) (node (node (lf 1026919682161262724) (lf 131954482577520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8657575999) (lf 1080977167783411776) (lf 8657575999) (lf 8657575999)) (node (lf 7852630117) (lf 8781496953679609561138) (lf 7852630117) (lf 7852630117)) (lf 70927023808625))) (node (node (node (lf 110511187370119) (lf 3440973) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971431) (lf 7379508360984463310872) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432139) (lf 1153037515701092412) (lf 14027432139) (lf 14027432139)) (lf 132507057823949)) (node (node (lf 1187857) (lf 107212047613968) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 109955995140124) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 8560136005003482988558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419347153)) (node (node (lf 1946378259) (lf 92369916493864) (lf 1946378259) (lf 1946378259)) (node (lf 12819194011) (lf 92367298756648) (lf 12819194011) (lf 12819194011)) (node (lf 1728667) (lf 9445777891021384646692) (lf 1728667) (lf 1728667)) (lf 141303956300021)) (node (node (lf 6715398561535624495238) (lf 954842291477118992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 8855365006862502707272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 8560145037491505184828) (lf 7449944167) (lf 7449944167)) (lf 17249059056))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 711647910256951312) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 1144030862041382996) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 8560172059089269456956) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325701) (lf 3457359) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458746023) (lf 900803493190172696) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432133) (lf 1153049062921994344) (lf 14027432133) (lf 14027432133)) (lf 130307833233612)) (node (node (lf 139273) (lf 107212047908880) (lf 139273) (lf 139273)) (node (lf 99517816152213) (lf 136347495432220) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 6567779561946705330196) (lf 121510330671253) (lf 121510330671253)) (lf 1153054011731837136)) (node (node (lf 1269907) (lf 900827139535339566) (lf 1269907) (lf 1269907)) (node (lf 1126004373065187498) (lf 8855364989270316662824) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761941) (lf 6936741474914936373286) (lf 761941) (lf 761941)) (lf 136905641238745))) (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 9371729694952907980816) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 1004393987374891044) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205353373736) (lf 9445804925813288452156) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1663115) (lf 3473761) (lf 1663115) (lf 1663115)) (node (lf 7583834159) (lf 927828389891653660) (lf 7583834159) (lf 7583834159)) (node (lf 8781650092566125297862) (lf 8707601867903835865096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090831)) (node (node (lf 46731190542357) (lf 89620801110044) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680295) (lf 113258019799068) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 9002857866071852417044) (lf 1777863) (lf 1777863)) (lf 68727597867061)) (node (node (lf 253969) (lf 112163272884288) (lf 253969) (lf 253969)) (node (lf 69823350956087) (lf 1116988373421981742) (lf 69823350956087) (lf 69823350956087)) (node (lf 1056849) (lf 8560226090190170095654) (lf 1056849) (lf 1056849)) (lf 70926889492541))) (node (node (node (lf 11074183301) (lf 3195179) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 711652306021744664) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 116009885696042) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 9445831973799331790956) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617462112403) (lf 1144006672784883740) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436448785) (lf 1152996279987929096) (lf 5436448785) (lf 5436448785)) (lf 9372026984762365821102)) (node (node (lf 7822230218758660702340) (lf 112163272884252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 810734798640676894) (lf 35737953558569) (lf 35737953558569)) (node (lf 729161) (lf 8781451909986754379812) (lf 729161) (lf 729161)) (lf 9150688575524852891828)) (node (node (lf 1368227) (lf 109964250021960) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 954873077803057216) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 8707800044979138199594) (lf 1925315) (lf 1925315)) (lf 140204310388927))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 7526983234382605828120) (lf 3154436111) (lf 3154436111)) (node (lf 13893214411) (lf 950367286131720252) (lf 13893214411) (lf 13893214411)) (lf 15772246187)) (node (node (lf 113811198697611) (lf 3416479) (lf 113811198697611) (lf 113811198697611)) (node (lf 29140480991253) (lf 954862082686615580) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 9445669789237164769288) (lf 941365585509941392) (lf 941365585509941392)) (lf 7584161873)) (node (node (lf 1677893641) (lf 89620801388574) (lf 1677893641) (lf 1677893641)) (node (lf 94298575369917379513745432) (lf 783718702461075496) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12765696388744587329562) (lf 9445579732637779984420) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 9372063017957968363702)) (node (node (lf 88859811084653856798556166) (lf 684626310076760080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 532537) (lf 1117009263874179136) (lf 532537) (lf 532537)) (node (lf 6778560549) (lf 882808885621522488) (lf 6778560549) (lf 6778560549)) (lf 70926889590897)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 756683906530738192) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377182341) (lf 1144050653250683000) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 9445615774628938547260) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261177481) (lf 3424597) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664260774) (lf 1080947480969347096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906480325) (lf 1153055659991761012) (lf 15906480325) (lf 15906480325)) (lf 69826572574823)) (node (node (lf 14026940559) (lf 89620398440472) (lf 14026940559) (lf 14026940559)) (node (lf 134702859460773) (lf 927851479636181020) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 9445471637450629873684) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852679219)) (node (node (lf 2080595983) (lf 107214061666350) (lf 2080595983) (lf 2080595983)) (node (lf 1126004372394033306) (lf 9372062974519473537064) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241820749) (lf 1062940778772758566) (lf 6241820749) (lf 6241820749)) (lf 1153058410315284696))) (node (node (node (lf 2483101701) (lf 3277089) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 900799095143661584) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 950362886474530852) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 9445795923012080205892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758505099) (lf 3309923) (lf 13758505099) (lf 13758505099)) (node (lf 925737) (lf 86869740339228) (lf 925737) (lf 925737)) (node (lf 8781650092016033906830) (lf 8560036922513145774088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192058031)) (node (node (lf 83418980840614172431630340) (lf 95668450738204) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 116556554731548) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023635) (lf 747687701855387684) (lf 2023635) (lf 2023635)) (lf 112434528969722038816768052)) (node (node (lf 237593) (lf 131948912050211) (lf 237593) (lf 237593)) (node (lf 34638307647519) (lf 1116991671687970868) (lf 34638307647519) (lf 34638307647519)) (node (lf 942183) (lf 1062942977796014122) (lf 942183) (lf 942183)) (lf 114852675792889672658288700))) (node (node (node (lf 2617319431) (lf 3309873) (lf 2617319431) (lf 2617319431)) (node (lf 892971) (lf 819738698689249304) (lf 892971) (lf 892971)) (node (lf 128107668971721) (lf 950363986388828202) (lf 128107668971721) (lf 128107668971721)) (lf 9150666052578913616040)) (node (node (lf 81605370723245044590043142) (lf 3195253) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 133602810945683) (lf 900815587817930780) (lf 133602810945683) (lf 133602810945683)) (node (lf 101553901283135817486237712) (lf 8560136001704948105224) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129856946281)) (node (node (lf 3691192343) (lf 116561319460892) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 918821190502973470) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 1044925280483213348) (lf 8120901657) (lf 8120901657)) (lf 8523817079)) (node (node (lf 88255274414891845003001860) (lf 112163273277516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019320927797406) (lf 1144024264971190336) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1597603) (lf 9445795908718429044778) (lf 1597603) (lf 1597603)) (lf 9445881518900173848766))) (node (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449468943) (lf 756688304577249304) (lf 7449468943) (lf 7449468943)) (node (lf 13893197963) (lf 1044957721713770556) (lf 13893197963) (lf 13893197963)) (lf 68727060930637)) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524332597) (lf 900819985864507420) (lf 64325524332597) (lf 64325524332597)) (node (lf 696403) (lf 9445471634152094990350) (lf 696403) (lf 696403)) (lf 141303419363565)) (node (node (lf 84122774184073) (lf 1116999920575774750) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819341491) (lf 819747495453573160) (lf 12819341491) (lf 12819341491)) (node (lf 2056413) (lf 8560172045895129923620) (lf 2056413) (lf 2056413)) (lf 66528306077753)) (node (node (lf 127005338443943) (lf 711647907975233552) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 131949717749824) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1071960072789655608) (lf 15638241445) (lf 15638241445)) (lf 70926889525313)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 756683910557270032) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 950362884595482632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 9445669817824467091516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 385065) (lf 9150539907251877609496) (lf 385065) (lf 385065)) (node (lf 61028331806735) (lf 7674512142180183867400) (lf 61028331806735) (lf 61028331806735)) (lf 69826438324303)) (node (node (lf 3422724115) (lf 878301993096364056) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675319574692) (lf 109959484866588) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 729171) (lf 8707628896098669903892) (lf 729171) (lf 729171)) (lf 16846348531)) (node (node (lf 999886538786652302) (lf 900827140072210486) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389140541) (lf 918829986595995694) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 7231970444888118886438) (lf 6241755165) (lf 6241755165)) (lf 8523849851))) (node (node (node (lf 4630814725) (lf 3309861) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 1080943082922835984) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 1062965521542905892) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 9003056057440805912656) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112159850840196) (lf 3228009) (lf 112159850840196) (lf 112159850840196)) (node (lf 7583834153) (lf 819747494782369820) (lf 7583834153) (lf 7583834153)) (node (lf 62127843434573) (lf 7674611221371986198536) (lf 62127843434573) (lf 62127843434573)) (lf 140203773485263)) (node (node (lf 117110136283283) (lf 107214597963804) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 1144046255204073500) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826967) (lf 765702100364902436) (lf 1826967) (lf 1826967)) (lf 134706483601589)) (node (node (lf 532505) (lf 136350381572160) (lf 532505) (lf 532505)) (node (lf 11732417495893667069982) (lf 918834384642506806) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1990885) (lf 8707709972986590625834) (lf 1990885) (lf 1990885)) (lf 70927023726655))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 892965) (lf 927825091356753944) (lf 892965) (lf 892965)) (node (lf 7969930299079227113608) (lf 1062965521945559082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235)) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 1080959575597105180) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 9445579717244617195528) (lf 132505178595529) (lf 132505178595529)) (lf 7584211049)) (node (node (lf 10268893319) (lf 136352529055772) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023605) (lf 1116979577060065310) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 1153011673150717988) (lf 16711885001) (lf 16711885001)) (lf 17114800375)) (node (node (lf 1026919682362613922) (lf 1144030866671910996) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4362592313) (lf 112158508154944) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 1098976173398360114) (lf 7852597349) (lf 7852597349)) (lf 70927023841393))) (node (node (node (lf 92918464454791) (lf 3457353) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049777679) (lf 8855220865286147522584) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458500) (lf 1098994320172548156) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8389501005)) (node (node (lf 7600842271574581174410) (lf 3506559) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538661720085) (lf 1080963973643681820) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 1152999578522812430) (lf 1728659) (lf 1728659)) (lf 141303419363537)) (node (node (lf 972861642219094152) (lf 92369916002344) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845873323) (lf 954855485616947240) (lf 16845873323) (lf 16845873323)) (node (lf 1826971) (lf 8707800041680603316260) (lf 1826971) (lf 1826971)) (lf 113643749955258445950812216)) (node (node (lf 100617059360903) (lf 819734300642738192) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 139646433460288) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1099008059235991608) (lf 16443547845) (lf 16443547845)) (lf 8657969217)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 7600842263873569800208) (lf 2751766537) (lf 2751766537)) (node (lf 15503794375) (lf 950352989393338382) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 9445777904215524180028) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885804043) (lf 3318163) (lf 2885804043) (lf 2885804043)) (node (lf 4362461225) (lf 819741997224149020) (lf 4362461225) (lf 4362461225)) (node (lf 12322920481182758518798) (lf 6936714436824497684488) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 110620845065368920025317422)) (node (node (lf 12013756563) (lf 918841536568459288) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 1144026463994478620) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 846758097833099284) (lf 974919) (lf 974919)) (lf 68727329415253)) (node (node (lf 8191210140077751713934) (lf 1144021519950659638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 1116988373153087534) (lf 8389107741) (lf 8389107741)) (node (lf 1827023) (lf 8781496947082539794470) (lf 1827023) (lf 1827023)) (lf 2056435))) (node (node (node (lf 13221568645) (lf 3227943) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 9150666003643397701648) (lf 127554691580040) (lf 127554691580040)) (node (lf 99135754527527676485877828) (lf 950352991003951142) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 9445804936808404729936) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 11289920813158069854242) (lf 954855485616750620) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 7583965263) (lf 7674647250169005228040) (lf 7583965263) (lf 7583965263)) (lf 140203773255855)) (node (node (lf 117110136283269) (lf 13086752796) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 6715371534432717832222) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002143725928598) (lf 8707628904894762926116) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134705544077493)) (node (node (lf 319523) (lf 139648916504640) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 1116992771199598646) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 7674728333653995716650) (lf 1990887) (lf 1990887)) (lf 14093889002893308969022))) (node (node (node (lf 13355835527) (lf 3277113) (lf 13355835527) (lf 13355835527)) (node (lf 4228243499) (lf 83571205439512) (lf 4228243499) (lf 4228243499)) (node (lf 8560262142083443753096) (lf 122608163455032) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987)) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864371) (lf 819754091852234780) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724066449) (lf 8560226073697495678984) (lf 114912724066449) (lf 114912724066449)) (lf 7584194665)) (node (node (lf 10671546503) (lf 139651063988252) (lf 10671546503) (lf 10671546503)) (node (lf 35737953443865) (lf 783718698434543656) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 8560136017098110894116) (lf 761931) (lf 761931)) (lf 16577880247)) (node (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 4362575929) (lf 1117005965339246656) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 9002857882564526833714) (lf 7315693637) (lf 7315693637)) (lf 8658083961))) (node (node (node (lf 110512261111943) (lf 3457357) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015105904783) (lf 7822230218754297856024) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871749) (lf 1153044112770859068) (lf 130305886871749) (lf 130305886871749)) (lf 1080994218402152652)) (node (node (lf 1140973577) (lf 878288798419763216) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593222676) (lf 112155286831132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 8707709957593427836942) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419314385)) (node (node (lf 1946378251) (lf 1144021519011135528) (lf 1946378251) (lf 1946378251)) (node (lf 16845889707) (lf 1144006672785080360) (lf 16845889707) (lf 16845889707)) (node (lf 2056395) (lf 9003074047650059616292) (lf 2056395) (lf 2056395)) (lf 136905775554793)) (node (node (lf 8486322024707362447522) (lf 1080943082922541072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 1117002667073142856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 8707718990081450033212) (lf 7047274535) (lf 7047274535)) (lf 141304291852528))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 711647914283483152) (lf 2751782949) (lf 2751782949)) (node (lf 125908377247941) (lf 1117024657305698416) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 8707746011679214305340) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3293521) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384938639) (lf 918817891968090136) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832771277) (lf 1099008066416705644) (lf 14832771277) (lf 14832771277)) (lf 131957302001868)) (node (node (lf 5435957257) (lf 918841536031588368) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573477) (lf 8322023452) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 738671706507608084) (lf 134705007206549) (lf 134705007206549)) (lf 1153054011731804368)) (node (node (lf 1269899) (lf 918841538044854318) (lf 1269899) (lf 1269899)) (node (lf 1126004373065187482) (lf 9150666016837537234984) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 761933) (lf 6936777503711955402790) (lf 761933) (lf 761933)) (lf 141303956185305))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 810727102059282448) (lf 3825541129) (lf 3825541129)) (node (lf 8486430125394151096454) (lf 950352990869733412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 9445831947411052724284) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 954849988058529820) (lf 7583686673) (lf 7583686673)) (node (lf 8191291231262545068174) (lf 9445471630853560107016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192090799)) (node (node (lf 46732801155093) (lf 107212987154460) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170161703) (lf 1144027563506122780) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023641) (lf 9445579723841686962196) (lf 2023641) (lf 2023641)) (lf 66528305913909)) (node (node (lf 532511) (lf 113260637044800) (lf 532511) (lf 532511)) (node (lf 35738356146207) (lf 1144009971320455214) (lf 35738356146207) (lf 35738356146207)) (node (lf 1585337443753328720) (lf 8781713119864653971494) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 68727329366077))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 756688302966538264) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107132035269) (lf 122606955462698) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 9445831974898843418734) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81604190059559036492267526) (lf 3457393) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 133602945179827) (lf 810743593928343580) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965257) (lf 7010609499510527197192) (lf 7583965257) (lf 7583965257)) (lf 9372026984762097385646)) (node (node (lf 954862087049461892) (lf 113260637044764) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558553) (lf 8855247890182446678046) (lf 35737953558553) (lf 35737953558553)) (node (lf 991321) (lf 9002812838871671652388) (lf 991321) (lf 991321)) (lf 1103514964915290292)) (node (node (lf 1400995) (lf 1144024269602144328) (lf 1400995) (lf 1400995)) (node (lf 140200551833775) (lf 1080973869248479296) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925283) (lf 9445669807928862441514) (lf 1925283) (lf 1925283)) (lf 9445881521099734106334))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 711652312329994264) (lf 7449468967) (lf 7449468967)) (node (lf 15772262603) (lf 1004410481660166204) (lf 15772262603) (lf 15772262603)) (lf 9224444023324234301610)) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 1080962874132037660) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080978823360118928) (lf 9445795890026731372552) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8657969233)) (node (node (lf 3825410069) (lf 86865915412510) (lf 3825410069) (lf 3825410069)) (node (lf 94300641436780481776877608) (lf 9371729708147047514152) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827037) (lf 8707718976887310499876) (lf 1827037) (lf 1827037)) (lf 2039929)) (node (node (lf 88859811120682653817520134) (lf 5829855753602429288464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8657575993) (lf 116556554731584) (lf 8657575993) (lf 8657575993)) (node (lf 15906709733) (lf 936852081955274808) (lf 15906709733) (lf 15906709733)) (lf 8658067577)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 3825541159) (lf 7379454313390888255504) (lf 3825541159) (lf 3825541159)) (node (lf 7822338331541218279556) (lf 1004392885984198664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 8560226102284798001212) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261243017) (lf 3473749) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071952929991475342) (lf 1116976278525181976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906611405) (lf 6936615357632695353352) (lf 15906611405) (lf 15906611405)) (lf 69826572574799)) (node (node (lf 114908697059465) (lf 107212584484888) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460757) (lf 954873077803057180) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 6936723450620822208532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577896691)) (node (node (lf 4228112407) (lf 1144021519413788718) (lf 4228112407) (lf 4228112407)) (node (lf 1548349) (lf 1144006672785571880) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1071947978161717286) (lf 8389369941) (lf 8389369941)) (lf 1121531563521933528))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 918813493921579024) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 1004406082002976804) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 9445831951809099235396) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758505093) (lf 3342691) (lf 13758505093) (lf 13758505093)) (node (lf 532497) (lf 1144001175226662940) (lf 532497) (lf 532497)) (node (lf 1712209) (lf 9445480638052814864392) (lf 1712209) (lf 1712209)) (lf 140203907735759)) (node (node (lf 83418980840616371656237060) (lf 107214061027356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802505322663) (lf 1144030862041055260) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 6936723459416915230756) (lf 1728663) (lf 1728663)) (lf 112434676557187076642734132)) (node (node (lf 237585) (lf 131952334995520) (lf 237585) (lf 237585)) (node (lf 69823216672815) (lf 98964368523316) (lf 69823216672815) (lf 69823216672815)) (node (lf 106994141370981130044981282) (lf 7231970447087142141994) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 114852675792889672121417788))) (node (node (node (lf 2617368583) (lf 3162419) (lf 2617368583) (lf 2617368583)) (node (lf 4093992997) (lf 83567178907672) (lf 4093992997) (lf 4093992997)) (node (lf 128107132035209) (lf 950367284923760682) (lf 128107132035209) (lf 128107132035209)) (lf 1925227)) (node (node (lf 87420906365067) (lf 3277173) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 918829986595848220) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 8707709954294892953608) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946257)) (node (node (lf 3691241495) (lf 131952334995484) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136281) (lf 927828389891932190) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368585) (lf 1062939679261130788) (lf 14564368585) (lf 14564368585)) (lf 8121147447)) (node (node (lf 99517145063557) (lf 1144026468625399884) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356260921) (lf 927853678659469376) (lf 35738356260921) (lf 35738356260921)) (node (lf 8929278100447367282850) (lf 846774590507515954) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9408965512754617893054))) (node (node (node (lf 79791760605869320014209030) (lf 3293509) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 25841409253391) (lf 7379454317788934766616) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1062952873400885308) (lf 1679437) (lf 1679437)) (lf 8389533805)) (node (node (lf 6420178585566483398790) (lf 3408255) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 918834384642424860) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 6936723447322287325198) (lf 1745107) (lf 1745107)) (lf 132507192107217)) (node (node (lf 84122707067016) (lf 89620801880094) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819341483) (lf 9150404808059149271080) (lf 12819341483) (lf 12819341483)) (node (lf 1810587) (lf 8707745998485074772004) (lf 1810587) (lf 1810587)) (lf 70926621024313)) (node (node (lf 100616656707719) (lf 756683904920027152) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 1144046255204073536) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1098981670956531768) (lf 16443613413) (lf 16443613413)) (lf 8658067521)))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 9371702673355143708688) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 1004406080123928584) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 8707908141265799938108) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 532527) (lf 756691601501437980) (lf 532527) (lf 532527)) (node (lf 12322920481182758551622) (lf 6125057697579801018376) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 69826438291535)) (node (node (lf 10134659219) (lf 89620398735384) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319459988) (lf 1144024264971190300) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 729159) (lf 801722101290909716) (lf 729159) (lf 729159)) (lf 9224480056519836713138)) (node (node (lf 999903581552459926) (lf 918841538581725238) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 927837185984954414) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 7674692302657953431590) (lf 8389369885) (lf 8389369885)) (lf 17114816755))) (node (node (node (lf 1122437) (lf 3326245) (lf 1122437) (lf 1122437)) (node (lf 92919873962120) (lf 1116971880478670864) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729259970569) (lf 1062972118612672548) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 8781713142954398154832) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13691388042) (lf 3260777) (lf 13691388042) (lf 13691388042)) (node (lf 7583834129) (lf 92363272028188) (lf 7583834129) (lf 7583834129)) (node (lf 44535523155985) (lf 8560054936911655288840) (lf 44535523155985) (lf 44535523155985)) (lf 140203773485231)) (node (node (lf 99516071190661) (lf 4295254044) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 136347764326428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 6936741473815424745508) (lf 2023623) (lf 2023623)) (lf 136905641205973)) (node (node (lf 532497) (lf 136352529055808) (lf 532497) (lf 532497)) (node (lf 11732696719620923899950) (lf 927841584031465526) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1876163) (lf 8781496949281563050026) (lf 1876163) (lf 1876163)) (lf 14093889002893577470062))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 892989) (lf 954846689523630104) (lf 892989) (lf 892989)) (node (lf 8560226109437932765320) (lf 1071972721200316458) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603)) (node (node (lf 96216999387271) (lf 3424633) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538930286643) (lf 1116988373152940060) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858284177) (lf 7674701293364533772296) (lf 114912858284177) (lf 114912858284177)) (lf 8657969263)) (node (node (lf 12282175639) (lf 10939760668) (lf 12282175639) (lf 12282175639)) (node (lf 31339638497305) (lf 86869740617758) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564270233) (lf 7010609514903689986084) (lf 14564270233) (lf 14564270233)) (lf 16712130791)) (node (node (lf 1026913085091496068) (lf 1117024662070427760) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362592313) (lf 1144026463994478656) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 8560136024794692288562) (lf 7047258181) (lf 7047258181)) (lf 8658083965))) (node (node (node (lf 110510650499207) (lf 3375437) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015105904807) (lf 6715425574329711493144) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249124504285802504266) (lf 1099000917242314812) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 110016824881924623630630988)) (node (node (lf 7600842271574581174406) (lf 878285499884830736) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325524299813) (lf 1116992771199516700) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 7231970431693979353102) (lf 1744981) (lf 1744981)) (lf 141303419347177)) (node (node (lf 118757524684936) (lf 107213658521640) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819259563) (lf 1080956277062369320) (lf 12819259563) (lf 12819259563)) (node (lf 1728715) (lf 9445669804630327558180) (lf 1728715) (lf 1728715)) (lf 113643749955258445145505848)) (node (node (lf 127005875364007) (lf 79169132396560) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336097181701) (lf 7600977402648716738632) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 7231979464182001549372) (lf 16443547813) (lf 16443547813)) (lf 141304358969585)))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 8855220860888101011472) (lf 7046766629) (lf 7046766629)) (node (lf 13490512007) (lf 950362884998135822) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 8781713131959281877052) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171595) (lf 3375457) (lf 1171595) (lf 1171595)) (node (lf 3154452497) (lf 86865713807388) (lf 3154452497) (lf 3154452497)) (node (lf 131405666967755) (lf 7231862342004387381256) (lf 131405666967755) (lf 131405666967755)) (lf 110621361578709332567638062)) (node (node (lf 7748434236364146507923) (lf 1080971123154092056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 954876376337989660) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557378146326) (lf 1098959680723943444) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 68727329415221)) (node (node (lf 2080612377) (lf 109962102112320) (lf 2080612377) (lf 2080612377)) (node (lf 1548468) (lf 95665833639982) (lf 1548468) (lf 1548468)) (node (lf 2089183) (lf 9002857875967457067046) (lf 2089183) (lf 2089183)) (lf 2056427))) (node (node (node (lf 1220741) (lf 3260711) (lf 1220741) (lf 1220741)) (node (lf 127554691563656) (lf 1080943083728535568) (lf 127554691563656) (lf 127554691563656)) (node (lf 99135754527527676485877768) (lf 122606687027238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 8781713156148537688168) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 17043571204107) (lf 3162479) (lf 17043571204107) (lf 17043571204107)) (node (lf 92487031301390908245950482) (lf 1080956277062172700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436465169) (lf 846751500763332616) (lf 5436465169) (lf 5436465169)) (lf 9372026984762366017742)) (node (node (lf 810731505810817156) (lf 109962102112284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 756691603112132638) (lf 31339772813353) (lf 31339772813353)) (node (lf 729173) (lf 9445498667844487168036) (lf 729173) (lf 729173)) (lf 1117027414004498644)) (node (node (lf 352291) (lf 139651063988288) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 1144014369366474806) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 8560172049193664806954) (lf 1892547) (lf 1892547)) (lf 141304358985967))) (node (node (node (lf 11208417415) (lf 3309881) (lf 11208417415) (lf 11208417415)) (node (lf 3154468879) (lf 1143997876691763224) (lf 3154468879) (lf 3154468879)) (node (lf 1663051) (lf 127558314950712) (lf 1663051) (lf 1663051)) (lf 16040943819)) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834789) (lf 98960341893148) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178579089) (lf 8707800026287440527368) (lf 132505178579089) (lf 132505178579089)) (lf 8657969261)) (node (node (lf 12282224791) (lf 783715955963707422) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023593) (lf 7600842277067709333544) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 8707709969688055742500) (lf 1007709) (lf 1007709)) (lf 17114783975)) (node (node (lf 30239724216359) (lf 136352529088632) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575929) (lf 113258019799104) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 9445579740334361378866) (lf 7315693605) (lf 7315693605)) (lf 70927023808577))) (node (node (node (lf 84122371432581) (lf 3359055) (lf 84122371432581) (lf 84122371432581)) (node (lf 131404458746027) (lf 9150395792063801491480) (lf 131404458746027) (lf 131404458746027)) (node (lf 13758980293) (lf 950367286265937982) (lf 13758980293) (lf 13758980293)) (lf 131957302051044)) (node (node (lf 1140973577) (lf 756694357259911184) (lf 1140973577) (lf 1140973577)) (node (lf 103915996995749) (lf 113254932676636) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632852) (lf 8781496933888400261134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445818464107210014928)) (node (node (lf 10671579283) (lf 878301994572759086) (lf 10671579283) (lf 10671579283)) (node (lf 12013887643) (lf 8855337967672552390696) (lf 12013887643) (lf 12013887643)) (node (lf 1663131) (lf 9445795905419894161444) (lf 1663131) (lf 1663131)) (lf 141303956300009)) (node (node (lf 8486285992611741450374) (lf 1116971880478375952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747322053) (lf 1144024264971616328) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 9002866895261339729980) (lf 7449927719) (lf 7449927719)) (lf 17249009904))))))
set_option maxRecDepth 524288 in
private def p29879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec6714e87983630640038ca104aa337c1248cb504a6332c32d837306ea214c2e886849d0b00fc05c4e71814602c2672c03f1c9602c2670c5e70c8923062f38680907b20f43da88d111821a6a3c5c0070f1632821b8c0071942338465a837104a6332a660c607198133860038249194102ee2f78684816f02dc00880ba99bb155429e4cd98ab205d266bc60b0cc23a4c1014cc180b6080a655c1af149d32460d78a46919b06b44f748b58aaa19043c7486f8b06392c23f80b890d3227443748639d5620ba429c481091e160a428c41d08b5202608d803f027d201e24585829007180c2e74801883e009a1fdc3eb09f20fea3c9c54f0a791e2e10d8cc08e57018410043b5808e39c218dc78b0a4e1e4a15ec84b0577234445a426f8caa19fa0bcc187030a009a096c27900b6091c2dd8202818306141c340bf8be619fa003ccc1000e17cc66f82571996093465a85b30386028c1b78cd71d1a32f412385f719c617b466e8eb5040a3a843b682bd07aa0c6c74d40079d6a081475081c3025a332c1258257196a337c02080a30cb6076c123825902f2336400383eb04de338c1888307192a330465e83dd038204543958cab046209dc13c827b19ba335c6488ce106361b5415d884f10a2214c40088031012211c431880705720ed405f80c100191cae0e082591d6a0814750831d05762144401883b0e56078c66b85ff04fe3382137c12d1996095c66f824b196a330460c80a30cb6070c123804103b63ad41028ea1183609bc4008839109e0af465e838106fe0b241bb8cd70e5632ac0f5802707e2160c24786848e5709640de831f03c607842ff804f19c20a0464846878daa187215ec1c10e1a1a1c15e426f87ba028c32d81c30082091c12c8eb5040a211c05880fb05721b2c33f40079d6a08147508001000a001c0198c9506220c146718cbd1982178438682c1109e214440088031162232c41d826f0e561db466e823119560c740f0426f8f4619fc67286cb0dda1bdc6708cdd0eda3a120bcc041091a02e2096ceb7192a04b4014803319b209bc66f824d02f232d2137c48d017603ec13741799832306c051817901711a1e18d831d19ae09dc655412d9d6e32540e1868719be093465a80410146076c09680b88bb7198c2c1412d85fe32f41868ce31982306460d812d09f221a2096c46f19be176c7508c19183604b475c886999b205e6245847f02f11a1e75b8c951d42070c02081db061a0bfc6718cbd19823aec434826f08de123466c85e1025a3ae2137ceb7192a01040e181db061a338c75d80b90146027c65a8c910d0e1b2c1868ce305fe32f43868cc11d6a081475086870d0a1954670826f19ba08f42ea876d0e5a3a1c46688df116509be12f8eb5040a08c437b8cab19ca17fc1f3826f1d473a9c15c4869838601040ed8cc105fe32f41868ce31d6e325407d82b310d211bc05a809f02023242434c0411d76045438681c11d6a3a844348ea3100233744278231057e0c746554ebb89ee13e466c841587da123420a4ea38eda17543868eb5040a3a84096872d1d72233466c8803091a22cc751486990d23ae466c848d01753ae61f585e109f20ff275bc1c3008a0c2c0ed4eb583863ad402081d69d6b3a4466c83eb1d4217442f985f719be338c1268257196a332c0208eaf01460c2c17f8c95197a330405c84f9006611bc09683fc9d6723744274eb187da1052467c0610a7921b63008646904f21b446188ce825b045438681c110d221b44008809109e209c46782bf0e5a0d3c0964eaf838601040e94ead80b607fa755c8dd107122be0e180490bf20762402c8051079203e2d7880f115d3a867508cbd1d563302416c8c310593aae16a81c305b60b7464a8ce3008a17dc0ed44a387de01742518609084d3a8616a81c31d42325402281db0be6337c746c24d04ae3a3465a4ea98cae19642c14ea7907223744234ea5838617dc38981db00260b4a751ce990852188a750ccc105e6338c16a8e9f838617dc02081da908b237c4224e9d822a0aea74dc367109e237442d4e9987da01242fc841090530fb402485f90825203640688289d2f196c3404e9591be2142749c019048d3a460e180490bf2075a747c04101613a361b88cca9157201445585ae9d17029c744c661048d3a1e118830d19ba338c36a85d51d0b17ec30e46838d0616cc343426f837e013c13781e49d07180432140f78bd6190a07ac0f5003203da740c35f06920d845354e7f869a0d8c5404e7d809a17f40f24e7b847a08dc2f6864290eb182c32a86c88c9b232443a464b8c9a16c43254e5d8b3a397273cc6610d8539de33182469ceb1e7c3ce85ce9ce739540ce845d8302009a22bc45d0a4a115a738c3ed0a1217d420a4e6f8cbe19742c14e6d8aae05d2735c55702ed39a6450862591ca222a311c6250b52188a733c8e51141399623084749cc711b42564e61827605d272fc59d0836119426784a69cbb106c2554e5b8f361f2a72cc4650921395e1e08a728d8f167c3b0879b0f9e0a041c446c58d8e16ec36243858ab205da0bcc37306ea160a0b7c1790a5205ba1c1c3850b020e0a72ac15902fe0672729c287040539462f486429c9f060c0cb454d8a9a0d3c3ba4e4d8da61b3c70b4bab9c9a2eac5de8341175939365478a83067a29fa5d5c353068e2eaa725c0a1014a160a724c11b05a5) (ReplayFast.packedGroup 6 0x70474e48a9843239f227fc5531cc107860de81e0857f0714729424183820afa0f2c1bd03c9078e0de81e2837f06fc12043f987d60fe21fec3eb07f913ee27684fe839b13b427d41bb837607322b2c8a90ac92056468881490d7237c435482591be2092418c8df106122b646f88bc90fb232443e451f91b2147a44ec8d911ad21e6472887890ab239442a489791da225a433c8671189226e43388ba90e3219c4384887913a221a411c89d1045206644e881890cb230c432485d9186217244cc8dd117d218646e8860903b237440e45af915a16ba2b2c89b0ac9225e44c85648a3f225c28f4895912a147a7cfc5fd03cf06f40f3450b8a9e1664285454d8e9e15327b1c5591ec53ae60198eb8998307146604ead838a3ab260cc1c718313a961838ea49cef071c73b4e5b8b3e396a731c59d1cc5076e0e181da83b3070c0ec441387da104a38bc4f30e2d047e27a811e83ab070c0ea41d78386075a0e9c1c303a508060e282008407071410141ff838a07fa0fec1c503f907ee0e281fa8a2713bc289450d89de1432288c4ef0a21103e1f6840e88230fb420844a78b3a129a213c3ef084d091e0e382468953167425444a58b3a1292255c59d095512b62ce84ac8f9f167c3e747c78b3e1f1a3e5c59f0f950b4e0e482d29c9307247244f9d82ae0e120cdc5a1033506562d08194832f16840cb47c98b3e1f223e6c59f0f993cee1de8f3a9de71d6c7794e558b4239527cdc15102e13e662aa863b0f1d06762d0819c9f2f107429e4e3b898619b471d4f958836135c22d447388c211ca7c9c0db1f23060c1e081998b4206627c7cf1d0ee93e3601b80909f17137422a4f898a7605ca7c3c7d10f661e543fd87ad0c761c643c74f8585e60bec6a54f838f1a1e443988ea09f0305cc0bb81331e4d3b5e2d08ed69eff0fcc22a4f7d888a14f2473c72911cd3dee04581531cd5239e27685970736239a448c89111d13de62f6864691cf1eb409488e69eef1d543c687910e663a827bac0cf01aa009a7b9c4e1011605c47b8c53908b53dbe1a6874f0ee93db63a687d30f2a165c1cd872511c61eb27b5c8d50ee13cd609d8f349ed312e47ac4efb83863bea439c8d910e53d9e3bb88d311d723b447587b89ecb3a343bb4f638eb21e427b0c1530b42036c089819500e601fc0bf845c9ebf0d343a787769ebb3c9c0bb43738b420f241b94f5b815e009a27ec4ed09f93d6620c843e90171d543c6400d801a22744054e89877e3a227abc5e70b9d3d5604584e102250dd62cf83749ea7155c0458113013e02e4021803f1ea311547a7c53902e12246454889090ff23b443f4f4d8c021afa7a5c03701613b4e0e38ed28a370ebc7a043298a3614641944f4989da150c09487270b2213fa285c4ef0a15306e2778c1a918f23244634f478a5214ec3c64e8985863a22363c7610d8e3bc265ec3c50b3e32f27a2c5a11979393e2d08e4e9e87054c2d0819502ee05cc06781311e4d3d060ef83289d17135472e450f89de143a471c77506670ccc47146c78f360efc0c18f3b07121b1c7454f3f9e521dd279ec13d026a009a79dc5a102be060c0ce4f398d621ffa221c4430a790cce47288d486630cc429d83329e6f3bfc3b84f3582ae3cce2a981729e6313b439184fe9e5f035c0894375877e0dd207ac4a101e93cb61df8eca9e57022c7354f298c4a2352793c07f00e6009a75ec5a11d793c963a68e869e471e547634f21806e02d242bc8ed10ad3c7e35b8f1a9e3b3b3c469489391da224c28f4f1b8eb61d7c2e74f1991e6221646488849e2f1c943ba4f158a86165c27687230f5a062427f4f138b420f14727450f8276143a788c6150eed3c1e73a8f069e1f0ecc76d4f0d8a8a131c2d34f0b81ba397a784c4f30b053c1e1dd838707120b447624f058c0e191a781ce4b004d3c0626c84aa9dff147421f4efd8eb21e3277dc5ed03a93be617b8d4890b3236442c4ef78eae1d4c2e74ef58f321e5c2e74ef389e61e5c38b4ef18b3e1e6c1e287ce9ddf13bc2cc850e9ddb13bc287450b87fe142a775c5e70cfd3ba6277850a914f22a44534ee78caa1bac460409b8b3e0f2c35887cc81330264007809a9d4318c475046bb8d6e1aec2e74ee58e661ce42e74ee385860e0a770c2c3070d3b7e35186a90b9d3b762ac81729db71a443dd4ed98ab23a6a76bc181019e065275ac5550c761e42445ceb511153b560aa80269da7196c1234ed1913e3b3e47688ea9d9b1d640af8ecb85860cd2764c751074a1ee2763c75107621ee2762c2450b9d0cee0fb833a9d871d441d28e869d83106c22d4ebf91ca238a473c8e71d7e13fa446c88d0f5a23644734ea78ab23a9a75fc8d911193af61de815f1c9d3a1e3ca87d91d0e1ee475dc8e31d6b23944774ea782a605ca733ce6711c53a863aa859f0c4e173c3cc86a30f8d3a6e0ab81729d2713bc39b8e6f0b9d3a3645388a911b53a260ab876106693a1e3ec8ce38f2a1eb265ec1531c9d328639d8c958aa21e3260dc59907fe143260cc0a304f63a22427c06b107320e446e88108f17183c306853c8e57198436043758f360dce3b087c886e317543b4861c85830714307872a8177171c2dd805503fd001e1b88cbd000e32840dd8c191836092412a8253196a337c665865b01460dcc1ba88531d0a325401882e5022a1e2c74381cd105e237442782c10e1a)) (q (ReplayFast.packedGroup 6 0x169a885c55300fe04e40b851098a8a131c0a451078c721e3a882c03d0bd6112c20851038cb644062f98680a1ff010405c50fd92a218544a04cad995a35346988215194532b687e8209044232b287eccc30416362a87dc4290c8510f6260843c992f087c109822b192d34ee69d8db30492357269dc24b04a634ea82ec66120b943e601c8096a1ef1bac6704d678046005c05c4d57a1ee359c12b8d56a1ef094c12a8dfca1eb00ec879c5f303ad41d613d81fc83ab17dc0ea4777a0ea1dda878c079004d43be72590bb016143b62f981d4a1d700fc0a342bf8c160afa874c047004d439e3e587cd0ebe3bd2838c63f20e143962c385a6a1c7161c26185a6a1c3161c26085a6a1bf010c7f050dd8e32142a86dc0a30165436602280490a19435e2df85c50d8543562d986c2a1a7080c3af860b0f9d02060408041047542b626890aca1a3153c83850cf8c561ab438350cd8d7a396a831d063070d432677490c91dd9432e7768ee902364326023813ea18f138431f845a9e3b1f4c3ca87751e3a1eda862ce5521860674464857f0846129a861c53902ba129c860c46d004d306e2a78c1aa17f153c22d50bd848e198432d8704a17700fc021850c9eeb42847ba50b98bce08ea7bacf7508bb42840cd819902ba117285bcf1b0f9942d606880d7004d42ce0408075004d42c6020907aa15f027c07950ad8d5e119438384a50c5618d429b9052a0773bd478fc7c91e3e1f2a43dc4d50ed31abc383443d87ea10642c2903b1cca21ec43c8873114210f43b485a6a15715f424850a983060662853c5290a721162852c4dd08ad428e21180d9094d422e046908aa14305fc0ac8196a13f009c788c17f1e2142763ba83330f61426e30f806b2133206445c4fb389c23eca84bc17f0b05425625084e6a127118424d4fab82ba3eaa848c74f0e9a2be2847c0371fa511e62c683f508f1423633a87aea11718fc2708456a113092412a82531b69421e02290858bee076a841c0df022542063de8f1d0eed41fe3de907d9da2169a220c44d088214f277cc6050c0614f26f0c58509f5360e6c18de11df2377a6f0c2e305ce35926c1cd831bc2389a0a4c1490b4d41ee2f981da991b03740ca4c8b99161e9c646507987ea13f2448c89119c53e3e3ca8f8f0f7141de3ba90759d1a169a6f0c2df1bc141ce2a187230b1e3f92838c41b09aa116a837c1571cd523ae35887cc829323ac44f41438292004c0a1506d9fea1272835c5550c76114a834c6070405419e0538026825b029c096506581da12b2831c0a71ced41863ca88e6a0bf198413d8246817f196c05f505d8146091a82dc6b309a212a282cc6b11cb5415e35784a4a0ab180477a50539dea1f1a828c0a7048d413e02081daa09b07ac11b504b8bde19542e750498f360e1a823c2870d8541163ca874d0f521dc436687b6a08719043c85041848a0e2281fc607001e080281ec5f1082106060c080e3032921f6213853c88f3073443e8478a0771634732887d039940e60e68f290ee140de0a78f230ea2147c47850358b7a1d02819c7110e8140c60aa8094a05f027c058502d86861dd2815c79b0f9d40a629b845aa04f106c252502582ae05da811ced711ad3a762cc8eef0a1a1c641f98e9ca043158c23b4e79850239e280fc08b02dd225e2308896a03b010c207501b8ab23e2480950198086405e2fa8412a02b106474950138ab2404631e8790a01f022411f4fad8b0a14fc26083f51f59403606c8026a01718f418d40e7833a038607080e7004d0afe02d82bea013186c7af4e5989a23962803c7f70eaa1e42802c08902dd400e3aa87c69e6f3cdc090806502dd400604481769fff0b4438b4f4f8a4a3d3a7fec7511f4d3fee31c85ce9e6f21cc44e8f369ff317e47584ff78a7605da7fac88511493fce0a981769fe3184c3b84fef8caa1a027f6c05504713fae29b84ac9fd30f240cb4fe787e611d27f2cf3f09f53f8e02184109fc3027c05a4fdf8a76065a7eec76107921f3a7e9c05101251f963f287950e9a3f4a7edc3c51fb31e6c3e44fd7891202d27eac7950f6d3f4e34787b69fa314dc3c84fcf807e02c2163c75d058e1c5a7e6c5630f6d3f2e12183888d4b101422a446b88d61a942524fc98f2a1d343db4fc78702160a44ac4ed08b6115c20b83f3112a18940e64fc5803e04fa7e1c5e91ca23f062de873e9f7f00dc05a801901253ef620d84a69f77106424c4fb9807a103a79bc7230c2a3cda7dbc5ef0cfd3ed623385829f67023431f811308ae010c7d8c09f0171056e0b0815a9cd3010c05c488f9cd2073243ec87d111d3ebe24e8f190f753eb627e86251142169a7d5c159004d3ea63a68fa78f2a1ee27d2c18303293e8e23284a48e93106424e47438e9216d43a14fa188c212627c2c5850fce1c8c2d38f819cd213ea788c159023d16be3f88f10801b00342d74f778bd610427b9c0a301713a7674e87709e0319b43744ea1809217e40ed4e9d8a3a10f2749c461092d39fe16183309cfb11942534e738eb2080a730c691075e1ef2729c64108ad335e0e881cf1d6123b63ac878e91cb1c643d448df80ae14f246ec4071dd1056e0ad802691b31cc474948d78aa63e02468c5591eed23262d08e72918b155c7b9451b8ea2146a461c7f71d410be617c8f84917f1674780412d838e04b245ec1c719ad22ee1af8e7e8383) (ReplayFast.packedGroup 6 0x1f9c446c88d09f5471e4778ebf0f5146f64778ebf19c546e62298455011a19128c2c4dd230946ce1f685c90b6e154c2868ee902761d02719ce310da238ca8d7c6c1095946a6349868f131d46962709184a333429c7355133834223ea1bdc37b0b0527263b09132938733dc12f8dae9383270425984c1138527064e484b9138146161f683ef0116155c22a517589b245ba4f0d1750fe61f8c4f05175936e1f744df516f87e20fbc82b506b87da0fbc8354ffb8fc21fd42e787f11ff5457e2ac84f107de1d64899c1570a793fee4db89bf1bb6167c278875507de156429e8153234d376e48c81ad1279374e0af83389aa315548214d459a8a374c6a882df1bd9374e16c82d71ac135166a28dd305d2376a0f8c33103de07c40bc8e75070d3f66069846d094d3e163fb90029dc33fbc33e86570f8d32b629f85a6992f325c65645098a12104a768c7d91d91312e1e18fd88f6318bc7fd47ab8f56157c3d84c378a8e3e12140c0a70cc20a02619c5a71da21eea614cc331896094c6144c338496471a612c0190161303e007801901691e968de825304ae30da181c3031dc21e946078c33232a3092607c3030f4a303a181c3032265105602185f108293b863d2915f185e092c12b8c291dc230da8afc7a504a609248de8c4b1dc3028c76983bb1dc131ae0d289ea987730ec1298c7c986331ac6184c858d5a1a9c2e747a58f4a0c0c8cc830322ea46cc0d2916e8f4b0c0c29a85230f4a46940eb47a58a66148c2f985f70bda457c3c687a516f6461464251a5808a46928a4cb5303422c0a4c6d14916b1262e4c5898d0b9d46761828386a2eb14d42919000a2db2cfc0d18a6ca2d305ac5364c87a2ea2e3a631cc0718131f5c604430386064672615c0a31da50dbe0e481c707150c0e18183e918c50c0e181859f0ff214cc291836f0f1e470c8b485330a6a30946078c87232a0b0c1dd833486df0c0c2cf87f9061a1e0461991688607167c3fc85230a6646e43c7830d06061fec11c823f235245b41b78c2aa2db15d42b9838d183245b40888702a35346e42cf87f90a4614cc3c7830d047208fc02a8037038a0c3c8d485350aea0c0c08f87390e761fec29886fb082a114c04991cf015a009c0d891aea39f167c3fc85230a6646e43c787390d0a196c61548a9837a22a28e6c1eb00c5472e02a809098d7094c63551c9822202c28e3c249185d471600a80b8a37b31cc12a8c2e98c301048794c478b66075a615c3e5188e09241268c2b237a3182631c3e518c5470e2f691c18082075a8dfc063004d46f618685330b3e148c3fc87fb0dee1e3a8ddc60703f932166318229190946e62cf87f9236f18f43fd443d8a9610f28dac5ed046a46d28afc5330b3e148c8af51b58076075a8cac233232946ce2d08a05034227da8d8c7e31815305e60b821d185d46be2d0890f0346249a8d6c60b0401304e37b8ce0981f304c113821b181d304e615821d182546ae2278094a35314d42918172a34f25a40d0893ca34b05cc8ccd1990342468e0d18a4ea34316fc0fc8026a33f181c100519d87c20f9462e519b80aa014414751998b422a7c8cbc1ad14c130fe5a883f5169530968cb8c25043630fa8cbc20f040e30aa8cac60723270154100519183422d0a8c7cb57231b0684583518b960e46260d68a90a30b167c8c287f3230f1f8c60651858b3e2fd43ee8bf0a307182c0fe518180b607ea8bfc2cb0e2d3b862ba85731dc145f63eb8ba0988330bc1038c40a2cb181c8b24c87986645f461982051856083c1138c25190e303a8bec205040e086c10e8c3f190e304a8bdc05503fd45e602a81fa99170c1c1c54c8780aa31de30381fe8f4b1e9463b8c7d0f4231ca3d2cc8b0f4a1e8c6435177860a0e2a8bac7d70fba2e2a5c6c7d7171945ce21484e290c7218c8a851718a8a2f12899c5350a4644cc8b781a103460694527900113ed45be29a85a10a462a7c0d681af14c24004502516d8362069c2d0916b836e27b28b4c5a122cf069c8b1516583fe00742e7516383622a5a8b0c04d2295457e3c787f8a2bb182c0ff515b863e078a8acc04d03cd455e2ce85a1013e455a89fc27b227d455e0859134a2ab1b548a9c5fb0c3d454602782752295453e3eb8beca29b05ac034514b8bfe07928a4c1a11611451e3658feea28b2cfc0d28a0c833f28140cf89f6a287068459f5141822208fa89fc59d0b3e198430586c8a27b2054425513b83ca44e630f91379136210a89ac05101e1291e54b81a3148d44ce2d09131967e068455b4c5f8c163ab2619cc3318be087c615512f8ab21e42896c2eb05de358a619c21b045230ca895c5550ab2025a894c0a704f2091a893c06100b6129a823c6550c161bbc250904685030a04123512590e2206a68bd1251a2e0bd46a0512585c20b7c68351238d321eea24cc41909721262600c74d0fb61eda5fdc03702163f825fccbfb17f212e46004e518bd218043308e510e62173a5fbc4c3097a131c5fb4bfb896613045fd4e3b8fd638ea0b6c05302da43e2355c6ab08421292890c59908ca134433d840709213ea63e98fa8a23f112c2f5803d0825447629c844502e111e62a08478a237179c2f78788a233151425c85a6a22f151488ac5890b4d444e542850b150d444602d90d2a21f12f4347910d0f6e146428e85a71fea125a886c8f311ea221445384970a2e))) (q (q (ReplayFast.packedGroup 6 0x69c3b38547034216248d18afd15be1c9428287ff1606130c2d3889f1142228c7678ebf113a41148168b0906ea2baa282c7250aa624f449c85890a8e1414575874f205a0d0c83b88d3098212cc7678afb15fe3c8c0458e5d1611141649e89390b12151c0ab910b0a0a236c45385a7095e13042598afb15fe3d54045841b1fb203643bacf9b004d14162a98971156e0d640ab910b0e4a24f449c84ef0ee61dd493f86130e9a2bec58484e1011623142cf845b08ae3e6c20e88010806141477a8e4a8c2f068494e81a3034e293c57e8b030a8e16240388f3509862adc57585a70c2e1d3c1a68f64a53b068494e4f41829e0eb47a0529f89c23d4a94ec1a3034e293c57e8939127a151c2c485531e6a3d7c57588d311b63b3c4538f230b4e2c2426084b315f62bfc0458e5d9f36397294dc5f10bde3ba294cc72520593d7e0388f3502762adc5758f5f04e6184c4628afaa3ef00fc0a043f78f2a1d348fb400d87ee003291dc5370a4e18fc91d4e7d89a639f27f3c4611fcd468e0d391a2a52f068457d4f518b7619fa79fc5570b12151c8398f3f20ee04841f984af1ea14a5627687250b12151c94a527f86b249fa94ac74f0686053c81690771e7e234c949c42b11253cc62608bc491173ea44458f30a523229c88c528f8b8e19fa66bc08d0c7e335c845500991d2229c786454b80a2009a139c54b201106fe13981bea3d306148f4528d810a4a2e09b816ea03b121480e4c478082028c6238246880f1cf42038512a5131cd438b52878a7205da942c2a9055e0ac4509528380b603ba940c29d157d40562589014a4ab1aec92a43df87be3a1a798c58f1e6149fe30d8772a14b0ffc04590a4a4fb0ffc2a7880100ee115293dc3ff08ad49e62329238a4ef05e42c152738b9e19e423382450ccd40ce3a1857d0ada40cc2039272a4eb15f42b6850b07fe40cc939c5ef092149c62c490778a8e41da937c6b124a949b635e9254a4d713843844e5d89c21abc72e841b01a6036422a8405004d29de1a4835506c229da7d0c4b31f4149a63579264a4bb0d6492e5267811e41c2932c761077e40aa931c74f2139400620d84d720014986793816ea4bf023c73650398a8640e292ec6170ee5496e73a8582a0b30f0c82c480187de20025d4c35b069e2ea292cc1e923f1495e2f885e708a549563b083c70f9d494e3b083c711d549460f48236a49f1acc381524d8ce211da925c7610f8d492631f8702a48f09246b252458e9e0d243ba52438d620a3a920c7230f5948fe0f5823aa47b10943084e3989ae3972062c4b5018a38e291dc08d08b548e6357920ca46f172c3a050358b6240d291acdef05ea354a68bcd171a96373c1728d1ca467182c11e52318f1608023b2c5bf0b921d948f8522f8b6e16fc321522d846e330411f51af8b7e0fbc2e283f1235d3f962a18fe49ff301247fc522b813e03ba914c5e7047d07ee0fd81fd00be1e2a913ce2104a635f26bfc2531afd413603a904c9eef111c7bb4f318a863cc232cc5f10cb219f2912c5270a520cd20f7c5290a4e0cdc8ee81eea44716cc2e18740a443014404852178f2a485a90fc5b30b861cfa90ec1f50671486e2fa8eb180863ac290cc7610f99485e8e38fa8a3fb1c4c8fe521588c212cc34c9213a21a1ef2908c4b321c94036069900c915f22bc22b520f8bee0762906c4d90951482e2f7873e9a7f36ec1298d3ea4131acc06f84a883df07bc01340eb81d6009a7f6cfed047d473e0b391ce9fdb3fb404952078e46223a8f9d1f31b9148162598bdaa4071e540a4520188363f62816c74f205947fe02a8094911f13041fa888f0b4d47f62fb8740a3f7070c189509387261c943d64e398d26424a694ce391a5213e471550218abe40828fcc3bb1cfd47de3b883330f5147d631586351de947ce6d6876d1b9547c61f784f10a7947be26084b3161947b60d389269f37154c0998f9a99af335c11f51eb834e24928b5c1a722d547a616491e2a3cf14842978170a3cb16cc2dd8648a3c7054408f51e18a4214bc0b94f898a4e3e228e6c15500c5107e20f91cca3bf42c411f51dd8392071419b51db87ca0f846f84de387ca0f641f08de2a003116c22a85eb1d613ce602880370129312e1e18c4b1e7240aa499c94b129a009a3bcc9351266009a038c13b200901be037800100e11dce3b985190ef13c663de8f19212525c60ab900092df25bc4b88026a3b3055403d8170a3430f047274fbd81be135c7de50798afe06522c6c58d20f1279e0d381b713cd45960e29164a21f1f848874f1d8e9a3c722d7c5450b5d23463fb88d097f307148d04bf797ee2fe2730c7511cc1475e0ac8194a25b0bcc896511d8a4a44728dcc59f237132b62c28cac8a1317d42844ed18f2a3b4287bc60121ed41d63059074a1ff028c87f4fe982be3fa245ec27b1179421e1889086a1830b2c77947b98e9a1ee23afc4ab0952108c86041f1858607440e781f08eb71d7c3ad8ef51dbe1f2a3c9c4ef0f253cfe3918f3f0399475625c8419092d3cb63b08f2c91c71d344718ce2a3a7054c0bb8ed71e4d4746230849893bf277c3f787e7136d277e4dd87f313bd46e627883ef0ab21d5429e4df587da0fbc2df85b70a9e46e26e2cdc5049638426a7cdf523a20bb417b8d4ea3a337ac71082f11abd37d66fa8d7d05d23882446c7291119473e29f858f0e46) (ReplayFast.packedGroup 6 0x37526a9cd531ac60b646f74d5385ae0b7c6a952ff9bd60c746ec52fd81b63cea97dc87f1d9e4b9a97cc4a50952108c07752f7803207fa97ac5590f194bce027826503c94bc66a682131a594bbe3c5887c94ef29dc5d548978b0e225a976c7510fc60522975c119027d1d1e27784f30e8d4ba60a98fa4a5cf127424d851d1f994b9635992a2a5c71e6c3e352e195be06845a252df886e0fe268fc0fb2551341e68e8d1f05ee341a7a1cf4302fe474a743c7550fee404a446c58f0e52223428c8e868ccb199412350518cb6414296ecb9f0fd62e6a92ac1570eb2477291dcef524a947a631b862d1de930168f487e30fde30128f4cbe70fae2fa25ffcbff0fae1fbc5e65187a3d21fbc8c348dd8e6e154446e441f80fa107a6f0c53f1bc1478e0c291e29fff138491d46598eba3ffa23ec47d0cb116362a0858c9e73042c79c51d98aae47628ebc17f23ad41163e9904483e3070c0f850ef89de43ba884c7e1221139460e38e50a187056486152db860e1c4c3a34fd18a4a3f42520d2db0fc61fd452052db94761f8451a441d8c5a10742294bff97961f8c5ff5187a30e2fc296cc3c320554b5e3588f8496e71a3c5b952d583da08f2969c65b0cfd4b462f78746a59f1e543d752cd8c7a08fa965c4f509e60b4a782c5ed04623c12964c7f706e94b1e3ca87baa58b2fc43f58beaa29f453c5fa87eb17dd453e3f0914ea5871f5c54851e997e61f5c5f84c0d947a1fac521451b8696146a604cc0d0fd63022606cc070fc230321b1d1e906c62f1a8f4c4c723d14b063d8823ea57f19bc3d74f879d6a15547c34eef8aa23bba95ec63b08ad4aee1d99122a57317ac3814ba9975229e41a18a809e0f0eec93c8f06a403135c90052b78082436a937c79b24dd4ad633a8476a5671a248ea52b1945a2f0e25f8bc2a5534aa451684cb178d4abe30a86e8a55b38841268db8a557132425c8a30a55313242638a34a54f162467151e3859e478a952c6af0ffd47ee0e491faa547037c26992a188ca12a278bc72720590dbe1b7838920561aec82e435586aa3c5a91cc4ef0b3a119426886ab24714a56204850c9cb3167423284d10d56396433d86791e11416e232905a81d707b411c40e581ca03aa949c53700c549e60fb8292a4eb187c1fc925d90d622ca267c465099e409a92dc3c31e3d48e6890925a9e13173c73a8f08a0af11942689056a46f136482b5215883614c2903c62908ad3d260c385829e531c9c7a48f290ee50d8e26383629e833d0488c51e9897a2f0a85dc1a112713c0e29781551e054296210853ca0df161c90a5039898648127fbc1a115d53f2e0bc8fcb004d3dfe0a8813102e13d9e3478afe86770eec19d4f5f9c9602e27a0c51f11451d6e3ad87c89783131c2618bc086c712e45ed435b86b629b41ac8a7886b70d6c1b18b689e7f00b42ef81ba8a13011c2844a7585620a5c53a4a4d86920d845264f378a4e3fda74ec867108538d63a68f6691a70d541af836114d122fe09891e8912b155c85d4857842245823a5c1c9038e0e0a326c0bd022514c606f86b3117d141632688a4831f069c8c681a10a0a3d9429885430b1e069c0c78b030e962bec2638f0d186e3cdc451474b8a861c8c2c784dd0116155c8378aeb029e1d3c44a86131e5640e429c8f7e831f14147b285310e4613dc0d3876710ae2bec74e874315be4a54575818f0c362adc0449005024230dc1cf84390732334a0c7c4df0a861c8c2c7874b1e7e1dc446988db1d9e229c88c818f15fe3ea49348b088e971d2c3a68b090f360efc1ba87cf0d5e1bc457f84b91c693a7626f893d12721c8c2c78e9d15d6053c3a78f3f0c26186c55b8089200a044c11e928d026202b402d80269e7f150c27687712072234c46d8893114e10ac2d34e9d8a861c8c2c784ed1d3a3a24584874d0ee240e446988db1d9e229c7d485a7031e4a4a74ec93d0c26186c55b8089251a40144b8823f026202b418281ee90af141426f8f65034e14c404588571cba2baa42bc5570a861c8c2c78f3e8a63069c7b2853103422c02298c1a10ece141429888570aa6069c58185470b123d04451889d10e63d7c575874f15f6185426385af1d3a0d0c09d8ade8a6313742984f5f8aa63cd44b88adf156e1c9492e4f418b4e3c34257853115f5215e0d087670a0a137c29892750b3246cc27781a712722bac2a385890e9e2bec42b8adf0e4a0d0c816907711a612e47678aff240e167423286af0f36160c91c8fa3030e061402e85392216009a42bcaeb0e9e16242a380711ebe2adc46988db069a215c76788a71e82481c88c8acb15fe037c93c4531983604e409d850b214a14c42f49236a4eb06840ab910b0aa625c479a850509be1d9c2cc91b309de069c49c8adf156e1624392853115f649fc46d88a722322bfc2ce846522421aac73a8583214605e2298c5530b3213bc60d83ff011649d409984550a62392c400529d91de189475f8f14a40f2bac7918b08a3470d647b64e5d82ae3caa282c1a7253a068c28292071cba069c0d08b0123462c0c04584c3186e04840b752078a0a069c7b29207253a06842c485471602468c575872309c2022c2ab8f3f829e1d3c44a8f3f0c7e0d3455b52079eca14140d39207253b068457e520782ae069c79581a1234716242a38b01240e2bea7b2c1a31cbb069c0d08a4e8c2f016c10045058c2e)) (q (ReplayFast.packedGroup 6 0x4f0e0db89faa783162c4ac53bf836225729dec1b1121d46e60a991b8a0d71384835409b8eaa1fdc04d53bb836225324d4c73b273d25264d481b112914ee62a9850ca73f154c9cf5303846a4c0a8f8c7590b42057c8f853b78af215cc29e4f698a8a3da29dac65b22511a860d08b588d3f2f843498ba08b571a7c2d586a0a76706bc51d53b1a30e1fcc3f38bf49ee339ac2ab8f70a5b717dc96d53af808a075a9d6c13b18354eae0808c8e9e6704ec7994f8f8fa63e3a68ec08920d1324e9d58d1d02d6324a9d5c16702ca32fa834c23720d208fa9d4c153208541b688c841920d94e9e347934aa74b12f4347933ea74718f4384533b875e41ba808c75920211b1e79d818324ca1e6c363828126760e7a9d0c57f09214e7e09d8510a57f00e416792be9ddf04ec777539d82a646829cdc0ed1f21498e2a1872324c54e161e492189f734e147dc816ea1b3436484252ef838a070c11c48cf919e4bba9ccc1af13f5425e27a9096a72f1d6429e53958ea64bd29c9c58f0a810c263898308a72305540bb538f8eae189c3c8538d8eae1d4c825c70920961c1a28dc14d0a354e2e7628290a67b09141c650e981163cac99e816f02a243a296fc02f25bd362e10f8d8a8a83150427d53899a8232a282ac755266a41543e45387850a460a9c2c047081d48e62cc9238a707135481353818b7a19229bfc4af0e0d4df62f386eb0cfd178e16e85e2a6f72d943f78b5ca6df4dbc5d74f77890a3dda437c04310dd4c162f58fe2a27308642fe8437005e177488888a90ce244e21fdc03307f5045608a930491973aac4655379809a17f410c81e6a27708342fe804f22754dde2fe8dbc807b00f481e5375a4ba188a9b9c30d2109410e0448384911315543ac90428b1b22242c64fdd9fd216047ee53719f5614f2194c8811106189442c832909f53ebe34c8faea67f4cfc656536f8fae1fbc5d8536d8ea23f329b5c7dd0a8e12e49b5849910fe221444f88f30b4e157c3dc536b8a8e1d342b1855d02914da63a68fcc9f1f1c8c3a68f8ea11b165c1ce908c9f9b446434c889f10fe3b3c7e691d49113222443f90149f8f0dfc7e353678eaa3f6a777c73b1ddd4d961e0819a9ddb3cf47764bbb8ab23d0a042c08502e92bd65dd81b115e9346e0a98ed71a363c9a9b1c7e3075241ba9a4c5550f214bae2c384b3269149f605784dd1836225408c92eb015a49f479e53618a6e11529afc55508b5437e24290dea6bb07240e28330a5bf175c96f508183061e6c1e283889b7b079489b861c996b36f421b8cb48fbf0ea434c87df0e9a420237fd3410dfd06761e580ed0f9e15f42c084ad0a720672393c7271fc93c962c787231e4946de64a91b70f1d4d6e3eb8a3aa6b305440988edca58b4b143f387f117d94d5e11f823d039e07ac7e553558392071c1c6535382a60652942d28526a62ddc1598a0ca6a70aac1568a349393167c4e4535182aa237a91ac5b11ea13c0e0e281c7051d3b360a88f029c9b0ef47664cdd8c8e19143ac8cdc9b9f373c7268e0f0d9a38426e7ce131c321b6c70f4d37a112357c1268d368ed7373c3b7876b1c35373e713876d1c39350611082151a5d341e24480b685f3341c17c923485ef0bdc6a042e385c6351a173c2e705ba0bc46a142e79a960b9c6e748af89c218ec4578c96a69f1bcc9a0534d84ce1a729a5c87f1d9e3a4c28e87b69d1b1f843a68e8ca57f1d6419a4da380f207ac8e682930c1239ea519c597073a4afa4fdc9fb146500e676c8f9d0072051a640cc8103f6368a76dc7951db54d2634c8461221a448a9a3c3730b023fa29a2c7b104713ed67da85ce9d971d64765534380c207fa9a0c8c30f2e3e124fdc1b113f54cfe97d889ea67b055403d8e6aa6770b0c1c653398cf6173a99bc5e70635225e25990e5112e227a99ac7550f994cce3e182890d894cc613c86071d59209e2f584128e5b11c421983f88d9f13e41fd88270e591336367849509993ac62f58eb0a65f181c818c2c10402017c29e444b889640c25d2cba50fde1f9c5ce4ba5974a1fcc5cf486390c606ea50ec103092a2872996cfa507994cae058932981420652993c7f30eed4c9699281a7034206944fb5325a64a06c40d78a04a64b45ac54f45e38e1a090217dc5e305f600c40dd53238022075a990c5d903754c1618e9304a63f08240dd531d8b02067298dc7d9259d4c663578f1b20a540c62f586489003155c400802700f611526a4c051215d346e0878d0d82fe0652635c15501aa065244ac08b0aae16641ff8c1b09ba225422a8133015a20024f3c173206205ba17ac1af05cb06c44f5412b822a04aa170c9e718d6298216fc2e505be34341708d4885bf0bd416f8d1a85cb359469382e51bbd4c5e66a84371c194c562fa8fe286130c2472453138aaa13aa988c13721694c3e2c285870b162c6a5c3cb870fe21f9c5c44b87970e1fac5c5530d8fce1f7459d52718fce49c2985c1c3038a08da984d13d00dd1dde2a38776a4e31c949385307847e08e402a8202a60b3aac75991590b5a0902892c5d7086e01bc89283f89d1b151c30a8f0d1d1a1dc2981c03b260317b40ec519d89ea13bc0a3515b8ba617f421c86db0c3d44462eb88a921a70fe4435883a9bdf060c3cd8ef105020e226eec30b23393756869911102ba0672287c5530a1d354e107915a9a8f354c6a38ddd05d2) (ReplayFast.packedGroup 6 0x17f462c84290eda188230ec4ef082a315402185fd0db6187c30e84290eda405c62c45df89de177c98f8035189e1054626c25518a9177e27781e6805313bc01481e78bca177c627841518a900a60f3883f10ba20ec418852d0a5e077419c8d0b189a0c7c10484ef09ea4c7c014803118420f5c1b281630281079e296852f03ba0ce46858c4d063e08242778d031d6620bc6928f9f03ce314c2d4931f006a00b4627911f1821349610484ef0002013498f932118221794629911f189d342e16a82d92596310a681cc4d063e0824681826303c5340e626831f041216b46818c430482002c6854d03989a0c7c10481c91a06342e13181e09a07013c0268c1d1822152e01b84f109ea027c2a54cf18bfe45445fece9d0d392dae24a91511082208c0644b3d86be0d2459e47478bde1d1a3e2c35d16d51d163b387dd27610be63f78bfc85ef155c0478ec085e314dc3e284a485db1f8c9d842e785f20bb48968d0905e23492171c2e305ce351a171c2e305ed0df62f4874485db0be489682e905da342a1bdc37d06f5200e3ae880299bf046c0a042f5836a0bd40db89e49923060c82449838b12151c83e89dc925f260c0d8892e98bf10dc66f4a45813e0434250805b279528763cd925a942f09b450e49e9805e44424f1c02f22491cb62ee872c911f161c44749e18caa4df21fdc5e107f527763e98fc88ccb46bc07940ab8156199246ec59911b9273e8b780f2939b45d407949cb84f23ab42dd912886df1e6c1b749c59e063c1a3f4c59325690d563f4835493831f4c90b49ab8fd2424a4cec5431e2d266e3eb92a6932f023486348d380ea3cba19dc76306750d6e469835a931f1d5c303912e931300dc81746598f3a19624c3c037014647224c2c043082a123485f903c92ff0a1c62f497d8b324a52192cdd1064a37ca4a4c949040e083c97849499292086c6c549499a5a08a469840878aae021c0b848cd919a06cc64848cd919a27a2491c9231b4e09b4678492384ce0994681491f942e1f5c50a491d96ae246e5a8872316a924567b28915153e06d452249158362465a3f6c7ed07523b6a0cec6bd0339244e29f88e681e7244c0d080f2922724f40d380f2921f063c99247798e463c723b2c3e507b237ca0d5c5631e29052e77483110a1903ce4f1814b0b421d9c07981ab0ef21d946ed4779835603cc2d0814b0ece4ef43b2c1530aa63af43b241ab829606ac2e487670b6e1cfc07987f90ef2243c49e89ab13761c8c4898983035a4e7448c490f829617243b385b70e7e06649dd877902961c8c48981b1036a24bc9ce890e835703cc0d54913929217142df82590d321b2472349118d320ea43de41aba77e26fa0ccc1b112b103ce0c1814b0ece1714011801d078a1e6c75e8cbd1e26066429d8fdb1de2312c3ff82bf01e61bc41238def02160e341cf82ff0476325c4bb892b03562442449c3c503063f7c625451d8a3a3bc23bcc14b0ece1f444f085619fb6147629d8f12829b0ea4792414b936e23f4490814b0ac205349ee93be829b14742b089490b8a16fc4ee86bf0ef24e740a64779a352263c2df801d1d7a267410181b512464ea44be834503be363a2b0c9bf0a3b3e4c4cd414da792248a0a5c9b70ef223f4490891d1292052c3d993de829712cc2c38461130e25fc3a892130ea2261c28e84b30b0e1a3c0a58549029a169c0a4889f0ac2224c20c8f931229052e4c3851d1236151420c84b30b0e169c0a4889f1146158443f91d10a3e02f40a592e903360f04489491b930a4e7448f906b123526164898989234a26124bfc51d1d7a3e4c4bf49878742147425985871f2642a47a28913017a15242d3889f10fe4bec8e8868f122b435c4c2451d8966161c34c910d0f2a14648378fcd07420ebc85480bd25f6227c4e292110aaa15248f88f451229146625985870a3214742d38ff51d2524764a489c11d7a3e4c4cb899b130e273c34c83af0ea2272c9a587bd11e623d444288a70b4e145c2a4849d123a02f497449cb8fae27324e0c949097a270483589caa697157c2c493d69cdb022c7364f5980ca184c7ac51338eaa1fdc971510d8b0e1184886934b0f6e227c28c85a691fb4db447e510f8aaa116247ec905036223ea47bc58708c21e548874779936e4db43bc88f7226623f247bc779004600749ed88f6a6db06bc0db893ca30b1a3c3a887b6a1af41ac4c447798ef2248649089e3924e06c44b449218342069c49e477992923e4c4cd93df1d7a1de44c98f930ef224f44df89830ea24f047e681ad123246144d047799d7a3e4c9e08017004a008c00e892103624f1c4ae8779125e0e943a887951f9a4bb44a08549230a243a4cdc75527ba435c7784921a78217142e485bf0b6e25644cd898b035a24848dc918513c64db44e253dfa7be1f8c3f789e2a7bf26ec3eb89bea7bb1d543fb8fda936f25540d889b6a7b74ba49ce80f2a7b3275439189e2a7af273497589e29a7336c41298d389393155c4e44909836e24229dec1b527794f568718ff520294f4e06d9352a7a3069c0db88fca79f36ec1268e22a36716648d9496d834e25b27b5c7ad1d7e3daa9e6c3c906e6057c98e53cb850e03ca447c53f111d4f260d6895ca78f12e425e894120d6254299fc4b9267d23de47b81ad11f50bde6a393c705ee0b9a9e3cd4705da0b9a9e0c58927814f1610e82271aa9)))) (q (q (q (ReplayFast.packedGroup 6 0x3f1242dc1a116a9215e4878a9e824f049c5804849835e281a41bc5eb0bd23ba241ac1a7153520ce02785fd04ca36f2417c5f71de920ae0d38a9c901b3c9c0b847a3808a4c023a3c5f321711d160d38aac8e1b06dc50046cf87763b2a073c3c101cd1a1e31e80fc822b099c08a46218cb61a12097c267025d13c60e384f309e2196c7ab45df84260df2131c2631aa50f7632a8fb686cb128437a933285f710a41fd41e38bf61754114876d0d0d0506117917a825f083c18e81158bfe078a048c20f063a078a014c1b115dd002e0058c27022a46d40058c27022a070c2a58c1d005204040a040298016309c08a803b01224dcc62c812f189e314c277852d0a4200a46108c450f1e13e4179876d176505060058c27022a00ec048937318b2314c0978c4f0bae13bc16a830b05fe31146108c430eda13e4019870d13f61b3c088843118a104be629800b184e045401d8091038613bc296852f0a4220a42fc844918a2152c82781d726e6307417f822f011a31643c78103188a310c19b8c3d0eda0c745154115988a3044048800b184e14bc290812f184205d40b4811518a60bec020861d02824dcc53d82f318b10bee08a8c531822002c6138091025e30840b485210a5e05d4277852d061a31643c7876d152a13e4627861d105104be27784f50a5e1484022830b0bbd04560058c270bda304411380910082470c0ed8eb704620b5417f8c21187a310c0158169022a013418e881110b601a415783648123002c6138747105e312441982fb0016309c3a38c210af615e4622809118a646d46088169025e20d2048cc4509de31240058c2707ba095c62a8415189e08140e1852b0a42184c2eb86210a9608bc60e8c3d0bfa0df4421889b012210a4229861f09121cbe365868281230f74102800b184e070c2a58c1d045e30f41be883f10ba20ec43584ef18921d1c12b8c55082a313c16a872f0862314408884891f7e1a0c0b186fb01211cbe2778c490016309c3a3825718aa10546278c210af615e41fd88348c43184c6228c210016309c2978521182205d430e816902822a121eec2fb0016309c3a38c490af615e46308c550f4e20d217dcc490e8a002c613874705f60c1c31042fb989231141ee84ef082a313c0058c2718c23084297852118b220dc27c85e1151605d4102874705aa002c61381c30a9646d41178c1d18a630f43b6837d11961cba097c00b184e31243d38c5509de105462784f905f600cc63082050f46316c3a382d5025e20ac406887110be3ae41b5846f0eda1a0c37b8c52906f059c622483599163162419c3dd188920be2bd857922ed1d1e624800b184e42c43a2c25718a91cb6297852102ed1876277852b0a42116422d84851ff1177e0bb814486fb17f497942fb83123122106c5d9041a17f430f41e784ce215a005c00b1889050627782fa81fb1d148c3406d886e27a2005c00b00d9024607e8c5a806310dc5e4400b87ca086c277852b0a5e14840188c1102ee05ac082809104aa315420a800b189e314c22c843714dd0246608821b039608fc626800b801630f4303802d03ce13bc20a85e7189e17940dd8833106a217440c836b00de1d9c21484330c861be46284031801630f40e2854b183a04042bd852f032a13c402a803707ca086c01881e709e613bc12a8c55082a313c01a85e5037620cc41a883110ba21a442485df07f211bc04886070466179c1be81ff0b9e113c12c865518a20ae436c8c5681230f9462981410122058c8f0836b061e1db462c4091806e14ac29080970122044422941418c3a050436dc08d016d050601b84ef09ea0504610816714c60684528461d811202da2efc4ef082a313c01b842906fa314c2188c510b5b0444683437d80aa181c11991950bce025c32483190c390bee21484370872313c80e8c508483012c07f806a806300a461081670052478401840fd8ede0f9c1b5403183ce002c61e80311822086c534823301fa1d1c6264031805230840f384ef0a5e1484032822102d205d453e803118b20bec27c8835189e206407e84ef0086209c7bb842918a2041c03740fd98b214b42908c530f1e1db453f403183ce1484014852f00ca05d46108169044229a4018800b187a072c3a38c551e7e20d443488190482307402580fd00d1090662a8065038a15e42bb84f109ea016c04f80270086313c3968c51148a199c27984f109de08fc960837c83cf0b541778c21005300fc8ce400b8052002c17482d918920db4621400b89de079c00540f5891213aa005c02900160c74621836d00db094c624400b8bbe01b46278035106a20644178eb31d5600a410481dd03961b6c41b800b182201348ac81e10bfe315c07a8265183903d66088c4f048230442bd82370b5a03d425086f30d8a3fa40828a0a8b5b3044627852b0a42314422a8433020e283a120c0fb021a01ac2198c50801720dc00582651202042c60e400b83c607842d6800b009e090460e8c430392152a480c52d0a5e09941338c1d18ae01442a590af094247746288109120120de12c81e303c217fc0278c570512307236dc1dd0a5a14bc62985fd1f3e45640278c11183a152c8ee823912e518862bc857b071518760b1876706d101b641b889b106a206410484ef00861884628861d18a6447c4138c11085200b4026816b00d9188602184ef1eee1214629921b081e) (ReplayFast.packedGroup 6 0x1014288519781b638e28c3cfff116945de3ac8551236d29ae7ec8a6a8a331a6428c9362a2eb49548af88d69b1b129c0794325864a363272ac63b24f5057606d83c11b22066c72a815d1e5e0a2e0e281c7051545be3ac8ca0883b137420e512d9d5219fa892c0f3216934366868a6aa23f155c9335111811613849af50d981123c741c250659b1e0fc483280f294330ea41d28a18a1af188c84c806ea18f1a6499f50bf81ba4ba201cc1530b4215648e9803902fe323285cc15500e605da85bcf9312291b3e0ab86ce92e714f43c5934285c303b44a6403982a615643ac89731db200e47bd84f502360b826e9c1df1b51314675e89149123224427d43c98fea1fbc8d841ef82ae1d848ee83c91ba6066c62880dd01e607ba84dc6af1d15424e70083d51be1422609b80849e5b057c7965049a646091a6e9c7610792374a698c3cb033a42840798d30833b0f2c0ce80ed209141ae8358ef0a0fb0f1472d50798f9a1f2c29d931ca0df0f2c1484fdb9fb641ae1e290498a76066a1c6c3c503060e3281ec47b090e160a43ec01b02a221f281dc59f24aa457c46846bb8d7a03cc35d50179dea400a070c3cb01c1400638c8c569cfb15ec0ca4be58c960cda5f1c0dd1cf91f6e35e92d883030604074802686570cac0d88be286570cac0d88be4865706c43ed41ef92e21494802808902ae3b5c94681311eea07bc013832b01aa018a4a6c15326c91f6e8008be90fb60e8c2a390e3113e3b3c4a681a117322d447e28ebd177125365e8939d129940065e88cbd12993fae1e290a89fd33aac4544e5f81da397a597c55701164002596c09f02252cae73a933d0b9d2c6e26c920895cb1d5455ed11b1dc1295e3a8933a93ab022c7b849d39bd609546a549738b4249548af8bba81c34284070819a929b06c44a5c1a116a11f7e4ea89d3004d100601b809286e70f244b9837287473f0458d8a5707462c049ce840087472b4c58083a3054a2ca21d1c3a30fbe3af455347df834e2c021d1cad316022bcc1d18b2f197a10060d38aa6874706dc3f187510746252c4a689fb09be2af459585470692069c553818302a63b5c9748c6b017a037458f891126d61f7c4788b0f0c26227404584570802009c45f8ae525322cb255ec1a7154e4ea414e8abc9fbf137c7b04fdd9aaa25227e2c7e11cc13f0652b81a11f8a3f027e4c67926713f160d8939d16a13f067e081b11d7a2d427e0cfc103622e645a88fc5197a2fa27e2c58b27322f943ee8bb90e9e4ba406e8bd91f9a3dec5e24fc183622e645a88fc127312d8614b8b609f834ea414a8b749f7f17b42fb878e9f3f30ac69f4f6d895a03ca7b2c1571d964afa7adc4650d7a3fac96c4f5789b649227a4c69913b93cfe3aa87ce9e5f02b47ad4f1d8a7614a431e878e984314e40cd4a5794ae2f446104f17815e3dd2610c1b516012f460d68a5794ae06c45454b1b97a206c458d4bad8116308253fd29111e925e61418eac919f0cb419788ce91ff23fc2648978824f144c2ad41238246049c5274a7194e21f12535c0dd1b2213645d68a7f06a700dc08943419b2242cc089433d86820d4c19e8a6a86832db41a08a6c9e0f4b0c5494f018fae2df277ed0a308ca3ada538c35b06a60d445384bad81ba2eb429c8d4708ca0082740c1b512192eb606e8fa494ff037401390c320f2428a3e2c35b14fe1f145d64e6b840e36f269cc74f0eed093e69c8e81049e39aa740ce811ab53ba60518e849db73adc8cf4ec18b6a4e0275cc21306fb0994751837c9d6f003c00c80b89d2701342fe909a9b4f36dc1368cf29b230fc46d342bd857a0ae26aacd551d26465410d82071b2135566aa8227041e329c8ca8d329d673a4c6aa8227194d3a4e10e821b19893a061258d389cd709246d84d3f9a7e092c9234e4787de0fc425280f29a7b34dc844824b04ae34f26f9c2c9018137461f783f101e613646e84def8d5a18a43834d538146354a6e8c4a505021acc05584a69a6b34d46a582491b5534d612582531a6934ae695824b1a5d36f612982491b09369e1f78d4701e5045675181149b1f1acc0798c84804300848e24d8b803e004c05c4d53806e02e26a6c2651b09351e26c84a69a63038422e4d2d8fc2438a692c0dd2419342e01b89892655340e2a385a699bf00ec8da90850635324601d822f03a5322e86c8ee898b71e2c77c894898b300ec0e94c578ab23bf262ac5b11f8119162f686448c97181c8bd864a98a71d549a4464b82ae3e74735864a98a33f744bf819a989f04ec0b74c4d8f2e1c3c3e747b98f2a46f43dc4b41834a2d02624c2c303ea0cc2622c5990aa23ba2621c227043a353261ec3431ed9309e0d38ab68eb71e6c3ad4c218aae3e5260ec4c31e0130461d292ec96c30ac41548b6085c3233c19b419f85c206cc0cf4bb38286337c18a4ba3848e02ac7a44b6f956a0d7c57b4a8394f63a045414aef9c963a12541c35d068a2a0a0cfc2e1036a067a54ac3c5192129f6183920e94f729ec5368e8114e129ee53d8b6d069e2de253dc3471d022dba41cc06910724582537cafd036a294a534d2971695298e2a884129457154429e4a0ba5ea2452503d2dd0fde1fd45d14a0181e61b0c81d86be93d308c44bf47998f2e1e6435d90b692e71e5c3cc8edf216d2586817800f215d24060d08960919706845a441238252048c545485f8022)) (q (ReplayFast.packedGroup 6 0x388c0528cd5279e06f470a803d20ba306412c827f1b4204ac70e88a9226e456a095ce011b4217b48278df1212639fc18f8aea807b33540de8e15020e1b84010846f18f631f47128e470256122c23f8e911d42081401e8e1d0ba610e436688b111723aac44381e7099a3684680812d06f607c201ec205020e31ec63e82311b42079c1338eab108e00f415c41bd83863354010846f090a38340958e250cc2417460c828104b209fc6d08d011c0201b407f8e1d0bda1bcc300904f140237c473f909309a60c7c514412b9c1a177466a802108de04ac70e822b262e4b7c92e86cc82571944368802f0bba0fac010846f0bda470c82782311be20b546d081bd03ce17fc133883b1086203c456882510d6219c33b83f907fa1a6c38e843509ee163c713889125b605a40958dde814b3354010934d1aca0874016846f0912123470a8e0d020e179421983f91a7e21c440d824100d6340402693b51b4100f61bd9092804326ac2558021014a4d5c63086db007926ae0528111016d12ae01091b5014900866b38e151aca029401b80211c3a087c01e80b7017202349008ab8807b385470e86e5014a2fec6809357007a38342188b0b162247bc38386b3185626ac5664021814a2fec6b38e151aca4d5c05b8021088a2aec7738d011c2a389425586d9263d2aee052808d1a024d5c3758e8b1c4a12549998aba804302949ab8d671c2a179c5fd8037242a2fdc0108fef2647362c3af5215814a2fec68080371ace38549ab86eb1c4a12540108d8b0ebe47bc58c4d67a692029258dc1a7155102966b38cd526ae43fc0208c611b763ec468080a51c2a2c6c84186550e0e1a0a841c5f30d092c6e77382311c4a368436c8653092a3a72052c0a526ae02dc2708682814b359c87f8dbb26ae01047d88d0104be02e405280b719aa420c70a932316162b3426191ef16362c42841ce991a02318410285f3267e38949a18e1d0df21a0a6b3ccd5016e420c99c8d6708ae010c7b98d3e9acf4ce470a8d65043a4d5c2f38d3f0042362c75b8d67014630ac32d80270d02010c845921515732ae42598abaa67310a49ab8d65043a00b40868d010482204440d8eab11364ce470e85d90bbe455499d8d3ea1074cf470a8cd526462c2c8f780b726ae34fc8418c2aa67b02dc9ab932b021a340499c933d1c394d763798f78a6af4d3487f93cea69b388c12a8d64a6971b941be5349806e044486d8d3e99e31254678534399aa383498b9098a67f1bbc7f75099805e175c120909922a94cf66b285d919aa087401693170482204440d8d3f1d56226c2ef91552677368460c8e24a673179c37c86810cb634fa8d5c037022246aa8f1cdf123b605ac54651538082093486d8dba9d3b079c74e91e28d9b1b348a95333843637c27bcc601046a3de2995c5f11fc54c8e21c84331c3a4c14706531f892a2c8298ec2271be126ae12f8dba86670ccc4d553139e4a27ea73cc4a11cf141e61e586b120f14bee33492cea44300dc9104f679ece2c22978d3171c394bb69768acb056e27c2976c2a7054a27da96ec55915c94b2e582872316012af63aa931315794b0e2c992cea583063c5304c3f987e2d3295fcb3f069a2d2295aca8b0e462a3a953c0371fd94a6e9518b4ca52f4a6c8965295842234ca948c10b046d49ee055837aa4f30ebc7fe52739abe0b646ec526785de37aa931c11b21d53c6678c866f0ce22f5278ccbed0cea2f4a487c18b121d1a3e7668454896f12dc348868f172d12de5ed86991735030e34c84b701863c623dcc3af0e4f165c3dc434386861c9a92dc46509a6428c797524984621c0a332c0f301ba3644332524782620b147884775a2161dd290bc989013e3a3c11b50ef816e166487752138b32143a906c795146511062208642a4131ffc2b089149fcb04847f251fd87ae3c928fcc3a11e8947c67e484908e4f1644094872681db1194076510d8966443237fc7f70dfd478e2ff934c8ebf391c3af4f619dbe3d82883c739220d260e3f389829f1f150c7c751e18792453a8adc21922b547760d891ea9dbf0fbc76f438d8f360e328bfc79d22fd2626085898887bb1bb41ee51d3860e47f28d2c55323a53dde0218f76a2771aa435186af01e6173a641d30b26ad12c62588e648d8f0ef43634c8199063202457c205115d3f2e3a58fcaa1d34c2c96050a58b1e498a766c3ed21d11bfe72386fe8a6b14d476650658a8a4f52811c5d9227540366c7927923b9321673a8c8524e53e2624a827519e13c7e0a98f3281cf3eac073497d827a25f260dc13323c51d8e2ce8763214911a62348c1b07fe136c0998800901b054c76b880c9dbf16dc2e490649893054c8114b2b87de0fc47b647998f323c7a39bc7f70eaa1cdc3988edf226507de1dd935d0cb20eec8fc8c4903ee05e459548dd82f223727c1d00d1c712cae16191f9077607145954eef8eaa1fdc7c149a98ab21cec09d8eef135205bc7c491a48f1303cc26c8e468e6f154439b86310f1147766c7938aa3631cec8d851118c7644428e9c13912f9472688391c4a3633d1c8d851c5a18246f635d92d8a36f3b948054c2184f61b22076c3c101da30842534eed8aa21cec77640e783060f049aa80e6a3631cec09d89a91dde3364882831aa35f1fd43f78a3ea3531abc7c251a5a20a1e3a46ec4ef11ba16647dace751f69395626d8e54a33b) (ReplayFast.packedGroup 6 0x332c0818c8e984308e43059306981710dc1204c078cc2182c6104c03a54e08fa3dacc03053a1ed2601c69d053e0faa5ebc03b23952e265bb87ef1711276e4d987ef13b52f5696287f30fde301a491cbd717a90fae3da8b7b0fce2de2077c3eb0002248c382870101de070c26880f316164d044d5452d8a5a15e43e34a2194421f9c5114bfd878e4862366c0a70d9926ae4d58bf78fde1f8c59d4bd78fde1f8c6014bd597aa1f5c5eb4b8ba61a2ce43eb8b3696170004521c3e9160a1f9c5834a3f87d228f652781b313ed271604a80990ab24d42491c9230e020faa491c0b701de43fc1f580ef0e0a043449191c293572c1c3eb8b08924709840008231051e22ce1f48aca915b19447c4443d97e22f9c5e58bdf087a2f52441c22b04223662432c8651952219e1078cbe90cb08441138d888fbb318c3f387dd181520f651f87e714791ed63f987ef171513e663a8c6509f2308a3b5c7ef0fe6290a34eca390fce28da34dcccf0f42334a34ad17d173d19de33b8ccd044e37a233bc22b045232fa327c1052755176e6ff87a11bf913de6f58463849a36aa130cda704c2097c67f44359b66093470b40b3814602ca077c0ef0002118c21a81bd040e13dc08885a51ab513de01b8e711a6d10d600080ef08c610d41548923104a081469b89cb0c9e044427b87052542176c5908ceb092a356a327c0371ce1176e10f851f84aa385a27bc1110e0a4654303917b04ee355c90c87b517dd118e0778463193a089c6a5446381de087410d8cbe886b00dc7b98d36885b042470843eb800220941dbc3db000103be000882501de1c141ed40ef81de34dc1db898719390ede69b8255130e333a059c037022202ca193cc9d04aa333a077c001104a03bc38289c5000203bc382882504aa26ac000414f87de3db2077c001104a03bc243847b090a11bc491814f076e357c6ac8ceb0ca2177407f826d064e34bc2ff81e71076210c75588ad10ce211c33b869b0fb20ae2193cceb04da0c9c26f89c4876f000412a84f701fe09b41db8d9b0ed6079a1dbc001076e137c1edc3e916050ede13680ff064f000469b89f104ee355c1ed89f6829f248c3d28825095e34dc051810d029e30b46af83710ca234bc41e864f092625820a7c9230f4a209469b80a3005a09546388c6f1c0e17941b88d9b03ce193c41d849310d60fe4216843512c2079c41f886504ce02f413e883d1aae118c34a83db1f76220c1dc83b7029e0c9c28f4371a2521b340c185da81df000469b80ef06e2373c03289231166357c6ae8d5b0ca2174c2fd843922aa22c4755889903ce06f41f58ceb04da125434e48b380ca00b412a8e111c2e041c21c85d922aa3a4c45c81bd1032090427b83eb847e272a1b8cd370146209449183711aba0fac6758abb1cd235621b8cd3704aa385c2ec85fb116633f407f826d1576381c1f482b910960aec8aa837108524c547104abb886e4262459c5d904aa00b408690db007e010c6918e07086e4554459883124ce4c82366c279250503be00080ef0d9a013438288251246079c4208819161609543288d5b1f122aec6754b0b9c22357c083802d00d610a421993051c0d2aee13380011a6e194441e8ad48d9b000407787051a6e20940de8abb00ca34dc36680430226436a55dc27915aa0a5c5814ab9820e03fc67c49ab935637aa4e2c0011a9626ae1f38b0281df03bc000882507d621a2491ce1f04aa358241ec5ff04b209f48b0883d1aad22a62ff8bfd22c1221e0e38e7490d307744348cfd1246387c07f876b22a121a612a8d6119d6079c13380ff0ed73aac42383e90571193e69b876b1c3e079c1338e9d1086193c43382470b5609f43da8d568ed709546b086511d3903be00081bd1eee34dc07786cd904a1dac6ac8d6119d6352c01786cc81df028c086805b01dd06f60de8d2e81df09e40968ebd01dd209636f86d71c3d203e4fe8ad505462c0a366c04b01fe1b323b5c4f7009600b407f82551bd6387c366c3e704da00f601e82b889ef095467e43eb821a02da0dec2551b3500f64258815229900862f280350416013421990d322950006010846f007a13dc1f58e150d9a203c01d85f30ed638740eb8205045e3684000848d1c1900062fe86e50bae10c430f88b111663aac43585df07f2340400082810379079645888b31d5621ac0f2800107f1203e36683eb1c2a13dc0108d650ed638743728d3f18320a042468c2b1b42340470682590862408a3b5c4f713c21b361f58e1509ee00f40108e251c8e1b643b5803b0be646d40eb8707040a08bc6d08267017e36ec32986cc8ed738942378c7b18fa359469f848d1c1a00d42f2871d1c3a087c21883f924ba455238ec48f09020dec61586c113120a4a360c5e7038e30ac02a91950d8200dc0bc89c487d70fac27b46c184664cc227bce2309ee387436e86c10e12476c58146cd99e2262468046c18b5200f22f0c5f71b1d16a64c393ce89ef4d348da803c899b113c9ae44ab86ea1b02052c055046646aa01ec02119aa029401e83eb1c2a0ff6083846f091a3184706820508660ff470e86e525be278c43488b90c4637c43b58169210e349a1fec02f040a08c46f88da1009a01ac40888131d5621ac1fc85a90bc245647138319063a3a946ef43eb891200820f8c285140106f60f2825b1b7504ae305866109420afc1ba86c8807b))) (q (q (ReplayFast.packedGroup 6 0x6f611a81bc9d47219c11e8b6710ce08dc12d8d9b263e093485e8d84941714ec949486984ce1f2675181e689d705a469144e981463a3a24fd1f50f8d096e43483b710ce4cec12d87c9104a28946e782350c5e18e4320811109d234dc275859d093e19842438ffb09e617248f0837b20a91f2612d886901de06c4433934901124d7212dd33b10d20edc433935b04b620945128dcf0c0218e49ab810d258a3bcc269904f01e6478477a87c9212633c450386b707963b945054ef390ce289432088251b9e138c87f8cf123c21af4503425ba6b64cec43480ef03620edc43389b3046e08f4020862f0c724d5c78c80ad209e478480b8ef50f92202c1408289241e1694086825b1b61202e80b93390b9e3b94779880b1e8e0b3429291bea673198435b93389e334cec4338869047a190411b935b21fe3c64271810d19e2483c14786bd23c14d760d68a8c9e3303bc0d88bd30c822f1c2608f191c214d6e99d886901de06c44339349104a28946e7864109d212843279350a6af1d548f053518fd628e29a4c869267b4864077533b90d22d9a99cccf1241d4b7e13f905ca43306bc5c64dd1836206b44f54869a43221a43848111266521a6434921910ce18f46e890bd814642f487f4dd190d2219c31e80412432374405c84df0e0a4c3412d85a51b61490e678930c9ba3219c31e809f248521a690c886710d22c2c3844869a43234dc6e880a3076e219c31e90bd1b164b7c859820510d20c9a96fd1ef20b942f626f90bd0e09486696f932100821c0438483b710ce02dc058902f09b6006401180a319e24ccc04992190d4e1ab498691b719bd4cce11e8866a64308e443352ed9fb64c9296fc86725da4b7a98fc86725db0104976530d81fa1ac45d252ed8c7a485c05880a3248703f4678924317494b7e69b80a31e964b1611b886692c334dc051863d0c6a0edc05b80b1002e1a7407e875b215a193c13e8960a54f10dc9ba92dea5070c6c5b352818b4a383a933c1b7035e2c0a92ec5a51bcd486634a8e87174927c650d81b113e1483e56a81b117352e364fe81b11469219e4338da1171a483c70e821301de06c471186dd16ed483e433920e812f025c8a9c05311bd2e3690787090b52483c70e82131c46174c38486cb19aa4d348a980fb24d6137c74c8e0d262e2e328a9d20f269a335438480411c3a388c8a9902f1a01454e8a9826508de121490ac06d1c19483e7118c8784aa470c6b2486790ce03bc0d88b8f035a06845368cbd167d2e360178e929423321c3f38b8c941f283c48f84b90d5e28427bec105141921a63658705021a21a24e2c77d0f0a3df44e2516184260844666486790ce45846cc82291b1145864328867236a458285ed0bd23df1ac407e486790ce081c109820f1bd246d46a551cb835a3c1a8bec1af1471219e1088866a2c334bc10d8d88a24f15bc9d04ee7842a37aa6efc5510aaa20a26d3c1b114b130260b789149713167c01d8da713892afe5bb81b1157d276689389d88feb1fd45c44bd59dce06c45bb87e116f92d9e6ef8bd48fbb30243ee4b6596ca1f5c5b341a983623c1c0d48d26900f11fc403498b8b96171c4c587ef1301337602f8cdc8feb1fd43f58b7aa2b70dd483a40998f22155404c486d8bda21b289bc75525c530263f88c08981b1fc460642719b2e36c41388e12a24f1fd43f589b89a83082c9c48d888417449c1058d411a95449e64e8209197d27664ec87ef135d434e5c7933507d53c06232912685f3132417c8bc29a8732c489b8cd0905f070c4174d19a1a6456c6f482091ab90be63f982f89a133424702843919913426218843319992e3e5c787ef1e010b6e16c8d4305b6342216cc2d905de34628adc21321a508961128d5d193a08b46a54225844a08841118ccca2b30d6c5388357151d08966f48225197d452e293936096c72d8c3f38b64905f1d54801831b1fa218444174ba7a71e080a5c7cb8f0fc62dea34ac6950fde1f8c5d3513784e232a2515c4ef1455443e79c84d51a91434e6cc8d2f0446362284cc4ad221e1392849c6610c0217b445986c287b70f6c3f587f5160d408e5838f79836a2972444cab70fde2b0a3dac7b511123082674cce904ca343a773cab70fc62b12585c111047513de21a876f09ed0ede0e181c71a6d03be00080ef0dbe37ac1f383b6947f2b549408b02876f1fac58340ef81de0eda459c6bd01e6071c13f9054901f4bb440740ef81de22cc35889ab000122ce51f88b3161603bc00089ab1dce3de44e686a90d463eee0ea831a9ef3070c4e686a911861a8c0ea90c11df53db63988c949dcf03bc82e8d36947f00044598b0b274626ac743810d1fb62452459ca3f01de00044d586b111663b9c151829d13dd28fe585800113563a1c51f80009dcf2b2c55b829f13ed3a769658b068bc3070c2f044518076070c228831b1dca483a228c03b03864c047bc84511dca202a745cdb104b6365a6ffd1af1469377e3fa92c49b9f1b7c3738e10944b1b7c3718e16944728943eb8a229b4f1d5475a4d8f97fe0fd4602458d97fe30142c68be10fae2f7a0eac1c31dca07526b3c5a126e135861f48d2705321a526a6c3e91a4f4d6c51c47b598063d8c610476b8f6a2e9234ec76b0d3922f61ba88bc99e333c4679825b19dd33c612f8d4c99a7323c12f8cb098c718042f686488e2b1c549db4ab99572) (ReplayFast.packedGroup 6 0x59c0778c19001e05940b381d5046238747128e230ca203bc38085d30dba00040d8844d1a0209e45cd826b1c0200040d8812d077a0762226c001036226b44d889b30462387471285fb045e335410281c504da03fc9a1920f057217e40f6884b11561c2c76241d5801e05940778167183200040d88e231c4a1b440ea8b7713964a146808c87052a3874907822b21fe335495185a917b6125470a41d59c46321c3804165801e4d32095c5ed19ba46ea077c00f279d00c623792a6801f00c40078167038a03bc4128a251b9e04ac11889e90bda2d9c43684d723c203cc82a8285270e192c1db412b82ce03bc0ea882481df059400780ef0362059c09591371cf23f6c0ecc1a116a5059600791e0806305940b38031046228940ec4031806207540b344358c1609ec39542c78c0e18344c78d5118050766007933c82cb059c018897f001e05948c1880b23c10596018816704f634dc00781c502ca28946e78b670bda3bec4369357089a47843c687330d7505960b3827b1a6e0a14305800f01de06c40e28b77136604ac8f086b70f3211442f686768257003c5b340a5a4ce28d2018c00f104a4cf2007c00f0e1204ac26f803121fe07640078709228204aa018c00f0e1204ac26f926b014a059435780f30d4607640b3860b01de06c40e28d37045e010474c8a45006246dc842900a80634c344e1843509ee00c4669412b814a0594358800f0e12059c163812b25d90b1e052816503b2003c384816701de34dc1178a450c9e1a747438dd082cb0764007870902ce029430580ef0362059416384d924d6137c6038d37045e010474c8a4501fa1a54491900b1386363c39d855120221e441018f3700363c1c09f8c92858f05940ec800f014a0b1c07e84e90f690b1e0ec800f0e12029407781b102ce34dc1178a450bb505960ec800f0e12029434480ef0362059c0e2827b0d4e1acc69b80f3045e0b1c93584df1d3203f4491900b0bee17843988ef71b1e16348098cc902ca3c1a163c16703b2029413d8d37045e0a1c32441d982ce02940ec860b0d620dd40fe41d9801e1c240b380a50c16076413d8c0703fe134426c8c0e83b3059c052897f001e1c243058d370082113c26c926b09be3a6416381fd0d9216cc0ec80fd0d2a248c8b78d8f13851a6e0c88b56858f0294353816712fe113c6c8800f058e34da227cd3702ce02944bf800f0e12182c07781b1089e45ec0ff8c0f1d46334c34a464981de06c42edc64f1a4d113e05286b301e61a9c0b3800f058f182c7dd80fc801f029400781670462075660c8d36801f059c052897f0de6182c0e2844f0d621a8c4e78c772376456c0078061279a34dc98085ed1dea44ec16384f303aa2714631444f814a059c7a3844f04f644fc330907518ee459402f865909e61d744b9878501f9113e8e18d36887b08c42278327807647fa052c1670e021c140e280a51e320c9c3c484df21fe192421e863523ea1d6c92582771d6e41a221ec6490e02059c21e8375237510f619387890e021c140b381c50c924d3c27083eb1e3225842f484df21fe043426c80a501de06c413b90790f9a1f2c293856d106e10f434d85db1db61e8448e819119f93b6e10e8d628c931c0434387010e0a0c9c26f81670c923adc63b464982ce1c043828f470c0e0c9c2708649014a3b6c97e89c89db7059c3808705064e137c76d43279e32059c3808705014a13a4193905f1ff609e41ba922c9ff7059c380905f0e0a029431e8ffaa0bf0c9c78c81670e021c1405281c526622cac9a78ffb8c9e1a724b0d3311656181c0e28ef50eb6492c13b91ba864f3c6427481670e021c140528961064d3d1e31880fc864f3c640b380ef03621c043828327016e3a8e26d8b8f1d46349a193c4e9014a0c9a78cc1670e0234dc779c23123853a8e0338bfe9cf30dd415f4cdd8c0e31dc0308cdc9be3456c39540999ec60262612c60b25ee417a4e4cf9d122913ae2758dea845b08b46f549c593922452459d12b0f2122a61118dea90cf271462b480ba79a4c92402cf63131e080a2eec00f18490ede9e6891484b71a749a08d4c837b043490b416782ce06f470e8e230dba00040d88da110ce08141db825b279e13a44c480fb06fa34021dbd333037b059c71181bd0dc238543688e2510ce0edc31c862f0c7a096c9e784e921fe198482e84d311661afa0dec167037a219a1fcc4b911510ede0b38e2310ce08140de86cb0da21b847128e150c023ddc706825b046a335473d8429076e340473c93ce876f00bc2ee8241102621ac33883f884b7059c9a641bd800206c46d08e23037a34049a681c3008208d42f68cd504b626cc9e784e9209e0a0471291e3200a099c09890b5241d096e71181bd1a024f3c2748281021a1c120dec00103620814027826504aa359411a8cd51be2093407f8dbb0572212c40281e703c2389418f905d04fe38020b3c25b1b361b7c07781b110ce06f41db880b1b124a0c11c8ef309d2421c0448d0f02ce2a32405c3b7037a096c6cd870902224c842748ef2876f4ccc0dec25b10ce06f412d886701de3a8c6cd86df076e202c08685a51b2d202e31e9218876f219c0778ea30c7a096c6cd86df046e01040d889b30c7218bc1db8ef30146413c40591e09de709346c24ea396ce3a8c12d80ef03623bcc6cc8709022236243b781af146d3bce751825b10ce)) (q (ReplayFast.packedGroup 6 0x24c8f080b516562d9c02b80b5001e318480187550fea18841128055006e22ca310c1c50c0e179c8f48646816b2d9c02b800f0caa059c05a458d8b761a1227bc1831229139633b8b8e88f3196c2f99048888702d48f0411f8c1609ec6f840938126047c02b84790466110a23cc093023e003c2728707047e137c2f98621001e015c0e2811f1b22024c272823f0e0e12bc26f84e1216211e413080fd174a41bc3cd87c71e6e245223cc5f30cd2402c39d86850e3216ec0f8892317fe11e460244e5823e003c25fc6f902250ede65882491939024e08f800f0dd612fc11f808901261ac41db8c208127003c08f86ef0dd6015c30586551b220714272887501fa46dc80581671dee3f443c8912f2162412c38987311a8e3f64294823f0afe024c85944e5801e047c37580570c1619546c881c504b207ac142930d236e059c77b8791225e14a4858823f006e232448a44bf823e003c02b86ef045e044a08fc11f09ee47820f8c167202d047e007865509ca2d9a05ac60b038a1af40f8409b84c2281a049c143023d017629285372235015e04980570d4e1abc35884bf0c22003c37786eb013642bc02e898508ae1c0405a8d1918564dec7458109141d12fe02b800f0d4e1bac05a8d1901261ac4615809b0d5e1bbc678858d14122d7c25f824e8b1b003c35380570b1a02d604980570d4e1ac40078c2b0dde273c35486af0caa070c63090b10e0246dc30892428137024c02b86a70d62003c375809b016a3184615810b1a3233c49bd40b58136024c02b86a70d62003c37786eb016a30ac9bd85a51d15026e04980570d4e1ac400786ef1856026c00780570d4e024c3588c2b0e02042c37789cf0d5219540e190b1236e490a380c6eb04791bce0d891428dcf06c450642898d7a0a2450046d79bfe46bc9a846bb93c2003a353cb67001e015c32a84e48d0f2fac0d88b308c970e1448a464990b62c12308c10b1a91178654785db835a2c122e9c1670cf9024e04991e083670bd40d98caa8b53383c66584371c05049637386e31c1d024e09280930b52042c6b045a980ae003c37580b5047a2e3a092c0931312015c35980f30d5a003c3758655016a04940e185a923de015a092c00f00ae1bac05a823b171d024e00780930be6070c02b86ef093e195407e8ef70ba61a54678824720920044809907b201632848438c05135606c4783812519d1174e07e800f012617cc0e180570dde127c32a86ad0ba600ec83d91b703ad174e02b800f0dd603f404981c30caa1bbc24f86ad016a16a65c791b72161163637582388a5b1f5c4dc449f87de0fc46c64093801e015c375823900ae003c375849e80af015c04984f7a26e2d9a02bc00f00ae024c05190591da5024e04991e089cb059c33f409381261c1c02b800f09ca17cc32d84890d09139604982390126127e68c8b8e8127015c0078093017e003c3438c60829f179c3424093a3c203f40498057029e003c620865b0bce1be4723862709e21c74342444d81463c82049c0931a8208dc5ea4093812635040a7c63d171d024e11b8d411421015e049800f00ae17cc0a791e10b3e14b4801856d0b0244b20a7c057089a024c0e1849f029e1e249a0882e829f400c2be87550a5a00ec5c482351d0e20bc6298fd3029d127e02b844d0126003c24f84e5021e46d438344e5a1ea00ec02880950636421c80d81a8899f027c7eb40958c7a18ec04a444d889a024c228d13723c111360498057089a02d411e8450893f33c41478694835306a44d54451971e22240d88977105d1136049800f00ae17cc0e1863d0df2189c723901710ca2e3a210c041205d0bc636b86e31c3102d68b080b4853f303441e409381262d9a05ac8831951024e02b81c301fa003c2f980b50f12024c14f8041021a027c383849f0cf202e205ac093053e03f400780570be6070c020809f13be02d433c8489093e1c1a14fc05718c2003a0b2c0411f6103be25282f10842414a02bc0ef00ae0a7c0b2863d16161c1a221c1110e0d05969488164853f015c04980f1821a026e2d2824e812733c41478ba480af113422890030f2e003c32b805701de05944ec80930912391c9a240938eaa2b9496e8ee10aaa423c3a34057889a03bc00784510c7a3e1474387070476122401b809b00ae3f4c43d8d4880af15f43aa852d0b3e003c6788b2b053e015c2aa844280af024c27280570959026e01b828f0136466c04f8fd310f603c2228c451174a0a6434e445188a203ba24fcf1b093d114690b828e889f1b9c227444d889a4782227c6d71c25113607780fd054718f411c429f8eaa14a429c911b0c22262c77a420b89122af20eacc2d0492002a0b3c5ef266d03be07787f501de05946a0810b25090596678828f140d03be077816702ca1e249bd8b8f07d633c47c2810d0f2e1c1c0ea88c282cb4dec5c783eb19e20594138910f1a863df415187ef1429059e077800f1a8234642f386f91c8e082c0b3810b19e1082e0078d190df2391c2f380ef02ce0a743b5829f1a4e240c9a041678d2a2e94313898b268103be14780ef02ce1e240868707171e0fac9a081d592f61fbc4ba416781de0a345c783cb228a1fbc5a08a1482cb3e143cb84af0e0e391c31d88ff118503be1478d4102160a3c14680ef013e014479c8037016a136c267870701e218ec1e580fc81df082c7358d2e801f) (q (ReplayFast.packedGroup 6 0x9040178e0c80cf1224880405780ae023c02d800f012625fc03380991d5a31dc05d85b10cfe1c1c087910e8133019c02b808f0126016c0e2828322ae042c2a592211e72155c04c8b6701fa494c475853b246102660859221038a152c01b91570132055c4338f628133042c910898f0c2d019e02b808f0126016c0338c771d5a16fc2d89181038a026407883730cee02d41f540f180ae023c049805b00ce31dc27240998126015c047805b00ce31dc33b87f480cf015c047809312fe071400782790506318404c8bfd01fa434c8f093df044a18ec5ff80f1076e019c12d40f181fa036c4e44099801e024c6308057011e0a0c02d81c50c2e467c2d885bf044a1e645c7409380ae023c0e28093013203c45b3861101fa277c8568bfa81e302640498057011e016c07c816701e248ac85780fd0d5e4e1483440f181f2023c02b800f276a03c207cc0990126015c047805b001e08c4020812501f2133c857876901f903e604f805b021a1c1c15f80fd268e1abc07c4125811e027c02b823101323a3c047810d024a0fa45f592810ede49720b3cb670133024c02b808f00b6026431e8167045e20140d485550216300a0b3c167013218f411f8421011d059e04c863d047e402c0078167011e015c0e2810d21621c1c399860b22764f7c82541a9a0222e9a0cfcd090b5103d66e889f68133024c02b800f03fe024c0478099245a47847ce93471229026602b800f0462478404c81671ea10266007816700ae071413782f113b607c2049c08f00ae003c1438283012602641198037013e067c07a8b66833f4cd48f080f59fae1c1a04cc08f00ae0a1c141809916ce071400780f5047e179c37c8e470f3203f207acb6700ae071400785f301fa277c3ad409980ae023c1418287266a024c0078099047e190431e80f51482378c68f810519950266049808f00ae0a1c007823101321c1c02084ce8133015c047828705064cd48f0409380ae023c08580df01e60a0c0e2800f01261e642f992288127023c08580fd00ae023c1418287266a036c049823f06364784843901b1229024e06d80df03d20a0c14386410c7a04342278de315ea2fbc5a98363076237e2047c1d50352015c047917901260dd407e409380ae07540d4808f22f6183402a8c7722f2024c04c408f83aa06a402b808f033e03f41ba8233045e4c1c30692e2833f082c0ea80570352024c117823300aa0b1c7398620811f082c0ea8057045e08cc0d48093001e308437782610d3a2e9407e86af279a30ac0cf808f05f236c412f8cf884c3015c0ea8233035208bc04987b484172d9c0078057035207540ffc451045e08cc32a860b095630820eac20b03aa07fc0d4800f0802110c55c8c2b18c21be4130822516c5110e049820b0d3910061058b66853f16c42c6420b83aa082c02b800f012606a40ff9133053e2ae461586f904c210045b2429f9656071448f8a2304c2196c23c8c17044a181c2f38c7723764594278880300be25cc3c2865883ab07fc049800f03aa43dc2218401170d075602b81a903fe460c049800f04161bac7b181d5279a067a0ffc1a90126003c615829f04c207fc3278a2083ff06a40078c2b053e0984595809300ae071425f90030cae1e5c3d882f103fe1c1c2449083047d07fe0ff8a1e897f06a40078c2b053e098434a429f801e024c32a84bf053e110e3778442853f0a7c55c84892106230411f44bf80ae182c0078655038a082c37586ef093e46dc8ef41f583622fda0eac1a9012635820d4c1a916ce416407e41a983aa015c0fa84bf0d4e06a402a8f630ab24e3c10041a980ae024c0ea81f5097e174c0d446a780ae024c0ea81f5097e47842e9c0550eaa44bc7c644bf83aa003c25f820b0e0e122404980b68803318411241f583aa024c02b800f0ba607d42008d070e0d18868098eb51805100618d81eb038a1bbc24f938d20263ad420041f580ae003c0f681c503ea2cac0f891e083eb059c0fa45d380ae07b40ea8093038a003c10584bf0e0e1224310864f0ba5188659592d7202e15f42f8805d2131174e0498d4c897f082c049800f0dde1ac455c8d4c8417024c00791e10dae07fe1058ab883ab024c02b800f03aa1bac37c81ff0d3a2ae48ca8bfd01f907fe0ea8057012607fc02a8037012907fe04981d5001e1be455c86eb1656015c0e2825a83ab003c0ea80570c0e33842f381c503fe2cac80b91e083ab024c02b800f0466075437c863d08872ae434e41d588862d9c59580570466003c2f3860701260714320901703aa2902221c057001e07fe2f381f58caa110a0eac0f51571026e0da8b708127003c0498c61013607fc0ea8c2b04c207d43838111044a4dea0fac09303aa015c04d800f0df2181c2e941d583fe026c007809318c207540fa8707022208941f541f58136015c00786f903ea494c31041f581fa075604d905903fe026c007809318c207543838111044a2e3a0eac1ff01363644007809318c2015c0e286f90c761a9c0fa84bf0d8200dc89582911852075446792e526451a9e37c8621a32a044a0ffc09b001e024c02b860b0dde07fc2e9d17b022507fe04d8259261a015c04d86b1001e1bac0498c61171e089402a91ad25fa02d67b189148137003c05a8c2b013602d4007809318c2015c0e286550c161b0c8bd81ff0036007492d89e1044a2e1c32a85d2816b) (ReplayFast.packedGroup 6 0x1ce418684e509e346f448a875526ce3bc43c08c2089cb06b449c44cf80b212ac26781ad16060a6c56544cf80b2245425fc3c30f361d540c191a126aa14a48e444ab8fee402a24bc7030f861c22223c767088d03d60d980f4890707b411d4479835e28a202cc05907d2111e02c840d088e32f421a444780b2103422381b108a30a5c56c4447888e103402c88930fe6063c0da8a66888f10340d880590e1910d60d88744881b0164583840d197a4622206c059231d02060d08b5680b310d4206808100b2224c14b8ad6886b020402c8b04881b020402c8b05027b069c5554081827a32f402c840d034e020414b8a9881030164040840d034e04f47448a9d069245ac4928927071e312c21a853b154619d48528f33154d1036040805910ad04f609e8059122a224c203c1b5039b0a5c524413d839a020402c838f127a24e4527818f153e0f143638aeb0ac21ffc09e86751e2e2bf209ec34f0e9e0f1449c893d0a8e162484e87192596430428e8f131eea44ec294813d081a14420e6c0591479020652180598362016404081a1197a2d52040c059197a020402c88bf1d12165c0d887e70a8e4c944e681a112ca2d2420384df089e111c46a88db0c4a229c0e6832d0aa625f479980ad1da907364b285470fce07341f980af1e5e02b44008efd05ee44645a7444f8e32484c48e44478e9e3dbc3b88b3f0c260224802830b047d10d645f8c4b015a149c29d8f5c880f06c41fecb4d05fe130494f82f685ff19d42cb85a7114221e475f90212119020602c8cbd16ce06c4040890f16a60a6c5a140818a8e1ffc5b380590b2e06c41c783fd078603cc17f8b5312ca2d3c3378799097a169c45088791d7e10d43d58b4d0102247217fcb67121d020609d840680b31e6c0d8920900b227342238915078a060c44993551baa06b42b0851d21523dd4378828101020e3453682ff1291111e796891480b348249928feb1126147478980590d5e42ba221c1a1109111062a7919c886b12d423087e8880f166420343438e9e0d0a200c2b1052e483a1a2cb6f068a0d2456043fd878643320a6c7d502990fa659b81b117e10ede59281b117bd0df65f681b116650dce5ab81b115590d563e9872686973d9c58143359f523ff45de433383622be47928af2865f268c0d88942865b2d440d88aa685f328140d889ec85ef2d2c0d88aa082cf1d640b342f1945a06c44fc41679d36055c0b342c7916a19041da919885132ea45d5428782c622ec1a58bbc85072de40c78b3e84d74b045474261882e125a12dca05147628e451489fb1e46163c0ff420b896e1a7a0ffcebb259d07c6277929683ab3afc04941bd850242a20d4c18f1551059e1808334829b19b496141258f2a1d341998354823f150c391858f112103e645d8a7a817728e405d89fa81e32a4c5488a8b01771e547d48ebb012502d61d58a9881332f4458040938b1e4902033c1b100ce2b32047cad716721a64591406783622c5c5898b15029a2c3a007c58f0e46150c471400180ae3354082806700ae335400081b1011e003c6d0897f1c4a024c70e822b0daa2dda049c057011e019c0078da112fe389402d8cd5000206c48cf8c7717fa4c745bb8a0d16fa037c5b9400f811e019c02b8cd5000206c41088b77141a003c70e86e5021a3852007c057000206c40338cd50422023c00785e7012602d470a4093801e179c02b80010362283404c8e250342099c59f80db16b9023e033805719aa00040d8800f011e024c70e822b16ee1b54712811f18c234fa049c05719aa4c7402b80931c2a019c00081b1001e2ddc36c89e11c49024e033800f18c2024a047c05719aa34040258067000206c40078da104222ddc0478e1d0bbe1b9436a88411c2a389440c848918c23fbc6b285f1005a4c5c035408f80ae33546d082110d76023a033c05719aa041403380f100ae385470e86e5000206c466a8439178e115c00780bb17b612cc2468bd28177385470e86e5000206c421c8bc705ee478a033c067001e02ec11893b501f102ee00785e700ae03c470a8067040a335400081b11b4202d605d80b51c4903c60338057000206c400780f1208e38940928e1d0daa28d40d081ad16a62a3406d80dd02a612dc7898bee824b015c033800f01e2411c7128c7d18f6179c303812504f233040b3826b1c020cbc19683bd0c9611020b3c057000206c475e9190824b03c411880f980ae34fa078c1bd00cd026632a860109421b0c35f8289021a240a033c05719aa00040d8800f01e238740338e150dca10e45e38457091a26145e9841b2409019e02b80f11c3a335468080ff0096081400081b1001e019c71286d504da4d0c15c85f10906211c40e80f91b7602740d080c680cf0264092800f0caa019a04cc05701e2387466a8d0101fe081400081b1001e36843a3826506fa4d2c36a8e151c4a02647f740f180ae340410280010362003c2f386bb1c4a023c1188d3f0cb6024c70a86d9092a2f6c95086808127003c02b8d3f0cb6179c2448680811f015c6808e2504da003c66a80ff009600040d88da122a2024c4208e151032208c04780f10cb63baa078c057001e36ec04e848901e1049645e843481f33a5c007406780ae003c0338d3e81e3032424984e28177041c1338092816b015c00782811fde0ff469f409988de120c90a40938db21f22047c429088e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c52741d59c9a024c39d80bb8f2a1f5c0d68f9314e62a041d78ffd11de23d475f88a7211a444c543911709721a04544409386da0e3c04980f501331e543eb8f451d7a0e8405d8335035e23bc58281d51601024e1b687950fae16241c780991ef63af47a290bf0c220e8419a88ef11ea3afc45385a70a22024c1e4cbc909722f7204cc0990fae0e3c6288f930a360f242ed451b949e4ad45478a730f722a021b6c36d0a3619262ac85e182a6342c7f9451b81ea0db61b685591fe62624974436d80b219245278e4d15d60c2e3a885491c9a24f449c87950fae16241c78f9315960ebc7fe814911de23c42578ebf10b2266c967851b0e3219a455b863d1e3a1c0c7d28e4f1dae308406a836d06161782324c0590f2a1f5c2c48c51035a2a2c540853f0ea23e4c53983af1ffa052447784af1d7e4234543868115123f343248a848d0303745f185391f4919267c9838f0c7615547c3853b0a6e1d5c7ff8fa508a63ab45368e91129118860d8931313fd059e0d881668bc3073c84f4209995e329c1048cc4817702ec51b45a99fba464c759458d90ba205a267c6c90e05132e30587068803137c38287070c4e3f22070c8ef095e184c75f92fb0e110166070805906e6069c8c640e1802a0164070837d97ea06c459d40e180b20df4070939d00b210040d882a515b1100602c801523c20384583917d1e3e4ba485f80bd0801111e5dd870c87af26ec4dc83d7160d038602c80e100b2408a200cbe7274a2f7a1ebcbbb22f903860d8918880b3111c1eb80e10fae01649338401171a1a1c0c78ebd16a606c455444bf9b4e2a3223cced70cca3c9a1ebc05907ae1004223cc5100b1100600a8ed9061e1fec62b43d781c21f5c02c838f18a2055c22381b1034e06dc79a847908020ea41eb800f065a27ec97e8ad288f33af4555444780b203846288f3502ae1f5c2c48447121e3af4992891b1e563a345a54447960a3af442d44018b1206dc0d887950e9a3c9488489fb1e562c3a1e4c7950fae473c00740e180b2005407081b1034e3af455740e1802a2c2407086a084b7005458481ad1525016600a80590792096c22381b5036229640d881a715524e742004447836216241c784470cde4c6c4708ecf0fda06dc56489f51f2620aa223c7950b120e3c76488ef1d7e19bc98d425b80b206c400a825b16690c360db8a0284b70ac402c4167836a297a052c1b1034e2aba02cc059002a47840529149002a01648f081670f2a02942c4838f04b62bac33792cf11c23b3c7638a9e84b7005402c87fb23c2059c052830d2362232c3ca8589002a0e3c3a8866f241a06bc12d88e111d23b3c45381a1230a3f143db8f0d169e2d0c3448b4b01be38e2186c01500b24784052891482cf2634052c0e102ce26bc4d980a502ce4d7458141678f2a16241c781670cde4b3c4708ecf15d646147e2830d15fe0b84565430d871e162433792cf11d2229c4708ecf0f2a46147e285891e1a293c57d8aff1596152472f90e314dd059e0b384471322264c1864447a41a2384767840da3f23ff20b3c167035a2a020b3c7950b121d4490681af11c223a476788a7230a3f143db8f0d035a2a245398689150a465c4f540e197de059c07043c79fee2d22052cbbb01490c365dd847881db2a1c2678a8480b3016400a87dd01da19248a4830d121e2d22186c5470f2a16241c7866f259e2384474890f264a3b3c4538c010fca3f148718689169e4a6c5a140ed97e6243c5ac4059802a1f742c48059078e0384076879515d62a045de874d0a8e0c3423c43c78b121a1c5f78a8d0e9a151c3ca80a5061b3d1485f8f7b07420d8c0a440ed80b200543ee8589071e03843ca866f259e23844748ecf114e46147e28ffd074203b42a385a721c6132c7a2844713d503b65478bdd05c22e72070ca93273a0a6c5d0405980b200543ee80e10a92058c2c4838f02ce1e5433792cf11c223a476788a7230a3f140d685a721c62bfc5658a6f095e03b20b3c1ad161103860d68b0280b306b4575401580b21d540b381b101c20c342ac83c71d0e00543fb92f51d6a0c3c4f389cd23d623421e3c0e102ce06c40d382b115510c360708914860306d452c40e180b2059c180830d0eaa054c8dc8559036206dc76e8137061e1e3c1e388f901c2203a1e3d3a90b190c363aa87f71d4e0c3c97a430180b2059c17a93dd036a3e4c53a416782ce0c3402c85591d0e1d543fb92f51d6a0c3c753801513ce273430b88d0802b005400b88d082cf0c3425f81570ec216a42068559264a3b640b3897106020f1c5f284bf061a15640ab87610f1e0c3c76e44bf8b52178431081a1097d192e14d82ad16b918865a982ad167d185e85d89648c2314fc8b8460d8e721e0482a45e1861a178449c81af1206022498545e18b524c9402c8755061a156488385d30112410c8028155061641a22e9c755237a1ccc8e245a9861a054c02c8755078a3bc40cd8281071a0c044c48cd88b1b2eec7bd85b90b82191a288cf31074513c6277855112e50c361868914888f2a1c26384bd088e2a12267c1af0b4e27ac25e84479e162a22186c447061a133c53693dd055a2a32267c44727ba0c340d684bf96060ab455b430d922a3cb41864447888e1782186c0590eaa133c48b84bf0e661ce418684f0897f24542558a8d097e139614d8a72899f01643aa84cf0e66) (ReplayFast.packedGroup 6 0x39345148751117e1e544828153075e052476e8fa5097a04dc0c08a30893715647a1939d0cc9117e7bd8a36883b155c26d850b206643ba1a2c4db0b320ffc28583450e6247c2204d2ab25611016414850906290e3e0a98ed725fa491c332816f071e3c9a199c1c903860c52144cb6d05422e4a01cc1531dae1684199915f0071048e2d091811cfa07ea05dc7571f2d019e0d880f50a5a019c3e8856080cf06b4033852d017603747ed92a520d502ee29683c50362192475e8a8100ce2a3c3a78919122e02ec1448a89152249c42598f75015e2a1a033c1ad0a5a019c06e8fea80cf14b43aa81b1122e24640338123151a3bc434483c503062a243cd85a10b16184478990a91eea29cc05e8409150e419454282a101061014853864114d910263448a89151a12f42778599081239bc2c186c308be107424d8a8510fe227c78641238aa23bba033c6490a5a162c0d88123151614fc9ee8a91151a1ca47c080668a5b06c48e581ad0c923af429681b115262a0454885db151e1a042e68a888d0306c43248a9115261e544898a8b1d7a2a0448c89170a5a16842a88681150a138431d868b150e295c8868a731cae1a2406d91a105221c0c29c824524ae1a12345ce550a160ffc03b80830e62107446e468183622a4c75e8a810ea2162c7e6861114e5192605d81b1035a29e2310c39700ad176e2a38c3c8b9b13642e6853902b229aa2e6c0dd1dae3432296c1ad0c2206c45468621152602ec53c858b14e631442ed8a811cc223bc47a8ebf114e3c3454881b10736338c0a687192225146e29689bc89cb2774822868d0d161c8438d88aa80cf3c3403340bb8176003c0de40bb835a02ea078c665120902ee05d81b11e0d02ee30881ad03622a4c539851b15020ebc2728a8f152203c41ce835501ea1c6405d451b877a1732078c1b115220e745498a8f01e2192428d44e58c2206b472681b10b1629cc5498a8115220ebc1ce87951ffa23bc47a8ebf211a338c5438719114e06c4272858b01ea1a045449119150a0a548c38a6c89cb184427241bd878a06f2324c3a10b99188654687e11525176e2c581b1151a29cc5408a9315163f143a88691075e14fc2ed44e5835a06c42728a8c83ff07fc7e2461183623e4c07a45db91ea41fc45384c700cd17360c1800f08563cec16190628a3b073c18b41bd8a3a06f484044b5896a4e9a2b5cb3d257d082e365820a825708c4095450f840a45621a2c3f10689127e24f90c286bb127c86242e98fc24e92143c35d050d0a2653b8288823f1f4c08f41b381f606ca16cc2e905b113b61158aba88f31f54906441d8aaa1072234cefd0bb9113e0d891ec888f09ec6124441845e2f5a21ac7531ed910ae0078ee2862f003c18b4315801e0c52189c00f06250e7e007839e87fb123499543d78b9a3b7a1c7c00f23f50c0e007830286fb003c641428b851640321b6c77d27190d168d284688667055c8ba4039a4aa00e2187c4f510f9086610c8e92861b36f4695430b9dbe3f7a0eac7eb183903b6109883281c306c41a240938f3e410202bc7d100ad019e87180ec802b483c5d08b99274a2e5a007c01500ce003c1be4067801e038421a800f01c206c4386801501c2075400783e90306024c1c793d31ef63c7c97490bf1e8a019c05e83b707424daa0eac0e10362003c4ac8957088e024a070c0e1001e463a070c09302a646840078b0722fa038400783e90e9a2c1c2c5801501fa2e7c0498f7b217e2f2c7e683b681c3024c00783d68127024c0d8800f1ef1024e8c5800f802a024c0078059034e0054049800f1319016655781b116b1003e00781a7001e038404981d500b1096e0ab8eca83ab22fc3eb81a1264a243c8d38617160a15644d48b0104b62bac76c8971061e075212dc53f09da1e543eb85890ea23b1c1d89037029223bc47a8417095e1894453911115f644642158aff09fa3f640909260801f03843eb80930b12016412d81b1071e4c941868aab06162a9c8fe800e861706c4038830a861b4c940d8838f061a1c641878ec31db22a72186c1b121b20c2e1548a9684b7024c07088bf0f2a1f5c2c48059002a0e3c992825b0ff22d543a685470616266c7b588e111d2184c76788a713ba169c344937e86172d542a38a9f12d2259438c844f12362d3409d850f05fe12cc2b584af09822d3c17b920121461104013425b81264c9407087d700b20e3c12d8b4306161c64187899b1db223845a48ecf24f10c2e5a190d9052a2cfa12dc9a9065a14fc54f896912ca0ff445f84df015a3c9c0b79311022507562ac81570d9e0b0c3ac88ed1f3a0cdc0398c7681c32454049c015012603840ea81b1061a06c40c193d3052e2b6a0eac0e10126005458493b3137e26f445f8153030631ac9e98ed708f20736945802681c3024c00a816704b6024e04981cd01c2192475e838f036e4e7478f8a190c41038607081cd812600541c781cd1ef63d1497490bf273a3af41d081d51e3e06c43ca858900ce15141858c1109722c8c7928b1e861706c41998af683ab15644c48ff2839b024c0d881b51f260732070c2f50127024c78f80f5002a07543fc805906162c142a3874d149e1e543eb8589071e31447c98aeb15960d3c1d78e35066a03840a4430b83aa024c3eb838f18a206b47c980bb15022a3c53987190f71075604989a901ea393402c81d515d6)) (q (ReplayFast.packedGroup 6 0xf7e15a83df054a275a1efc2b512120ad40798d9101ba25b20e6c69d01e6113c2688e470d12184449783ef20ae1a5400b80250046007432c81b10d1e2564499895d0e9a0ea41ef81cc889f196407983ef0362113c2ed469d856a26da34ac5850b122742347c2b5002e0094011801d12b2255439189328d1b0f841f28dea856b23f407982b507de2f8c8d388fd01e60ad41f7844f97c6113a15ac2b50cb324f400a91a6856b196434691e10ff616dc2e2867d278223f407983ed002e0094011801d036225444a2895d12b2130c3368e3b0f2a38b426b82b5128224ac2a28f0d07ea30444508933126a3afc47291768d1b1a2c8dc89208d174ef46ed46598cb20fbc07988fd0d0314c44e68665234d19661f780f311fa14c44e68665089d19262a290e08c5f1e6c8d4461181e613443598e4687c70f8c02b45db927a23ec15b895088cf119c75484908b9b1ce47df83168587138495e41f785860c541dd81f7244a3efa04cc3b101310cc621582c304f60cc22d7c7550ba64b6435b85b503a243a22b0c5892405090e95287f881cf090c07345418e9e16ba24ec49d096d14de12b824d1b6636e43b68daa8a5b4f3c12582571b9914760d88b188a373af458d4511935e06c44a7450b92ea06c44944509834e2b7a27ed163167d13c65ae81b115610cde3c58336896f38cc36c86e11c7d127636a86e51c6d0ece5658b0907662a7a221c0150885126e1a2829088bf1e54886441f89be1c2431a904e883b13bc2cc80af24ed10667388d3c82973a440a5440d8bda3a0a204cea119150f262a49114877b1cc432c43558e7631121a2c0df22490ce67c180f309ae391a19ac4d71be90bae26392ae85b318bc96a42d79a2e0b6417582d71a090ca600a89fe81870ebc06142f188e2270203cc079272104a62cb81290e521502174c31702360c52144cf390525082e29292868413015c70e41ff8412087494a41cd8a861de20c0c74d0fa641ca060d0cb018243220a4c2d305c5048e39a90c081e314fc3eb906081331c8c04c40e982aa107c6d140bb801e37ca04cc88b03120d5204ac41b24021a3a033c55309fe42248784039826e147200ac1af00ce054c7898039036226f400a4039812a1ecc0d8851b007102560d780950f66019c0a981b100723cac4814095835e1ecc03381b1012a1ecc03381b1002a269c4cf89b9097210647a292e9273a1e541d080bd1f5e260204ad0bf120600e60d7801580ce06c401c8015137e312451d401580ce4e7401c80150ff203f403381b101e202546248a371472286c2a380bb146202645138c3d1d7a28a204cc1b11436019c2a984ef02a61684007813b24be283404c8a2903f6077c6d081891a2102662a984ef02a63cec1de8763013102ee3ca81b1146e019c2d086991306443425e8a2f146a4eb420e4095836203c40338039002a03f42c58183189228dc51c8a1b05e2151c3a687951f9a28c404a9239145e13048fc814881333ab473f4095946a4aa434889828073019c9ce801501fa019c0a981b101e200e45f98a3b17d2060c76b8ebd18d62efc1a18bb1117e3c9c0e6403980ce06c404a809900ce06c407480391ef628e201cc067036202ec47786251d7e00e2074cebd03fd00e63ca8067036200e204ac0670362025404cd0bf147206c403390bf146e27ec03381b101323d140c483a1111502562c581b1012a0fa45cf8bcb26d22f7a04ac1b100ce1e5405d88f5012a229c5e28511222d02ee7a28ebd07420cd204ac1b111de23d43128ebf114e32b478a83c880733c5422f4015802a06c404a936f00722fd41cd8085873e015a01cc01503621f5c8be801500ce4ea49ce8b8f052a1a5200ac1af00ce4e7404a801500ce15640a9858b036203c40428bf514762ec45d093a900724ba47a290bf18922df40918bbf017a0e845f08be9067e077c09489130e52158c1948499179a022c4574085836203c404a801500ce02ec0c08183217e28e450d89fb0f2a48e4517808514521d441d78fa711de3afc84640e38982445a042c55902a6168479d8759077a306c07480e30672009c27881390109060603381b10a7e42fc5139061147102ee0d880f1012a00540c080670ab2054c2d0858b03623d1475e83a103fe13bc6248a39143628c4514879525d61d445178fcd145a02ec1a241ff83622e640d88bb90746295c5ec418180ce06c40c08a39173e4ea414a8b7a8303019c29f81b120c2289c5c893a9052a2da204ac1af0362019c24d80150b16349c51c8a3b1c9a28a42068905012a26a44fd409591ea229c4778625117e15640a9853f195a12bc76e8fa51fe6048409b818100a2378427e8409012a1c641f984530a6e3e6200ac1af00ce4e740d8914f05d2162c0788015147228ec5138a3514361e541cd891313f63af451483af1ffa1d440ff88ef221219b475f8a2d145e43743d6401583060ba43fd81b1229e019c2ac8153275200e49748f45217e31ac09180bd07421b14144801517de2e845be820b1ba50056362806702a63b5c3fd81b1229e12dc3a887bd1b5223cc44280150a2e14fc2d18e3d093a346c3ba8bd8802b1d440d884b700ce054c76b914f0b1641fc1b1808b0eea00540ef8b7516d241845bd428983620a2457a42e9835e06c4033849b0ff646c48a7858b13f628e451d8a350a7e14244f8894d05c202f41748a308a13) (ReplayFast.packedGroup 6 0x1ccc43783110ab6199428942cd8636037406d80cf01aa070c203865d03a2073c01389890e2a1b242e786430c2a0b3418887168e2b18ac919465d880e049c32e857f02b11bae0da8a5082b3037406d80d50386107c2db904f02b216c40cb865f8f861b2218dc12701ba036c26f863d27461c0c3fb831b080e1b242d8904e8cbb137c255cea10921101e06a865f0cba1c5218dc0dd01b6033c06a81c30b42073c01384f502fe262473792330d91049e06e80db019e035405e81c30dd6049c2a885590c7a155485881cf004e1e64255831b0fa200542038b0115f62b2c57f90c71611049e85880cf01aa070c0e7802706221bac246908b0f56049c09a855a8f5704c480243118622474c78846eb81aa1bac24087148f330c4496d8f108e2b168484b81c30b6d1bae375848d21151bae020857d03861e64375862b1a4a1eac38a47998082070c3cc87ab815a1b3a3ccc58103861e6464687148f3315e42d0878b0b0208f44c481948e2b1c2c21387148f1f015c63d47898bae10c42fd92748d8f175c21b82188b0b0bd40d081a715f9020600a80808a37448426c846521461aac2ce861108390c061808b0303b20c0400a8b02860306dc5c681b10a22069c554851b16521c74180451b836206dc28d86c7034e2aa43d58b8d0fc606d452c939d217e2b547bd85848d8f06dc5c68789036214440da8a590d8e2c6a28dc1b10a351e260d881b514b206c43c781a715523af40d881b7034e2aa459882b50f561f8c5c6851115ea4e7456a878911e222744ce87988f1f06dc5c681b1036a069c52c8aa927521e3a3d8c345051d1eae5f781b1166913ae01b803f09d6333a3d0c57b0aea16040508ce51e9605ba3cfc3bb24391e5e3cb879f002a2d4a3cfcb030f2f06c43cb8b35197a2aa23ccc71d16510e4e3ca839311191e5e3d981b11552054c0db89fd0ffa410c3c7d39d147d1e263a881b1122242fc5904785a652009a3bec7010f1d1de6005824b049230b23bacd93198e37dc6fd91391bf9191630386448ee337ac3b68e168ed7092c12b8dc88ed302bc34a475d80ae388a3adce1104aa356a3abc6610b9d07de1408702802f005c0fb40e7802e039a20ec017083916be00b85ae81cb005c0724753802e48ea033c01700cd183600b860c8803005c20040ef802e03ba39cc01721cd1cde00b88868e67005c6b3472b802e3ed2145c01705151ca600b88dc8e4f005c4064721802e1cda38ec01718911c6e00b8c848e1b005c776470b802e3f22380c0171ded0db600b836c8ddf005c85946d7802e49f21bec01706f91b3e00b8faa8d8f005c5dd4535802e14d2361c01714391b0600b8fca8d77005c98c46b7802e39621b7c01706dd1a9e00b8f088d43005c8fa415b802e056a34fc0170f611a7600b8e5082f3005c0bc4695802e3dd222ec01708b91a3e00b88d08d17005c46b4681802e3b9233ec0171e4d199600b8f3c8cb3005c46c4643802e3c6a30ac0171de9184600b8e748b9f005c2e74027802e009a1c6c38d1639176e5298015034229922e4c16b1bd516165888b31166a2c842c290911f99171612591f28b7316e4947451f8b8a147c6ae45c584a6095c6bc45bf849632622dbc0171e5d0e466b182571af90d5e01f816e86a314e42948f8a867f0e641c88b06867b0cf419f835106ae2a022d2c1a106e516361b9867505eb2d340d88aa281eb0bd407a456d8de615b21adc35b14e22de22b6cc27152d14ce72d87550ffd14c680484788a47148c299878c8a13005c91a867f0b8e195480b45078b1a0daa268c3f115dd113e7748d5302dd0fc6283859a871b00540d08b5a85e30bc41c6801512710e3630b82f18362069c17881c703920e344ad42f1836e06d40d383f105e206c40928925121a254c47c939d275224b414e850a824b16242a38124871b0e3449243f18362255a1f7c1b11d010f7e0d8895285b706c44ad42d785ae0b6a1ebc92d002a06844af43358b4a34fa178c931002a2402061c75101850ade2d890d4856b2b9c00a8b4703422b9a0e6c1b5149506662b690aa81e7005c0e39066804706c40114025836220d2011c01525c1007600e81b125c100762848a9a802f23f400e81b1002e0fbc07983f1246e14c433291ec803b005c1f7868101e5005e011869d003a0ad42e285bf0b6e19f447e80170c8600944d089bb134a26cc30a866d0ffe3902012c1b10b6e0ad447e80170046171433e895112b2251433687ff0049005e00b82b5066a03ca012c69d003a0ad42df85b70c8643f47204023856a005c8d9868a803b0ad44ef40178cb2005c497801d0362254415a87ff0b6e07342e2867d0332005c49789df0b921cfc07983f10046391415b86dd0cda390c4838fbd245d008e0d8868e803b03cc1f7853107ae4f4200bc2b513be005c1ef85db09a2113c6c840178bb607340798017034e25ac0db890701ba364200bc5db07be151c34a82b513be03cc1f882f11c8e1e249c184af0b4e227c76783ed002e007439193c2803b0ad44ef86950a8e391c25785a711462274922801d111e49944cc401da4ca265200bc2b513be005c0128023003a1f7c9ec888f138d0fb61d48fa885e3176c07986af056a090c34483df03621a544ef85c90b6e1cfc1f6868f12ba38bc4c183a905e1176e0d882a512a113460db890a889f03cc00b80250046007406e818f12dd))) (q (q (ReplayFast.packedGroup 6 0x4de23adc015149d1b4e3ee80150da504e648a8133827204ca379c1d91605191608c858289fb08c4322435986b213f2373c1b10ed11b6e55b87dd0de51b4e57581df1595039e48e8b4d1696223c5a8400f801e060c1e080bb01ce0e2228cc805067e146225bc4bf096e06d45a943dd8bde0f742ad4329836e0ca232ac06100be4e5c0fd42b385660ac4287461d8386071c69e45cd89121a0a25dc22f23250ede1db84bb100116b63ad825704a635d2297c5cd0ba501160db804481cb03943af452b80823f82290c2d7062611ca27cc6e713dd0fa61f4839509f1085e10b937682931fb40a4847289f30fa41ce8b048993028c7e78756882b253499243fb862a11ca17cc4c9178501b670b806d1c0d0b5e16b8d1685cb4c0c3c842ab8cc2195469e410392ae06c44dc407d80a2009a022c1a701ea0be49ce829713e100ce17289e4801700cc748800a8067002c019800f1d4100ce081800b0092070c27a8045006608f403e80a3004d00ce01986410c7e2032081c231045e1872022c4ef082a202a019c00b09de1052005c00b008a1b6c007880f038614ac290803310164adc0518809021a04443638ef308b100ce2958521006611642d684528067002c36986db060a003c407857b0af218fc881838a8017208c2bc857b0db6002c183800f0715002e019882300161b6c007824b18e900ce411800b0db6003c019824b18c900ce36d800f085215ec29787cd184613e41fd803310e2206c0818809022204348f381951229040e36d800f038613bc295852113f60aac22a8c690a96040c60f42ab89de27ec41180410db6003c40784290a5e202c7f082af05320aac2f98c61267e307c5cc824124be0a3c2208c148f9b1f34411c80f21fd1b6e407852b0a423abc82785ed0db61162407c80909ba1ff2406cb670ffe322412b8c7a901314ac2908455236a114a3fec57b0a5e4c9407a81951a16479c04f8fce8c4318845c547f1802a2ce23f6c75705d2046c17184728fc7015c71345bf84a616fa3ebc25318711f36125800a8a1f143c992479f852e0a6c51a44aba0f612aa3c4c13b27711df63a5912c8eaf0c5c17384728e97123c34146ff85aa0b8c40482e68d8f14bc29584f50ff9018e292852900c508b670b822d199d088e01a82230d8d1b4e2f993ae8d5f196c8414519804a2b7a15ac2b51a7d0d5e01b835688e700940118ade884f12cc23942b5a16214b20e6c7e30a3101768d4857d0fee1abc37f805d094903be8d4857d0fee1abc26c92370dfe017602e80ee804b00940d881cd030606c475e8add084e2ba43a8874b056a1b4c9e990bf18d62b1c571936315c2004c14a8d1d1565109e0d884268da706c4369474b836207340d8939d054a2b1a369c1b713e5172e2e587ec8d8f1b4c3c4456183624642204c2d10ef9005e3ac801685d71fc417540e7838e039a1d9c7d70ac102d605a83b2872f084c9a5438f805e1b1a0b0c1610f3d0cfe1cb833e86630eec198414b829610220f7c1ef071d1ce60e287cc8667071c3ab42d186660bc2049c3bb0e9618441c3809305a2173a389c1c90e26173a1bec0bb06f90dc605383708b5308142d440ef81de1ce2145c3bb05150db63bd836c879f481c22b86330d4d0a1e02d811283033be4428411f9116047c1e7818081f303e4541828714f5202e005824b049a31c2143c287151d20160d8839d072e2eba401cbc903622c4a400cb1503622f2a3fec063004d132e30384ca88570eec21547f58fea30d412b8c2c8feb094c12a8c708fe72a7c5aa832d1e522d123f6c68122fd0e9e45f8026816b06c41d380b515b50e9e1d383a900b11f160d88a4c86b70d6c3e247e98fd2095412b8c9c8fd332941298cce8fcb094c6b647e184a6327a3efc2531ad51f7600a8ab6837f194c04e81be8f9b027c02d80268f97013442781e68f9305e41c547bd8c564b523dccb050ed31da442d47b783622b3a3dac3bf0ff11d5e30087568f330054575450f802a27da1adc2d50a1e0d6a3b4c0151609076600a81d88e2f0dd45a4416da1f205b446f445f96122c1c57e845f15fd1c565ab87d716b1080e78082028d931ac42ad466589ea009a32fc22b188519769ce85a19f2603d22adc64325b114ce00a81a105e9144e36584c3097a1474289431b86c606c418d4513a07212f45e744cf969e12f45a944b7834612fa099c133004d0256045855909ae025224ec5332055125e2c78ce2884f0f147a281cc880f17b482743418cc2091a137c5f304dd0c6e26384bd16190c463678194839f127436e84b6832f1c045154013815a137c0e1801300821b3c093819518c23a448934053a3ae044c7d280530b6d049e26f80ad23ae0d02009c127091e004a093c4df0386065c09387692386125a093c197024e033c0e181cf0d9e3c4a0cbc4df073e037406d8989032e47048e185b10b66133a0cbc1590502065c11e8ebd057d065e31e86f101fa14b20acc7030e0a18f43fc4127802615bc26f904f1d5e16cc2f681590e05004e0938197002643cc0bf84f501ba036c26f81c30b423a440eb84670b6217b438187090cbe1a52166c0151355065e0e180d50b6d049e06a81c30b6e049c26f82cd0e0617b40cb801303b5065e06a80cf0636049c1668f5709be1c1438185ed0c56037421381cf0386009c3d587f903861b3c013817f032e13d42d087c10c2a) (ReplayFast.packedGroup 6 0xa7c24486270e0e1aa404c9087099634fc11c885281c3051c1cf9087013230a43bc80f901c203ac2f78685091a1bdc37d903518aa140409a85ef01f204e43424135873e04d409d85c10ef230a401f85b702ba183c3c584531fda07ec0af932482bb08e44a488cc828f0e7c04c908718521de407c80e101d617042f786850dee1fdc3bd8783028e05742db84c882bb0e7c843877918521c6408b811b066e1e2c62d8383079a0c3411c88250da6162400a8395156a3b0c56241478b8216f441581f30ca904e621285c10b7a17bc62a87f90a02190c29e805f105503e632b867909a1038637b908701f20e7c04c90871a6a17bc34284810ef2123c61485cf0e1e1bdc09c87130dda1fe46268c4b152a0efc98381fd01c225248984139807e03e42e786810e221cc4322814681f3071497789490a1503ae2dd8139073e0a7c247848d0b7a1bb437b9087013217bc90590350f1204d469a80eb02ba027c14580f882bb170401f8fcf17f21ec209cc5ef0d0a0e7c84386f701d6026469a85c10b7a1bec1b681f90f0604e426485b7022e088a09cc5bd007e4b442398139015a027c20a885e827317040138133022e046c19d833c813300fc84385ef038e196c0f680a318561a1424684890902123c04c86f70dda0f747e781610b7a1fe41b6878303f203ac013811704464b440ae8138844713d418188bf18b6468452381b122d9058604c846f038e00fc38d87f9073e1c4c84386810e6211cc0a3833f1a8a06143538c31185e319c636822318b902661cf81c70d86028c01f8fcf05261c6c39b870f05a202643408473028e061419f86a700ae31f204cc6c3007e421c3a18303001e1a9c0bc80fd02c2413438a85a9078e2cfc55b8b7b16fa2dd404c8b7885a31c3c27990870a021cc439a8473073e0b443108c3a85a3028c7e781c7083a035c1684293838e16f435684cb08021cfc81a84ef060604d41bd8345052507e60fc882a88e3383468082091c4a13b466a42f396c2192c5cd829516ed0b761408112859f0e7c07e87f91a7d085e1cf87fb23c234fa0f2c39f0ffe2d9c69f40ed83ca03b41cf90b1080e385c12684e91b6507961cf84072162385c1268db309d20e7c02081db0b66101c8588e17049a36cc051824704b23a840e980fb021a04447c98cfb03ca19bc36882b11c3209fc60c869b0ee907961cf8ea11c0a3334017804b04b208146f4803d87ca00f2076c39f0082076c2da85b3080e074c74f90b1038603b470d8e17049a36cc23980a3048e234c0138de905ba0bcc6eb82cf1a4103b61cf8ea1080e01040e990b101f6079410b80ed1c221b942188471199e042c648868d0da911c61cf8205109237ac0b590d681db0e7c8588ea1042e01040e98205080e3a7c419824d1b6211c40768cb10a6e4a9a076c39f0082076c2e890b102163244679884901da361210bc39f1c0e09346d741e5873e01040ed85d10b663a8420381d31d3e42c40e180a3048e096446980270bc2042c64881e51c16380c6f28cf71b2a1b943b682168bc30e7c12c811303ee115c0cf8281225209f40e7877507b22f1a0f2c39f0082076c2e885b503a608142038e9f216203ec0858c9103ca1a3436a8e1083cb0e7c3d084730bc218c4218847103c918c61cf8cf91002379a2f0c39f1b3e362416e82f31b0e343c167c2cf1c9107962fe81e50c3d0f6e1ed81a107b600540d88b530fd60dca291c78102890f8e1cf83e323b505d60aa915302e9132699287830bc203d21fdc39f0ead0b8e1cf82e307f512961cf84c881e7071c252875f084603ca264c4c91a7910d61cf83e285a3454c0894145873e18f416891c30eae1fb401f81450f0e1e9469e87f50146009c21a91f72172106221ac39f0c4e18c405187370c7a470c3ab852308e610d4171452381460c5421ace85188a0dfc4034145873e18f48e1875705a2189c3188523028a154464a84350e021844877839f1a7a0aac05184011d0905161cf863d23861d5c3f6880d073e18f48e18d3d0c4e18c405187370fea148c3ab803f028a0c541bf82cb06661c1481e8e84828b0e7c3f6875702924e540a2480d98ae47da023c047104d0b4e6c582d28cbf197c406486fa05a2d22433d01510cb3fd4324485b8d9e3e9215fcfdb057e41f203ec037013e01f242cd0a122691686134819107b22d0a1acc5a1122905360a68e671a59007600a81b1003a06841ac8b548a4f149c814437d890a010c86d41ed8bde4b4a00fc01f015639dc0c2858283a308f40f6823f03a218441be4857a2fe173a38ac2a922cd07d60fa871487632c2457583b1153d214e3e88b8f23c21c246308948819706445a94009819600240664851824230da0fbc1f70225212669e8041210a101c29b45f79a7a47048e185f70a6d20f61258cb8906f027c81780d5004d20d61258d149067095c3d0c6e10dba383a3b8c75107651b5670b8cfd1b3604241cb45c59c2e1b5470f45378f4214dc2e287708f434ab412b824b1b950d5e1ab87a1205e4d4a417c1eb105d085e0278216905f466c11e482b8dee1bb491e870a904b005456148238702214a1c8d22704aa0e4203cc1330aa601e2130c68904c1203e2368026901b330c10f8c9a9013022462c48059006063c17b480187ca3ae23eec56115311f369928f4501e91e460268437005e0e3c035829b1fd220423b4c04d109e)) (q (ReplayFast.packedGroup 6 0x19044bf8deb0d1a366c10786da80930e7c708805b0dca385c36c8e1f1c0e03e43e8861d003e31c463984a30636036406e891500921e1c3bf853d0d1a05442db8bc080930124402405b81f2007c02bc02b160601560d381b50f2e12fa024c39f0866042c667402b8362076200fc39f00aa333c00f8e0700ae3844219805b005e012401580fb00c233f40538c7701361c1413d805e814f0e7c667804b1c0e3844219802f0d96385c22b8703045645741208259050a09ec35888111bfa36d45c0881d013a029c1d580c681370e7c02586cb0de231dc70f8259092a04d412088111032207442680cd034e0ae2030c39f00ae0124015897f0e064cc402fd1c31a79015e1cf801f1c0e0154667802b01f6138402b875d1c2e1bd421b85d71c3e08ac8aa88b91032026c037405b873e007c7038055199e012402d8cfd02c2015c3ae80f31c2d007e1cf8055199e051c70b822b009200ac00f80fb18e231cc6f5811d0032018402f815b02ca357c0ae8d3c82cb3a647fc85270f25056e1cf8deb00aa333c02481c50056138480e868b07ca45a208ec043023a46b410087030b621384208411d873e010c0e28e911a7a028c013815b0fda0ed498a921b0a4239b4270854f0a060b1408e835b0e061e2c32c4147873e015466780490056181c0a3863b01f21f440b28c771bd6089c0b6897901b61d94141416d80aa015c089416580ae058602a8287009104d61cf82271bd5015608880550e06007c1cf91b5026901561cf804900aa00ac8ae91ad04f634f4020842b03a503b61148dea80930e7c015801f0d9603ec6cd8049199e03b470391051c2e0444381810b19fa3ae474883d91a7a4b7c6fe40ed873e366c076839f1c2e01246678161021633f20b0c39f0426175c2fe8049199e1b2c2ef88431136187c218814982223842076c39f1b360124667801f026a0e7c6cd8049236a333a035c20f1bd501261cf8ee7073e0134015801f0d9603ec0358049085203b47038e991abe051c70b84390bb238443ae86f51c3e3f8c98a810d10d2099c2da8cfd26ee0f6443187671bfa0b543da8148828f007c98240ed873e1b2c07d838f0866385c02b8e1080d70e7c017802d1c0e3a446af4049873e013401586cb01f601ac40d889b01da385c1c7820d04321da47038d5f0baa01247108a7d25fd03b61cf80fb0eba0e7c37887cb1c3d00ae1cf802b0d1a03b209acd531a79015e1cf86fd0eb900ae1cf86cb01f604d470b802b199e042c1178cfd1b361a3475c402b873e04d470b86cb01f600ac703838f028e366a015c39f02da04d400f86cb01f63a6421484e10e06015c1cf8e17040a3ae46cd8c191b6a029c12f802b0572348c4259087057614dc3114147873e04d470b8147021a1d7467e80f38dea03ca0a3c39f005e04d470b843702da081436580fb0e0630646da80a700af015c67e40a784be029a09ac39f040a007c07d863f236a08c49828ccf1b3637ac703804d005e04d41f38e230de21bf470f8e1103ce10cc4274135873e08c46cd91b5199e081436580fb10d2387c378875c81db0e7c0768e171a7a028c00f8d530172015c667823b008633f460c8e0701e713b470f40ed873e34f46af8205003e1b2c07d86350c7e3f8c70380351aa6333c02b8cfd01f21bc437e8e1f1c2209b421980a7857244f41204057873e007c02b81651a79015e1cf8205003e1b2c07d82811c3e015c6cd88691aa6333a02bc05718a204b202bc01f014e3a14802401f873e03ec6388c7309be015c3ae8e1101da357c09a8ccf028e02bc69e815d0de2058431e863f02da1ee40c782f7086612e47038b4f091611fc07992a3003d05b61cf868c82c30e7c0768d5f026a333c10e856d028f0e7c0768135028e1d720aec39f005a38443658e170e0610e42ec82191832366a0a3c39f09be34f40fb81bd0a461fe209ac39f09be04d44c4861d00a504d61cf813501da357c2b6821b13a504d61cf808900ea18742db898923ae2452076c39f002611bc07d8135199e03b47488e072386245470b8163045a278a076c39f026a333c00984df1c221d7423780fb040a24540b180ed028e381c21989e300de385c40886f104623aac70f81e71b35051e0568139838640146278ecd060a101209ac013026a022448a4135873e46d470b80130386137c70880571d5e3a4470380ad131210c448a867d1eaa0bdc4879359100503b61cf816308de03ec75088091d5e381c667820513c603b208ac20f063e045208cc03b097608bc2d881d681f30e7c3ae40eb873e06f2070c67d022502660709087013207941cf908701c202642f785cd049e3edc32b8c290ef21a0c24785b9007e392c24684670232009c0758509042d03ae1cf8779185207943bd87830f0234d48a98d3b045208fc3728abe81c30e7c01f90870bde03ac07c80e1091202643428c290cae04e2070c39f026a071c843824f01c20cd209ac39f0bde421c07580f9007e026461481350cae19e409cc3f11ebd04d61cf908701c234fc2f780eb0b9e1c4438781350d0234d402b80fd07d21f1c3b789e11a7504d61cf8473210e038469f833f00ad03e61cf84f30ef2071c32d85ce81d70e7c070908701320a7c61487791a7e122402b84cb061a03ac81a8c550276140469a80f90c52180c315816d0b7e08541f540f989961c1c11c89490d522842075c39f01c2) (ReplayFast.packedGroup 6 0x8bc6f58d9b00a238840f188b11d56098c0978dfd06ee3762028c39f005a00ec8da8e171bd608bc6cd82670bf6421c8428d2305aa0c1c6ec8091063a20ec74a81c0808f0e7c01685df1076210c74a889b03c6388484390851a460b541838dd9063a070201ac39f006a04044c48cfc806b00cc00284f880670e7c0168135199e37ac11491b51c2d00b61cf8d5f006600b401a8047199e01441cf8205235622a470b4047873e011a01ac39f006634f4002803504f209f46cd8dfd07b226246678105056621a201ac39f1abe0014019802d21be381c01a809f1a7a31c46398e770bba48ac0c18ebd207a04b47f0844d1b3613ac66781050091013e1cf8d3c805b0e7c019802d1312333a016c39f006634f4002802d1b361b3475e812c805b0e7c0198d5f043a3844083802d000a1f2c2198e07008640ba019c39f1abe34f40278ccf005a08740198055873e33f405185c9073e384436c849501fe012c1368689000a01240348d9b1022206440e8899109a00242d582b903160eac6fe8277142e02ac97c4033873e33f40278ccf01fe357c10e802d009634f405180050066058c034881310620df47038deb0bca06ec1778fcf1a4500ce1cf8cfd009e333c07f80050b9200ca027c037073e001420c4047844237aa00fc04f04ea2daa002c05b003e011c11b839f008e016c0028e1f00d601ba023c39f00b6081400f80611b35007e1cf807900aa011c67e80051c3e09b400f868d173501e61cf804719fa026c667804b00b6081402a80051c3e09b430e80fb0db2171470882311abe34f46f5802d01463ddc703868d02d617945398069200a204c03c883103760b54931927281370e7c02d8005046608bc2e2806e80d71b640a4405b80aa007c1794055873e001470f861d008e33f402a8d5f1a7a01ac36c85c51c220444667821d0136016c6cd82771bfa0f640c88b3f25fa40fc22e405b873e01546af80051c3e01ac36c8e110222333c01680fb00b5026e1cf80551abe001403585c51c3e1b647088f771c0e17940888ccf043a011c67e804b01f608dc1cf8d5f005a07a46f5816b00d2204c41881bb1a9e49cc17783091a4501ae02a806b073e357c0378ccf005a011c67e804b040a001470f826d01f6026a037c39f1a7a028c30e8047003e022437791d7096d01ae1cf80551abe001470f804719fa007c0358e17043e01bc7088495170a38e49508b7f09822e0a037c39f1abe087c0028e1f008e33f413680fb02220272035c06b00dd0276667804b005a026e01e8dea80df007c55f406b873e015469e8d5f008e33f400f8207043a366c6678277232a37f497e806e80ab0e7c02a8d9b00d601861cf804719fa013c0028e1f22a2210440c80610db217148e1839f1c2203ec11a8deb199e3ddc703802f229901861cf804719fa001470f91511d56211c13680fb0d1a0ae202ac39f1de6385c076839f000a3bcc2e28e17008e33f470f826d003e03ec02a8061199e13b47038e991d2212140f48e111bd6005e57a8439002d01861cf801f022208bc7088b7f1d2210c47034055873e001477985c51c2e387c0238cfd003e38e402a8e91170a381c24a84ed1c2204446674055873e10a400285c51c2e011c67e8e1f04da007c07d808d03d2333c6f58af5002f005c1a4834f26120ae200bd0d70c460d1c15e4005873e007c6388c73000a366c02a8061025613f4118886d00823bec07c839f0aaa31c463987810efe005c9974061873e385c1cf8055000a366c305804719fa007c03081110976050470892fd050a1b946fe806f87b2032a030c39f00aa00146cd8c190082011c67e8db5013a097c30e80fb18de333c089804b0456018404d82851bfa11741ec8191018e207c410881d102a20b442382b90dc62d3c59f81e91bd62d240b58321064601bc0dc843b085e162c7a0409b873e015400f80051b3630646da8ccf008e044c03080410c3a33f4362875d0f8637f422e85a080c30e7c115804719fa012c04e825f01f6124c26b84d301923a6440f8e07102a00bc6054055873e00146cd8c191a7900161cf8055000a08441038ccf236a357a002c39f00aa011c67e801f000a333c8da8d3d20ba04447c9827f1c2237f41ec819116a62cfc04684c7169500161cf8055008e33f402780fb00ca044c7bb8e07005e00142e48068800b0e7c02a804700ca044c7bb8e070c0233f4132804f003e03ec408881d10c2001469e82ab20ba09fc6fe83d903220ee406687b309261afa002c39f008e33f4027826510223aac0f08319102e2174409886b00ca077400f840723860b546f5868d02d60c74002836b1bb2348c3b38ea51cf60bec710405f8bd21c4a002c39f05aa17b4108804719fa0994027801f210e0c147108dd9063a078441d883f10823a5442e88190bc60d9c002876721f6090202ac39f1c2e017c69e8055073e04446678e170426077407d87911c0e08f47484055873e011c67e801f01f6015202fc39f008e33f470b801f01f6017c667811100ab384407c83970dca015202fc065008e044c1cf80a3042603ec3c88e07090a39a2023c10d008d016e2e48049842201341338838808f0e7c02480f91c22187400f80570db21b9470f8e170c0217ac02d86470636034c06c80dd122a4014099804680b70e7c02d4049873e012402dce1100b61b9470b86d91c3e03e400f87ff073e)))) (q (q (q (ReplayFast.packedGroup 6 0x6d40d38a5b1ef62aaa14bc6db05be0a5c27842df8cba15b215ac7550f861ad435c82b485b31a3c02f42d78ab21e6c1e182d7017604dc85c8218857b1bdc37c814284bb0054565420f8852184c109821f045205941178327025d08263cd803581fa1fe40c8403180620af40c840318ece337c750820f21da081431e86cb0a3202140f280a7041200c401a420f8a32021412e90ff09d2107c757414383ca029c21980b2806b0974357803480bf0bc416c87f70eaa167c239862f22661aa43518eb5200e1e3431e805f0e420b7c0a18eaf041d0b7e3c6805f061e0b7c875820e85bf1e8c172816e85b34f742ac891485af1d5429742d3802a2bf2168c76120550b1628c891521520ddc1894223862e311411142bd8a32021215dc04308a90ae62998afc845708441158da4856b1a0497a426384c6026a0c8c03501370ad404d8190856b095c6bf42b38d3e0b6438085ca833f0e7c0cf42ab873e1e8214fc39f0fc508261cf820885270e7c1c84289873e1872143c39f0fd90a161cf852085070e7c3fa427b873e0aaa13cc39f1015024e1cf809284ef0e7c3f44271873e1bfa131c39f1f3d097e1cf87c884bb0e7c15a424f873e4bc2120c39f0b5908e61cf851e846f0e7c2964235873e274a060c39f018108ce1cf827080030e7c000422f873e19da112c39f044908b61cf864e844f0e7c1864223873e2eca110c39f152908761cf8cf084330e7c3604215873e0dba107c39f05ad08361cf91da83ff0e7c6f141fb873e37120fcc39f187507de1cf87a483e70e7c6ab41ed873e34ba0f5c39f1b3107a61cf8d5c83cf0e7c6c941e5873e38320f1c39f1b5d07861cf8d9483bb0e7c70141d9873e33e20e3c39f1c1107061cf8e12837f0e7c66841bd873e38620ddc39f19fd06e61cf8dec83530e7c6ce4191873e35920bfc39f1ab105b61cf8c9c82cb0e7c6a54161873e37e20aec39f18f1056e1cf838682a30e7c663414f873e383a0a4c39f1bd1051e1cf8d9682830e7c6654135873e33ba097c39f1b1104b61cf8ca882570e7c6f3411d873e33ea08cc39f19d504561cf838a820f0e7c1c140f9873e36da079c39f1b6103b61cf8d84819b0e7c6d940cb873e32c2064c39f191d031e1cf8cbe81670e7c70a40ab873e3872053c39f19a902761cf8d00813709540014079873e01e4001824d1a2502661cf84628123095c41e407984ae20d2037c66f000501b612582571b5900e601c85b708d20c6c1b18687036206a201cc5110072063c26382f680c313d40bf877c80b70e7c1274055802a2bea028c39f03060f041c4404781ea0d5c992403987be26d201ac39f0072008469f8d5303fe02dc01a80471f3d00ee45f867c80730e7c69f865b0042053c1cf8d3f276a00d422380210e0e02cc01d803908e100ee1fe84e106f900e61cf80211a7e00d4223870701664ed401d4035873e34fc32d8f9f004200d434285ef007100ee1298d71194e35ec6c084ed19d900e605180b7017200e485b4035873e34fc010803b0df200d4059823a806b0e7c0108d3f0cb611cc01a8f9f03d21a142da82d280770e7c0108d3f0146196c23980351d0a3e7c867803b18321c1c02f875680770e7c7cf90cf08e600d469f865b004200ec389839f1a7e11cc01080a31d0a0b9a01dcd530e8d00d61cf803480430e7c33c867b1a7e3e7c61d805b0902122424781c700aa008486786a7030a00ec1cf81c7014607ac013803f0a4100ee0108051046d00861cf80511a7e30ec02d8055004200ea028c39f091e12242408f9f0cf619e41cf8d3f038e30ec02d837b0146014403086a71e96061433e84f680c31ab46f784cb051101561bf882280a3433c35381850dde3d2a023cf930ad900861cf8d3f09020c0c2478489091a3e7c33d86791d6601441cf83031a7e071c0518021030a011c1a280b080430e7c12c8d3f038e028c23786cb0d6e1a9c1e786ad099601540308e151aca33547068e2500423682030c253194e35a46c08d771a660f4417c886880b70e7c3eb878e80ab071c1bd827d0d8d014605787fd06f61f32023c39f1a7e028c08980b080770e7c23990ed006b360c04c82de806700b40198433049632ea019c24b1b8100b61258dc6803f18543fc4017873e3462002c39f1a81000e1cf868d000600142874003873e005c1cf80031c3e007c1408d3c803f0e7c0018e1f05020e7c00f80050006387c3ae86f5212a12145228d9b013e0d946fe8db504ba1284237861d005a01b4667885900f900b61cf801f0006387c2668105199d007e1cf842c802f040467e400380c2001400f879f073e007c01a8e110db2000c019802d0d12001400b805a803f000c01a802d0d123bcc3814017873e00d470886d9000600cc0168005142608bc11881e9199e37ac00b8e168007000c01680050841000e1cf803b199e366c03080351c221b640198cfd1f12007c329800300aa36d201dc39f1b3600b401d91b51c2e37ac028804719f901ae13383d502290146028802c80c30e7c01a842c80b728249248a1e806b00d41cf8ccf020a0014346850e806b00b401a8051800a00ec8174035873e00d4016803b006600140288d9b045e11048ff843d02c610a42248e171bd6381c2eb9155116e217408c8c910bee0c6416a836880a30e7c67e8db5006617fc979883b108a06fa01ac39f005a46d470b85fb006a) (ReplayFast.packedGroup 6 0x25400f8067008e02c40548043009e060c07181f3052e038408589cb000a0f4c0c2834501ce02d2070c01f090a011c05480a1030a0382071c04f0afe15d42bd856f06f502c600f8047012a121402180a900ce02c448a812703261a52058c04f0112044c1408158812b007c0508043012a004c7488ea1122a022409c4095814202c2033c01f0b0215d42bd856f0152019c748848d009e121404a85bb0d463e143818705089647943e883ff243e12941498297011e091493d82d103fa060c0f98005031e0f4c48e40958b0215d42bd856f1746025435892b881531234144406781c619e43518f57003e16042bf866701523e142e185b30aea15ec2b7818306fe0dec0c287cf0a76041c750882900ce2452083d32500861bbc20982e30e8213fc48a40e3803e16042ba857b0ade038c33d85f90bea17ac205804f094a05e45d18075247d038e00f85810c86038c3e3913b012a12342428709009e101c31f81231051038e00f8095091a013c75080e322761f0c165810681c7007c04a848d009e3a8424286430b021c0c7ab87cf0c5620a42e78379251102562c085750af615bc3648ba281071554531401f890a12340418047015a007c74880e3009e1cdc73b82090d5a0252071ce91091a17d4027838105c5007e041848d090a007c2fc85eb009e1c0c1048c190545007e023848d015a020c242801f009e1e6c39b80e31ced007e24680470916020c2428ea10276377c00f413b8ae615e409d801f803e1c2438187bf0ff1007e144862b0e6e007a09dc2890c7a1c0c73784090e761a0480c8609132d038e3568158803f1a84315801f01fa08da04ac6270e05011e2458046810712340418283001713bc00588288107123423f848b0b060c0c75081f6803b29fc891400d857224549928a9f003a003202ac089200a3cdc163401d953e162c9928915057200742ab808b204a2d240718297012a015427086130c76023c1a680830276053469c413b89c2022c2ab84b3169e106c15d8b2e81072454992808b0aae40945a48f7f153e162c4b2813b010247647a787e7010634e401384b324022d3a04ac01d012a2454992808b153e0004073c39d0101038e00e8a9f264a245415c8071251a335c1968b2f0a7e133c073401d953e4c9448a82b9004a130400e808f01c60a5c802807102420cb461b8080803b259448a801d07b60b640fa401d922a26a461f832d1f720ae40128a9f1f5a062400e81e481c72a7c04780810fce038a0a6c7e70101039e2c5928d19ae2cbc01583db169e438c230814d1141003600e800c812b007454f405589c2275200ec965264a245415c87d10102025402a808f0ff2151c0ae829701c6155c045801d1efe039c5a784b305fd039e270824308360aec19c401d922a4c940458557052e023c2a3896525c2007480f839b0e4a04840739211169e3e54900909b0c261fcc06c813281cf22844518855113a0bf43b981cb0c260892071c08f122a0ae401280e701c6228c44e827316923cd4970872524fd05760478547264a245415c815d004a039c07180710aa6228c9708971113a1c94437415da64a245404484e10c7e3dc202ac09512ca4c9448a82d902ba0094045863b00aa3cdc46282c7052d057604082b90fa213040ae409581024c9448a82b90fa2015c3fd87ff09861d540bd8297054202543ed87dc82f7022480282c7004a05762a282fe812b0ae45a784610eaa4c9448a809510fe0ab414b8089200a0b1c01284e30c9a126204ac4610b2a057202ac2b901163e743e8817b12722c2454f8aeb012a01543fd8a5709c23d84565417b857208140458f9d002a259404a8b4f0ff612cc31d84e12222001c160822a82bb21dc926414d90f24932078c0151611012e0458024801b05342398081073602141788015034200345ac805f011e151c392829f244640d402592110c922d3c01286bb0bd22eb2025c725114622748168716801b068400a839b010a03c45a8855305ce003401284e1016612cc2d18b4f20e2434414b863b2346023a006c39b014e1e5400a896712c605742ca84c10a8a1924059889f1142136443f88791d7e2d3c3d787ad112e40548e884b10cd619cc38f817d02f61a5c025800c85cf0214045802509820bb20a6c47301020e6c173802b000200540d0808b00b20dcc012854502990b9e1ed802b08e60b9c00084c305db044405942e7873632f42d242e5872a000a16fc4570049023e04782df0f7206c40db81a7036a27fc55590bf14b50a760d88a42811f1ee40d3808e827b12e4836408f827a1ee40d8829d1556124c075808e853b1ee40d88aab05ca0a743dc42e5827a1ee40d88ad7004a03ac25c85450fe20bb41d482e523aa158c2ae8c3285cb21fc442889f11e644642af91228107153c04186a485bf2c8c0d88bdc853b0b7c194427588ca09968138024827b1b9c582865d027906a613281a8849f093c37d819e83df1f140f741ed8a0a3da208cc11904ea07b20f7c799069e1d6a0f2c08503c9015600a8afe804b009402a8a68804b009440181b1034e06d402282f714a219740a99043159a049614e8296804b06c4092818b004a2c52092c435121e0bda08fc37524d21ffa012c1b105ee1bac0d88cbd05ca2bb40d88b17024a00940228f3503de2c3c090811e85cb06c465e8b17127e0d241d28f8f008a1c7458742df8362)) (q (ReplayFast.packedGroup 6 0x5e2b883030955004e0018049002601f404b80e3002e0aac3008069015e02b401785eb104e122c07b8083009a101c027905d04fe1cdc34e80c0809b000c15580170cde0a24386873b08d20edc12682b1053603cc0358b9e805f000c024801301c60aac03e8025009a00bc36f814280d3004c071804900061b8403440978026038c00980010ff6012403e801300060aac00b8289049a1b8412080f3080e103416b905c80fb004c02480030002001407182ab0c821ffa03dc75b14c101ae3308f4d0c864712034c0030482093487f80f280270124009801f010a01a40a1819100aa0092034c0490026007c0ac8005211601ea009c049002601a438287030c7e0012034c069009e012416e40698026012402a8fb31d2101560ac908b2385004e024802500aa3a6400980850285015601282770482013421c930504710126024808509be138402a8013032243fc11b405580863a640a44049809200040cf891480930434001828900021f44002804909ba155c02a8eb71b16038c0478671031e0bd4097803f0e4d012600180010092025c07181011832042a024cf77051200bc027844f015e121c0248535070a1ffa026c277032a000a017c01301c617b4203801300061b4401780990372103419987810efe45fa017c005002601ac0b580030da20ac4126840705aa0014118801300d6081407d807d03c603e4076802f081a013403487670a0d01f614d8003056219bc002801300f604343e88b9f014608c42f6840700820a24122885b056639ec135860502de04c405c91cd0b6d01ae001828904ee093420385ed0196038c368806b037d01ee009800300f6050437080e280f7000c012825500f6057c120407b804a000c126803d0026001414484070bda01ec035801680f7004c071406b881a417433082b280931e6c3fd403d83c610cc07940138d960094002820501f6000c01e84df02b218f43788255049a023c083804902da06fc1188013018e01ec096826700d6054413e81088093000c12a8025040a03ec03e8433005e070412082310256051c4348361009101f60128205019100f63658025000a081407d800300fa1bf43788255049a041c053803d019307740e3817f0ca208c40f0826707f100f61028433005e070412082310256051c02682670079029e12a90ff02d901f6012800304aa032403e409d808a0214053819101fe14ac04e410b849a1b7406641018da21b740de40c9a1fe000c12680cb019a10dc0f14097847a001203dc12d037e050445680c8802f1b8400b40578f6e2e5200bc6d10381001603d80970326015c1448297023a0404002810b022201cc0978109023204d4378915d002e311c10e41358e0606ec63b81a882331a243818c7723860464103826d026904be0a9813a82131f742b081a71595001614b822f00ae064c03d82972386013c11286fd0009040603d8297023a015c14480970326000c08081d31d220424088808b004a093408380a30075042614b8101238608ba080c07b052e04740c98057009e028c05c84df020200140c98057052e01ec08e804f014602e426f8101012e0a2418587d1021619f40458235050e1e042f4808f1d82063c145856a8203013c00b84470e0501f613b8239086e05fa03dc097264a054c0eb8037052e01140c980570512072c790807b00fa152c79c90a10aae136c08081090c76111439987c10ff10426084814e82033ce426d86130e0625fc114812e80f7054c14b8045027601ec012817b0dfa083c080417b821205ea0ebc0450326075c37e817c83af08bc14b41cb8032027c09d4097812e03d20cac24104aa057e219817e812f0a5c08e809682bb216c48a4005800a4cc4089411d8326015c01b8041044a001402786fd26620d4a04bc057023a065475b8289052e064c05c8fb10146013c75782792386075c18185b1122a04ec29485390a76057c81880970222138437a8025051e057415486d2812f2cb42298096832b3a4402181499ee6013a08ec19300ae03d405680af09be245400f912700260a5c144804f0d9e06544c489cb00090406080811c825f0524109812e833f03ac3fd4193852e059615680e280af0a5c0b282ad00ad05f60848105028105ee08081d882cb0a5c37b817b0dee31840f4822902c905ee14b821b043e05220b0c2bd049d057609681e1086e07aa0acc457033e00920a6c4e1004904ee8eb8784827312f457f412788360092022c0450a1d048e33782e480e32d3c0d88aa480cf019c0388015122a02043f38e5d01c600540d0800d0102137c48a858b004a49a493783bf24ca3a245a7868908e612e409e839b0b420582083c1e301e610cc21880cb019a46d437b804e80e31d9c0758a9f1486243a033c06701022c1a033c0eb122a151c3b380e30b121f9c0c78b49001a11bc26f810700ce228445180250c4a227494c827308e60a5c8028071024224749c983a2820f151c3f39115095e063c2c480e3122a259454f8b4900ce009488c8b4f095e1194851846f0a360e8c1a18473117e16da033c18f16921d3c4b2846f0ece155c0458895123a0e8c00f806708ae11542b58fe52239019e7d980672115038e18080eb0de606c458d40e1964e06c45f040b58b7e05b412480ca81631c4c14240a9992e08ec14b40958596097a023c74d0e46163c3ca91c71fa9007e246801f09ee) (ReplayFast.packedGroup 6 0x62424b402b8d32004c04787f90a861c8c3a68f49005623c4334889d1fe249aa015c7d3008d003600a932503620304015808f00ce068407e874f0b160054009800d01ce031c02c402b8056068400a858b01fa004c00680e700be01643a880c79f9a009404580c680570304015400d818200ac006802501e603d407380c90316021c07f808e8193039c88f82970026155c12c80fd03be00541e680c919021fe407fc41b22224c9207ec1b10f3200d207cc087011d03ce060801501dd02260448044801b003407b80f3018203be0d8802b03424c94038896500ce03bc04740f781e6068402c400d81ea00540d08545006a0ebc3a881b10f6609641e680c10602039c04083b3001a4c9425784650d56031c02682030112079c0ef829681eb00540d0807081e706c407580f081db0d7424f932c81cf005448a40c9875e0eb402c40c18182032400981b101ce03c473088ef1d7e06c407884790101039e07580c8819b14e478940c983420322065c39d0001032606482a1052d032699289150112031e0d8804d000103060d88799034200d205cc2ab000502de3b58003049a033205ac6f70161002e2bb800b0921013e0bc8ea9009d00ce01980008163004c0c840a9996a10c421c8cb2814f370c6df8433196d001e22b80250002001c05387e50866094c651400788ae00940008007015210e43ef40a98fc20002003c431086e001a053c2531ae5018603080008147390467384371c5902866e18e3104a2053a04ec3072109016e02d8000813314745e74097898a2bf202dc05b0ed500b601680b2812b0054049c1b10131021e009890e80bf1fdc3aa805f05b23a1c897903b0386355414b4081810e06c40404087960e069c1b981b514ba4e742288b06810b0efc7b240838a320002034c62b0c6a02c414340138026023c52180690fce110a03ec0fb264901ae2ab802480d3004c02983db0d96290c0d880548027014c00983db00a60b640e4810304421fbc30b405380a60b340fa4053834226aa028c1c30bda189c018404f8b9e184404a403b87c202ca018c6810e02215a00dc01b0062262401d80db181100c6018827b07860a42018c217006209ec2e185c70b76013c3858eb700a20a5c100828f044e262410880b480a300ec16792cd01120d6200dc04f0cae171c01f80510036046c12f4051807e00ec13d85c709360f0c02982cf009e1a0c027865700a209ec01f85c700760d1414780310b763adc100863d201e2452029c04f0cf2085a024c3cb1e7d00ee027865700a24c92018c03104f626241dd82908063170c2dd85b30b8e1d4c928803b00620b3a01dc27b0b7616cc04983bb030a0a341488739007e0fea018c03b052e1e04759842b00620f6a01dc23f052e197c1148c430436328a01aca9d03622d22017c02f04ee013c0518f4b1312261c6a9828900a600ec48a402f80ca00bc02780a3008602e4242801f01c6012405080348093013c0548c19039d00d6017804f0146010c05c82830606122c23f8fc7062900be01784a5006a00bc141804f01460a24181804900d61e6c8608755062e0ba418a803f1d0a0ddc1bf8027044640f403e821508d20b5c15b404980ca000403481450586025a01ac03507b61ffc04d4035806a00bc0328001052603ac48a939f009206c40d0804c8093012474e402f80ca000403480830e761cf439a802f010a021c012809d0ff21ffc27080eb1ea6245204ec02f0512026c1ed80fd09c244ec8a592e2810f019400084370472028404e8191053a039c5214085810600bc39a873d0e760194000806905060a2418185990f1202142808087004a1b5c1a884dd03021caa043c283009e10dc219823904820ccc23d84df06f601f2042c5990a1a245429480eb23420b343fc8262805f013c05180b71f9e1664017408380ca0004034808501060c0c04380a187b6026c3c087fe810f0a0c02780a9214e115c043847b09ba121c1b8806b1fd64c92043c04f014602dc74280b9021a021c7d28914810701940008069010a020c22b84e109b602da041c04f014617a431d873f243e1c3c0418246810b0a0c02780a305120c0c0128437086608e412080a108f6121c1bd8085207a060c05384df2649029e1448fc30c1a01aa042c5e900ca198c3cd879d1cee1cdc39f80850c4e1e0414b91e1278902860128433048202dc086804f01463a14032800102de0b1204ec437086608e437e8240813306840064097804a10dc11c406b87b601aa042c69f090501a612b80688107312c3fc80fd013501f61ed849d00d71fec04d406984a635ba030ccb504a2317c715405b887210c466d825119650156033808e809b0dcc1ce8a9e80930e543a24041949e0e74548403d95a206c45cb401381d62452000c0130002010c24680b701721a0c596801300020ff424684e1009100e622c80248003004c0268055000200f40e180410be642c4181805b0e96001404289150e5a1eac3be858101423d7c29a802709123cac1c288d302b2044c01c840d1e0a4144119810880b7018441b85cd022500f602a8001000a004c2e687ff02b2394c31c802525a602d402d803d086609240bf4055809a004c0428161004a138490392bd00aa422c0ac8c1303210136022817d1a0e004a024c6fb0139004e0098045045a01240208013205d01260098045020a09da017d3b901e9))) (q (q (ReplayFast.packedGroup 6 0x13604080510142023c4c48001003a021c02640518142023c005808100a201141ac808900820014043839500fd01460b28297008a013e044891480831c2487a80b0803701ac025810a8017002c4f080810bce19a43098017038646d4041801d003619fc2ad801f00a2011c04785890a8e050438c814d273e0d6200dc00b0102005c8da801d038627842f385c30cf2196c00d402d8cca013a00dc0e30026006c01687fb0ffe1dfc8de401b898e09d400640178bce02d433f92d30035002e0d08289015e02b4005802f010601bc239808900ea26240718271004e18f4911813f00d1002e05680af03420a2400585ed236a076c118801701d20664893804103520112020c081003a0004144809100da04541648305004e01e406b8063141605d40b4804081d302048da801d015e005c0d082310bda076c00580ad003e11fc24580e30cde03a40fd81ab01be00320d5d1b5008903a604080e30cde007492c80e700020a241228fc706f60acc192808f069e010445f802701ae03a20d4c0d704fa02ec01341a1a386067e017851900de038c00280b0832b3e6c013419381261a4c08f413f922a475c09f413b81261a44023411d8e760472083c4b9023d02a608380e28033006409d40a785be02a40534139810e01fa006c00d0271025e0068096832300341d84189801a117a0bcc00d1d3905de006834a829b0034965414b801a29ba094c00d1271047e0068afe81ff003458f40ef801a2922073c00d15d503460068b0081970034527409b801a24ea04ac00d126d024e0068aca80ff003454f407b81fe041c0a6406f81021464037405f80d605da011c08d00090036006808101ce06bc02580ca802b05540398384801b017c047800d002a06bc06b80df01a2036c04080e700f6164400981b1034225945a7911911421894094802300c34d64013813700fe05ba02fc00d002a06bc06f80db017a020403d8591002606c40438b4f2232227c450887f0c4a3afc0d58498802b06c4040807b0b22004c00a81a100be2d64030853101c5018607381af034200540d8809305720034009905b028e2d3c02284b90112018404d405f81ce02040d781a1002a06c404982b900f6004c04a80e301de017c0a384b9011e011461b80890312026e00280b2812b020400a807b0b22003400981b10d963c3444f88a110fe3afc519856307863d6c24e92b3169d024e237809480f706b40d88093034201ea049c1b1002a024c2a9894a812700540d0832d002a024c0d881a112ca06bc2cc91a500260184000808900e6052c0bc800503f2026c05881f0801b00340d8825d023d028606d8f9080c30e74040405b80b6018405040e58d6603920c7c04b1f39061606e80448287050c0714183839e060638180e282ff049c081810a82fb03fc071417b80264b1c04041718e0e098408c414f81c603fc0a7414982920b7a0b6c14901c504ee067813a823b17d408e416b80d6012c0b84161809601ac7f9415f85b2038a0acc089070905460258044829f041c0938118829b032409380248227049c25340fb81f6139a022c1130089041608280448207040c0224149829a0112046c08d008901de03b80448097012c02240af815e01120a3c4df00890516269804482871364022410d821a0112087c10f00890446088804481bf037c02240db81b6011203ac0750089035606a804481af035c02240d981b2011206ec0dd0089033e0678044815b02b4022407380e6011203fc07f0089034e069804481a3034402241418fa60fda09ac7d90725005e2b3801681230244000412d8b0e109a005c569001504ae1ba82be823f00342b0411d8852104a08dc429081d009622d80248233114c012410b88aa0092083c4d50049041626e80248207135c01241018c7e009207fc63b00490236046802481fb100c01240f78c66009207ac62d004903ce31b802480ef01dc01240f18a9e0092064c555004900a60148bb4818f2a240d88a5481832edc0d88af081172a4c0d88a5e810b245c0d8890c80cf269c0d8894680b30b6c4de401d872a0002006c067122a019c00e81a100e2003402c87590b3a02140ab8a2b08461544277876303620ef44b293250126442c394405983620684033808b168a0204042801d00e20034047811f0a8e06b402c8a6123464c942a98971052d02160d881a100ce022c5a2832d0a7e00740388013001a02048308059122a021408f408b80ce24540068e890342019c045832d00b203042928559011e019c0d0801d00e2004c992809309a63e8c34480810f2a4a744ee40c1801a019c0d881a112ca4c940498e9b217204c42db408b9e6a003202ac6cb0ffd00ae21f80650415007600e80672649007600a8093002a06c400e80e30342259425e858b0026003448a8157010200ac012911911420a84312829712e24014821855302420cac48e8de08057055c0458557112a3e740b8832b10a2023a00ec01d0d9606c400a80550026017c48a401d81ee162c01580250026446444f8ecf10fe12e434c92e723aa158c134801c80cf3af4006402b810206c4015804781e22632015c02b1f821e5434c8013036200540d0910d12ca019c44a8914805703dc015853f0c7615543ca869900260034473847311da1c6402387bb25760e840d881ad04b601ea033c1b105a60bd2023c597002623bc3128ebf09f6) (ReplayFast.packedGroup 6 0x760028023078a07fa00dc01d0045001600080050b0a0004002814b25d20004002801b01320e341978023017a009406780db01aa015c1d4869902f623cc47a8885114e052c0a98027026605ac25c8748804f0004009930f22320582012c001000a161200dc001000a006c06e85848037050c0028045006e0004197814b0b0a01cc09740058026008c013803d0286006c022891500620224260803b07c2001200dc027004602940118027007a037c0a18013034e245408491dd0036192444f8ecf0069006e00080d901a6049c025806b0036009402181951d6100d6011803f011e00d40448124807f008c1f68080807b009c0268023034e01c2013c0a10026008c013814301ba01d48eb8037007a192444f81b51d9e013c0a9935300e6066c2bf812f074212a401f8058809f059c04280ef0ebe0ea401fc68902f500f606e81430046044c018857f08da0fbc1884027809a008c01e806701c20ea4027805d013e035403480c702a605ac090803f0266009c07f813108e604d40404069836a008a02ec02300620172027c04d007a038401183a91d7a013c060405d836a031a027c751098215141d98080809b008c02681b5122a1974037404d8966161c009804f017a01ec0b6804b00ba169c28b85471f42023c440804d10f23f9a02ec01300f612cc2c3889f114221fc43c8fa11cca105c1f9801a809f12cc2308587002600c432488a110f211dc02e92e9009d01760d38022809f00042c6403580463e740408ed1006900ce2a28013009d00c60b681508047000401882b901ce004c019811f00ba01fc011804714ae028404940238046017465e807e80bb00cc08f8069004600c4094805b02be03e202dc00103160ae423085870026039c02381910ea202043ca8f23076623cc47a85150a2e22142b2818d1f4100ce00080230062039c09482b90286016c03f8087011e00cc02e8081008e064426085450ee1016e011815301ba3e92011c915002600c407380230286043408f805b1fd6011a02dc0010572295c04540238002032c2a4801302520ae40188023009e047c06e807501d6475c01b805b01d9013e32488a310e6228443c889f10fe13042c3846100f6405423b80bd0d1219a40228f590305008e00080cb0a920ae42c380130062039c027811f00d2118490888a1114621e444e84770cd201dc04780230a9a03c40bc40778002004c075817d03121a240c04023809e032c2a4803103de008c040404f8252037403a811323ae00dc03b880e8047000401880e70e9e0ae42c38013023e01a423092110eee41dc44f88a10c2621fc43c847508ee0fcc3d382df0046013a045cf91012501ee43291d080633af401880798272023a03ac143030900c6000808100260ae475e8031008e19d448a8f9d00963b64324812111423eb475f80d125863cd428c4069800201a200ec01d010101be07781cd01150176025805c80db03240a7404d82fa0132034c2b90966047a031c7c501960d3c073400d802e0032030c6cb22e5017603d80e280b7039407140518d9603ea027c17101c501360a480e280831b2c179403380ba038a018d2c901c500be23580e2805b1b2c23e40218fee038a00fc6cb0ff5003e75e807c8003003c00080178cba01f2007c001001b0a641578092800f004c08f81ed222d00060008105028e038c00382970c3200340a284af0222003a003c017001a02040008147091204440038083051216bc3ff4017810200040a387fb000f001c000814701c6004c08284850912044433780a2801b00040a3800c802b005403040078002051c071800b0c2600040a28147020a12bc00391b5001f038c00980810cde007488b88a5118e1ba4344817707861272003c001002e00bc0888082800300040078007020203dc8e080b5033d001e003800c801f0004003800f001a007c01091b5016a0902010c0130102007401080930482445c8e1889f0c7a3b3c047808700fe3af4075879924f2011a010c6f7185600ca007c001015a02bc007801f004201148da80b50512449c0cf8311009d008604080ad015e2624041801d0252041c06e80d9004e22fc48a400f898e038a000c00700020036071800b85620a6c0494001815a001c00f800d0002262400f8007015a00340008081015e002c044800f072a04a40ae400f80ea013c8eb8027038a08741eb40018002092c053400d98560d04381400b81020a5c005801d052a024a005c0810082001428c83950252216c48a8073074d001e006801f009a002c05780ad000e06640c186b10e12493c1448081005a05240008083003a016c198800f0322041c12b827f1c51001e056800d009a19ec33c8007038631848588031219e00b43de4007815a0034009801f009a002c01080070dda2624781802d86b20224039800500c21462006c081009a002c0288519072a04a405780ad001a123c246802d000e0d640398060805b48d418185f318c209bc05f882f00590036057808100a20e5428c80e30cde01340058183005e018c1aa8199224e0344034827f1bba02ec0ad8219013a11a40068d2880d3020433780b70dca07ea031c0510a3200bc0058183015e02041ca8129009a3a442fc8ddf0ba6478403187fb046d018e122827f0812074408e808c80a3002c07180b90b720004057801300a21fec0028d31009d014605586e50165)) (q (ReplayFast.packedGroup 5 0x18400680810f2a1ecc02980190196006c0448009003e003c324889f1d9e01643dd807f01ba0072007c04b001d00761d78f3b01cd006600c8163122900660068013008a1524872889f1d9e0064049801d273601cc08f401980de009a007c00d0192040c0bf802d00cd0036012805d012e01c40da804d02a6003401080d5001e154c0998172801f025c01080db00ae03740218031012206d4026800f017a00a40a98013074601dc656813d1146012c44e80190046023c0ac82968043025c0da92e9009900661a4808b00bd003e75e8096801b00440a980188013023c043800f011e00fc0108035001a026c04a80930b26011468188a3113a228475f889f1d9e151c06d8fdb129a3cec023806300d601d467a881f001100fe03f8035041900860478045006a164c0278d03114a231c00f803f00aa008403f40558d12096483e802100c100fe0118297007e260c03d86130042011c046807f025608f2001c08500aa0e64001409f8206099202ec1b7004900b62f8802d00ba0992005c00f010100160058004813b064c002406182760012000c00500020182028c0050002014204cc001023500a6000802880af000402b409780021612048c0050002144a045c541000901060208004811300040c4408580021cbc002407b85d6001203bc001261d01d6272800480e712d4002407180020cba037cfc5000901b60ea800480d723dc0024069818a0012016c02d0009019e71d800480bb0014000914680b73c3400240599e1e001202ac66f0009013e3368004809b00042ed404589860012021c001013100fe3748004807b00042cd403b8c32001201bc7d5000900d602a800480631a4c002402580020ae2011c2a1000900861528004803f0a9c002401b803e0012007c001000a1cbc09140058002008c01080470572004c002801b023e003c07380c30126009402d865d00fd00763ca8080803700140d980010026009400e80a900420ae4324889f1d9e008c023801b0062024a017cebd00fd006e170801a804b000401080970009007600080230042011c00980250126007408f869903110076012800500fa0074000802100260ae4324889f1d9e024c0118047010249e4013cebd01cd0076000801d000a01f40a98021057200940498023008e004c093802f004e439444f8ecf0063003c040927901cd009e09380210b3a04a42a3853f011e034403680fd032d003e0078004804b005c002402381d6006a010c1b7000900760d98004803701f4002c0010046001400d801d00260094010808f0102069c2c482f5122a151c032804b01121924260829711460d7c30d88731dfe4c9a012c3e30045) (q (ReplayFast.packedGroup 4 0xc000811f034a003c023800324da15f435e80df013e00442564001801a124c03e8005000200ca002c18f1229000e0068003001e011c2cf8013008a001c002808100121d5400b8015195a0f2406880cb02a628aa00bc00d000a003c0238013010200243aa811f10ce1a2496c809c802b0034027811f114221e409683f3114a231c0078047002600240648015023200e4028810f1fd50056006800f008e04a430980f501e601b430a868900920272002c00f008e000c0ce8004800f000c00780cd008d000e03e8003000e047c0938011801a161c009805b114621cc2a28045082e14e403f8915010e023c0ac8297007600aa003c53900fe124c48a8087011e056414b800d008a02041058065009600ec003400380fe01e448a807d010200342c3801301ce005c04983ad0032016c44f887f00d2047c008800308e50046006800f008e1e6c2cf812913520054068803d0022061c069846d1cc60fd404c8583056a31fa00cc00f008e1e6c2cf812900961cb404189a9002a00f47254017801a003c02387550f360f0c96c87db0d12047c433804b02de0e1408b8155043204dc041400f8102003400e8019273a01fc3ca80370b26013c3d9801b00120114035811f002e003c88b889f11423b3c75f8ec70f52400407340198032032a00ec7b30126) (ReplayFast.packedGroup 1 0x5800500fe000400181a3019603e40ab81a502b20102002cebd00050006001802f0102003400980090316)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29879 : (runProg 6 (evenMask 217) (s29879,get4 s29879 0) p29879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h48 h70 h78 h88 h92 h93 h96 h112 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R (R Z4766 u78 78) u126 126),Z986,Z986⟩,⟨Z1770,Z5819,Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z7775,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z179,Z3682,Z179,Z179⟩,⟨Z1190,(R Z4992 u96 96),Z1190,Z1190⟩,⟨(R u70 Z1979 70),Z6626,(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R Z2783 u86 86)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4002,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1339,(R (R Z5151 u78 78) u96 96),Z1339,Z1339⟩,⟨Z2197,Z7144,Z2197,Z2197⟩,(R Z2888 u88 88)⟩,⟨⟨(R u109 Z659 109),(R Z4382 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1510 93),Z5389,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2327 109),Z7487,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3089⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3386,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,Z4823,Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z6182,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,Z7792,Z2652,Z2652⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3759,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1208 24),(R Z5064 u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2032,Z6787,Z2032,Z2032⟩,Z2812⟩,⟨⟨Z459,(R Z4116 u126 126),Z459,Z459⟩,⟨Z1366,(R Z5174 u78 78),Z1366,Z1366⟩,⟨(R u107 Z2226 107),Z7260,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2957⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R Z4556 u96 96),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1572,(R Z5550 u96 96),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7538,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3169⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3505,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1068 u29 29),Z4900,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1869,Z6368,Z1869,Z1869⟩,⟨Z2674,Z7845,Z2674,Z2674⟩⟩,⟨⟨Z305,Z3821,Z305,Z305⟩,⟨(R Z1279 u29 29),(R Z5085 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u48 Z2060 48),(R Z6842 u92 92),(R u48 Z2060 48),(R u48 Z2060 48)⟩,Z2835⟩,⟨⟨(R Z507 u78 78),(R Z4156 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,(R Z5206 u126 126),Z1416,Z1416⟩,⟨(R u43 Z2244 43),(R Z7434 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2994 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4592,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1612 93),(R Z5753 u96 96),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2514 113),Z7617,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3606,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1152 24),(R Z4927 u96 96),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z1892 45),(R Z6556 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113)⟩,⟨⟨Z340,Z3873,Z340,Z340⟩,⟨Z1313,(R Z5119 u78 78),Z1313,Z1313⟩,⟨Z2094,Z6871,Z2094,Z2094⟩,(R u24 Z2856 24)⟩,⟨⟨(R u107 Z558 107),Z4202,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1432,Z5336,Z1432,Z1432⟩,⟨(R u45 Z2307 45),Z7458,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z957,Z4728,Z957,Z957⟩,⟨(R u24 (R u16 Z1639 16) 24),(R Z5773 u96 96),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u49 Z2530 49),Z7732,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u48 Z3272 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z991,Z4785,Z991,Z991⟩,⟨Z1775,Z5870,Z1775,Z1775⟩,⟨(R u113 Z2613 113),Z7779,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z184,Z3707,Z184,Z184⟩,⟨Z1194,(R Z5014 u96 96),Z1194,Z1194⟩,⟨(R u70 Z1985 70),Z6698,(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2787⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4040,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1343,(R (R Z5156 u78 78) u96 96),Z1343,Z1343⟩,⟨Z2201,Z7193,Z2201,Z2201⟩,(R Z2892 u88 88)⟩,⟨⟨(R u16 Z683 16),Z4408,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1516 93),(R Z5413 u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z7522 u92 92),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,Z3099⟩⟩,⟨⟨⟨Z35,Z3418,Z35,Z35⟩,⟨(R u24 Z1007 24),(R Z4839 u96 96),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1837,Z6300,Z1837,Z1837⟩,⟨Z2660,Z7804,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R Z5069 u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2046,Z6797,Z2046,Z2046⟩,Z2818⟩,⟨⟨Z478,(R Z4126 u78 78),Z478,Z478⟩,⟨Z1385,(R Z5179 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z7279,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2965⟩,⟨⟨(R u16 Z788 16),(R Z4564 u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1581,(R Z5588 u96 96),Z1581,Z1581⟩,⟨(R u49 Z2490 49),Z7565,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3179⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),(R Z4907 u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z1876,Z6414,Z1876,Z1876⟩,Z2678⟩,⟨⟨Z323,Z3830,Z323,Z323⟩,⟨(R u93 Z1286 93),(R Z5103 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u48 Z2067 48),Z6849,(R u48 Z2067 48),(R u48 Z2067 48)⟩,Z2839⟩,⟨⟨(R Z511 u78 78),(R Z4164 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1420,(R Z5248 u96 96),Z1420,Z1420⟩,⟨(R u48 (R u43 Z2249 43) 48),Z7443,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,(R Z2998 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4624,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,(R Z5758 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2518 113),Z7623,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3260⟩⟩,⟨⟨⟨Z162,Z3632,Z162,Z162⟩,⟨(R u24 Z1156 24),Z4939,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z1925 109),Z6578,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2734⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨Z1318,(R Z5126 u78 78),Z1318,Z1318⟩,⟨(R Z2100 u112 112),Z7044,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2861⟩,⟨⟨Z579,(R Z4216 u96 96),Z579,Z579⟩,⟨Z1437,(R Z5342 u96 96),Z1437,Z1437⟩,⟨(R u109 Z2314 109),Z7467,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3063⟩,⟨⟨Z967,Z4735,Z967,Z967⟩,⟨(R u24 (R u16 Z1645 16) 24),(R Z5778 u96 96),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u113 Z2550 113),(R Z7736 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z995 24),Z4792,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1780,Z5978,Z1780,Z1780⟩,⟨Z2626,Z7783,Z2626,Z2626⟩⟩,⟨⟨Z188,Z3713,Z188,Z188⟩,⟨(R Z1198 u88 88),(R (R Z5019 u96 96) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1990,Z6742,Z1990,Z1990⟩,Z2796⟩,⟨⟨(R u70 Z392 70),Z4060,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1353,(R Z5161 u78 78),Z1353,Z1353⟩,⟨Z2205,Z7214,Z2205,Z2205⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 Z732 16),(R Z4474 u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u22 Z1530 22),(R Z5511 u96 96),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2336 45),(R Z7530 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3103 u92 92)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R Z4861 u96 96),Z1019,Z1019⟩,⟨Z1849,Z6328,Z1849,Z1849⟩,⟨Z2665,Z7833,Z2665,Z2665⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),Z3793,(R (R (R u70 Z294 70) u78 78) u86 86),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1216 22) 24),(R Z5074 u78 78),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z2050,Z6809,Z2050,Z2050⟩,Z2822⟩,⟨⟨Z488,(R Z4138 u78 78),Z488,Z488⟩,⟨(R Z1407 u92 92),(R Z5187 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2235 107),Z7406,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2975⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R Z4575 u96 96),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1591,(R Z5616 u96 96),Z1591,Z1591⟩,⟨(R u113 Z2506 113),Z7599,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1104 22),(R Z4912 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1883,Z6426,Z1883,Z1883⟩,(R u49 Z2682 49)⟩,⟨⟨Z329,Z3854,Z329,Z329⟩,⟨(R u93 Z1293 93),(R Z5108 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2078,Z6853,Z2078,Z2078⟩,(R u24 Z2844 24)⟩,⟨⟨(R u107 Z542 107),(R Z4176 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1424,(R Z5271 u96 96),Z1424,Z1424⟩,⟨(R u107 Z2271 107),(R Z7450 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z924,(R Z4688 u126 126),Z924,Z924⟩,⟨(R u24 Z1627 24),(R Z5762 u96 96),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨Z2522,(R Z7693 u92 92),Z2522,Z2522⟩,Z3264⟩⟩,⟨⟨⟨Z167,Z3641,Z167,Z167⟩,⟨Z1161,Z4949,Z1161,Z1161⟩,⟨Z1955,Z6586,Z1955,Z1955⟩,(R u22 Z2750 22)⟩,⟨⟨Z348,Z3883,Z348,Z348⟩,⟨Z1322,(R Z5131 u78 78),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7091,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2871⟩,⟨⟨(R Z613 u80 80),(R Z4248 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5373 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z7473,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3073⟩,⟨⟨Z971,(R Z4754 u78 78),Z971,Z971⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5786 u96 96) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7740 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u48 Z3281 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,Z4814,Z999,Z999⟩,⟨(R u43 Z1789 43),Z6006,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,Z7788,Z2647,Z2647⟩⟩,⟨⟨Z192,Z3733,Z192,Z192⟩,⟨(R u24 (R u22 Z1204 22) 24),(R Z5059 u78 78),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨(R Z2018 u47 47),Z6780,(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2807⟩,⟨⟨(R u65 Z437 65),(R Z4084 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1360,(R Z5165 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z7239,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2946⟩,⟨⟨(R Z774 u80 80),Z4492,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u22 Z1537 22),(R Z5545 u96 96),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2360 109),Z7534,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4866 u96 96) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1856,Z6346,Z1856,Z1856⟩,⟨Z2669,Z7838,Z2669,Z2669⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),Z3799,(R (R (R u70 Z298 70) u78 78) u86 86),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨(R u24 Z1226 24),(R Z5080 u78 78),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u48 Z2054 48),Z6814,(R u48 Z2054 48),(R u48 Z2054 48)⟩,Z2830⟩,⟨⟨Z500,(R (R Z4150 u78 78) u96 96),Z500,Z500⟩,⟨(R Z1411 u92 92),(R Z5191 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2239 107),Z7417,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2987⟩,⟨⟨(R u16 Z798 16),(R (R Z4582 u96 96) u126 126),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R Z1596 u29 29),(R Z5666 u96 96),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨(R u113 Z2510 113),Z7603,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3234 u47 47)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z4917 u78 78),Z1148,Z1148⟩,⟨Z1887,Z6442,Z1887,Z1887⟩,(R u113 Z2713 113)⟩,⟨⟨Z333,Z3861,Z333,Z333⟩,⟨Z1309,(R (R Z5113 u78 78) u126 126),Z1309,Z1309⟩,⟨Z2085,Z6863,Z2085,Z2085⟩,(R u24 Z2850 24)⟩,⟨⟨(R u107 Z551 107),(R (R Z4184 u78 78) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1428,(R Z5276 u96 96),Z1428,Z1428⟩,⟨(R u107 Z2278 107),Z7454,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z933,(R Z4714 u126 126),Z933,Z933⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5768 u96 96),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u49 Z2526 49),Z7701,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3268⟩⟩,⟨⟨⟨Z175,Z3672,Z175,Z175⟩,⟨Z1186,(R Z4981 u96 96),Z1186,Z1186⟩,⟨(R Z1969 u6 6),Z6597,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2763⟩,⟨⟨Z352,(R Z3978 u78 78),Z352,Z352⟩,⟨Z1326,(R Z5137 u78 78),Z1326,Z1326⟩,⟨Z2175,Z7139,Z2175,Z2175⟩,Z2878⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4278,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1504 93),(R Z5379 u96 96),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2323 109),Z7479,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3078⟩,⟨⟨Z981,(R Z4759 u78 78),Z981,Z981⟩,⟨Z1754,Z5792,Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z7770,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,(R Z4767 u78 78),Z988,Z988⟩,⟨Z1771,(R Z5837 u126 126),Z1771,Z1771⟩,⟨(R u113 Z2603 113),Z7776,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z180,Z3683,Z180,Z180⟩,⟨Z1191,Z4999,Z1191,Z1191⟩,⟨Z1981,Z6628,Z1981,Z1981⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨(R u24 Z363 24),(R Z4010 u96 96),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1340,(R (R Z5153 u78 78) u96 96),Z1340,Z1340⟩,⟨Z2198,Z7167,Z2198,Z2198⟩,(R Z2889 u88 88)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4384 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1513 93),Z5393,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2328 109),Z7488,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3090⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3388,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R Z4824 u126 126),Z1004,Z1004⟩,⟨(R u107 Z1828 107),Z6198,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2653,Z7793,Z2653,Z2653⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3760,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1209 24),(R Z5065 u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2041,Z6788,Z2041,Z2041⟩,Z2815⟩,⟨⟨Z471,Z4120,Z471,Z471⟩,⟨Z1367,(R Z5175 u78 78),Z1367,Z1367⟩,⟨(R u107 Z2227 107),Z7261,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2958⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4558 u96 96),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1577,(R Z5582 u126 126),Z1577,Z1577⟩,⟨(R u48 (R u16 Z2453 16) 48),Z7545,(R u48 (R u16 Z2453 16) 48),(R u48 (R u16 Z2453 16) 48)⟩,Z3171⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3506,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u93 Z1082 93),(R Z4901 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1870,Z6406,Z1870,Z1870⟩,⟨Z2675,Z7848,Z2675,Z2675⟩⟩,⟨⟨Z310,Z3823,Z310,Z310⟩,⟨(R u93 Z1281 93),(R (R Z5086 u78 78) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u48 Z2063 48),(R Z6843 u92 92),(R u48 Z2063 48),(R u48 Z2063 48)⟩,Z2836⟩,⟨⟨(R Z508 u78 78),(R Z4158 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1417,(R Z5225 u96 96),Z1417,Z1417⟩,⟨(R u43 Z2245 43),Z7435,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2995 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1613 93),(R Z5754 u96 96),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2515 113),Z7618,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3246⟩⟩,⟨⟨⟨Z139,Z3608,Z139,Z139⟩,⟨(R u24 Z1153 24),Z4928,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u45 Z1904 45),(R Z6568 u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2725 113)⟩,⟨⟨Z341,Z3874,Z341,Z341⟩,⟨Z1314,(R Z5120 u78 78),Z1314,Z1314⟩,⟨(R Z2096 u112 112),Z6872,(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u24 Z2858 24)⟩,⟨⟨Z565,(R Z4213 u96 96),Z565,Z565⟩,⟨Z1433,Z5337,Z1433,Z1433⟩,⟨(R u45 Z2309 45),Z7459,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z958,(R Z4732 u126 126),Z958,Z958⟩,⟨(R u16 Z1641 16),(R Z5775 u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2531 49),(R Z7733 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,Z4787,Z992,Z992⟩,⟨Z1776,(R Z5871 u126 126),Z1776,Z1776⟩,⟨(R u113 Z2614 113),Z7780,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z185,Z3708,Z185,Z185⟩,⟨(R Z1195 u88 88),(R Z5015 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u70 Z1987 70),Z6700,(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2789⟩,⟨⟨(R u70 Z380 70),(R Z4044 u126 126),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1350,(R Z5157 u78 78),Z1350,Z1350⟩,⟨Z2202,Z7200,Z2202,Z2202⟩,Z2893⟩,⟨⟨Z724,(R Z4414 u126 126),Z724,Z724⟩,⟨(R u93 Z1517 93),(R Z5415 u126 126),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u48 (R u45 Z2333 45) 48),(R Z7526 u92 92),(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩,(R Z3100 u92 92)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1008 24),Z4846,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1838,(R Z6312 u92 92),Z1838,Z1838⟩,⟨Z2661,Z7819,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u22 Z1213 22) 24),(R Z5070 u78 78),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z2047,Z6800,Z2047,Z2047⟩,Z2819⟩,⟨⟨Z480,(R Z4128 u78 78),Z480,Z480⟩,⟨Z1397,(R Z5180 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2232 107),Z7398,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2968⟩,⟨⟨(R u16 Z789 16),(R Z4568 u96 96),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1582,Z5595,Z1582,Z1582⟩,⟨(R u49 Z2495 49),(R Z7588 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3180⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u22 Z1097 22) 24),(R Z4908 u78 78),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1879,Z6416,Z1879,Z1879⟩,Z2679⟩,⟨⟨Z324,Z3842,Z324,Z324⟩,⟨(R u93 Z1287 93),(R (R Z5105 u78 78) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u48 Z2069 48),Z6850,(R u48 Z2069 48),(R u48 Z2069 48)⟩,Z2840⟩,⟨⟨Z512,(R Z4166 u78 78),Z512,Z512⟩,⟨Z1421,(R Z5268 u96 96),Z1421,Z1421⟩,⟨(R u43 Z2250 43),(R Z7444 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2999⟩,⟨⟨Z883,Z4636,Z883,Z883⟩,⟨Z1618,(R (R Z5759 u96 96) u126 126),Z1618,Z1618⟩,⟨(R u113 Z2519 113),Z7628,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3261⟩⟩,⟨⟨⟨Z164,Z3633,Z164,Z164⟩,⟨(R u24 Z1157 24),Z4940,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 Z1930 109),Z6580,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2742⟩,⟨⟨Z345,Z3880,Z345,Z345⟩,⟨Z1319,(R (R Z5128 u78 78) u96 96),Z1319,Z1319⟩,⟨(R Z2101 u112 112),Z7073,(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2867⟩,⟨⟨(R u16 Z582 16),Z4224,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1439,Z5349,Z1439,Z1439⟩,⟨(R u109 Z2315 109),Z7468,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3065⟩,⟨⟨Z968,(R Z4741 u96 96),Z968,Z968⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5783 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7737 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z996 24),Z4795,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1781,(R Z5992 u92 92),Z1781,Z1781⟩,⟨Z2628,Z7784,Z2628,Z2628⟩⟩,⟨⟨Z189,Z3716,Z189,Z189⟩,⟨(R Z1199 u88 88),(R Z5020 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z6755,Z1996,Z1996⟩,Z2797⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4068,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1354 u92 92),(R Z5162 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2206,Z7218,Z2206,Z2206⟩,(R u113 Z2928 113)⟩,⟨⟨Z764,(R Z4476 u96 96),Z764,Z764⟩,⟨Z1532,(R Z5522 u96 96),Z1532,Z1532⟩,⟨(R u45 Z2337 45),Z7531,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3104 u92 92)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R Z4862 u96 96),Z1025,Z1025⟩,⟨Z1850,Z6332,Z1850,Z1850⟩,⟨Z2666,Z7834,Z2666,Z2666⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3794,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u24 (R u22 Z1217 22) 24),(R Z5075 u78 78),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨(R u48 Z2051 48),Z6811,(R u48 Z2051 48),(R u48 Z2051 48)⟩,Z2823⟩,⟨⟨Z489,(R Z4142 u78 78),Z489,Z489⟩,⟨(R Z1408 u92 92),(R (R Z5188 u78 78) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2236 107),Z7410,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2976⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z4576 u96 96),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1592,Z5640,Z1592,Z1592⟩,⟨(R u113 Z2507 113),Z7600,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u22 Z1106 22) 24),(R Z4913 u78 78),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1884,Z6430,Z1884,Z1884⟩,(R u49 Z2694 49)⟩,⟨⟨Z330,Z3858,Z330,Z330⟩,⟨Z1304,(R Z5109 u78 78),Z1304,Z1304⟩,⟨Z2079,Z6854,Z2079,Z2079⟩,Z2846⟩,⟨⟨(R u107 Z545 107),(R Z4178 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1425,(R Z5273 u96 96),Z1425,Z1425⟩,⟨(R u107 Z2272 107),(R Z7451 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z930 u86 86),Z4690,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u16 Z1628 16),(R Z5764 u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2523 49),(R Z7694 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3265⟩⟩,⟨⟨⟨Z172,Z3654,Z172,Z172⟩,⟨Z1164,(R Z4969 u96 96),Z1164,Z1164⟩,⟨Z1964,Z6588,Z1964,Z1964⟩,Z2751⟩,⟨⟨Z349,Z3884,Z349,Z349⟩,⟨Z1323,(R Z5132 u78 78),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7098,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2872⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4266,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1500 93),(R Z5375 u96 96),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2320 109),Z7474,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3074⟩,⟨⟨Z972,(R Z4755 u78 78),Z972,Z972⟩,⟨Z1731,(R Z5787 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z7744 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u48 Z3283 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),(R Z4816 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u107 Z1815 107),Z6008,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,Z7789,Z2648,Z2648⟩⟩,⟨⟨Z193,Z3739,Z193,Z193⟩,⟨(R u24 (R u22 Z1205 22) 24),(R Z5060 u78 78),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨(R Z2020 u47 47),(R Z6783 u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2809⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1361,(R Z5166 u78 78),Z1361,Z1361⟩,⟨(R u43 Z2214 43),Z7247,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2947⟩,⟨⟨(R Z775 u80 80),(R Z4508 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1538,(R Z5547 u96 96),Z1538,Z1538⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z7535,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),(R Z4867 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1857,Z6348,Z1857,Z1857⟩,⟨Z2671,Z7839,Z2671,Z2671⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),Z3800,(R (R (R u70 Z299 70) u78 78) u86 86),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨(R Z1275 u29 29),(R Z5081 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2055,Z6817,Z2055,Z2055⟩,Z2831⟩,⟨⟨Z501,(R (R Z4151 u78 78) u96 96),Z501,Z501⟩,⟨Z1412,(R (R Z5192 u78 78) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2240 107),Z7418,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2988⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4584 u96 96) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1609 93),(R Z5668 u96 96),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2511 113),Z7604,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3235 u47 47)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3581,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1149 24),(R Z4918 u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1888,Z6446,Z1888,Z1888⟩,(R u113 Z2714 113)⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨Z1310,(R Z5114 u78 78),Z1310,Z1310⟩,⟨Z2087,Z6865,Z2087,Z2087⟩,Z2852⟩,⟨⟨(R u107 Z554 107),(R Z4186 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1429,Z5291,Z1429,Z1429⟩,⟨(R Z2294 u112 112),Z7455,(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z934 u86 86),(R Z4716 u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u24 Z1634 24),(R Z5770 u96 96),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u49 Z2527 49),Z7702,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3269⟩⟩,⟨⟨⟨Z176,Z3674,Z176,Z176⟩,⟨Z1187,Z4982,Z1187,Z1187⟩,⟨(R u70 Z1973 70),Z6598,(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2772⟩,⟨⟨Z353,(R Z3980 u78 78),Z353,Z353⟩,⟨Z1327,(R (R Z5148 u78 78) u96 96),Z1327,Z1327⟩,⟨Z2176,Z7140,Z2176,Z2176⟩,Z2880⟩,⟨⟨(R u45 Z625 45),(R Z4306 u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1506 93),(R (R Z5380 u96 96) u126 126),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2324 109),Z7482,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3079⟩,⟨⟨Z983,(R Z4762 u78 78),Z983,Z983⟩,⟨Z1755,Z5798,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z7771,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z4774 u96 96),Z989,Z989⟩,⟨Z1772,(R Z5862 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z7777,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z181,Z3684,Z181,Z181⟩,⟨Z1192,(R Z5012 u96 96),Z1192,Z1192⟩,⟨(R u70 Z1982 70),Z6688,(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4012 u96 96),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1341,(R (R Z5154 u78 78) u96 96),Z1341,Z1341⟩,⟨Z2199,Z7191,Z2199,Z2199⟩,(R Z2890 u88 88)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4388,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1514 93),Z5399,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u48 (R u45 Z2330 45) 48),Z7492,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,Z4825,Z1005,Z1005⟩,⟨(R u107 Z1830 107),Z6296,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2654,Z7795,Z2654,Z2654⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3761,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1210 24),(R Z5066 u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2043,Z6789,Z2043,Z2043⟩,Z2816⟩,⟨⟨Z472,(R Z4122 u78 78),Z472,Z472⟩,⟨Z1371,(R (R Z5176 u78 78) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2228 107),Z7263,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2959⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4560 u96 96),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1579,(R Z5584 u126 126),Z1579,Z1579⟩,⟨(R u48 (R u16 Z2455 16) 48),Z7552,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,Z3173⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R Z4904 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1873,(R Z6410 u92 92),Z1873,Z1873⟩,⟨Z2676,Z7851,Z2676,Z2676⟩⟩,⟨⟨Z320,Z3825,Z320,Z320⟩,⟨Z1283,(R Z5087 u78 78),Z1283,Z1283⟩,⟨(R u48 Z2064 48),(R Z6847 u92 92),(R u48 Z2064 48),(R u48 Z2064 48)⟩,Z2837⟩,⟨⟨Z509,(R Z4160 u78 78),Z509,Z509⟩,⟨Z1418,(R Z5237 u96 96),Z1418,Z1418⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7441,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,Z2996⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4616 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1614 93),(R Z5755 u96 96),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2516 113),Z7619,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3255⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,⟨(R u24 Z1154 24),Z4929,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1918 109),Z6574,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z342,Z3875,Z342,Z342⟩,⟨Z1315,(R Z5121 u78 78),Z1315,Z1315⟩,⟨(R Z2097 u112 112),Z6873,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u24 Z2859 24)⟩,⟨⟨(R u16 Z576 16),(R Z4214 u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1434,(R Z5338 u126 126),Z1434,Z1434⟩,⟨(R (R u45 Z2312 45) u47 47),Z7460,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3047⟩,⟨⟨Z959,(R Z4733 u78 78),Z959,Z959⟩,⟨(R u24 (R u16 Z1642 16) 24),(R Z5776 u96 96),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u49 Z2532 49),(R Z7734 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R Z4789 u96 96),Z993,Z993⟩,⟨Z1777,(R Z5872 u126 126),Z1777,Z1777⟩,⟨(R u113 Z2616 113),Z7781,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z186,Z3710,Z186,Z186⟩,⟨(R Z1196 u88 88),(R Z5017 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u70 Z1988 70),Z6712,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2792⟩,⟨⟨(R u70 Z383 70),(R Z4050 u78 78),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1351,(R Z5158 u78 78),Z1351,Z1351⟩,⟨Z2203,Z7201,Z2203,Z2203⟩,(R u49 Z2902 49)⟩,⟨⟨(R u16 Z726 16),(R Z4416 u126 126),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u93 Z1518 93),Z5416,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2334 45),(R Z7527 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3101 u92 92)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,(R Z4859 u96 96),Z1009,Z1009⟩,⟨Z1841,Z6314,Z1841,Z1841⟩,⟨Z2662,Z7829,Z2662,Z2662⟩⟩,⟨⟨(R u70 Z277 70),Z3773,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R Z5071 u78 78) u126 126),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2048,Z6801,Z2048,Z2048⟩,Z2820⟩,⟨⟨Z483,(R Z4134 u78 78),Z483,Z483⟩,⟨Z1403,(R (R Z5181 u78 78) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2233 107),(R Z7401 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2970⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R Z4573 u96 96),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1589,(R Z5614 u96 96),Z1589,Z1589⟩,⟨(R u49 Z2496 49),(R Z7593 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3181⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R Z4909 u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z1880,Z6418,Z1880,Z1880⟩,Z2680⟩,⟨⟨Z325,Z3843,Z325,Z325⟩,⟨Z1290,(R Z5106 u78 78),Z1290,Z1290⟩,⟨Z2072,Z6851,Z2072,Z2072⟩,Z2841⟩,⟨⟨(R u43 Z522 43),(R Z4168 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1422,(R Z5269 u96 96),Z1422,Z1422⟩,⟨(R u43 Z2252 43),(R Z7448 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z907,(R Z4644 u126 126),Z907,Z907⟩,⟨(R Z1623 u96 96),(R Z5760 u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2520 113),Z7629,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3262⟩⟩,⟨⟨⟨Z165,Z3637,Z165,Z165⟩,⟨(R u24 Z1158 24),(R Z4942 u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1931 109),Z6584,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2748⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,⟨Z1320,(R Z5129 u78 78),Z1320,Z1320⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7081,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2868⟩,⟨⟨Z593,Z4244,Z593,Z593⟩,⟨(R u93 Z1493 93),(R Z5353 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z7469,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3067⟩,⟨⟨Z969,(R Z4751 u78 78),Z969,Z969⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5784 u96 96) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7738 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R Z4797 u126 126),Z997,Z997⟩,⟨Z1782,Z5994,Z1782,Z1782⟩,⟨Z2645,Z7786,Z2645,Z2645⟩⟩,⟨⟨Z190,Z3718,Z190,Z190⟩,⟨(R u24 (R u22 Z1202 22) 24),Z5044,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2006,Z6758,Z2006,Z2006⟩,Z2801⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1355 u92 92),(R (R Z5163 u78 78) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2210 43),Z7223,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z772 u80 80),Z4480,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u22 Z1534 22),(R Z5543 u96 96),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2338 45),Z7532,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,(R Z4864 u96 96),Z1031,Z1031⟩,⟨Z1852,Z6334,Z1852,Z1852⟩,⟨Z2667,Z7835,Z2667,Z2667⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3795,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R u24 Z1219 24),(R Z5076 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2052,Z6812,Z2052,Z2052⟩,Z2827⟩,⟨⟨Z495,(R Z4144 u78 78),Z495,Z495⟩,⟨(R Z1409 u92 92),(R Z5189 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2237 107),(R Z7413 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2982⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z4578 u96 96),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨(R Z1593 u29 29),(R Z5664 u96 96),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u113 Z2508 113),Z7601,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R Z4914 u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1885,Z6434,Z1885,Z1885⟩,(R u113 Z2708 113)⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,⟨Z1307,(R Z5111 u78 78),Z1307,Z1307⟩,⟨Z2081,Z6855,Z2081,Z2081⟩,(R u24 Z2847 24)⟩,⟨⟨(R u107 Z547 107),(R Z4180 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1426,(R Z5274 u96 96),Z1426,Z1426⟩,⟨(R u107 Z2276 107),(R Z7452 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z931 u86 86),Z4692,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u24 Z1630 24),(R (R Z5766 u96 96) u126 126),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2524 49),(R Z7695 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3266⟩⟩,⟨⟨⟨Z173,Z3656,Z173,Z173⟩,⟨Z1167,Z4975,Z1167,Z1167⟩,⟨(R Z1965 u6 6),Z6594,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u22 Z2754 22)⟩,⟨⟨Z350,Z3885,Z350,Z350⟩,⟨Z1324,(R Z5134 u78 78),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7136 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2874⟩,⟨⟨(R Z615 u92 92),(R Z4274 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1501 93),(R Z5376 u96 96),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2321 109),Z7475,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3075⟩,⟨⟨Z979,(R Z4756 u78 78),Z979,Z979⟩,⟨Z1742,(R (R Z5788 u96 96) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R Z7764 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R u48 Z3284 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),Z4819,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u107 Z1818 107),Z6118,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2650,Z7790,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1206 24),(R Z5061 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2021 u47 47),Z6784,(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2810⟩,⟨⟨(R u65 Z449 65),Z4092,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,(R Z5171 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R Z7248 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2952⟩,⟨⟨Z776,Z4512,Z776,Z776⟩,⟨(R u22 Z1539 22),(R Z5548 u96 96),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7536,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4898,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1858,Z6350,Z1858,Z1858⟩,⟨Z2672,Z7841,Z2672,Z2672⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R Z1276 u29 29),(R Z5082 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u48 Z2057 48),Z6833,(R u48 Z2057 48),(R u48 Z2057 48)⟩,Z2833⟩,⟨⟨Z505,(R (R Z4152 u78 78) u96 96),Z505,Z505⟩,⟨Z1414,Z5196,Z1414,Z1414⟩,⟨(R u107 Z2241 107),Z7419,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2992⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4586 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1610 93),(R Z5669 u96 96),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2512 113),Z7612,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3236 u47 47)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1150 24),(R (R Z4919 u78 78) u126 126),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1889,(R Z6536 u92 92),Z1889,Z1889⟩,(R u113 Z2718 113)⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,⟨Z1311,(R Z5115 u78 78),Z1311,Z1311⟩,⟨Z2088,Z6869,Z2088,Z2088⟩,(R u24 Z2853 24)⟩,⟨⟨(R u107 Z556 107),(R Z4188 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1430,(R Z5330 u96 96),Z1430,Z1430⟩,⟨(R u45 Z2299 45),Z7456,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z936,Z4720,Z936,Z936⟩,⟨(R u24 Z1636 24),(R Z5771 u96 96),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2528 49),Z7703,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u48 Z3270 48)⟩⟩,⟨⟨⟨Z177,Z3675,Z177,Z177⟩,⟨Z1188,Z4985,Z1188,Z1188⟩,⟨Z1975,Z6600,Z1975,Z1975⟩,(R Z2781 u126 126)⟩,⟨⟨(R u16 Z358 16),Z3984,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1333,(R (R Z5149 u78 78) u96 96),Z1333,Z1333⟩,⟨Z2177,Z7141,Z2177,Z2177⟩,Z2883⟩,⟨⟨(R u45 Z627 45),Z4312,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1507 93),(R Z5381 u96 96),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2325 109),Z7484,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3080⟩,⟨⟨Z984,(R Z4764 u78 78),Z984,Z984⟩,⟨Z1756,(R Z5814 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7772,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z3315 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z990 24),(R Z4782 u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1774,(R Z5869 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2605 113),Z7778,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z3694,Z182,Z182⟩,⟨Z1193,(R Z5013 u96 96),Z1193,Z1193⟩,⟨(R u70 Z1984 70),Z6696,(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨(R u24 Z372 24),Z4020,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1342,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1342,Z1342⟩,⟨Z2200,(R Z7192 u92 92),Z2200,Z2200⟩,(R Z2891 u88 88)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4392,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1515 93),Z5412,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u48 (R u45 Z2331 45) 48),Z7513,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,Z3095⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1006 24),(R Z4828 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1833,Z6298,Z1833,Z1833⟩,⟨Z2659,Z7796,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1211 24),(R Z5067 u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2044,Z6792,Z2044,Z2044⟩,Z2817⟩,⟨⟨Z475,(R Z4124 u78 78),Z475,Z475⟩,⟨Z1378,(R Z5177 u78 78),Z1378,Z1378⟩,⟨(R u107 Z2229 107),Z7264,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2962⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z4562 u96 96),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1580,(R Z5586 u126 126),Z1580,Z1580⟩,⟨(R u48 (R Z2456 u47 47) 48),Z7561,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u86 86),(R Z4905 u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1875,(R Z6412 u92 92),Z1875,Z1875⟩,⟨Z2677,Z7852,Z2677,Z2677⟩⟩,⟨⟨Z321,Z3829,Z321,Z321⟩,⟨Z1284,(R Z5102 u78 78),Z1284,Z1284⟩,⟨(R u48 Z2066 48),Z6848,(R u48 Z2066 48),(R u48 Z2066 48)⟩,Z2838⟩,⟨⟨(R Z510 u78 78),(R Z4162 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1419,Z5243,Z1419,Z1419⟩,⟨(R u48 (R u43 Z2248 43) 48),Z7442,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4620,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1616,(R Z5757 u96 96),Z1616,Z1616⟩,⟨(R u113 Z2517 113),Z7622,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3258⟩⟩,⟨⟨⟨Z160,Z3613,Z160,Z160⟩,⟨(R u24 Z1155 24),(R Z4935 u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1924 109),Z6576,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2731⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨Z1316,(R Z5123 u78 78),Z1316,Z1316⟩,⟨(R Z2099 u112 112),Z6880,(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u24 Z2860 24)⟩,⟨⟨(R u16 Z577 16),(R Z4215 u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1435,Z5339,Z1435,Z1435⟩,⟨(R u109 Z2313 109),Z7464,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3052⟩,⟨⟨Z960,Z4734,Z960,Z960⟩,⟨(R u24 Z1643 24),(R (R Z5777 u96 96) u126 126),(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u113 Z2549 113),(R Z7735 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z994 24),Z4790,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1779,Z5972,Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z7782,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z187,Z3712,Z187,Z187⟩,⟨(R Z1197 u88 88),(R Z5018 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u70 Z1989 70),Z6739,(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2795⟩,⟨⟨Z386,(R Z4052 u78 78),Z386,Z386⟩,⟨Z1352,(R Z5159 u78 78),Z1352,Z1352⟩,⟨Z2204,Z7206,Z2204,Z2204⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z730 16),Z4420,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1519,(R Z5417 u126 126),Z1519,Z1519⟩,⟨(R u45 Z2335 45),(R Z7528 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R Z4860 u96 96),Z1018,Z1018⟩,⟨Z1847,Z6316,Z1847,Z1847⟩,⟨Z2663,Z7832,Z2663,Z2663⟩⟩,⟨⟨(R u70 Z286 70),Z3774,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u24 (R u22 Z1215 22) 24),(R Z5072 u78 78),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z2049,Z6805,Z2049,Z2049⟩,Z2821⟩,⟨⟨Z485,(R Z4136 u78 78),Z485,Z485⟩,⟨Z1404,(R Z5182 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2234 107),Z7402,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2972⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z4574 u96 96),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1590,(R (R Z5615 u96 96) u126 126),Z1590,Z1590⟩,⟨(R u49 Z2505 49),Z7598,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3182⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1100 22),(R (R Z4911 u78 78) u96 96),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1882,Z6422,Z1882,Z1882⟩,Z2681⟩,⟨⟨Z328,Z3847,Z328,Z328⟩,⟨(R u93 Z1292 93),(R Z5107 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2076,Z6852,Z2076,Z2076⟩,Z2843⟩,⟨⟨(R u43 Z531 43),(R Z4174 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1423,(R Z5270 u96 96),Z1423,Z1423⟩,⟨(R u107 Z2270 107),(R Z7449 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z923,Z4648,Z923,Z923⟩,⟨Z1626,(R Z5761 u96 96),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R Z7688 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3263⟩⟩,⟨⟨⟨Z166,Z3639,Z166,Z166⟩,⟨Z1160,Z4943,Z1160,Z1160⟩,⟨Z1943,Z6585,Z1943,Z1943⟩,(R u22 Z2749 22)⟩,⟨⟨Z347,Z3882,Z347,Z347⟩,⟨Z1321,(R Z5130 u78 78),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7086,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2869⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4246 u126 126),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),Z5360,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z7470,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3070⟩,⟨⟨Z970,(R Z4752 u78 78),Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5785 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7739 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,Z4798,Z998,Z998⟩,⟨Z1784,Z5996,Z1784,Z1784⟩,⟨Z2646,Z7787,Z2646,Z2646⟩⟩,⟨⟨Z191,Z3719,Z191,Z191⟩,⟨(R u24 (R u22 Z1203 22) 24),(R Z5057 u78 78),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R Z2017 u47 47),Z6779,(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2804⟩,⟨⟨(R u65 Z434 65),(R Z4082 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1359 u92 92),(R Z5164 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2212 43),(R Z7238 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2942⟩,⟨⟨(R Z773 u80 80),Z4484,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u22 Z1536 22),(R Z5544 u96 96),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2339 45),Z7533,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3496,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4865 u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1853,Z6336,Z1853,Z1853⟩,⟨Z2668,Z7837,Z2668,Z2668⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),Z3797,(R (R (R u70 Z297 70) u78 78) u86 86),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨(R u24 Z1221 24),(R (R Z5078 u78 78) u96 96),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2053,Z6813,Z2053,Z2053⟩,Z2828⟩,⟨⟨Z499,(R (R Z4149 u78 78) u96 96),Z499,Z499⟩,⟨(R Z1410 u92 92),(R (R Z5190 u78 78) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2238 107),Z7414,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2986⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z4580 u96 96),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R Z1594 u29 29),(R Z5665 u96 96),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u113 Z2509 113),Z7602,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3232 u47 47)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u22 Z1110 22) 24),(R Z4915 u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1886,Z6438,Z1886,Z1886⟩,(R u113 Z2712 113)⟩,⟨⟨Z332,Z3860,Z332,Z332⟩,⟨Z1308,(R Z5112 u78 78),Z1308,Z1308⟩,⟨Z2082,Z6857,Z2082,Z2082⟩,(R u24 Z2849 24)⟩,⟨⟨(R u107 Z548 107),(R (R Z4182 u78 78) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1427,(R (R Z5275 u96 96) u126 126),Z1427,Z1427⟩,⟨(R u107 Z2277 107),Z7453,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z932 u86 86),Z4712,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u16 Z1631 16),(R Z5767 u96 96),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2525 49),Z7700,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u48 Z3267 48)⟩⟩,⟨⟨⟨Z174,Z3671,Z174,Z174⟩,⟨Z1185,Z4979,Z1185,Z1185⟩,⟨(R Z1967 u6 6),Z6596,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2755⟩,⟨⟨Z351,Z3976,Z351,Z351⟩,⟨Z1325,(R Z5135 u78 78),Z1325,Z1325⟩,⟨Z2155,Z7138,Z2155,Z2155⟩,Z2877⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4276 u96 96),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1503 93),(R Z5378 u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2322 109),Z7478,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3077⟩,⟨⟨Z980,(R (R Z4758 u78 78) u96 96),Z980,Z980⟩,⟨Z1744,Z5789,Z1744,Z1744⟩,⟨(R u113 Z2557 113),Z7769,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),Z4822,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u107 Z1819 107),Z6134,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,Z7791,Z2651,Z2651⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3758,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1207 24),(R (R Z5063 u78 78) u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2025,Z6786,Z2025,Z2025⟩,Z2811⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,⟨Z1365,(R Z5172 u78 78),Z1365,Z1365⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7255 u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z2953⟩,⟨⟨(R u16 Z778 16),(R Z4554 u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R Z5549 u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7537,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3503,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4899 u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1862,(R Z6364 u92 92),Z1862,Z1862⟩,⟨Z2673,Z7843,Z2673,Z2673⟩⟩,⟨⟨Z302,Z3818,Z302,Z302⟩,⟨Z1278,(R Z5084 u78 78),Z1278,Z1278⟩,⟨(R u48 Z2058 48),(R Z6839 u92 92),(R u48 Z2058 48),(R u48 Z2058 48)⟩,Z2834⟩,⟨⟨(R Z506 u78 78),(R Z4154 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1415,(R Z5198 u96 96),Z1415,Z1415⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7422,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4588 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1611 93),(R Z5671 u96 96),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2513 113),Z7613,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3586,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1151 24),(R Z4920 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1890,(R Z6552 u92 92),Z1890,Z1890⟩,(R u113 Z2719 113)⟩,⟨⟨Z336,Z3868,Z336,Z336⟩,⟨Z1312,(R (R Z5117 u78 78) u96 96),Z1312,Z1312⟩,⟨Z2091,Z6870,Z2091,Z2091⟩,(R u24 Z2855 24)⟩,⟨⟨(R u107 Z557 107),Z4198,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1431,Z5333,Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z7457,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z941,(R Z4724 u126 126),Z941,Z941⟩,⟨(R u16 Z1637 16),(R (R Z5772 u96 96) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2529 49),Z7704,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3271⟩⟩,⟨⟨⟨Z178,Z3680,Z178,Z178⟩,⟨Z1189,Z4988,Z1189,Z1189⟩,⟨(R u70 Z1976 70),Z6602,(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨(R u24 Z359 24),Z3986,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1338,(R (R Z5150 u78 78) u96 96),Z1338,Z1338⟩,⟨Z2178,Z7142,Z2178,Z2178⟩,Z2887⟩,⟨⟨(R u109 Z657 109),Z4376,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1509 93),Z5386,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2326 109),Z7485,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3083⟩,⟨⟨Z985,(R Z4765 u78 78),Z985,Z985⟩,⟨Z1768,(R Z5816 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2588 49),Z7774,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29879 ok29879)

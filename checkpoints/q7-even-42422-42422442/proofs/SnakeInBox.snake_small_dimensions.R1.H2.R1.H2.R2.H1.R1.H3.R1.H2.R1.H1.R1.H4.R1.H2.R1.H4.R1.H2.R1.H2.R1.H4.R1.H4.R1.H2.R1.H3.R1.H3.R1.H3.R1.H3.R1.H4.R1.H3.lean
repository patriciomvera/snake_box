import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s30955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 7379454317788934766616) (lf 29140078370853) (lf 29140078370853)) (node (lf 12148170901) (lf 6493893499862860808200) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038938879508502) (lf 8560145030894435418160) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 40134926082057) (lf 3359055) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 837769590141796380) (lf 128104447385737) (lf 128104447385737)) (node (lf 103916399648939) (lf 9445471633052583362572) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 9445831971600308535400) (lf 6778560549) (lf 6778560549))) (node (node (lf 113811198713999) (lf 13087473688) (lf 113811198713999) (lf 113811198713999)) (node (lf 130303739076749) (lf 94569274638376) (lf 130303739076749) (lf 130303739076749)) (node (lf 105015911309487) (lf 8781713106670514438158) (lf 105015911309487) (lf 105015911309487)) (lf 140203773255855)) (node (node (lf 83572884127876) (lf 7084261372214724771856) (lf 83572884127876) (lf 83572884127876)) (node (lf 3288703017) (lf 819754093328646196) (lf 3288703017) (lf 3288703017)) (node (lf 128106595147973) (lf 9002857874867945439268) (lf 128106595147973) (lf 128106595147973)) (lf 1693423836420964440))) (node (node (node (lf 1138823) (lf 3260715) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 7084387477402337886232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1499191) (lf 8781397851398063046664) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 9002857882564526833714) (lf 1777817) (lf 1777817))) (node (node (lf 110512261243017) (lf 3391835) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 622620) (lf 129204361732267) (lf 129204361732267)) (node (lf 95507501207548606221221916) (lf 9002803818478277361676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16040927463)) (node (node (lf 1140973577) (lf 94563100622883) (lf 1140973577) (lf 1140973577)) (node (lf 34637904994319) (lf 864783492532666408) (lf 34637904994319) (lf 34637904994319)) (node (lf 4362592305) (lf 8781442893991406600212) (lf 4362592305) (lf 4362592305)) (lf 7449747505)) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 97318390276241) (lf 1144013269855010868) (lf 97318390276241) (lf 97318390276241)) (node (lf 8560262142083443769480) (lf 9445831934216913190948) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140754603065534))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 864777994168942620) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105015642841239) (lf 7674728314962298044424) (lf 105015642841239) (lf 105015642841239)) (node (lf 942181) (lf 9445777904215524180028) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 9371720695450234617886) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738356244535) (lf 9445669791436188024844) (lf 35738356244535) (lf 35738356244535)) (lf 1049465172316979368)) (node (node (lf 114908697059469) (lf 13087801408) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015240155303) (lf 810742496027377708) (lf 105015240155303) (lf 105015240155303)) (node (lf 581699) (lf 8781695095570539806740) (lf 581699) (lf 581699)) (lf 7852679219)) (node (node (lf 1946329101) (lf 7084369458605781860368) (lf 1946329101) (lf 1946329101)) (node (lf 92487031301390908245950482) (lf 1144016568389828666) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 8560226090190170095654) (lf 131405666967695) (lf 131405666967695)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3473729) (lf 2617319431) (lf 2617319431)) (node (lf 10920940892388331913224) (lf 11543085084) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 100067639099544) (lf 6051198665889813790732) (lf 100067639099544) (lf 100067639099544)) (node (lf 1990891) (lf 8707908145663846449220) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292621) (lf 837756397747126302) (lf 97318390292621) (lf 97318390292621)) (node (lf 69823216672815) (lf 6936741461720796839950) (lf 69823216672815) (lf 69823216672815)) (lf 7315497005)) (node (node (lf 3422740499) (lf 5829855753602429288464) (lf 3422740499) (lf 3422740499)) (node (lf 8781442908838841073806) (lf 7084360467899201519662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6912811079) (lf 7010528450110397169700) (lf 6912811079) (lf 6912811079)) (lf 974963)) (node (node (lf 2080579601) (lf 139647641436176) (lf 2080579601) (lf 2080579601)) (node (lf 1482805) (lf 688204) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 7231970447087142141994) (lf 14027448521) (lf 14027448521)) (lf 3211535)))) (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 134702322573477) (lf 7674512142180183867400) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023623) (lf 8560226095687728234544) (lf 2023623) (lf 2023623))) (node (node (lf 79791760605869319544422404) (lf 3490127) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637749897) (lf 864793387331960860) (lf 15637749897) (lf 15637749897)) (node (lf 104466222637226) (lf 6494019602851450667020) (lf 104466222637226) (lf 104466222637226)) (node (lf 15638241445) (lf 9445831974898843418734) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955783) (lf 107214597963804) (lf 113810124955783) (lf 113810124955783)) (node (lf 8707655931444491223180) (lf 95668786282536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 140200551866543) (lf 6936714443421567451156) (lf 140200551866543) (lf 140200551866543)) (lf 1144045712696787118)) (node (node (lf 98966248267908) (lf 6420223621556246741008) (lf 98966248267908) (lf 98966248267908)) (node (lf 35737416572945) (lf 837768492375031860) (lf 35737416572945) (lf 35737416572945)) (node (lf 128107132035269) (lf 9445588739837034741796) (lf 128107132035269) (lf 128107132035269)) (lf 8255266875))) (node (node (node (lf 1335435) (lf 3211569) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 9371810764144247308312) (lf 30239724216359) (lf 30239724216359)) (node (lf 11437512784544503578646) (lf 7010555456314998652936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 679963) (lf 7674701321951836094524) (lf 679963) (lf 679963))) (node (node (lf 7379454317793767399556) (lf 3162467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6862972516324592599178) (lf 688156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 11658630518499183001628) (lf 8560136003903971360780) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 16040911047)) (node (node (lf 5435957263) (lf 810743594935025710) (lf 5435957263) (lf 5435957263)) (node (lf 61026049810471) (lf 109962437656616) (lf 61026049810471) (lf 61026049810471)) (node (lf 11806492703664705601584) (lf 8560136008302017871892) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 8657936465)) (node (node (lf 1677893641) (lf 7084333429808762830864) (lf 1677893641) (lf 1677893641)) (node (lf 864788446912544936) (lf 9371810780636921724982) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 59928820162573) (lf 8560081975002093977638) (lf 59928820162573) (lf 59928820162573)) (lf 8658083905))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 10603446300) (lf 1384489) (lf 1384489)) (node (lf 12282405033) (lf 9002947931467330224136) (lf 12282405033) (lf 12282405033)) (node (lf 942187) (lf 9445804925813288452156) (lf 942187) (lf 942187))) (node (node (lf 81000834017453136196747268) (lf 3178869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538393350181) (lf 7084333437505344225310) (lf 33538393350181) (lf 33538393350181)) (node (lf 35738356211759) (lf 8781713105571002810380) (lf 35738356211759) (lf 35738356211759)) (lf 1925227)) (node (node (lf 97316510998665) (lf 1335372) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458762415) (lf 102266124582956) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734412161093) (lf 9445795896623801139220) (lf 46734412161093) (lf 46734412161093)) (lf 135256306770098)) (node (node (lf 10478020865789331144716) (lf 837748700628860944) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 100617462112403) (lf 900825483691229248) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071971074416623758) (lf 8707908129171172032550) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 864786790262095900) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638710399027) (lf 7231790286609372577804) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990819) (lf 9445804930211334963268) (lf 1990819) (lf 1990819))) (node (node (lf 81604190059559036492267526) (lf 3408255) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 864777994974527518) (lf 130303739125925) (lf 130303739125925)) (node (lf 96114251527134608856891438) (lf 9445525677347623534606) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 130307833233580)) (node (node (lf 1220629) (lf 711647907975233552) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 100067235512366) (lf 1450033) (lf 1450033)) (node (lf 13490512007) (lf 6936768495413189017636) (lf 13490512007) (lf 13490512007)) (lf 17114783987)) (node (node (lf 4362313753) (lf 837753097467166744) (lf 4362313753) (lf 4362313753)) (node (lf 29140480991253) (lf 139651802185806) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912791167120) (lf 9445579735936314867754) (lf 114912791167120) (lf 114912791167120)) (lf 3227925)))) (node (node (node (node (lf 548875) (lf 3227943) (lf 548875) (lf 548875)) (node (lf 95119098552453) (lf 95667712540696) (lf 95119098552453) (lf 95119098552453)) (node (lf 12148056213) (lf 6936714436824497684488) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 9445777897618454413360) (lf 1777753) (lf 1777753))) (node (node (lf 110511187370119) (lf 3473749) (lf 110511187370119) (lf 110511187370119)) (node (lf 32438747488267) (lf 1144016568389681180) (lf 32438747488267) (lf 32438747488267)) (node (lf 35738222026805) (lf 8560054939110678544396) (lf 35738222026805) (lf 35738222026805)) (lf 16443547845)) (node (node (lf 7600842263877932630150) (lf 548892) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (node (lf 140200551768223) (lf 6494001592850987663380) (lf 140200551768223) (lf 140200551768223)) (lf 8657952877)) (node (node (lf 3691175955) (lf 7379454313390888255504) (lf 3691175955) (lf 3691175955)) (node (lf 91880723694654925561987088) (lf 900818886621462580) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 128107668971721) (lf 8781587017975575740452) (lf 128107668971721) (lf 128107668971721)) (lf 115457138711704186634616894))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 927825091759816728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12282388647) (lf 7674647250169005228040) (lf 12282388647) (lf 12282388647)) (node (lf 12765696389844098957338) (lf 9445615774628938547260) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 2885804043) (lf 3309923) (lf 2885804043) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 7084306415907579953182) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115557138605) (lf 8707718963693170966540) (lf 106115557138605) (lf 106115557138605)) (lf 1908841)) (node (node (lf 3288473613) (lf 13087653934) (lf 3288473613) (lf 3288473613)) (node (lf 34637770711055) (lf 139649252048936) (lf 34637770711055) (lf 34637770711055)) (node (lf 17248559295) (lf 9445579723841686962196) (lf 17248559295) (lf 17248559295)) (lf 7047094321)) (node (node (lf 10268876937) (lf 6715425569931664982032) (lf 10268876937) (lf 10268876937)) (node (lf 864788446778294416) (lf 1144014369366573110) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1695823) (lf 8707709970787567370278) (lf 1695823) (lf 1695823)) (lf 17249059008))) (node (node (node (lf 10000375941) (lf 3277117) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 819747494782369820) (lf 26940786663433) (lf 26940786663433)) (node (lf 12282306713) (lf 8781713103371979554824) (lf 12282306713) (lf 12282306713)) (node (lf 1925349) (lf 8781587032269226901566) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3375481) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59927477755949) (lf 7084360459103108497438) (lf 59927477755949) (lf 59927477755949)) (node (lf 69823350956079) (lf 9002677718788222386190) (lf 69823350956079) (lf 69823350956079)) (lf 7181262891)) (node (node (lf 792713258540826760) (lf 13826023502) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403384971431) (lf 927836086473424940) (lf 131403384971431) (lf 131403384971431)) (node (lf 97926681115943859833552900) (lf 6494001601647080685604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13724904574675183108148)) (node (node (lf 10671538318) (lf 9371810759746200797200) (lf 10671538318) (lf 10671538318)) (node (lf 102816619585683) (lf 113262583201856) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465229) (lf 9445831935316424818726) (lf 5436465229) (lf 5436465229)) (lf 3293449))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 95663149137948) (lf 11342766217) (lf 11342766217)) (node (lf 67624059232299) (lf 9445399575458545303564) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852597349) (lf 8781713142954398154832) (lf 7852597349) (lf 7852597349))) (node (node (lf 81605370723245044590043142) (lf 3539327) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915728511141) (lf 9371810767442782191646) (lf 103915728511141) (lf 103915728511141)) (node (lf 106115691405471) (lf 8560226076996030562318) (lf 106115691405471) (lf 106115691405471)) (lf 1957999)) (node (node (lf 46732801155093) (lf 819734300642738192) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 11677564974) (lf 35737416622121) (lf 35737416622121)) (node (lf 57729796874309) (lf 8707655926492527198244) (lf 57729796874309) (lf 57729796874309)) (lf 16577781943)) (node (node (lf 319523) (lf 6198817661073102192664) (lf 319523) (lf 319523)) (node (lf 64325524299813) (lf 1153002877058015252) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544182333624451366932) (lf 9445777894319919530026) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3490073)))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 7084369463003828371480) (lf 99517413499013) (lf 99517413499013)) (node (lf 134702859460773) (lf 9445471630853560107016) (lf 134702859460773) (lf 134702859460773)) (node (lf 729161) (lf 7010609522600271380530) (lf 729161) (lf 729161))) (node (node (lf 110511187370117) (lf 3408215) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532266470469812234) (lf 109956263641116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 33539064438813) (lf 7231916387398939181068) (lf 33539064438813) (lf 33539064438813)) (lf 1892455)) (node (node (lf 9346855575561) (lf 10940039198) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060971) (lf 7379535391378320605224) (lf 61026184060971) (lf 61026184060971)) (node (lf 1581121) (lf 6936768486617095995412) (lf 1581121) (lf 1581121)) (lf 7449944145)) (node (node (lf 10671562903) (lf 6420241635954756255760) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 12080218164) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560262142083443769540) (lf 9445777891021384646692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141304358953151))) (node (node (node (lf 2483101701) (lf 3506485) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 139648178307096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16577454263) (lf 9002857859474782650376) (lf 16577454263) (lf 16577454263)) (node (lf 2105553) (lf 9002947960054632546364) (lf 2105553) (lf 2105553))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 92369580261406) (lf 26941055131661) (lf 26941055131661)) (node (lf 105565801365676) (lf 9445615748240659480588) (lf 105565801365676) (lf 105565801365676)) (lf 7047028777)) (node (node (lf 5435957257) (lf 13087719478) (lf 5435957257) (lf 5435957257)) (node (lf 97318524510375) (lf 95669054717996) (lf 97318524510375) (lf 97318524510375)) (node (lf 141300197728433) (lf 9002893894868871446548) (lf 141300197728433) (lf 141300197728433)) (lf 13577380159482921353264)) (node (node (lf 2080612379) (lf 7600869285471334072336) (lf 2080612379) (lf 2080612379)) (node (lf 32439150206995) (lf 864793388137316410) (lf 32439150206995) (lf 32439150206995)) (node (lf 100949364644900102929465358) (lf 9002866883166711824422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 1144006672784883740) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953395353) (lf 6936615359831718608908) (lf 12953395353) (lf 12953395353)) (node (lf 1925351) (lf 9445831948510564352062) (lf 1925351) (lf 1925351))) (node (node (lf 94567463469188) (lf 3473785) (lf 94567463469188) (lf 94567463469188)) (node (lf 59926403915789) (lf 6863008537417445982238) (lf 59926403915789) (lf 59926403915789)) (node (lf 69823216705591) (lf 8707601871202370748430) (lf 69823216705591) (lf 69823216705591)) (lf 130857723322538)) (node (node (lf 936845489248256136) (lf 139651063988308) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015105872015) (lf 11543412780) (lf 105015105872015) (lf 105015105872015)) (node (lf 1026930679425286276) (lf 8781397866791225835556) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 134706416615604)) (node (node (lf 104464276177038) (lf 9664299024) (lf 104464276177038) (lf 104464276177038)) (node (lf 8929061901273753084066) (lf 113263120072776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465169) (lf 8707655929791062081578) (lf 5436465169) (lf 5436465169)) (lf 3244301))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121808009) (lf 864790088797028380) (lf 97318121808009) (lf 97318121808009)) (node (lf 94905178124558541550665754) (lf 7231862344203410636812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 9003074085033454960744) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 10939924496) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812916909) (lf 10603888670) (lf 130304812916909) (lf 130304812916909)) (node (lf 140200686117047) (lf 9445669792535699652622) (lf 140200686117047) (lf 140200686117047)) (lf 69826438094895)) (node (node (lf 83418980840616371454885892) (lf 1143993478645252112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362477615) (lf 11677630510) (lf 4362477615) (lf 4362477615)) (node (lf 99135754527527676485877828) (lf 7010609514903689986084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1693423836555280488)) (node (node (lf 1368227) (lf 711652309108768792) (lf 1368227) (lf 1368227)) (node (lf 11363716799950764785684) (lf 6493884492663606050824) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 680007) (lf 7674692308155511570480) (lf 680007) (lf 680007)) (lf 3522845))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (node (lf 16443154611) (lf 6936615357632695353352) (lf 16443154611) (lf 16443154611)) (node (lf 1777863) (lf 8781505959779352690736) (lf 1777863) (lf 1777863))) (node (node (lf 79790579942186610048679940) (lf 3408207) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879653513) (lf 864791188308672540) (lf 11879653513) (lf 11879653513)) (node (lf 105015911276715) (lf 6936723446222775697420) (lf 105015911276715) (lf 105015911276715)) (node (lf 15906709733) (lf 9003083094431732973676) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 1144021517937393688) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884109) (lf 6641611585233067819048) (lf 130304812884109) (lf 130304812884109)) (node (lf 105015911309471) (lf 9445795893325266255886) (lf 105015911309471) (lf 105015911309471)) (lf 1144045712696983758)) (node (node (lf 98966248267922) (lf 7379409277394614468624) (lf 98966248267922) (lf 98966248267922)) (node (lf 35737416605713) (lf 100067638165556) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107132035271) (lf 9445579732637779984420) (lf 128107132035271) (lf 128107132035271)) (lf 8523833451))) (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 102264782405656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638307680295) (lf 7674611221371986198536) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 9445579740334361378866) (lf 14564270233) (lf 14564270233))) (node (node (lf 6198790635083801870468) (lf 3490139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102815948431499) (lf 139646433067036) (lf 102815948431499) (lf 102815948431499)) (node (lf 11658630518499585720364) (lf 7010609501709550452748) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 16577798375)) (node (node (lf 26939175854089) (lf 94568939356204) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060943) (lf 105564391079976) (lf 61026184060943) (lf 61026184060943)) (node (lf 4362575921) (lf 9002803822876323872788) (lf 4362575921) (lf 4362575921)) (lf 8657936489)) (node (node (lf 10671546503) (lf 9371720687753653223440) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766673) (lf 139650057355316) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262142083443753096) (lf 6936768496512700645414) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140204243271870))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 900806791724777500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135801968418983) (lf 8560226073697495678984) (lf 135801968418983) (lf 135801968418983)) (node (lf 827459) (lf 8781713131959281877052) (lf 827459) (lf 827459))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 6641611579735509680158) (lf 33538124898317) (lf 33538124898317)) (node (lf 35738356244527) (lf 8707908114877520871436) (lf 35738356244527) (lf 35738356244527)) (lf 1049465172316979368)) (node (node (lf 97316511015049) (lf 1144021520621748288) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524477583) (lf 98967589650476) (lf 97318524477583) (lf 97318524477583)) (node (lf 1614019) (lf 9445777882225291624468) (lf 1614019) (lf 1614019)) (lf 16577896691)) (node (node (lf 4093878293) (lf 100065222246416) (lf 4093878293) (lf 4093878293)) (node (lf 92487031319405306755432466) (lf 113262180548666) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130855844044998) (lf 8707800042780114944038) (lf 130855844044998) (lf 130855844044998)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 810743593928343580) (lf 97318121824421) (lf 97318121824421)) (node (lf 105565331456152) (lf 6124985642184786214924) (lf 105565331456152) (lf 105565331456152)) (node (lf 1925315) (lf 8781695121958818873412) (lf 1925315) (lf 1925315))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577771) (lf 102265185058846) (lf 130304007577771) (lf 130304007577771)) (node (lf 69823216672799) (lf 8707628892800135020558) (lf 69823216672799) (lf 69823216672799)) (lf 13429720636300764741676)) (node (node (lf 12013707411) (lf 6198790635077291409424) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 98967723868206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 98531217785703672605851654) (lf 8560054952304818077732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1040503)) (node (node (lf 4362330137) (lf 711652306021744664) (lf 4362330137) (lf 4362330137)) (node (lf 33538661834789) (lf 17046683724) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858284177) (lf 8560136020396645777450) (lf 114912858284177) (lf 114912858284177)) (lf 3244303)))) (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (node (lf 88255274414891845003001860) (lf 6641611576436974796824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058213) (lf 9445399573259522048008) (lf 12685058213) (lf 12685058213)) (node (lf 1630359) (lf 8707800048277673082928) (lf 1630359) (lf 1630359))) (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560081976655523119240) (lf 102259682131996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 103366643826858) (lf 6936741460621285212172) (lf 103366643826858) (lf 103366643826858)) (lf 16443613413)) (node (node (lf 113811198828687) (lf 13086916636) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 6862999535715749363752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 140200551866527) (lf 7231862348601457147924) (lf 140200551866527) (lf 140200551866527)) (lf 1144045712428351662)) (node (node (lf 1237015) (lf 6641584550441164013584) (lf 1237015) (lf 1237015)) (node (lf 4362477609) (lf 102266661453876) (lf 4362477609) (lf 4362477609)) (node (lf 114912455598217) (lf 7674728330355460833316) (lf 114912455598217) (lf 114912455598217)) (lf 2089087))) (node (node (node (lf 1597579) (lf 3244337) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 109961363914776) (lf 56628540153895) (lf 56628540153895)) (node (lf 11437512780695877238806) (lf 7674638242969750470664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007691) (lf 8707718990081450033212) (lf 1007691) (lf 1007691))) (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810658) (lf 17046683676) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 106115557187765) (lf 8707709956493916209164) (lf 106115557187765) (lf 106115557187765)) (lf 16040911015)) (node (node (lf 44533509398543) (lf 837765192699297838) (lf 44533509398543) (lf 44533509398543)) (node (lf 34637770743823) (lf 11274911784) (lf 34637770743823) (lf 34637770743823)) (node (lf 12953575613) (lf 8707709960891962720276) (lf 12953575613) (lf 12953575613)) (lf 8657936433)) (node (node (lf 10330573011789929414664) (lf 7600842263873569800208) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 797232803100295312) (lf 109963377180726) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 59928551661581) (lf 9002803832771928522790) (lf 59928551661581) (lf 59928551661581)) (lf 8658083905))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 1144001175226662940) (lf 26940786663461) (lf 26940786663461)) (node (lf 12282405017) (lf 9445669789237164769288) (lf 12282405017) (lf 12282405017)) (node (lf 876611) (lf 9445831947411052724284) (lf 876611) (lf 876611))) (node (node (lf 81000834017453136398098436) (lf 3277173) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 783713202218582046) (lf 26941055082509) (lf 26941055082509)) (node (lf 35738356211743) (lf 9003074034455920082956) (lf 35738356211743) (lf 35738356211743)) (lf 7449976939)) (node (node (lf 114908697043081) (lf 1597516) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403519221903) (lf 864785691555921964) (lf 131403519221903) (lf 131403519221903)) (node (lf 46734412128261) (lf 9003083046053221351444) (lf 46734412128261) (lf 46734412128261)) (lf 7852679253)) (node (node (lf 1302559) (lf 102264245534736) (lf 1302559) (lf 1302559)) (node (lf 133602945179827) (lf 109964048269376) (lf 133602945179827) (lf 133602945179827)) (node (lf 130855776862350) (lf 8781695105466144456742) (lf 130855776862350) (lf 130855776862350)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 11879653543) (lf 900815587817930780) (lf 11879653543) (lf 11879653543)) (node (lf 34638710399019) (lf 8559955859918876213260) (lf 34638710399019) (lf 34638710399019)) (node (lf 8929278100447367282850) (lf 8707908152260916215888) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81605370651179753903570950) (lf 3441023) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460059277) (lf 7600923336363444011038) (lf 103915460059277) (lf 103915460059277)) (node (lf 96114251527134608856825886) (lf 7674692289463813898254) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15906717868)) (node (node (lf 29139004465171) (lf 756683904920027152) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941189365801) (lf 102266258800686) (lf 26941189365801) (lf 26941189365801)) (node (lf 1646665) (lf 7010555471708161441828) (lf 1646665) (lf 1646665)) (lf 16577880247)) (node (node (lf 4362313745) (lf 864774695634042904) (lf 4362313745) (lf 4362313745)) (node (lf 64324987412517) (lf 17046683732) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 8707718980185845383210) (lf 696403) (lf 696403)) (lf 3277077)))) (node (node (node (node (lf 548883) (lf 3260711) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 7084360455804573614104) (lf 125905692598437) (lf 125905692598437)) (node (lf 16443154597) (lf 7674584199774221926408) (lf 16443154597) (lf 16443154597)) (node (lf 5973385289) (lf 9003074054247129382960) (lf 5973385289) (lf 5973385289))) (node (node (lf 84122371432581) (lf 3490133) (lf 84122371432581) (lf 84122371432581)) (node (lf 90067113590792198824411146) (lf 900825483422728220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738222026797) (lf 8707628891700623392780) (lf 35738222026797) (lf 35738222026797)) (lf 16443547813)) (node (node (lf 7600842271574581174410) (lf 1597468) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 26941189349415) (lf 819747496795750440) (lf 26941189349415) (lf 26941189349415)) (node (lf 7084410014100092207262) (lf 6936723450620822208532) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7449976913)) (node (node (lf 3691241495) (lf 7600815242275805528080) (lf 3691241495) (lf 3691241495)) (node (lf 97318524526761) (lf 109963242962996) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311039013001) (lf 9445669804630327558180) (lf 119311039013001) (lf 119311039013001)) (lf 115457138711704186097745982))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 113259898847256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12282388631) (lf 7674692286165279014920) (lf 12282388631) (lf 12282388631)) (node (lf 778319) (lf 8560226102284798001212) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 864795044787683500) (lf 9445588726642895208460) (lf 864795044787683500) (lf 864795044787683500)) (lf 860263)) (node (node (lf 5435957261) (lf 1144021519413788718) (lf 5435957261) (lf 5435957261)) (node (lf 61027123585063) (lf 6641611587432091074604) (lf 61027123585063) (lf 61027123585063)) (node (lf 141300197744817) (lf 8781505944386189901844) (lf 141300197744817) (lf 141300197744817)) (lf 8657707057)) (node (node (lf 14563877013) (lf 6862999522521609830416) (lf 14563877013) (lf 14563877013)) (node (lf 1466419) (lf 113261912113206) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 9002857875967457067046) (lf 61028331806735) (lf 61028331806735)) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3162431) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 864783491727163420) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953493673) (lf 9445831918823750402056) (lf 12953493673) (lf 12953493673)) (node (lf 1990885) (lf 8707908142365311565886) (lf 1990885) (lf 1990885))) (node (node (lf 79174300680324) (lf 3408249) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926672416781) (lf 810734799445983262) (lf 59926672416781) (lf 59926672416781)) (node (lf 69823350956063) (lf 6272631653468280750094) (lf 69823350956063) (lf 69823350956063)) (lf 16040960235)) (node (node (lf 936828446616682632) (lf 688163) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015105904783) (lf 11543347244) (lf 105015105904783) (lf 105015105904783)) (node (lf 125357748953282) (lf 6936723459416915230756) (lf 125357748953282) (lf 125357748953282)) (lf 16443654372)) (node (node (lf 12751986838) (lf 900799095412162576) (lf 12751986838) (lf 12751986838)) (node (lf 133603213631667) (lf 12885590080) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523155985) (lf 6936768498711723900970) (lf 44535523155985) (lf 44535523155985)) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 11677319196) (lf 15637749927) (lf 15637749927)) (node (lf 34638576115755) (lf 6272631652368769122316) (lf 34638576115755) (lf 34638576115755)) (node (lf 7047258181) (lf 9445795929609149972560) (lf 7047258181) (lf 7047258181))) (node (node (lf 81605370723245044522893318) (lf 756694357259911184) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318390243469) (lf 109961766567966) (lf 97318390243469) (lf 97318390243469)) (node (lf 140200686117051) (lf 8707800029585975410702) (lf 140200686117051) (lf 140200686117051)) (lf 8523735119)) (node (node (lf 46732801187861) (lf 837748699420655632) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189333009) (lf 1144009971320061998) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535120437257) (lf 6936777502612443775012) (lf 44535120437257) (lf 44535120437257)) (lf 1144050111280365750)) (node (node (lf 352291) (lf 6420178589958019465240) (lf 352291) (lf 352291)) (node (lf 64325524299797) (lf 1044939574134595646) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544308436063486623764) (lf 9445795908718429044778) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 819738700702728216) (lf 125906229436549) (lf 125906229436549)) (node (lf 134702859460757) (lf 6494001586253917896712) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973286937) (lf 7674692309255023198258) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001391241) (lf 3424599) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532267569981440010) (lf 13422362652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738221977629) (lf 7674638245168773726220) (lf 35738221977629) (lf 35738221977629)) (lf 7449944167)) (node (node (lf 1140973581) (lf 13087522846) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994343) (lf 837761895305265192) (lf 34637904994343) (lf 34637904994343)) (node (lf 35738356260913) (lf 7010555462912068419604) (lf 35738356260913) (lf 35738356260913)) (lf 7449944113)) (node (node (lf 10268893319) (lf 6715389541134645952528) (lf 10268893319) (lf 10268893319)) (node (lf 97318524493969) (lf 927840484922605620) (lf 97318524493969) (lf 97318524493969)) (node (lf 7969930299079227113608) (lf 8781713118765142343716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 141304358887615))) (node (node (node (lf 4630585349) (lf 3522869) (lf 4630585349) (lf 4630585349)) (node (lf 96218610196615) (lf 756691601501437980) (lf 96218610196615) (lf 96218610196615)) (node (lf 12282290327) (lf 9445579717244617195528) (lf 12282290327) (lf 12282290327)) (node (lf 17181638864) (lf 9445669817824467091516) (lf 17181638864) (lf 17181638864))) (node (node (lf 24740957921293) (lf 3211631) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416811) (lf 6420241643651337650206) (lf 59926672416811) (lf 59926672416811)) (node (lf 103916332548268) (lf 8560226075896518934540) (lf 103916332548268) (lf 103916332548268)) (lf 7047028777)) (node (node (lf 5436219409) (lf 12483584058) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155307) (lf 9371729710346070769708) (lf 105015240155307) (lf 105015240155307)) (node (lf 17248559281) (lf 9445615752638705991700) (lf 17248559281) (lf 17248559281)) (lf 13577380159482652917808)) (node (node (lf 3959660571) (lf 98965710602256) (lf 3959660571) (lf 3959660571)) (node (lf 63225878454323) (lf 105565599039546) (lf 63225878454323) (lf 63225878454323)) (node (lf 100949364644900102929432590) (lf 9445588740936546369574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 783720896249823260) (lf 57727112224777) (lf 57727112224777)) (node (lf 864791196094234776) (lf 7674485122781442850828) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1990887) (lf 8560226106682844512324) (lf 1990887) (lf 1990887))) (node (node (lf 94567664820356) (lf 3506553) (lf 94567664820356) (lf 94567664820356)) (node (lf 59927477723149) (lf 7084369466302363254814) (lf 59927477723149) (lf 59927477723149)) (node (lf 69823216705583) (lf 8781388847497343172622) (lf 69823216705583) (lf 69823216705583)) (lf 7315742797)) (node (node (lf 936845489248239752) (lf 17046986878) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131404458746023) (lf 139649520484396) (lf 131404458746023) (lf 131404458746023)) (node (lf 125357547602052) (lf 9445480653445977653284) (lf 125357547602052) (lf 125357547602052)) (lf 134706416615604)) (node (node (lf 2080612377) (lf 1143993478645645328) (lf 2080612377) (lf 2080612377)) (node (lf 8929043885775664726162) (lf 13422461000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 9445525692740786323498) (lf 5436448841) (lf 5436448841)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 98961147199516) (lf 128104984289445) (lf 128104984289445)) (node (lf 94905178124558541550600218) (lf 7674584201973245181964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 9445795942803289505896) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387271) (lf 9664225296) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304007577741) (lf 139648580960286) (lf 130304007577741) (lf 130304007577741)) (node (lf 106115691307167) (lf 8707908115977032499214) (lf 106115691307167) (lf 106115691307167)) (lf 110621361574202983892762670)) (node (node (lf 99516071190675) (lf 6198817656675055681552) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719377) (lf 1144009971320127534) (lf 3288719377) (lf 3288719377)) (node (lf 99135164195684672269221896) (lf 7674692301558441803812) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1693423836555280472)) (node (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 11363716799950764670996) (lf 6936606350433440595976) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 974919) (lf 8560136023695180660784) (lf 974919) (lf 974919)) (lf 3440927))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 9371702677753190219800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103915996995749) (lf 7674485120582419595272) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023641) (lf 8560172052492199690288) (lf 2023641) (lf 2023641))) (node (node (lf 79791760533807327459983364) (lf 3440975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637815465) (lf 12214255644) (lf 15637815465) (lf 15637815465)) (node (lf 855787295844221098) (lf 7674593209172499939340) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16443580645) (lf 9445804952201567518828) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955787) (lf 107213658325020) (lf 113810124955787) (lf 113810124955787)) (node (lf 6936768500368374268044) (lf 7084333443002902364200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 140200551866551) (lf 9445831922122285285390) (lf 140200551866551) (lf 140200551866551)) (lf 1144045712696983726)) (node (node (lf 810731505810817156) (lf 86871082516496) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362477613) (lf 9371765743541136310324) (lf 4362477613) (lf 4362477613)) (node (lf 114912455614601) (lf 7674701308757696561188) (lf 114912455614601) (lf 114912455614601)) (lf 8523833403))) (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 864774696976515096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11437260579116744491030) (lf 8560054936911655288840) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 680011) (lf 8707718984583891894322) (lf 680011) (lf 680011))) (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 13825064988) (lf 129205167038635) (lf 129205167038635)) (node (lf 11658630518499585654812) (lf 7231970430594467725324) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 15638257863)) (node (node (lf 44531361898505) (lf 94563100811308) (lf 44531361898505) (lf 44531361898505)) (node (lf 34637770743847) (lf 900812289551695912) (lf 34637770743847) (lf 34637770743847)) (node (lf 8657575997) (lf 6936777493816350752788) (lf 8657575997) (lf 8657575997)) (lf 7315726417)) (node (node (lf 12282224791) (lf 6641611572038928285712) (lf 12282224791) (lf 12282224791)) (node (lf 106114751733905) (lf 102266795671606) (lf 106114751733905) (lf 106114751733905)) (node (lf 5302231115) (lf 7010555472807673069606) (lf 5302231115) (lf 5302231115)) (lf 2105473))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 86866519113756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076653868811560468630) (lf 8707800026287440527368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 9003074060844199149628) (lf 876647) (lf 876647))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59927477723179) (lf 6715398556030482104350) (lf 59927477723179) (lf 59927477723179)) (node (lf 35738356244511) (lf 8781695091172493295628) (lf 35738356244511) (lf 35738356244511)) (lf 128108541313192)) (node (node (lf 114908697059465) (lf 13423370312) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403519221927) (lf 819749695282135084) (lf 131403519221927) (lf 131403519221927)) (node (lf 1630403) (lf 8781713109969049321492) (lf 1630403) (lf 1630403)) (lf 16443662515)) (node (node (lf 4093878285) (lf 9371765723749927010320) (lf 4093878285) (lf 4093878285)) (node (lf 92487031319406406267060242) (lf 12482936890) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 114363102445710) (lf 8781587019075087368230) (lf 114363102445710) (lf 114363102445710)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 11342766245) (lf 819750793317302300) (lf 11342766245) (lf 11342766245)) (node (lf 105565197238424) (lf 6493920523659648335884) (lf 105565197238424) (lf 105565197238424)) (node (lf 1925283) (lf 9445777908613570691140) (lf 1925283) (lf 1925283))) (node (node (lf 43433863553039) (lf 3359103) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915460059301) (lf 9371783745845017919518) (lf 103915460059301) (lf 103915460059301)) (node (lf 69823216607263) (lf 6936768483318561112078) (lf 69823216607263) (lf 69823216607263)) (lf 15906717924)) (node (node (lf 12013723795) (lf 7084234350616960499728) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 6863008546213539004462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893181639) (lf 8707628904894762926116) (lf 13893181639) (lf 13893181639)) (lf 974903)) (node (node (lf 4362330129) (lf 756688302966538264) (lf 4362330129) (lf 4362330129)) (node (lf 33538661834773) (lf 13825114190) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448465) (lf 8707709972986590625834) (lf 14027448465) (lf 14027448465)) (lf 3293455)))) (node (node (node (node (lf 548871) (lf 3162407) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 6715398552731947221016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058197) (lf 6125057697579801018376) (lf 12685058197) (lf 12685058197)) (node (lf 2023575) (lf 8707908134668730171440) (lf 2023575) (lf 2023575))) (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 927843783054671900) (lf 1400875) (lf 1400875)) (node (lf 104466155454634) (lf 7010528436916257636364) (lf 104466155454634) (lf 104466155454634)) (lf 15906676933)) (node (node (lf 6420178585566483398790) (lf 286748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 7084360464600666636328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 105015642808479) (lf 8560027921910960783380) (lf 105015642808479) (lf 105015642808479)) (lf 9372022478413690945710)) (node (node (lf 2080579607) (lf 6715371526736136437776) (lf 2080579607) (lf 2080579607)) (node (lf 3288670225) (lf 7600923348458071916596) (lf 3288670225) (lf 3288670225)) (node (lf 128107668906181) (lf 8560226089090658467876) (lf 128107668906181) (lf 128107668906181)) (lf 70927023726655))) (node (node (node (lf 1335443) (lf 3162419) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 9371846792941266337816) (lf 30239724199943) (lf 30239724199943)) (node (lf 11437512784544503480342) (lf 8560081958509419560968) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 614427) (lf 9445588753031174275132) (lf 614427) (lf 614427))) (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 6641584558137745408030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115557187757) (lf 9002857861673805905932) (lf 106115557187757) (lf 106115557187757)) (lf 16577781927)) (node (node (lf 1140957193) (lf 864786790463569966) (lf 1140957193) (lf 1140957193)) (node (lf 61027123585067) (lf 113260972589096) (lf 61027123585067) (lf 61027123585067)) (node (lf 106115691421873) (lf 8781496937186935144468) (lf 106115691421873) (lf 106115691421873)) (lf 8657903697)) (node (node (lf 10268893333) (lf 95667175669776) (lf 10268893333) (lf 10268893333)) (node (lf 864788446912544912) (lf 9371846809433940754486) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12249124497688531386436) (lf 9445525690541763067942) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1056833))) (node (node (node (lf 11074084997) (lf 3195197) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 783718697226534940) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953510057) (lf 8707908112678497615880) (lf 12953510057) (lf 12953510057)) (node (lf 106994141370981130044981282) (lf 8560226103384309628990) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 3309941) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416805) (lf 95668115193886) (lf 59926672416805) (lf 59926672416805)) (node (lf 69823350956087) (lf 9445795892225754628108) (lf 69823350956087) (lf 69823350956087)) (lf 7315742763)) (node (node (lf 114910844559501) (lf 139651063988300) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015105904807) (lf 105564659515436) (lf 105015105904807) (lf 105015105904807)) (node (lf 97926681079912863791333380) (lf 9445804903823055896596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852564565)) (node (node (lf 4228112399) (lf 9371783738148436525072) (lf 4228112399) (lf 4228112399)) (node (lf 102816485367955) (lf 12885524544) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 9445777892120896274470) (lf 1712209) (lf 1712209)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 95662612267036) (lf 97318121824393) (lf 97318121824393)) (node (lf 33539064487979) (lf 8707529812508821061644) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 8781695128555888640080) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723237347941498886) (lf 3473791) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812884139) (lf 864777995511398430) (lf 130304812884139) (lf 130304812884139)) (node (lf 106115691405495) (lf 8707709957593427836942) (lf 106115691405495) (lf 106115691405495)) (lf 130307833233580)) (node (node (lf 29139004497941) (lf 774698303697944592) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189365777) (lf 105564793733166) (lf 26941189365777) (lf 26941189365777)) (node (lf 40136939708425) (lf 7674638258362913259556) (lf 40136939708425) (lf 40136939708425)) (lf 17114783975)) (node (node (lf 4362280977) (lf 10200776728) (lf 4362280977) (lf 4362280977)) (node (lf 64324987412501) (lf 936823494854443016) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 8707908131370195288106) (lf 64327135043605) (lf 64327135043605)) (lf 3293461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 98966247473176) (lf 125906229469349) (lf 125906229469349)) (node (lf 16443154581) (lf 8560027915313891016712) (lf 16443154581) (lf 16443154581)) (node (lf 729173) (lf 9445804919216218685488) (lf 729173) (lf 729173))) (node (node (lf 92918464454789) (lf 3539285) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532267570048622626) (lf 12885426204) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 35738222026781) (lf 9445498654650347634700) (lf 35738222026781) (lf 35738222026781)) (lf 15369543845)) (node (node (lf 7600842271574581174406) (lf 139651063988252) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994347) (lf 100066832859176) (lf 34637904994347) (lf 34637904994347)) (node (lf 9371810785588751548590) (lf 6936741465019331723284) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 7449976881)) (node (node (lf 3691175943) (lf 92368640737296) (lf 3691175943) (lf 3691175943)) (node (lf 106114751783085) (lf 927840484519936052) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107132035209) (lf 8707908128071660404772) (lf 128107132035209) (lf 128107132035209)) (lf 115457138711701987074490430))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 10201235480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16577388723) (lf 8560136001704948105224) (lf 16577388723) (lf 16577388723)) (node (lf 1040479) (lf 8707800054874742849596) (lf 1040479) (lf 1040479))) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 7600815249972386922526) (lf 26941055131685) (lf 26941055131685)) (node (lf 864795044787683500) (lf 8560172032700990390284) (lf 864795044787683500) (lf 864795044787683500)) (lf 860233)) (node (node (lf 44533509398541) (lf 12080930868) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026049777679) (lf 6862972516317008347180) (lf 61026049777679) (lf 61026049777679)) (node (lf 12953559217) (lf 9002866873271107174420) (lf 12953559217) (lf 12953559217)) (lf 13577380159482921549872)) (node (node (lf 14563877001) (lf 7084360451406527102992) (lf 14563877001) (lf 14563877001)) (node (lf 32439284441139) (lf 12214501430) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465414) (lf 9445579733737291612198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3211583) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 900812289282998300) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953493657) (lf 6051171644292049518604) (lf 12953493657) (lf 12953493657)) (node (lf 1876163) (lf 9445777905315035807806) (lf 1876163) (lf 1876163))) (node (node (lf 774698310208405636) (lf 3424633) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538124849165) (lf 810734799982854174) (lf 33538124849165) (lf 33538124849165)) (node (lf 34638576148527) (lf 6936714440123032567822) (lf 34638576148527) (lf 34638576148527)) (lf 15906726059)) (node (node (lf 7674638247921714299016) (lf 688195) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131404458746027) (lf 1144008871808434220) (lf 131404458746027) (lf 131404458746027)) (node (lf 109964384813188) (lf 7674593222366639472676) (lf 109964384813188) (lf 109964384813188)) (lf 134706416615604)) (node (node (lf 12751986830) (lf 109960827043856) (lf 12751986830) (lf 12751986830)) (node (lf 133603213598867) (lf 139650862661696) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465225) (lf 7010555475006696325162) (lf 5436465225) (lf 5436465225)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3408201) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 1144009971319816220) (lf 128104447402121) (lf 128104447402121)) (node (lf 94902964506261946789871642) (lf 6493992581253686394892) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258149) (lf 9445804936808404729936) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365067) (lf 878294295977984016) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577765) (lf 10603823134) (lf 130304007577765) (lf 130304007577765)) (node (lf 106115691372719) (lf 8781587005880947834894) (lf 106115691372719) (lf 106115691372719)) (lf 8523735087)) (node (node (lf 83417800140907063963435012) (lf 864770297587531792) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719401) (lf 927837186387722286) (lf 3288719401) (lf 3288719401)) (node (lf 57729259970569) (lf 9002812838871671652388) (lf 57729259970569) (lf 57729259970569)) (lf 8658002025)) (node (node (lf 417827) (lf 6715326495137909162008) (lf 417827) (lf 417827)) (node (lf 64324987297813) (lf 1153025966802100286) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 6936777509209513541680) (lf 974937) (lf 974937)) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 100065759117336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 134702322458773) (lf 7674593206973476683784) (lf 134702322458773) (lf 134702322458773)) (node (lf 729113) (lf 8560136024794692288562) (lf 729113) (lf 729113))) (node (node (lf 110511187435657) (lf 3473751) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816082665643) (lf 1144024264971190300) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738221912093) (lf 8560081960708442816524) (lf 35738221912093) (lf 35738221912093)) (lf 7047274535)) (node (node (lf 26939175854093) (lf 900827139132686376) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189316623) (lf 102265856147496) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362592317) (lf 8560081965106489327636) (lf 4362592317) (lf 4362592317)) (lf 8657952849)) (node (node (lf 12282175639) (lf 774698305845559312) (lf 12282175639) (lf 12282175639)) (node (lf 106114751783057) (lf 113261777895476) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560226109437932765320) (lf 9445795905419894161444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140754603131118))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 810734797835190300) (lf 127005875314855) (lf 127005875314855)) (node (lf 16577388711) (lf 7674701293364533772296) (lf 16577388711) (lf 16577388711)) (node (lf 843877) (lf 8707908141265799938108) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898341) (lf 774706002426953758) (lf 33538124898341) (lf 33538124898341)) (node (lf 105565801316524) (lf 8707800028486463782924) (lf 105565801316524) (lf 105565801316524)) (lf 128108541542600)) (node (node (lf 79724190736521) (lf 13087752250) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524510351) (lf 6862999537914772619308) (lf 97318524510351) (lf 97318524510351)) (node (lf 1153027620231151792) (lf 8560226080294565445652) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13577380158383141290032)) (node (node (lf 3959676955) (lf 9371756716550672252944) (lf 3959676955) (lf 3959676955)) (node (lf 92484965266054652776169490) (lf 109963645616186) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644899552838074382) (lf 7674728331454972461094) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3252619))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 810742494416699420) (lf 57727649128457) (lf 57727649128457)) (node (lf 105565331554472) (lf 8559928838321111941132) (lf 105565331554472) (lf 105565331554472)) (node (lf 1892547) (lf 8707800059272789360708) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 100066161770526) (lf 97318390292645) (lf 97318390292645)) (node (lf 69823216705567) (lf 8707610878401625505806) (lf 69823216705567) (lf 69823216705567)) (lf 7315693645)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 6715425586424339398702) (lf 131403384938639) (lf 131403384938639)) (node (lf 1630279) (lf 6494019616045590200356) (lf 1630279) (lf 1630279)) (lf 16443539636)) (node (node (lf 2080612369) (lf 113259361976336) (lf 2080612369) (lf 2080612369)) (node (lf 8929061900174174208146) (lf 139651399532616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448785) (lf 8707664936990316838954) (lf 5436448785) (lf 5436448785)) (lf 3293453))) (node (node (node (lf 22541129293831) (lf 3391821) (lf 22541129293831) (lf 22541129293831)) (node (lf 11342749833) (lf 12080021532) (lf 11342749833) (lf 11342749833)) (node (lf 105016045559987) (lf 8560027917512914272268) (lf 105016045559987) (lf 105016045559987)) (node (lf 7852564549) (lf 9003083092232709718120) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938927759) (lf 13087408144) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460010125) (lf 774711499985092648) (lf 103915460010125) (lf 103915460010125)) (node (lf 140200686117039) (lf 8781695092272004923406) (lf 140200686117039) (lf 140200686117039)) (lf 140203773485263)) (node (node (lf 99516071190661) (lf 6641539514444890226704) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416605737) (lf 139649654702126) (lf 35737416605737) (lf 35737416605737)) (node (lf 99135754527527676485877768) (lf 8560136017098110894116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1693418338862825560)) (node (node (lf 1466531) (lf 6420223625954293252120) (lf 1466531) (lf 1466531)) (node (lf 12685058227) (lf 7674476113383164837896) (lf 12685058227) (lf 12685058227)) (node (lf 581655) (lf 8707709976285125509168) (lf 581655) (lf 581655)) (lf 3473695))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608610) (lf 6420241640352802766872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99517816152213) (lf 8707502788712033533960) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 8707746005082144538672) (lf 1777815) (lf 1777815))) (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 1144014369366392860) (lf 128104984289417) (lf 128104984289417)) (node (lf 104466222637234) (lf 8781397853597086302220) (lf 104466222637234) (lf 104466222637234)) (node (lf 15638241477) (lf 9445831973799331790956) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 107214061027356) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709976289488486564) (lf 783718699239850024) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 105015911243935) (lf 6567779561946705330196) (lf 105015911243935) (lf 105015911243935)) (lf 1076488969238724782)) (node (node (lf 98966046916740) (lf 9371657637358869921808) (lf 98966046916740) (lf 98966046916740)) (node (lf 3288702993) (lf 7084387492795500675124) (lf 3288702993) (lf 3288702993)) (node (lf 128106595147913) (lf 8707718976887310499876) (lf 128106595147913) (lf 128106595147913)) (lf 8255332411))) (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 11437512784544503578662) (lf 6936768480020026228744) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007699) (lf 9445831941913494585394) (lf 1007699) (lf 1007699))) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129205167055019) (lf 1144027563506122780) (lf 129205167055019) (lf 129205167055019)) (node (lf 11658617006051033448476) (lf 7674692288364302270476) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 15638257831)) (node (node (lf 3288473615) (lf 13087637548) (lf 3288473615) (lf 3288473615)) (node (lf 25841409253391) (lf 900812290088566824) (lf 25841409253391) (lf 25841409253391)) (node (lf 8657575985) (lf 9002812830075578630164) (lf 8657575985) (lf 8657575985)) (lf 7315726385)) (node (node (lf 1253401) (lf 6862972500923845558288) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 105565330604086) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 44535388872717) (lf 7674638259462424887334) (lf 44535388872717) (lf 44535388872717)) (lf 1056895))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 927828389891653660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953510069) (lf 8781587002582412951560) (lf 12953510069) (lf 12953510069)) (node (lf 942183) (lf 9445795918614033694780) (lf 942183) (lf 942183))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 6862972508620426952734) (lf 59926403964941) (lf 59926403964941)) (node (lf 69823350956091) (lf 9445777877827245113356) (lf 69823350956091) (lf 69823350956091)) (lf 128108407095464)) (node (node (lf 114910844559503) (lf 1144024269602144328) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015240155279) (lf 100067101294636) (lf 105015240155279) (lf 105015240155279)) (node (lf 1613893) (lf 9003074038853966594068) (lf 1613893) (lf 1613893)) (lf 16577880243)) (node (node (lf 33537050976269) (lf 7084387473004291375120) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816619602099) (lf 139650460008506) (lf 102816619602099) (lf 102816619602099)) (node (lf 130855844044942) (lf 9445669805729839185958) (lf 130855844044942) (lf 130855844044942)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 837765192095219740) (lf 92919941079177) (lf 92919941079177)) (node (lf 1531963) (lf 6936642381429482881036) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 9445795923012080205892) (lf 1990851) (lf 1990851))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 95119232770189) (lf 7379562407478526738462) (lf 95119232770189) (lf 95119232770189)) (node (lf 96111964126363120197550110) (lf 7010555459613533536270) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 130307833233580)) (node (node (lf 97866602414227) (lf 83572547584016) (lf 97866602414227) (lf 97866602414227)) (node (lf 8781505959233624260750) (lf 819750795330633774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15503794375) (lf 9445498667844487168036) (lf 15503794375) (lf 15503794375)) (lf 8523800631)) (node (node (lf 1946361873) (lf 810731499300290584) (lf 1946361873) (lf 1946361873)) (node (lf 64325524299827) (lf 1144027563506171982) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027399313) (lf 9002857878166480322602) (lf 14027399313) (lf 14027399313)) (lf 3178773)))) (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 99517413531813) (lf 783709903683698712) (lf 99517413531813) (lf 99517413531813)) (node (lf 16443220149) (lf 6493992579054663139336) (lf 16443220149) (lf 16443220149)) (node (lf 135254427353238) (lf 9003056039848619868208) (lf 135254427353238) (lf 135254427353238))) (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 32438747504683) (lf 12482723868) (lf 32438747504683) (lf 32438747504683)) (node (lf 1548349) (lf 7674611223571009454092) (lf 1548349) (lf 1548349)) (lf 15906676901)) (node (node (lf 7600770206283894702214) (lf 1335324) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 7379508369780556333096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 140200551833759) (lf 9002749779680795328532) (lf 140200551833759) (lf 140200551833759)) (lf 7449976937)) (node (node (lf 3691192343) (lf 7084306408210998558736) (lf 3691192343) (lf 3691192343)) (node (lf 4362477585) (lf 105565196386356) (lf 4362477585) (lf 4362477585)) (node (lf 128106595131529) (lf 8707800041680603316260) (lf 128106595131529) (lf 128106595131529)) (lf 115457138711704186634747998))) (node (node (node (lf 1597587) (lf 3195187) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 10201169944) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292339) (lf 6936777487219280986120) (lf 12819292339) (lf 12819292339)) (node (lf 1007643) (lf 8707746011679214305340) (lf 1007643) (lf 1007643))) (node (node (lf 2885787659) (lf 3260771) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 6715371534432717832222) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103916399665325) (lf 9445579719443640451084) (lf 103916399665325) (lf 103916399665325)) (lf 15503777959)) (node (node (lf 44531361882121) (lf 11678277678) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049810447) (lf 11274977320) (lf 61026049810447) (lf 61026049810447)) (node (lf 12953575601) (lf 9002857866071852417044) (lf 12953575601) (lf 12953575601)) (lf 8657903665)) (node (node (lf 10268893321) (lf 9371729694952907980816) (lf 10268893321) (lf 10268893321)) (node (lf 864788446912512144) (lf 12214435894) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12248998395249496195084) (lf 7674692302657953431590) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 17249067201))) (node (node (node (lf 13221568645) (lf 3244349) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 810740295393411100) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953510041) (lf 8781695088973470040072) (lf 12953510041) (lf 12953510041)) (node (lf 1892581) (lf 8707800055974254477374) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538393350157) (lf 6715425577628246376478) (lf 33538393350157) (lf 33538393350157)) (node (lf 35738356146207) (lf 9445831921022773657612) (lf 35738356146207) (lf 35738356146207)) (lf 7449960491)) (node (node (lf 114910844559497) (lf 13825761358) (lf 114910844559497) (lf 114910844559497)) (node (lf 96218744414351) (lf 109962706092076) (lf 96218744414351) (lf 96218744414351)) (node (lf 97926681115941660810297348) (lf 9445831925420820168724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852433461)) (node (node (lf 86441664369572064459407374) (lf 105562780467216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 133603213615283) (lf 1144019866924712000) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523156041) (lf 8781713119864653971494) (lf 44535523156041) (lf 44535523156041)) (lf 3227913))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289447) (lf 927837185984806940) (lf 128104984289447) (lf 128104984289447)) (node (lf 33539064422427) (lf 9002677717688710758412) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315726437) (lf 9445777915210640457808) (lf 7315726437) (lf 7315726437))) (node (node (lf 81605370723245044590043146) (lf 3506559) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 130303739125901) (lf 105563719991326) (lf 130303739125901) (lf 130303739125901)) (node (lf 106115691405487) (lf 7674728318260832927758) (lf 106115691405487) (lf 106115691405487)) (lf 15906668716)) (node (node (lf 46731190542357) (lf 783705503086903312) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 927837185985052718) (lf 3288719405) (lf 3288719405)) (node (lf 57729259986953) (lf 8560081973902582349860) (lf 57729259986953) (lf 57729259986953)) (lf 17114783927)) (node (node (lf 303139) (lf 1143997876691763224) (lf 303139) (lf 303139)) (node (lf 33538661720085) (lf 936823495659749384) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623812) (lf 9003056036550084984874) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3408153)))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 9371756720948718764056) (lf 125905424130181) (lf 125905424130181)) (node (lf 103915996881045) (lf 8781388844198808289288) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385241) (lf 9445831940813982957616) (lf 5973385241) (lf 5973385241))) (node (node (lf 110510650499205) (lf 3359063) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 1144019866924613660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 33539064504349) (lf 6936768482219049484300) (lf 33539064504349) (lf 33539064504349)) (lf 9003074085041038983332)) (node (node (lf 1187857) (lf 10603487262) (lf 1187857) (lf 1187857)) (node (lf 26941189349391) (lf 9371765736944066543656) (lf 26941189349391) (lf 26941189349391)) (node (lf 9371806279240076607646) (lf 9002776801278559600660) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8657952873)) (node (node (lf 10268893331) (lf 9371702673355143708688) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526737) (lf 98961684267060) (lf 97318524526737) (lf 97318524526737)) (node (lf 128107668906121) (lf 8781695104366632828964) (lf 128107668906121) (lf 128107668906121)) (lf 115457101795695841518534718))) (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 1143997876692221976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292327) (lf 8707709954294892953608) (lf 12819292327) (lf 12819292327)) (node (lf 778271) (lf 8781587031169715273788) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350187) (lf 756691604454309918) (lf 33538393350187) (lf 33538393350187)) (node (lf 105565801365684) (lf 8707745985290935238668) (lf 105565801365684) (lf 105565801365684)) (lf 860201)) (node (node (lf 3288473609) (lf 12215148598) (lf 3288473609) (lf 3288473609)) (node (lf 61027123585039) (lf 783720898263105580) (lf 61027123585039) (lf 61027123585039)) (node (lf 17248559293) (lf 9445588731040941719572) (lf 17248559293) (lf 17248559293)) (lf 13577299093589848621104)) (node (node (lf 972861642219094152) (lf 810727102864588816) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 63225610018867) (lf 139650191573046) (lf 63225610018867) (lf 63225610018867)) (node (lf 100948774286038799349235726) (lf 8560145025396877279270) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3244351) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 11274616860) (lf 26940786647049) (lf 26940786647049)) (node (lf 12148088985) (lf 6493893502061884063756) (lf 12148088985) (lf 12148088985)) (node (lf 1876131) (lf 9445804926912800079934) (lf 1876131) (lf 1876131))) (node (node (lf 94567664820362) (lf 3449251) (lf 94567664820362) (lf 94567664820362)) (node (lf 59927477723173) (lf 98966650126366) (lf 59927477723173) (lf 59927477723173)) (node (lf 34638576148511) (lf 7674584203072756809742) (lf 34638576148511) (lf 34638576148511)) (lf 16040943787)) (node (node (lf 936845489248256140) (lf 1597524) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403384971407) (lf 113261241024556) (lf 131403384971407) (lf 131403384971407)) (node (lf 1026930679425286276) (lf 8560036937906308562980) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16443654324)) (node (node (lf 104464276177038) (lf 927820693310636048) (lf 104464276177038) (lf 104464276177038)) (node (lf 6863008549520194945170) (lf 13422395464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523123217) (lf 8560081977201117233194) (lf 44535523123217) (lf 44535523123217)) (lf 3195149))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (node (lf 11879653541) (lf 819754091852234780) (lf 11879653541) (lf 11879653541)) (node (lf 94905178124558541550665770) (lf 6936714439023520940044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 8781713156148537688168) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387275) (lf 774698305241579536) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915728511117) (lf 113260301500446) (lf 103915728511117) (lf 103915728511117)) (node (lf 106115691372703) (lf 9002947934765865107470) (lf 106115691372703) (lf 106115691372703)) (lf 7449731119)) (node (node (lf 83418980840614172431630340) (lf 9663905808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622097) (lf 113261375242286) (lf 35737416622097) (lf 35737416622097)) (node (lf 57729796874249) (lf 9445534696641506197540) (lf 57729796874249) (lf 57729796874249)) (lf 13872528069060857757784)) (node (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 11363464594523139899412) (lf 5239505895649074839560) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 729111) (lf 7231970450385677025328) (lf 729111) (lf 729111)) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 9371765728147973521432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9002857884217955877012) (lf 8560036922513145774088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777865) (lf 8707709977384637136946) (lf 1777865) (lf 1777865))) (node (node (lf 110512261177481) (lf 3490135) (lf 110512261177481) (lf 110512261177481)) (node (lf 96218878664843) (lf 113254932774940) (lf 96218878664843) (lf 96218878664843)) (node (lf 33538661785629) (lf 8707655913298387664908) (lf 33538661785629) (lf 33538661785629)) (lf 7449927719)) (node (node (lf 44531361898509) (lf 11275624488) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026184060967) (lf 7379562412976084877352) (lf 61026184060967) (lf 61026184060967)) (node (lf 70922862583869) (lf 8707655917696434176020) (lf 70922862583869) (lf 70922862583869)) (lf 8657952817)) (node (node (lf 10671546515) (lf 7600833256674315042832) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766697) (lf 12080283700) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262138234951729288) (lf 9445804912619148918820) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140754603131070))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 837756396002066460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015642841255) (lf 9445588724443871952904) (lf 105015642841255) (lf 105015642841255)) (node (lf 876645) (lf 8781695117560772362300) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3375473) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 94568603549726) (lf 24741897609229) (lf 24741897609229)) (node (lf 1564735) (lf 8781587004781436207116) (lf 1564735) (lf 1564735)) (lf 128108541542568)) (node (node (lf 97316511015053) (lf 12886237248) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221931) (lf 7084360466799689891884) (lf 131403519221931) (lf 131403519221931)) (node (lf 565315) (lf 9002947938064399990804) (lf 565315) (lf 565315)) (lf 1990771)) (node (node (lf 3959644179) (lf 6863008529720864587792) (lf 3959644179) (lf 3959644179)) (node (lf 92487031319406406334308386) (lf 12482871354) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967751) (lf 8560172046994641551398) (lf 131405666967751) (lf 131405666967751)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 10920940892388331929608) (lf 864785690750451740) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 105565331554456) (lf 8707502790911056789516) (lf 105565331554456) (lf 105565331554456)) (node (lf 1892515) (lf 8781587035567761784900) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (node (lf 103915728511147) (lf 7084387480700872769566) (lf 103915728511147) (lf 103915728511147)) (node (lf 34638307647519) (lf 9445480641351349747726) (lf 34638307647519) (lf 34638307647519)) (lf 7315693613)) (node (node (lf 3422724115) (lf 684626310076760080) (lf 3422724115) (lf 3422724115)) (node (lf 131404458745999) (lf 6862999539014284247086) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302198343) (lf 6936741473815424745508) (lf 5302198343) (lf 5302198343)) (lf 2023543)) (node (node (lf 4362330141) (lf 9664364560) (lf 4362330141) (lf 4362330141)) (node (lf 8929061901273685835922) (lf 13825065036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436416017) (lf 7010609518202224869418) (lf 5436416017) (lf 5436416017)) (lf 3162383))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749925) (lf 1144013269854748700) (lf 15637749925) (lf 15637749925)) (node (lf 105016045559979) (lf 8707601870102859120652) (lf 105016045559979) (lf 105016045559979)) (node (lf 7852564517) (lf 9445804950002544263272) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124972175) (lf 107212584943640) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884133) (lf 774711500521963560) (lf 130304812884133) (lf 130304812884133)) (node (lf 140200686117023) (lf 9445777878926756741134) (lf 140200686117023) (lf 140200686117023)) (lf 140203773452495)) (node (node (lf 810731505810817156) (lf 6862900443329807499280) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 26941055115281) (lf 6863008549512073887796) (lf 26941055115281) (lf 26941055115281)) (node (lf 99135754527527676485861384) (lf 8707709969688055742500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1693423836555182168)) (node (node (lf 1351717) (lf 6715371531134182948888) (lf 1351717) (lf 1351717)) (node (lf 12148170917) (lf 9445363544462503018504) (lf 12148170917) (lf 12148170917)) (node (lf 974871) (lf 9002857881465015205936) (lf 974871) (lf 974871)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p30955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x307418f831d188e301436b80b7055a0ba4774cc431d8230aa52fc3e103ee297c60480571e0608943298ee91d1d3c2e15d82d11da73b4c6114ee982c60f847744f098d9a0a52783c42f18793c0e52f8c0904920f8410d8c2b03ee3bfc6118f0304ca09fc77b8c1d0626310c2108ef50d3a3a3c40e881f0cb6198439f87450f721ef4624880f115a19c411a8eb9001a301432686cf0d9a311c62282ff09120d7c782c72f0e0a1e6c6254ef58566086c77a8c2a862b308c18a8c2a9e073bfc52f8c0902c60f840fb83d708423bda18ac313062a10fc61e4ef798460acc124821b1dee30aa77fc2e9188a086c77f8c2a9e03203446f88269dd311440bf4a5f843630ac7748c2314be0ba46228eff84fe3bf63938c4294bf0f840fb8a5f0ca2194c3498c4907e630cc24083dd004e0aba52fc3e103ee089400c801b14be0f7433082ae94bf07dc1f082251dfa014c5fe821b1856120c2408c3d1866071c1f9851b18923bfc2268a5e9dfb014c5fe8019043630ac0fb82cf05a630cc62287ed89021fb2774c3e1043630ac0fb8efd1dd23bce15c82bb17fa3114029868f04493ba677984211dfa09fc621828d043609941898c1d049230ac76183e11dfe3124338869d03ee089400d803300a6016c1ed8bfd1882198429f8ecf0b563ba277fc1f70d261d14112801b07b53bf610d8c2b042609fc6218ec107c20bfc61983f31df7312477cc7450ea93bce1468249043630ac77982b31def099413f8c1d0626310c34e8233101e1ee440e8ef585e20a545fe86cd06023112779c3e11de30a34124821b185607dc132827f183a0c4c621869d0466203c3dc881d05e22ff402982250d1e311436682bb05290bc605782b90525086e178821a9ddf203c776c8e110393b2e13181f706723bb4110864f0ca23b2a776c0170032090c32c82ac9dd7057c1de4ee98dce3112199c3250666308a763c7bf10650cce188833306623b1a75fc1c7015e0b0c25082931dca212a202c1f7080a3afa773c54300b61a542ac47ed8daa0aba3e1c7c30fd93b9646f881a9dc708cc1df8edb901e23844174ecb8486008415642f5804615a40c286230b410bc67658c410d2a0bd462282f118660bcc5fe82dd18463b6c76f4ee1914a1f7276fc5430ab53b2e1798bfd05ba308c05782f5188a1b340f982f118660acc33c85ab1d963b7c618846d0532206c3da88b50dc53b7e020853f080e10246048c49038e17b406485511dbb1f64435c8cf10d53b2e1798bfd00820bd462285ab0cf214fc1788c3305ba308c76d80af0d9a07cc15981f704ee088c329869318921b8c45a88b70f6a1ef440d886b05321544233846d0bda30c47658c089db702bc36681f3056607dc00d803300b6086402b8c41181214fc33c85ab038e03243ea87d90f6a1ef440d886b05321544233846d0bda30c462488c98e8a0f7210dc27703ee3b5c62088c9003200cc029805717fa302410d821f07c20ffc209840b1862312461981f502be1d042f681c702f21f9c3da882d0786119c2368469184630f476cc33b0551086e02b8c0900a62ff4019801b003214fc0fb86510ca619b4344868f0d26086c6218c45189216ac2f6855110ce21ac3da87bd101a206c45487d91db2308c0f986cd015e0b1c14c80c908ce071c25d8c329db30ab4188833f067a0ce46238c05183a1b2c34d806303e2193411c874108420f6c61848c984ee3b5c62081f7043a08841f0841107fe104c20586510cda30246188c491866057c2f681f50e821d4446487b5105a0f0c233846d08d2308c61e833b05553b5e0fb805b0d2a088276ac05301a13b464678804924719ec021820c92432d0449183e918263b44112821f185609fc132892118853b467688c0904ee087c10e86510d26006462482af07da0fcc6188ed3890230ca768c05704ee0872765c16307b92bf649189259d860892490cecb183a094c57e8b410d3a0c444908923124a006c019805300b6015c5fe8ebb188230243398ecf18460d5c7664ecf815e2d2c3da880d103608cc1498421076a119c1eb8c3096971f5443380c902e6154257ec25315fa102c2298c330a462d2a766c71b188d3b2e60e892306d22cdc1898ec9863a0c7c763cc05188e02dc762c6d705593b0e3478ec18e4e311275fc47d1d7b0f5c1ec801b0ca6089275dcbfd06d230140aa811d13391bae37586510ddd3ae60f98063064e08d23fdc6870d79045630087fb11ae226a089c11300420452741cc1318660fbc6044e7d9cfa3a0c73c87111d0139f67418e7c9d6f176c35a8e6a9a1b3adc68683f31af93ade1f883f51a513ad6030869d04693a0e74187230e1e3a22741ce830e2e3a1a759c0b70daa0ac2758c8d511ae217a59ac2b708da2cd2559c6b50d6e2aca757c8d910f3231443c4313983a30ac1898c228d8f1b1c32786c4982b094c1258c149d5b0d447544eab8b1a16043074ea98dae1c1a2d1c69d046d16762d186030b39223e2a186910ab52226471888c8fef223c46b87f68b5f16942d747c78f8e2222753c5e11d4b15942e44ea38aca17842e2470b8dae0ac2384c70b0cb21c22750c1bb092e11e274fc35d048d3a762608e9b876a10a274cc3b509220fe274bc61d0ef53a5638c87131c791c566238c450e2a30aa749c6650ca2015c1124e9183e60cb423582949d1f058c1ed4e8d83de0822745c05101a5) (q (ReplayFast.packedGroup 6 0x1efc3f487db02f2003c77947c98f921fca1ddc3bb1df923363cd85148f871d440bc87c311990eee7788c09081230cc18a8c49042e07dc347822104460ba41ff8c23077630c40f9846d0e82057c1e18ef51062233c40f4efd843630ac6228efd04361a2435f86a10e293bc60fb84111de2088a78cc35b18793c3635386be9de704c40614ebd8ab6310275dc0770c1d2d2e3cd870496171a843604b07838612a2204c40b043630ac20486890d1e3af220cc1f700a60bf410e4409862a31247888c410cfa14fc0fb821f04460b9417e82ff0066015c61183bb17fa311460481f3015e1b342d585ed052e154440d88df10cd0c560fb8693062a1024619841905ca087a581c071048529ee188821b185607dc18f831d188e301405b870a94bf08fc12080210cb20ac2204c31512420b9c34982e903ee10245fe8c45042e016c10c8057188230242d581c714f5248634981f712410c5634981f7062a2486209821e8813104c111431594be308c34981f705fe30cc18a846708da30c420488c90036088a18ac41306290eee611821b18560c4c18b83bb00e2301218ac30117fa0bfc6198c2303e61a4c10b821b185607dc111801700ae30241dd8ebf062a146428d8b0b160630f4280845c8777308c10d8c2b03ee0c44189831904861aac623431586022ff417f8c3300ae30240e38033015e07cc10b821b18563bd475f881b07121ed43ea80c2842f07dc1f08b07042e119c1dd89211de2088c00d83151892297c46482e905fe30c4611846d18650c561f083bb03ee3bc411180571812014c5fe8033003624841598f11188214fc583821708ce086c33e83ed07e630c461983d705ca0bfc18a8c23188a3aec05785ab052e3b945a54ef18d1e3bc275ecec1188524861dd83e103ee087c3478ef287773c64583821708ce0f840fb83bb0d26089400d80571192302461883e5186624846118473187a3a4e29584b4924307dc583821708ce0f8434982250036232461880571812014c5fe805b0032086c61582af0daa31141698920877709fc6218f19160e085c0fb8c49077630c475e8c331e360fcc6118e9318110eee13f8c430ce2099460e869d1e320924583821707c2086c0fb83bb076a0fb46048057044a1a3c34a8c45188214fc7498c2306261b34119864d101e23844554e9387c23a4c02b8b07042e119c0fb82af016a3c3457e4ebd9e322c1c10b846707c23af41f08f19160e085c233844d09653af60fb8ebc9e332c1c10b821b185607dc77f8c231e3230c413f8c431e3630cc78ec2ff1d813c6e23383e108d630f421783d907ae1d140b18c4907e6302278cceff18460acc5838217076a11b461982fd05fe2ff462280af0d9a3c5e61182490436099413f8c1d0626310c34e82331dde0a5a789c8df10192c1e0f88c1d04ca07cc61183e103ee2c1c34782e9043d2c1e52f8ef3160e312210bc3e1043630ac0fb82171e260acc10f821d0d1e014c62282d317f93c4e1f0821703ee3c4c347821f04460bfc02b8c3318120fcc1f28c491e2b3be46184f1387c2085c7888c410a7e07dc6228a5f189219dc75d8ef3160e308c77882230066014c02b8bfd181202bc2d58b4b1dca0a62778cc4504363bc46154f1183ee016c34a82229e0719dc2d586e29de731141f0821b185607dc10f8ef18d123bf275dca5f189231141f0821b185607dc36486cb0d9a311c6118b071dae0874620801900a60ab45fe83570b563aea583cc4507c2086c61581f705ca0b9c6198bfd07ce0fcc6188c0900ae058c11186530d121a5474783dd18863104218842f053a16ac60e8b071879297e10d869314bd2c1e129831b160d297e6228c2b0e4e1c5462182f18d421afa10bc21b185609fc621821705e20f161748ec0876f08d40318c0485e3085c1e2827f1886099460e869d1e06297c618824918463bdc77a83b7103a1ee44078235001a0bc4622866f0f890bc61328c1d04fe310c34e82491e06085c6118ef5103a1ee44078235001a207c3de88ad14be30c477b83b70422084c17f8c3307ce31241788ecf911e3102178c6730c9a1b243724217878a09fc6218265183a1a747818a5f186209241f0821b185607dc779801b0066014c02d821700ae2ff46208c090a7e19cc7888c231de20bc476783b7103e16ac3de8c45115a193436486ec9e232484787c6d50dd924866208bfd188a16ac4904ef384fe310c1f0821b185607dc4924ec38f7a204257ec1f7044a1a54620868f188a086c6158bfd0b562bf23e2cf090d9a209432687c511650f161f0821b185607dc15983c51de6308a1e2c2b304fe310c1328c1d0d3a3c0c52f8c3104920f8410d8c2b03ee3c347618c47078a0894328866d0d1e1a5434982af188a310462482d10d9614fc3a08c330c9a11fc4558c3d0f72108c4078232878b0f8478682b304fe310c1328c1d0d3a3c0c52f8c310492086c61581f700a6085c02b8bfd18120b4c16783ed02be31146198c490daa0abc23f8c3d08461d54119873f10263b1c1e24ec387c23c341598265183a3c0c52f8c31049207dc36b82ad06ae0d546028c3d00c6108c118880f0f721edc76182250066014c02d805717fa310460480ad0a7e057c00a4ec384fe310c10d8ec318553c36159821b185607dc00c80b5044a2ff434782d318893c0e10d8f0304ca0c4a781c311043630ac0fb826504fe) (ReplayFast.packedGroup 6 0x3b6c1e142fd82aa308c0f98ef50f8a11b40578c3305fa2ff2338c1f3101a206c11a8009052d10260988bfc877723843eb4215802a00f46044213877608546188213004e00640aa821b0626307461181f3062a09240fb827f07fe310c112869d0ca608cc21083da877708546188213015600640aa821b0626308c0f9841903ee203c3dc881d052e1b34622868f07fe089210ac213015600640aa821b0626308c0f9841903ee085440787b9103a0a4c14b846d0d9a30cc622868f07750856338821502aa086c1898afc8427307418a840902aa086c18980ab042630c43e2881d0f72203c10a8afd983a308c0f98315049230ac1198eb90846301461e827f06be29ee7668c429253239c46847c582aa308c0f984191dea0a5c23686cd18660bfc622466f903e3b0c75c42138ce219bc6198315041e084c10a80ab0056009c00c815504360c4c60e8c2303e6106412481f70cee08cc11a8eb90842003460283d707b6119c244873f0e8a0a4c1af8c49103e311c3de86cf115a193433e8ebc8cef0c541078155184607cc0fb880f0f72207457e4671983a102418a466f862a02ac013815504360c4c61181f308320bfc62286cd052e20743dc880f0cde108478b466f85fe311418a820f02aa086c1898c1d1846106412481f707ae0f6c233873f0e8a312433b840903e608d400687c4842b02ac013815504360c4c60e8c2303e6106418a821703ee0854107892904fe310c34e8a7b0ce230cc17f8c450d9a19bc14b8f17103e10843de83db115a1cfc326467194f60c5410a820f004e055410d8313184607cc0fb867115fb3bd4233846b1e0e0f5a338c48f14f6307418a827f18861a740aa821b0626085c10a820f1252009c61181f3049230ac0fb881d103e1ee43de880f115a08cc21083d707b6196c330873f0e8a122462486710c9a1b3c7828c4694f70c5410a8999841e055410d83131846085c61888f7186611b42458b5e91ef0c5413f8c4304363c7461547bf8d9e311a20bc6610e09085660e8315042a102634e827f188508560558155184607cc20c821b062608542338293103a1ee440782171666307418a82491d7230140598411181210245fe8155184607cc10b821b1856148c75f4215843605541898215180a106410d8c2b024e05644cc44078f66005210ac1551846106410b8b33043630ac0598bfd042a30cc59a8c31080e30240e38a5a842b0c5420c82171666085420b8c090382296a20ec419042e2ccc0aa8c23043630ac20583ff18662cd461843c5869e01c41568659048d0b963508b4a82ab106418a8249043630ac0fb826504fe307462181f10d3a0f142338a7b083a1b5c47b82e505ce30cc5fe815505620d541ab8c3d180a146c031811d046a0a7e40688df104e0e420aac8f705ce107436b8155062a099460e829f016e1efa47bc41d0dae05541e28467062a09fc621841903ee0abc00c80b515f9107620e831482ab102c61983c507fe30c42348c3d082230240af8315041e119c13f8c4304ca307434e81f10832092410d8c2b03ee0aac157885106a602ac05a880f180a05545fe87b900c6047447b803d13671edc00a470b8e8a31221e2c315078a107613f8c4304363b3461543c5878a30c41ff831504fe310c1328c1d043630ac36b870b083a26cc3938c4514bb1a3c37349b3980a085c10d8c2b05ce0a745fe8155023a26ca20ec41d05ce1efa385c6d707fe0c541328c1d042e086c61581f7016e0d5c156870b05ce120c5fe8c3d063624960ad813113491efe5fe8217043630ac6028155023a0c744d2441d8832085c10d8c2b03ee3b2459943c58f7e2cf418a8265183a0f142118c3d04fe310c10d8c2b03ee107452e805312492cf618a8265183a07c410b841308223124604874102be0f0a52ecbfd1886106410b8afd167a015c23f8c091866071c52e441d9dfe0c521e2c7bf062a09fc6218265183a07c410b821b185607dc1df8eeb0e8230246248057083a1a4c1e282248f7f0c541248265183a09fc621869d105e1ee44078851043630ac0fb87bf063a0c7c6028c47016e1b5c7714ef182ea12840d3851908bd1efe18a824904ca307413f8c430d3a20bc3dc880f10a2106410b821b18561efc6248413078a2cca3dfc31504ca307441787b9101e07c4124827f18861a7411a8063180a02dc006885110661efc457821b185607dc33887410c9a1b24771c3c5055921460f88311046608d42118063187a0d4c6024419862a092410b821b185607dc15984190ca21a2434786931886311462482d305760b445fe8c23186602d415682af0622119c785847f186230f40fa874104ca307434e84231dc5106615984191866086c61582b718460b3c5fe80b500a6036220cc2b3043630ac0fb8419188a0b4c4284419856607dc20c885197fa014c1dd47f3824e30123edc5ed0f873b7c62045518a7e19f42f6855088330acc10d8c2b05723c3c611441783ee015c20b82248777102c1124315843630ac0fb831505660eec110821f00a62ff41678409881630ca1ddc315043630ac3478c4505a60b445fe8c330816106218ac3151892102461983bb003600cc029805b00ae2ff46208c090bda19f40e38217043630ac0fb87db0952129c28d8467187a1fcc3e1815f18620ffc21783d68fe707dc39f874118620ffc21783da8fb717b442788510f7a))) (q (q (ReplayFast.packedGroup 6 0x20fc47188a08c8f0554609867f03de0024057823517fa191c34e8751188617b43418c410faf01543ed47b982aa304c61582c903de31143668715052e1cac0588c4b180a14c43dc47bd8f7a1b5c36a87148f7b055460981ef185630cc1648043040a201446787d90f7a2ff40e3876b180a02dc15782b1061e0d5c623871b18861a0c37247bd82aa304c0f78c2b0592010c1028807117a232c40188e1105219fc05a82af05620bbc38a835506ae30f4602851b00c60e4411a81170c8e1d442f680d300aa31023b5c0ad023a030a222c155182607bc61582c91812010c1028805119e213c624881b183a119c39387c5188a308c36a84830f7a30f434686830a36310414584a10bda071c5fe82ef15fd0a36429881b101a07f40aa8c1303de1084146842f04621a64322869f187a00240318c47180a111414b8c230dae0d5c05b82b108ce1204619851b09d21e2c382444583fa055460982b305960b2415a8bfd1866308c05a848106ae0aa2204cc1d185607f40aa8c13088a0f5c1ed86530cc21d14624876b02aa304c33f8467103607bc3e28c230906120461e8c330a360fc41038803100a23844678829109e0e443938c450dce0bbc20447c59036203414a82930c8a002411a47bd88ce120c61e851b0942071c37382ef17f91c9e2338155182607bc7848c230906120461e8c330a36128a222c81b185607f400d81631812111439383d90ca61cfc3a28c4902aa304c02181ef07ea19fc1058807117a232c3ed87508f730d7c46647b582aa304c15982b5055e308a393c15518261c9c3b5c2c9056a3b4a393c46702aa304c604804303de0a546118483090230f46198e830a36081440288cf109e070c250444582aa304c0b18c090086206c4068c1d185607bc31f8645046a00240318c05088a119c33b8c230906120461e8c331d060b2428d820b100a233c42784a28cef07bc15a8292888b1b2401381fd07b2194c222858d8dca3112222c6c90d9a11142c0c2b11845111636686cb18460d5c623428d82aa304c0f78421086230741258232842b02bc0aa8c13007e30f40f78801042a0a5c149863f0d9a119c23584731d1a08346228c33186209241f082f903fa30ac12c824b188630743538431048a008c1eb421590020554609803f187a07bc40f87bd1062085460e828d041a0814320866d0cf619fc33a86810492092c6228c491886310461582f90d8e1afc61985810b1a196c32f86a308d6183c17f8c3108460efa17fc403086605941ed428d842a307440e87b9101e22d4400828d02aa304c01f80b9187a0f8417f8c4506120c34366867b1d1a09241278c430a6a102c62483eb07ea3c0c6188c0918821066343845d08ca10cc21a81b31d56183c35286c2881730740aa8c13100200fc33d8e8d049e310c12483e10d0a1174232819d081611143b5875888171a1477c42ff87c2055460981ef05fe3124345840b1d1a18f411984231e29102e34583e102aa304c124824f18860c5635f865b0eb10bfe0aa8c130cfe0fc47468c3304960be4615421590020554609803f042a310c35382ff18620c542058e8d049210646208677188a0924360c6830d7d19de29f81551826200401f8e8d049222d443386cd0b563c0c2a68c490ad61a1436044198d0e0f8435381f902aa304c20c8c4907ea302421882451d1e01d43a3841d9d561b0220cc68707c23be2205c3e1080b0554609866d0cfe3bea18ac6a702aa304c0f7831485ff085462186a710020554609803f03de0bfc18ac20d040a19b4180c2490d7d0bfe10a8c430d4e055460983eb18920bf6139821b8d0a1afa10ac1f910021f540578155182600fc0f786751d1a083412482591856084417c8535188a1c3c62386ab068a0ebc12081170862031c61885ab042a310210bc077048908560aa8c1307d20fac6048c4904270164447421187c207e40aa8c1318663a0c1f183f11862312421887451d1d055618a826502a9004614b80110c99055610d8c2b042a30cc291821518660c54124841902aa308c60e821b062609fc621869d042619c43da882718560e4438d8727188e311410b830117fa102c08e8211180a0d7c61e4217862a09fc621821b18561c6c6238727188a1b4c52e4215862a106410d827f18860bf41ff8217185623dc10a8b3f0a6e1f1210ac2fd042a10bc2024215843630ac2908c3c8427055461186c90d9a311434786e702aa308c3678c470d9a311432582fd183a0c5413f8c430d3a086c18981f304920bfc1808c3317fa02bc2058211187a0d7c60280631d72203c33b87b902ba058c3db821484230c5410882fd07fe307413f8c430d3a084c0aa821b0626308c0f98249042e30ac0fb846b0a363bd477b8ebf103a108460487b902c63a3c4078667046a0174018440b97fa0bf41ff815504360c4c10b892518550bf660e8c31062a09240aa8c2303e6086c189827f18861a7417e881d0f72203c1198423187a3ae46028c2b083a102c4cc83148f8b1cbc625441d85fa207c3de883102aa086c1898419042e1f14599841d08ce2cf23e2cc1d062a09240aa8c2303e6086c189827f18861a7417e881d0f72203c1198423187a3ae46028c2b08170d7c76642fd983a0c5413f8c430d3a055410d831318461064124821705fa1f14233846d08e630cc61e840b1d251f160f9829505261924004800f046a) (ReplayFast.packedGroup 6 0x9ac2248c43183a0f7c00d802f02ba05e42f68c41001a0a9e328855a801b17b46208155182619fc2ad864f0d1a31143ba874b001a312a032c40318920f842008c0907fa30cc00886530cb61984333873f00ca0924142826b188630743ba8c4b0b1a055460981ef0cfe010c1068807117a232c3a885ed188200341538bfc85ff0b84157400d82aa304c0f78043041a2014467870f188e1a7442787d91002237c454880d038e129c25482ff001a002432686db01910bfe34e8155182607bc2d1823509820c445a58c3c80cb00441f0840118120ff4619840318920f2c0aa8c1303de19fc021820d100a233c40388bd1196037c6218775189614ec23181a70e7e199c32987eb0fb21d442f68c4100ca31141538bfd038e05d400780c3022e0ec41d7830d067e1c3c62342a780aa156a0dfc569006101962008c09080631240aa8c1303de19fc1f08043041a201c45e88cb0e7e194c3a885ed188201943eb8bfc80cb100460484031892055460981ef0cfe0f84021820d100e22f4465873f00220ff461987eb0ca619841e58805119e037c6218775189614ec23181a70ea217b462086670cb6213c3ec880111be206c40683b303fa071c2538175001e06fc06181170dd2156c1d782e3002e0c44611824508e211ac60e824f00c9037e32d86530d7d00460fe8155182607bc61580110492092c12c8c1d188610c435382450042008c03a80df07ae0f7c1f084010806194c3308747181231243da80430cfe083440486c3114a15ac755886d051b3104079c53f0bda153a06fcc2b02aa304c008824b183a092421881fd04b2310c353824500e2301403a8077004a008c120831103de119c06f83db07c210041fe8403181230cc62480430cfe03cc1648c23041a0a9c40088050cd6237c46786831036213c3938c4481e707bc15a80b10526207c46788050419037e3298747079e183c23086230d85004661581fd02aa304c0f7828d0862037c233831306221b4461182b501e60bfc3ed8245186609cc1fe84051886144c39f83d50e8a31243d9880111be206c4548677002202c4623835d18091ece0aa8c1303de081c10483f50066061c604451382aa304c15a831103fa07bc74785131812311c021835d0412301440080b111be206c14942ff82aa304c32d86ab0d4e311c62186750a2503ce2338017004601dc03a807105fe30143a38745079e183c0798c488da330ac14680df06260d4462387150e36310c34182731e190c4e21881fd06260bfc3d9451383fa055460981ef056a0c643678295103e233c402820704120f840218e8f18110bfe233843103fa055460980170042008c03883db180a0f841fe8c3305fe2004401880511be2384467881b1052213c2898c23062e146e05886768a27055460982c9090630f4190851b0e4e0e446228117023a2ff417780d08627119c21881fd0cb60f543a38745079e091c624801700ee01d4038860f180a03cc61184810906084461e81d90642073456140f382aa304c33f81ef062e0ad40588293103e233c402820707ea30240d9817e81bf0a342188c2b03fa055460981ef06261b4406f85810f6a0ac461187bd0cb61cfc3a2824704823124011805d00e209cc33f83d7180a310c1f083fd08a602c41038c331002237c40d87df115219dc008846b188e30f42898707039616c407947bd83fa10c41ef80230f6708fc12382730d5629ea2c0c1fd0cb21984123823b80460f7a06fcc2b051a10c418981fd0f66037c011807104760f5c1ef8c0507fa194c61982ff1002237c40d858118461afc3de47b398560a3435586a714f51606058858081bf30ac1468431062607f40aa8c1303de09141398c430cea1ef461182b50fb630cc1fe83d907ae1cfc3a2815d02ca058c6248c0900860fd410288011006237c47087b3103622a44148011188e0d6c1ae8c3d03b2301405882970cee192c00a87ed07221cbc06f8c4b0a6e2b423f6c4c509822b3a008c6cf0d3600423edc15518260ad421881fd05fe200446f881b0b0202c46028e9f06b2311c61e87c38d9e3a423decc4318560a343dcc3511d991b46218831303fa05546098021004e02ac1eb83df08020ff432d8c091866091c02182c905fe200440288df119e206c3ec858118460d3c05a8c0517fa071c3b5458182aa304c16481ef052e19dc367846b1e32311a189c1fd06220c4c237c021004e091c32d83de86270c440fe8313048e008c03883df180a198418b858086270c4432c86ab0562311c18c8c22851b30ac0fe8c1d051a0c4418e8313063e0c6c6028c47187a02dc36b848305610a366158155182607bc14688df10020bfc61983fd08de1014104803300861024604440587fa1012237c1fd02aa304c15982cb056a0b345fe8c23188a02d43f6440982c6061a17fc155182607bc24782c908123124201874505fe311433d8209008e3104348875885ff07f43a282ff0806055460981ef0d16111410282091d061a0433a8e8f1882310c21a854300b23aac2ac44458d1605546098033008e1f0a204c1ef0cfe0fc4103428d983a30ac1d981fd02aa304c0f7880d10360a3420483e108020ff42018c091866312416484450f7a308c3e2847108d611bc61e80650f71191e3cd87b080cb055460981ef0086081440388bd11962fbc5f68647052e19143688233046a01943b284290c62)) (q (ReplayFast.packedGroup 6 0x308c36683990806312417b8c330e160554609867f001a119c0f7800300860a64604881f1036100446788df100a212c10384a30492146422e428d873200440aa8c13051a010c60484010fba30cc3858b428fbb100429a84bc851b0e642018c4902aa304c14683e107ea30243edc051030d0a360aa8c130732100c624867f001a119c0f7820d100a233c427828d184612042418c33187a1474251428d9002237c40d8727188a0554609800d08ce00440fe81ef0d9a3c2414c8311051a02c461e8c050a5e04fc1d647459dca2002201c1fd08061d141ed428d86560c941468c0500e230723ebc8a510d91ef60aa8c13057e0b547694751867a0ab2393c399001a119c0088155182607bc37582b305f20b8c17d8c330912308c5fe803f015e1c9c14c86cf188e1d4462183d5100a233c427870b0f670714253470b83fa055460983e107e21c2c1ed475180220a1434182f08e4f0554609803f002214bc619881f1046233c45288050fba0f546218285038a030c08b83af068e046c60246d19e262002362c6830dd2163632c86be88fb14bc135834107510f560aa8c130cea07bc106820904220f7a1ccc00d02aa304c013801b07320acc23e8c330902308c15f83d488fb0acc0aa8c1305aa0f5606c8bfc873305540b18c09001a0f541e6815d08ce11f46198e83073231140e1858d18921a2c3aa458d82aa304c02181ef0cfe08344028807119e22f442787eb1de10e660b1815508fa3a0c6048c33001a0f340ae801103fa16340d3845f08c214bc1358399073e30f460e8333166516360aa8c1303de248c40388bd0fd6010c0e1817488fb055460981631812010c00683cd0046119c00881fd03de1014240847d0a6a308c61e828d076e31147848513903e233c4028209049211721efc24f18390ede29a82f909790a9e0aa8c1303de083440088df10363c2414a8293188a1b3c05882f9188e30141a58b32851b0c441928c1d04d608fa006c011001a0a346198535096d0a360aa8c1303de00340fe83b707b21d14624867f054e0f5c0b18c0900860fd41068805119e213c1468519160d0a360088155182600340fe83b707b21d1462483d702c630241fa82a703de19fc021820d100e22f43f5815d07be117c0e381a717fa0a340bb43b7854e00340088155182607bc2178431187a30741db853509660bdc16f82f917fa308c62283250d9a02bc10a8ee5052d0ede2188c1d085e30f421082a7001a00440fe81551826144c62487451192058c6048e8300860edc3aa4513986610bc61e82a7001a00440aa8c1307e2144c53e8c3302aa304c1f8851d170e2cfc2358c2305c207145fe451382aa304c1f88431183a10d421982a7001a1464227844d0b1a293c289824f188516360e181c518122ff40b1855980a205fa289c155182607bc33f84a9109e233c402820d008e1b1c7558c40876f055460981ef0ca219b4342820d1886200434e824f11be20341db8233064a308a1efc2a7001a07f40aa8c1303de0f641eb874502ba058c6248c090cfe010c1fa820d100e22f43f5817505ff069c22f42a7801a00440fe815518260acc0328c23057a0a9a032c2b300ca0a9e6198535096501960aa8c1305aa0b5c0328bfc801b00440fe815518260ff4619800d05aa0af416b8bfd1846019662280b50daa0bfa006c1551826100c624867f0802302402183fd18660f8400881fd03de083440088df101a206c032800d054e0f7c210842f086230f460e831318460b8405a82ff05520ccc36b8471867a311c60284498d3e0f2e031823886270c942358295052619140048238854f055460981ef0cfe0f84021820d100e22f43f581fd02ba0f2414681c302f10a36017801b004e17b462082a71846070c14642a7854e0bfa146c5ed1882055460981ef0cfe010c1068805119e213c14686870d1a310c62284a709521c3c391846b0a32311c6258c3d06922332146c5ed188200bc00d855a801b01940aa8c1303de100c624867f07c210046048043041a2024452886d100e22f43f5880111be206c1fe8c3303fa2ff40e3800d07963074189824f18860a341ef801b005e05740b281790bda310415386870ab23aac351866a851b05546098403189219fc2008c09008610cc21a86c70ad63aac14643cb802207f421883df004608fc1a283410672311c61e87c318450c4e5fe800d080230241fe8c33038e01940aa8c1303de100c624867f07c2010c1068805119e1f6440088df101a00440fe831307960edc34c869d0d3e310c623833f1d520ac405b85c50aca1b121dbc1fd02aa304c0f783b70562009c05b83df180a10840318236876f055460981ef06220cf41db43cb97fa206c4068c3302aa304c0f78c23015e030c08b83cb052e1f14322846b1d7230f460283cf8a5e0d1c1d743cb98460c441928c3d074f14bc1d7431397fa00342008c0907fa30cc0e3806502aa304c0f78403189219fc1f08043041a201c45e87eb100a233c42787d91002237c40d880d00221b2418980c3022e0f2c611829706220ca41928c47187a1b4c297830d074d0f2e254851907620a841d743138cc619440aa8c13008607f40f78009001e02bc0bc8c230bda1b5c6208c470ab61a7c00d823708420f7a006c40118120ff461981c700ca055460981ef0806312433f83e10086083440388bd0fd600440fe8249050a) (ReplayFast.packedGroup 6 0x12da055c443184605546098435042a200460288df06be02ac623446f8886308c0aa8c1305660ad4615852d09711126003864c888700346188155182607ec19d83551856311c34f8851101a237c400844305960b241668bfd1866311423f8418888700346188155182610d41f083e3186611fc295871505da12d221ac155182607bc10282070066011c33f8c41111e3122219c0510061106636a80b505de0aba202c68b0dd90f560aa821318250f4e05a8ed881b70d243df80da87a307f423740db82aa304c0f78311068e0a5c0588c0481af035c00c80da8533146414c43b786220ce417a8c2284271a041098c40847707f43a3844304760912199c683064b1a9c13786be81571b3c0554313988e301417bc6cf065e02c414b428d86861a9c1378b02842b018c19381ef042a08d431e8645040e1d14064421583de203440788df11c2200440e82070c7e0322065c1dd13d503260588327052d02ae194869f0ce1004603b8242801b004400680ab078e10cc217843107a230f460e80c9089e074c17b8333072a0e8c06583250662308c60282a3021a005c0bf40cb8022032419983a3072a0bdc06580ab085e003421981d3089e14641468c330862307461e83d1078e1084233821518460b841518bfd038a1294425817f11be005c429810d09ce07346024215987a055460981ef0626237c10a855917f90cce06580ab085e003421980110192074c29d8c4b089e14641468c330862307461e842108ce07f419983b718460f4c17a881d11c2215427384e9039a1e34602834b188d0f4e5038abb03b6296a1dbc1fd015610c460e842f187a0ccc0658433002203240e9853b189610d43cf83d3039a301419e82fb16761b5c1db43d395762b0419f83b78f1a311a17dc0b70ea10bde0658011019214641468c33015610c460e842f187a1084006846702aa304c0f78c091d06010c0e184a1109e212c46788df100a0c4c491820d1846311433682a785c63c3a065c01101920a34619800d03fa055460982b30f7a0b5c15e8bfd188a308c05a86d5055a0e7406b40c9851a30cc0558431183a10bc61e800d07a60f1c210801103fa055460981ef01923024741804305ee308c15380cb05661ef416b833317fa311405a86d5055a0cfc19e8c47180a1a7c37480630d0608e4621880d049e237c400820a81970bdc61181551d0630246198467182607bc0658801100a237c467880d109e0bec1998b33067e11c217dc2e117fa071c25342a782aa304c33f8675054d032e0aa8c131812010c74181ef01950bde0aa8c131812010c7418c3303de0af418988df1002032e10683d50cfe0a9a064c28d186602ac2188c1d085e30f4210801102aa304c0f780c901960acc17182fb18462ff4192831311be0852065c0c9051a30cc0aa8c13019631041db8c23057a0044006828d0192032c62083b7184607f40558431183a10bc61e833318660f1c210846702aa304c0f7831311be200417b83d518860a1420c42f782aa304c0f78003007e0a4c5fe881d11c2215417b43b78d1a3c3a065c0c9051a30cc0558431183a10bc61e800d07a60f1c2108155182607bc34080470196308c15e83b71002237c189c80d10360c4a1dbcc3302aa304c0f7820d07aa0fc46218c490d061d6217ac15518260af40f787c30526311c058834b1809032e0fe80ab086230742178c3d066603241468c33001a1084233801102aa304c0f786d501961ef45fe8051016a0bdc06a82ad10ae04fc19f88cf180a311c4088448819730f41998b3902aa304c0238681186630f423381ef067e0cf46238c050d3e018c11c880d1022237c467880110ae082412483b10732054a064c28d186602ac2188c1d085e30f400683d1078e108400881fd02aa304c0f78c450cf60b5c1db8801100a237c467880d103622dc3ed831317fa308c0648333080a31042d58b37067e311c36586e2819331140aa8c1303de02ac210828d18660b5c1db880111be206c2188c1d085e30f440683131846003414e82a303fa00441e383d10fb62ff440288cf0fb2071406485ab1882150c02c855b0aaa00c434382f481930554609803f03de03240658009022e120411b8249075d120634e8c43050a0eba205c6450471101602c8186876f055460980ab001a0f441e383b7007e1f6c5fe43b7851a30cc0aa8c1305ae19ec055800d07a60f1c0f7820d07aa0fc4153cc43054e312217bc0510732035405982f6873304fc17bcc050a3a0a660e684e6851b02ac218842f001a10d421983c708ce004420284810a6a308c14683b7188a0a645fe82f709790a9e34287548533055460981ef187a30741928f09104a216445c881f119e201440d88df0d9a14d401f82a70412102c1278c4918860fd47818c091882150c02c8eab0d0e155a146c0ab001a004429a83c7056612f2055c00d02aa304c3938c4501560b5c1608ed281571c9c622815518260e642018c490cfe0034233801103de02ac5fe803f051a30cc1fe84810a6a308c36680af0a260a62146c155182602ac5fe803f0732100c624867f001a119c0f7870b041a2014467884f0f6502ae3938c4502aa304c1cc8403189219fc0068467002207bc14682f705c230cc611870b0d9a128c1068801100a237c467881b109e0a6425380ab0162301409f80d300a2070c60444a38e4e3114008828d05c2)))) (q (q (q (ReplayFast.packedGroup 6 0xd5c623869f0466203446f880100ca2ff420c8c450cf60b34019406582aa304c125800d186207bc165803f086a08241f083eb0cda1d746244013800e30ac0aa8c13183a092c0068c31000630f42118469186611cc6118467062207bc06e806306ca08c436b880d101e237c47088010f6e004c21a83b900ca2ff401f80ad0412190c00a406583f602d417582ae802707ec0aa8c1305961ed405a8bfc800f000c61e8311001a30c40aa8c1303de001c62483eb0cfe1d04009846708e611a46118c3303f60cf419c833f180a3074623806308461a7c11c880d101e237c4708801105e0f04002815f041a3024206806480270034618800718921d040aa8c130cfe0fac18881ef01b6308c0558c1d068a0d0c1088c47180a02c414d881f119e201441888ad07860014009820d0c9a0b0434d8c450666310a055c0db18460034618800718921d040aa8c1307d6000c61e831103de108c1df8833117a204c4108213180a0d2c62386cf0d3e02aa109c0b100c6102c14d40db801a30c40038c490e82055460983eb000630f418881ef067a0ce419f8c05183a311c21180630d3e0efc76d8238800f05546098213000e19b433d8c45054e084c0038003187a0c440068c3102aa304c6118473042a30141a18c1d01b6108c40f88cf0405036e0018c3d001a30c423981551826084c003867b188a0c4417a80db1865080e320863d03de2044418823304060efa10ac003042a05546098213000e19d4621867b188a03741998366842b084c003863d000630f4188800d1862055460981ef067e0d141a58c23183a3014239842300c602c411c8eef0535084e0018c3d062200346188155182607bc3648645042230742118213188e0cfc1a5821518463014622847300c602c43458239101e238440e829305661b9a109c6c90d9e1b2c6118c4505c61012108c339068a1efc6114007800630f40068c31000e1a641088423183a0d141358c470d36086c62142118d32000c61e8311001a30c40aa8c1303de0844623833f068a0d2c6118c1d180a11cc34e80630162310c14d8685103e233c40883010461084634c869f0d363074621826f0435001e0018c3d062200346188155182607bc1098c45042a311c00388b310b2205c412821118460cf419c8c05183a018c2118238842b000c61e8311001a30c40aa8c1303de0cfc1a2834b1846307460282110846018c40f8ec30471001e1098c45000630f4188800d1862055460981ef000e2384401881d105e0844611833d0672301460e8063084608e440888cf10ae1c44625821508ce11a4619853905be12e210ac00d1862000c61e8339183a108c19e8c050622055460981ef0532085415982d718660be47758c09083612f210ac00d1862000c61e8339183a108c0aa8c13042a0f8c1898c32842b07bc1de8005041908460f7847305823c22003c80f000e310c3428213188a000c61e8311001a30c40aa8c1303de0a1435f865b0d4e307421182390002018c602833d18460b0410883031865001e0aa8c1303de0c4c6198215000e011c021864d1882302439f8691082a1d62189c40f06260e6632987568627103c3ae4303881e1d5217cc3e1097908560018c3d001a30c40aa8c1303de0f8c10882bd18460cf419c8c05183a018c211824f0b461b441054213888a000c61e8311001a30c40aa8c1303de036c619846907c6084415e82d518462ff419e8339180a307403184230472203440888df119e200442b82b304160e6414c8249076108460068c3102aa304c1f18003187a11a418881ef041a200446f880d10360a541db8c23183a0cf421183cb1809036e17c86ea815708e4004829a8007055460980db184602ac1608c45056a30ac0018341183a093c62182b30d061bba06dc00302aa304c19d834d1856092c60e40ab8006055460981ef0156233c40f80db1856092c60e835b06b20c4a055c00304920c440068c3102aa304c0f78805102222b4055821106820d1c1a48c1d180a311c03186cf0d3e08e42978421042a3124109845d188a0f84222820c842b07bc1f5874108920832109c155182607bc1094211815620c44028003049205546098c2b049630741ad82110e29084e22e83e1082a248c6044211801a30c40aa8c1303de084462483eb0e8208340028043007e0f0c6048bfd08da30cc295840d060612f2108c43702aa304c0f78445041a0f84108852b08b902ae4188003049200346188155182607bc320867f040631240558c0902be0f041e1842108da30cc295840f08b902ae0aa8c130cfe084c6244003801a30c40aa8c1303de000c60e8341069a0d6c1ac8c2b1846311c60282b505ee207c4678805086a0f841f58c49006619b43ae4033801a30c40aa8c13086a0fac62481ef0412111438a4003862200346188155182607bc2218c23042a311433d86cd058202ac1f58c4900660ed41ea88cf103e0a5c001800904121b4411843d583de20144088209000208c2019c15518260b0433d81ef0f8a237c40082090066011c767421588de30cc2218c230622055460981ef042a119c1ea82b518560d1c1a48c05188e02c4367869f0cde0a6a1eac46f18660854233844318460c440068c3102aa304c0f780ab0f8a0fa41f588df1812312440083d5088a0822237c44318460034618815518260f8c15e80aa842b11bc05583e10a56) (ReplayFast.packedGroup 6 0x214a3efc8df0fbd1936457864c909722c4326484991561932318c8a30c61210645086308c032274300483f9136180241ec89f0c011eee44c86008ac721c42b140158f76005211bc1f1046d1e5631a87948fb71d9474b46ad8c461f6a054c1fd015108ee356823a8aa301142a842f783e60bda17dc1fb05f520ce0fc8b0280cb07ec032483183f63aca417c6ab1d5908960fb8224844707dc11145538a86154a10fc1f7043d08860fb8220843b07dc10e424583f20912123c1f9048d0aa60fd82a8848707e4121424183f2090211fc1f9047d15562a185548aaf150c2ab42b183f60ac2155c1fb05550abe0fd82ae855b07ec156415582aa304a1eec1fd07b90f6e0fe83da87af07f41eb43d983fa0f62416c1fd1d1d1d263b48748851b07e4146482585ba3b2a3f8c1a50fe1159e2b3860e830b008c0c24821876e00c240ec0fd0a0e075240dc50f05d5205e34287530cb61afa409c18f0859085e3b6821690231594307480d80f6201e2a3859a900b161c30742f585ea21f23ffc2f90af11fe62ad877c81eb03d407c80308feb1d943bd441b83ee106a3f9c2110a511fc628681d68fdf0e2c29447ed8c6a1d8c3c847eb91ae21da3eec8650ff11f6e0cc809d036d1f163bf88d111ce18d447287908f871e1431a84d90ece1e4214cc29910911f063c284d908910f062b285e307811efe3b2877e8f7b143c00645f18bd617c23dcc55f0af91ede39e88d511ae23023dac88111ce23443bf47b38a9215e23acc015114a1f023abc623013a056c0ac80b301b20154028859b0ea3182c0db474582023a8a39fc77f0de61abe35788d88e4f229c4494715989e305c1278c208e17239c44046e38c6a1d8c371433383f60cca377c4e10c851b8e37a873b0f2a0c4c45f46cd8bee17d421646cb8bd618540b9874f0be51abe39d8691918a230a33bc50b041119c66148da5049a35aa324c4e104520dcc6d24643845210b2320c55b0ef518fe282800c8b471704089455b9112234a049c093011e00c22acc74f0ef514e647188488a37012406a451391ce20f2281c77b09d324a441e44e78626234225ac8e7112e1802253c7690eda19aa252c86510c5128e47684a1918a221a240c7651d350586213842d02c20f0a23fc4ff0f5e11c63cf846f8c1a074a224c3b51d41111671a84438e4237f221ac50b03a5107630c86b50efd106e344821e883313c40e9441587e235da207c4290817235c420421184222392202c4ff0f3d0f5601380d88797142c3d143c181fe1712054c16307ad029e053801701510efe1da8e18877b13dc17543b781ea0742199c6d505590c4e47388e48607074c243819f034a0f6a180c5650b410bf62bf82f9911a0bd6471887485db140c175c1a503a50a6647188e8852b223447187ee842f1a843ce4215914e1ffa109c8e30fe90846473885a841306640e94203808e0822032c0b506a23b12019c0870027203446f87ca80231abc356860e801f1b5c382400d8ede1e7a005c1f90d5e085a003c1f908ba10f430786af0021000e0068c3102aa304c0f780071856004c00182b3056a0b341658c23188a2ff436a80b5000a302402183e902be002c007820b1002237c41683c30e821014624400f800e30ac0aa8c1300060b3462282b518460acc36a866d0dd9002e0038c2b02aa304c00182cd188a0ad461182b30daa0964019400580a20362001c013000e30ac188800d1862055460981ef000a000c0058c1d00ca310c12c84351002237c40d882d04220f0c00786770405084600180071856055460980651886096421a880111be206c0058c1d00260c440f78649052a1ee4611420398460d3c3f940ab914e1fc2032c00d1862080c624874102aa304c33f80030016307413986a703f2001400980071856084413986a7001a30c40aa8c1303de108421d843d077e01944198c41117a011c05542038006002c1018c1c8423091403887f281b702d40684003801a30c40aa8c1307d631241f080030d161d72001c003183a0034618815518260fac62480db04071a9c17e40db800e3ba2001c00d1862055460983eb1892001c6158003187a0c440f784230496036c62186750d3a08cc40688df100208242228ec081b70034618815518260fac62483e1042100160038c2b000630f429080048017001c61581551826092c0068c31000630f42118013062207bc21a880111be2034416823100160ef2055c8070419001600980071856000c61e8311001a30c40aa8c1303de001460280db183a0d741a78c4718461b3c14a881d11c220a41c8824904b202aa06dc42304960e4441588cf04060f52002c0071856000c61e8311001a30c40aa8c1303de001460e84230496018c1c88f01046100160038c2b001a30c40aa8c1303de036c4678805000a0f841f58c49042631043408047041209641088c4284271a443ae42118d0a1d7206dc013000e30ac18881551826207c415851b0722308c124825906a202ae62187150d4e1b02002c013000e30ac0068c3102aa304c0f78805106210d412c8c430d4e001421a824904350016624867f0e82083400283c280cb1a1c20e4013800e30ac0018c3d001a30c42398c2300260d44623846918661c5438d86d505da00ce62186830dd1004e0018c3d001a30c42398c2303f6119c0038c2b0622055460981ef183a108c1258013180a)) (q (ReplayFast.packedGroup 6 0x2874504878d09c20ad40ea8d4b14220d5c68b4c1d9a5e127c4fd8a0909e20e7c29e4abb8c2a1e943d78a1f116d28b660987db0ada1164229844d145a1e943d78a1f146a18540b98aba945b1f6c22c8a3508b21f6c6098a2d0c3e18ec2f38ac183ba259a516cc130ada05cc30a84590fb6296c2268ac1143e17cc45b86b50f4e28b2560cc130ada05cc30a84590fb6296c279879f0ebe2b02609c45913da1f6e3ed8aa9089a1f6c60987651509304e2b6874f02e21874560c33308a617cc45b83990e461cbc6a38d23073e1baa491c7650ec62a1a3edc56d0fb62b0449185310f5e2fac226816d06662ed40ea8c13182b079c4ef4c1381fe03f45f28b790e12304a491cac10fb615b40b6833308b2113460a81e712452f9e5f386f716f52fc637a86f316e9248e2028bf1176a248c4ef84f11a6e075427080fd16f1237e46f877e982b2b043ed87a717e310145f54831861e20c41824ac18fb6076c57c47db8ada05b430e8453089a1d3c365888911a62b045f881db15ba1df43ed81e70e5e26141998453074a0e646914ac18d962224469874f02da1e943d787db15812fc62268bf10ec61d942028bb697e315b430e816d03ce1d3c2f988b70666114c1cc840508de0e943978d22967b187c2f385a088df1e9c4f0440589fe11bc202456d983a3054199845908a629f450a861508a611346148b830eca063c2b687a71746308c229816f17e22cf4605c1e713752fc631d8605080a076c56b456d82de18542f58bf11a861dfc14481e711a2234c6058c21096a22242b64c2b8bce027c30f85a098531ad4611c1e718432e4c4dd87f98c3e179c31d45f38c2a1fe42f94c1d88a62e7a60ac33308a630545cf4c178216075260ac453089a2e0c3d7853108a611645d18a1514fa05bc0ed81e715ae26ec0ea80fd01fe2d8c3848b9d1827138437b8d32981327ec240c19309ae120259ec5cd0bca2e6459e8b9c8e4f17cc1fcc72707f1301676887d897fb1d943b18bb6970f2e1c6028bfd1ba60b546444c05856a0b2c1648c8a97fb0af415f8c96970f2e1c6b48c75058635725c3cb8718e60b3c6af4bef856a0b341648de497db0af41608dfc970f0ae415b8c76830b005c0c24b4b9696139426d8ad896972b1426e8b6495cb2b9426c84e3158d2cfe35a86e295cb137c26a84e115c92cf62af87fe967716943ff87231135297e3ca859189ce1dfa2c1c5910b06183a352c6a50d46183a17ec5db05f9156e2ad85f2882b297c59d84151c452cee1f383eb1b05297e6d08a5f1c952cde5da8af909c62faa59ace17024e3412599c615160f1d3c45b4b038c2a1d3c3b288b695ff15242f84afd83c22762567c74f13752b0630a8b83176e1d3c3b188b6957722dc3a78a14943f1d8c3b28a1e94f70064156433388b2114c0c142ef85de0cca52fc3e31c4d29762778839853a1222393c7271071296e3a78a34940f139c3e14923946a2ed45f58bc5031e103e3b287c309b20ed420788ea8313248c2cc41838312006c0c149b38dea1e524ccc0b700610f1605b83c492531e1426d8790924b02d41564923809e3b7a47bc6030b85239e358873a83b318340ec48a989b622a2405c05304491bfe106885110151bf637f86fd0cd51df63b2877c91cb05cc3ff47b58d6a18643b185a50abe1ed2471c1731a6123862f7855b0eed237e41e88da91af15942e148d58d6e1e02467c3571d512336302860d036d232e02a85549193155434b48c78abe21f2083c103020e00c2462c6bb0f7d230e34a8ede917b166c2a385f091731284476879485fb152417e85f0916f19042f948b580aa155a459c635031e1d9c41e88ef0f1d22c62da84a30f1d22be05980d4915b1dbc28787a2914f1d8c45348ab8a161e7a3fec4a10ff922a637a8792914f1bcc3c748a580a20342451c5eb0b4216742ae85470f7622242f743c98cb61d4a17cc2f90bdd06860d083c8900f201c2f748a18abe16da44fc04f0aa9227602a80d88f6b1bcc3da85b4913715242f885ad10ae22422ddc5bb09461e4a3ffc5490ffe17c23e3c7c7118d0bd62bc82f50b5922660cf8030912f1ec431d456d8ada17c21e4c3c902cd1d762ad85ee87330e643ae48938cea3a32447c19f02cd212e3ac884a911b1e143c848878d0e155a440c70f0b6921fe02d8695044921f62d285b490ef1bd4270879490eb1bcc2da4871802a1f62036c06d0c1d21be2d685b50e1621ea371c7a70dc51bbe3b386ee8197078406542038d02080a436c1fb14bd0f160fd83c487a70b841e940c983e20322434c2511829219612a8eb4846307c411843c383ea0f0a11ac1f1046908e60f88238846707c4119429783e60a5a149c1f305250a6e0f9829a8a9b14fc2a6454f8a7e153a103c1ef040d08360f7820c8b6f18cc2db45f38bd617ca2f7c5eb0bdd1e4631a8790839f18dc0e747938c6a1e4a3c7c6350f1d1e5e31a87968b7b18cc2de45bb8c6616ea2dac6330b6916e631985b8841707bc105420583de081241dc865107518c64538630907b229c41e4015919e00523f4c8cf0fd11f3e46787ce90932384424486391c226ca42cc8e110d12136470884c900723844014857918a21fa40cc8c5103120fe46b883e90ab235c46a484191c62102429c8e310f920de4718836908f239c423485190b221ba3f2c8a50fc91f4645287d0880f237c203484f91be) (ReplayFast.packedGroup 6 0x140e30a850282cf0f340b34ca19c1e39e415d8dee987f32842f68c6482cf065c0b34b07987e395412d8d888ea337dc6ff85ed1a31180e30187508ad315a403c4a55813a33dc79b48078b42166c3438ede8f03019c02480a48ef7188c0db80a108b9156630a855888f323a429c84788ef317ac420474d8d6a295239fc5b90f8e1cea326c7630e7d0be617c857887871d343a583c31d8e1932046c6150e9e2c1c3bd816911a606dc444860b100d022e0458001011917d63bc85f50f013d463b18f4f8de63d363ca84a30b711d7630a875c8d5f1d3c30a838b0d6e1abc46a475d8d6a1524281c75d0f0112063b2850309013d2e48c891b00613d260cd8091036d190630c85490e9e19027a3c50703a53d0e2ed8f429e8b1d8c3c286f311613d0e2a4861d083a1ad446988d9111221e42f881a90afd3d0624983850a513cfe3b7876907b53cf630e8171160d2fb626384c1150d040608087010b910bf630982fc8fff184c3ff48778ece21da0cfc19f03a1081e33a820696970ad45f64ae596961e2c5724a5d895a29722b1c61d0f7d15062a08562819707940654f398f523ce260dc6d718353a4e0268e92840707bc10143d383f60f4a79dc19908313ce63c284c70fd9190632085ee90df16944374927924e1b844a54cf78cba195435f4c1f81c633da395cc1f1e721cac3d78d598b32252c6ac89569cc724040ed89128b33150c2a2865d0caa187c2f385990b36027c35f4d5992ba150c331865d0caa1af44a285db0a921ad472d85e512a21c0c3798e628e57150c32e86550ff21af44ab894b128a1ad42a48e611cca1cac3708e050746249a60fc8fd03ba244a38acc1f0e2a095412d8d589e73195433186e49e5b1c142e54d5784f20882499c6f70de624ca60fcc4f1b9609346cb4869981a3cb44348d5704ae307a79bc5430a8a3cd6311859e9e6707fc74f82d71be13cc63ee81c889eb13d429e4f2f818231da4acc76f12b13cb66068c2d1ade09346d44f2b84f63c7a4acc19d0c1d25364a689470a92256223bc55f0c3615240b785f10ffe222c385852a88eb11dc317847490a302dc36b8850940f187450387be885718743b2818f0f7e2344289842a81a300840684f2980aa1a3476f42ef816a0bba793c1fd03f6122a432c1f110c93c9603580a29e47007406c4f21816a0aa278fc6891e3b014c1104f1b886e3c6635382409e2f1d041e14f158d120a0402682209dff09d477f4f0f810e3c2e3e888088dd319643744f0983b6246a783c59501493c1635382449e0701ac0338360939b261c26289cc9e0307744e84eff8d4e01ac1224b778de62dda77ec6ab04813bee038823e9df301ac1214ef780d608fa77ac6a704853bce08c805f01053bc63688ed89dd730140614ee98382030a771c1cd01d13b760308ed29db71aac121423780c208da76cc063066a3b4e34f82349d9f25944c081db12e917fe033810e884f1aac4194425884e17fc2124ecd816e0d3c1564ecb8082153476e80c49d9300fc7464ec58b163b9a428c35705591f4e42887d29d8313ec22647938df21e4a75fc7630f4e1e3a6b5c049027a35aa220c16508820f6a454c785115106960d284f703ad3af6379856d0ece22e275acc971ad20b646fe4d51809e1a1c2c7855685d31b5434782e90dd130f63b18c3c98370cfc1564c0f845236a252ac6b714a92c3e35a8b0e981b303c12c825304ba3032607cc0f04b6093c60d4c0f9aa2303a759ceb31bc635f415a8dfa9d673acc15b82c91ac53ace6b782bd1bad3ab636b8924993b32746be8ca9059637ea64ecead193a0b2463e4ead85aa0b3c6b74eab8d6e2c02750c1cd15653a7e7508e9f19160b0463b4e9f858e3a7a750ccab1afe0afc6f24df19be20b0c16a8d649be3324c15e8c7e840f093c1034ca39be20af46cc4c8d849e094c6b44c6998d232346f582c31961323616282db191931a67158ddf058e328a545c043008e00fc63449c99516030405d89c887f71d3c1fd4a8b92e602fc5454e9f85b2357a74dc053043920ee199846087f71b2c0b9889510760fea74bc33f05571b5c1554d5184aa3542749c27904393a4601381868be71adc2f94e8f8e9e17ca741c68f043d389e06081c89c331e2c50f488d8ec622326bbc0551ad702cc0694d4b816a034a6a1c65d0cc61c1a699c6a10d7a345e328870698972e643708b42989318942da4c478e021e82315c62b0b69310642a841c987b1dec273878e9867005c0694c318022091a614c6590d7903d651680f49847128430040f581ea075207bc0f701f600c2610c0b302210f6632983d8983b13c429e4c138c0e182c2cf4c098da208d255dc01b07b528b60cf81d2837b135c0c98481037a211410a81ce913713c40ea4899833e10621fcc74f0d9605cc24b83b507f122063e082990f8521d602480d28b7316942dc47db853a12123c6c1a3113115b62ed85a50abe21d2295c5db0b4a220444d444d81fa0752199c44d08b21f6c50e856d089a11643ed8c13066628d43a78173157614ac20286cb1116144c6048a228a571b2c4458847143a28e43e08a2286671f6c22c8a35145a304c3ed856d08b211343a7817315760ccc20289fa8667113422c87db0ada1d3c6098173157628b40b986150e9e113422c8a1f116e1b2c44a883b0666114c1cc8c1d091e14d429584ad07f6348c69a89fb1472))) (q (q (ReplayFast.packedGroup 6 0x20ec22f45b98ba216e22c0c61315fd120e09e8780887f188c7a443d1887e0d3424183d10b020ac2295c55f0a551ed62e887b49677175459d48e58c262392181c55b060511de2e884769f5709bc1d74f6186163d841824f9985a631da45dc8bb17c91fd63a787f49f232ed43a78b828afb01fc2be45f58e9e1b2c44488d30be9310e6218d8d049a370223dc47b11d122f630a85eb0eca1adc2db88df11a6157444488bc8dc70dd43714f69893e389a45cc6f3117221f2488c42108b91efe3c287c48b6f1adc3df456d832e05ec0db4539817216da267c5db0ada1bcc2d2855f110a22c4313883e88f714e423d44cb8996133a3e2c7630f89238602b821c82cf05ec0b34897872e3eaa2dbc15102b603742e685b6890318543a784808eef094476e4561874205622adc1fd03f6121202dc05b0ac2289c5e9877717962f343ae846d1222158402d8a270c421ddc5e586b50ab62e9c3b2819317a618542f58637118a234446f85130aba157c36d8bd116da179408088968eef016c2ad8ba717a61584513877708da2384488c457164523863fc87b10bce158402d8a270c4602742ad8ba70eca064c5e986150bd618dc35b87bf11be23442ae85130b36201c36d805900aa2db4466815302b60d2c1a387a28ab7016c5e98561144e2f342ad8bcb11c21d722adc19d17a6185404e862308a2112c0db8b2308da05a42ad45798af22436757841c8eef02742f386150bd6188431b81930eca1dda2bdc55f0b9e15ea470c44b08d9228e35a87838b4a3e623bbc8a30d621ddc47088d10a8e12d42ae859a8db7064c26f86428ac3016c0ed8a948a07027c231420f841e0e8418744298c3a1d9446f405b83ca077c02d8976811b115c52b405b83be078c4f6808d00b62aa430a85eb02fa05a43108aa10c6e112c5428765032608ac54d85e7013a201c2ae88df08ae1adc52b422b8bb63e4202dc1e303be27b45508911121a02341f085190c6e115c2258a57150a132c0c9805b15562aa41158a9b07871ec43fc422b8c2a17ac0c987650c6e1aec28188c511aa237c46888d30ac2144c189888908521fb457f87830785016e310844b150a1d9422b8a57122224343c5838b0d6e2aa42f5861511be1efc2ae88d111b223742898691094a10a42168529076608a4115848f0db62a6c2f3809d167a166c403881700b6107a36dc6b70a063da42af8f850e961b6a7b4c6191ed1231630c88c49f5b06340c98a1c9f570a741824fa98072082a7d3caa9153615245504b6586f20e3c4d6408f811e33dc0ab4839895e20e2267c4cf16c93e0e340820c8fb712bc3ed45ef8a9217bc463c5cf118d023604681df15412c962ea873a963f186435a855f0bd6237a587c399096e392a408c6b70d6a2c92357c49b151d190614286c6811b2c3c357839903ca077c0f18519096e2a3c53e89ed12ee1d3c24886210c82179c04e8e39011a1d7c3b28a85033a204458cc5d115491abe5878b190d5e077c320ca9b14fa1d3c32085030eca295c2288a848d5f1abc58cc1df03c627b2357c6af161f077c55446af8c4607940ef897714fa179c04e808d0ebe1d943b18a851556067422885051022295c3d186f1154a174435748bb8e9e2e72426c6b5161d1dc635b86b5163d17be7c185ee8787057c1e146fb8a9217ba36ec6b716311b6e36d86dd11761bea2f7c6150bdd150642685408acf1dc42b34fa59cb61a3634685529f4715942f188069e8308447a048e18c2a23827d0c86916011ece2ed87b29f3f1adc2fa4f9d8fd615e27cdc4cb1c553e662af82f49f2f1ad42b14f958c3e15942f0859a837f15140df4f93900e01542cd4f918d6a2bfc3ff88890bf6234c20e4301817e33320c4c5e10aca187c0c483009f1f0a142324f8d8bf221023b7c76f0f391de62d287789f17219403080329f13174443e4f878bc63a927c2c6b50bb61cea3fec5d101ce073c3fe85b89f0712844484f818bf221f27bfc15b0b8205427bec01104893dee3078f5b0ee61b9632786e49b13197433387731b111af632a865d0d793cb632e85450cc63cb27bcc5db0a92396a7bbc0e103793dd632b865f0d7d22de30a88b69ee70b8c3754f7180ce0432461c05b118523563b1878509ba1f122adc55b11a91636328858c9edf104402b82229edb16543634f6b816604327b4c5db0f6d16463b187ed0d6e1642593c6b5164d3d9e11f824100ea00427b2c6e1070e02fc64f4f6383ee07ec1824b2786f61b8a587c6b7164d221e35b8b0e8d831624443416382c610041ed46838d061b943604f618d1e088a18ac68506291b9632c86e49ebf019c05144f98f5e003627c800c962f1d943b18b169ebb0e04706468b8d163d6e32986610dc93d66378836485470a8c2444f578d26088a345c68b0ea5140e35d85490a053d5627987a09ea713744464f3789e61e7a763c26d1cf301ac05247558d261d5272ac28f08f538961bc84c30dee14a439d869110c137de3a7875c93231ad435b89908e731bdc2dc87c70e7116e637b85b89bdf005c00c810c8603187c2f0830087070e2c1c18b008f6f1edc3bf4ddd87160e1458046dd8dba1b6c4244ce38c3a1dfa5d4cd7116963762239c7650ec62ea2236cb8f0e9e2f4a235cced19b20af4671446988d237ac712846d1c5511a62358de508d23772235c47308d6387a6c4c5450c1d33de06680cf0061) (ReplayFast.packedGroup 6 0x3e344744fdd94123f8c7ee8b4c87ab01441ea81809fc72d3c5308fe308fe2d4c5ad8a091fd61fe42f3862716ae0ef476085d10de62d1c59c870909c214c47284fe394c23f8c504457b8af601ec29c4ff383d629823e0c5e51a0d0be630985490b9e157c17c4797867a3e6214cc7670f0a1f0414c87968ddf063c3774ff181663a2a7cec8850eea3e727f7c4371df93fb602c85549fd7079c4d04fe59df607527f0c7651d1d3aae0ee89de85fb3f8453087a51fd63f945808b4716b20bf43fc86b70eca3a3c5a189a108aa079c50442fd9fd62d1c3b28b591fc229847f28eab05fa11545a18e8f82e63a3a17ecb4f1fca3aac5ac8a6116022d4c504808102de0bf27f5c7ad169a113c50487ad169a0ef47edcfdb157d0a5614a81aa9fd33f6c50443bf89820efa7f3cfdd14113f961998fe09fc7076c55f4fe18f5a2d327efc6f90fe13f760f48a609fb7076c5304fd9864e018c75c80e90fca20525c4c0b1065e16cc5c4829a9db70d1476d4fd78c1e10f47be4fd5829a0ec27e9c1f30162017c20340f3808a03ca034c069035e028a78bc15f1e2d3f4614181b108c9355e0268d569f5f00d42d38fae93a7169c09789d29f9b1eb402d47f19f9a16022d7c0fd0fe114e62af85a50a7216ba2ddc6f90b75141e28382089f9f05bc2f84df189b637c27e6c88b0e16231a450c02101a5175e2eb88a0956f066455b4fcb8b821c227d7c6731f5d3f26285848897031a7c367832917013f1e7898ee51d7219140644fc59f8a355412a8c429f8b07fc12d8c429f831ea43b1879494bf134437c87a90ec6297a7dfc10706a628b26eec071069e08fa326c5d90c992b165628ad695b307f40fd848c958f0dec5b643879bba2d341c08387131d2b163a78af88997132c5638ad909862b12563c4c109922b1a5fcc12102362fe27d4c12d185901b60cd806c899713142654f61858e3572374c64f0dd12b3e56789de98af19fc7d44c01980204b462b4f518b0a02927a7c0dd0c5d357e6af8f419d2a38cc3878e349abf38dc71f87251c852d2e6af8bef1696374a6afcd691afe0aec6af4ef581fe0692778c27b083539560d88e549d3f00e411b86d11d193956025828302863d7a003cf670876001a3c7c5fb0f1d38861378ef488f30ed423c87c29be306ec24c8e549b030de459f4d758452216c28984249ae73d043e1421184221f0a693ce471b060b046f441d983b21e8a692c75910451efe26d87be8cdf19bc0644d138f360d7c3844d0f869e1a9c41945898b12154a683c6210c75320e2c186c698ef181c21d8c6098cb0674311856698c3002c12280750c1d2c4e2c78b1293573bc410543ef825616cc4d543eb83ca25da1f4c021003202921f2c3e507ce07040e18c830496325a1f2c3e518c2071468443e587ca071468c824b1a250f96632824b18c50f8e1f283e907d60fc41f18d2687cf07040e18c7687cb0f9c1f28d8107da35ca1f2c3e507e635d21f3cd071a120f9c68743eb87d234941f58d2e87d30fd41f783e91c4135de01080190145305e24a8b488d473a7c6f882db058a31ca21cc4390d4618141448c1705121b1a60bc595182e194c3b987990c75305e35186be982706d42cb80a682ef057c0bb4ba18cfe0fd4021820a973700ec7e08086972f02c417b8b8981da1f944114b858cea082a5c0c23500120a5a58dcd771ad6166a589c6870d852b5627d8c168947128c3c94ad389c63af255bc14503a1295608587f08c4f179431348bd833603e40e848078ba23d3a0bac15f02e90356015801f01a9102600c8f60822b1fe408a84ad08b2295422a8c13074614c404e85e702b6121c06784091635045622c8a5518260e8c7df80cf156e2c6c0b48b130ff2116452a844f08aa14c407a88bd0f4a02743118fa30bce1ebc0ac880701ba157408a8b829173174445c4115970a045456a8b8917422e6c26b818d8ba23d4208ac61517162b5c0c68ba30c6e135c08a48bd8f4a02743118ad317022e5c2f38637032622f2589cc1308b229547df8b1b02d20e8c0678b130ff12c6e04e8623087e06dc0cb8cf69627113c22c8a550a6203d43d2809d0bce1ebc0ac80dd16262be45e281bd17692c4e5fe8b32956f188c04e8455089e11642f3863b02b2201c3d287af0a620374301820902d22c4455b8fc516352ade55b8fc5037a2c4a7e2cb1716653cc6798889482cb0f5c0548165036d3f0e341830e9ec302dc7b04ab7962e2adc5998aac9827027431186570cbe007401684591dbe11546098187036d304e04e86bf18253f0678582029f7f02741d185e702b53ef678882230d12167a7ddc06b048d1f4e3e9854c970b1d8c3b28b849f730dd46d24fb7845236ea7dac04d1f671a241114f99816e0aa275ac05f006a046404347919d6a1e427abc3cb10a21222685c4131ead31e6031831d04692a2e5458d0b18c2011463c4d0b807a01046854eb59f323ad416482cb19553ad67cc8c9f05aa3ad27ccc2d705b20b3464b47918f223e6463a82db1d693e661688f988f2335c463f82cf1afd1406277850108bd18be0cc81d08c531d9436d462781fe171430581d0831b06340c98a15089e2e0a08ac1150f2223ac477883f042a18a40e741158c5e189c08a81ce8b7b1e5425185bc9f6306640eb4359886e0d627d7c5750a993d26058829286b30d64132823e95ff05cc24f8c668f03)) (q (ReplayFast.packedGroup 6 0x16cc63fced918ef20543f280ec98e70adc65542cb859631cc64482c5192d31ce16d82c71ba50b2e64f8dd9058637f215ac2b505960b4c15c8d64856b31cc63f82b5192531ce15d82cd18e52cfe2ed8b3e98d7077457c47058c9e19443824c3f9ba23a0412a8c5293a715cc4e94c33979615245e94c178f5a2e3a609cb9f0a922e4a5cbc6cf06523b747778296920709b44814b5b987e32625a8c88d04112d1e2ba854e967702cc0a085c100e22d4255ec60d18ed25761978b9687df0c8c1f74409816610223fac55f0fe9240601a8ef286bf0d7c48048a78f4e229a4a8c5191f9924f630b8fce92730d6c7f743ed87da3c5a499c289182503ce33e80f2926309cc78d491d9e5a060248ac04d157924261798f2a86db0ddc1b68b4c90670d3c41986591d99133e31a84ce8f6b1e9c3da422b8c2a08aa39cc5d10e71241e3d38f448e7f174439f47f58c262cea0c6c7a70319091e30a87f480eb091c03a8eba920b0124457490380d63b6a28bc05708220872213c515111a145a1aec35d084d16a601f85a9023e031a480c79b1f9523fe2708806907320e447f8d6d04a6363247fc24f0496382241ccdc11b4e09646aa4753843e08743288019055d1cae50181e714ad1af63118099036d199e1258127072220ac7688ec31d1a18f463c465d823602b403180c301d21f7c3ea461180ae28b4104817e83b31444380810b03b10f2e04b80f48303060448983cb03be25022ccc4ef073a14f2202ce871cce17b46a443cb8e560606202891b05da24540c0890111fa079c48941818cce254448d89150c2218342cc881d1a860f2c4998941103a007c01781810f02009432e82470d7a114c3a9891d120a242448382291b951d4e35e84ab08a624746a081c31c7d199e48a8839168e14644a88543003e198c333802f0cba19543a987030f62060448188ff0de6242e7448c171cd123fe48588fe9073146448d86110c1a198c32e850b0f460754383883906ae3d5c5ad848c8c23246c21a891b0c2210644a046119236362430f8611122a25447a381d3097e18cc4808957127224c45fe894512ba17ac0c786f90abe20fc4758fc0922b246c0cc8405127a188448a493d923619dc202c4051279221644288eb0c55250e3b2818f096924561768d888f2b1be426887949207250c4818914982f17b46a64b5b87fa12f25abcb57079522ae4558b578c1a10d24a3c0bf1979239e34888e68f731ae43dc4839853a1424333802f1072251a5a4c5ed1a55251e1ed848c914f1e144534405928e2d2420289130f4e24045ad895c880b1e94310840516ad2d6e23f8f089693255c4a385eb12a218cc48981bb16b625745a488a711d221042d2894a96b711fc5abc72b1235101620283bd16ad247635a86b712392d6613f8f6e928f251c2cc894111fa07ac489494d83d6277a4a3c94112a2251c4a6891303d22402214c18f085125363d689450d6a175400f802f00560094489849503be38947a589310a2207ac7d880fd11f9251e4a087ad0cc6197438186bd12a2150c3d88b59128e1ad44a68e6496b31eb43798e7f0d6a2512481c1e912052d5e0cc8d8896ab03f43174b538f4e1f125a8c35d02211a8e79986a2969f373c6e185b319b92d263c2895c968f1eac4ae490b83d2242a5a2c2811f692d0e25882fc968312b437549db818202ec4ed4b39868620ca2b0c09f0ac1071e7188d3b038e32e255fc2dd1aad2af613e8d0a911b13dc27d84ff097e2af45be8b690f4e2234475885516f218543fa85b716c6114c58447bb834e1eec4d64abd89e213ec5b542958c260a542c0485390a62622538cc2714c3049c6014a09816630cc61048738a9229c2429c9fd03ce29323ddca7303ce28422bdc6330b9e157c2f585490f7612d4300885310e612842bd43d987b2088a4d1c1c5038631aa4d0ce2d038a32ca4cfc8ed0942231a315c55f0baa1bcc3158ebe933b05b4599499b82e61d8c59948df8b7e1c222ddc4d11b01069646f8b47133a2afc1768b491336282417e829914c207a40f38b4d1342069423f8ef50b5e03745ad8b5716721e142af84db0baa16ea4cec99b1fd1237e4cd8a091fb6266c504818f0eca237c4d081e714c1237e14c861905fa189c5ab86330abe2d642f588df0d762c044ce8333169926767f3899b933626844ce8ff31699266e530899b169a26764ce8455168526765a9829905fa37dc5ac499b85fa077c55f82990c4e2d4c5ab899b0f6a2d6a4cdc1df157e189c5ab8b5305320bf43e38b3912db1444477c0fd1f611f1e2af85cf06f21bdc7c287c710f921c643880c28c630d2c1d64299969e3f7414c8631169a3fcc3188b4d05fa23bc0ef805b12d923be3188abf0cee082431782ed097e037447782fd133a268c4cd8767100e267c2f087b11a0d23be33b83c28c633cec55f8757134207745304299969e3f7460b8a611fc63fac3ab80d7169206ec0ee82fd157a0a645ad8b5716b218d43c285a50bd6113c3188b4711de1f0a14ccb5516a2113c3798b4509b20a6422a8b40957b17846838ff5157a14c41044ff5817a177455f8ad504122ce4299837b19353fae4d087578bce1fe429d87569fc71ebc23f87f9134229840ee8abe982f2d3c7ee8a61182e2d340f589a0982f12e42f387570ff20bf402d8a610f621bac5a68c17157e06640e985110f360ea41428d5e9f1b) (ReplayFast.packedGroup 6 0x6543c387890cfe08bc14881c9007e212a03cc0f900f1286e2888208941f3c4c43248a78f0a18d445341018a12179438081010c121e8a3b4c18b17a51d7e31987650d6a175420e855f11a210a43858c48889b144422646e383162f4c0f48a348317062c55445998d6e1b8a14cc2291b71062e0c5875f1e76286c14c8333141e322c0c5875f1e762f843ab86c715f22fac59b8bb5165e2f6c42685db15a61b8c5f28b790bca13bc726439f9a960c1a14cca1b031611543d7875f066613cc0c5879f1eaa1da43b68d070b320a641cf853d067e122214ccbe113be02f41cc818b0ebe3cec2568b411462035c14c45998316341c3af87570bca28c42cc8ea9091128c6199875f17c212b45a085350d8e0694597884d120d0a662b582990dc207745628cca9437113c0c5475f978a1d7c518878b1916062c2278a1a946311fc5f54a1b976a220422a8b9e8ebf2be47558bc50ebe2be40c5875709ba1e143c58c8b17b61ad430c87c48ebf1d7c507cc6b13bd1d7e3af8beb03162b845f087af1a0e113c2f28af916f231f45da854117c91d7e0c58be115f22fac5e286370f5e13f427c87a10f3e22845da86f10ebe2f940c984d703ba277c3ab845917b61b1c42688c70c32157c5f98c22914313f46234757822a1d5a0c5c18b1551133e00b88a0831728d460a8c93170e226c06e82ed08fe2f843138ec1031628dc50d8a311a6e283a0c5cc93170e2fc43d2847f0c4e356427881d30c16062c3038be10c722b6407a8beb099e025c2cd80551881133e5f28bdb0c36133a5f8cec108fe189c3848be709e2074c303889b17c218ec0a38141183a12b45a081a501821b846644be797e22f9a6b2c5e10c75133e3b184ce9abb23a4476884109423e02649cb87192628d45c3847f1aba2f145da8beb140e1adc1998b2e9abb0ef45c34ae1837206ec5704d3789c20632649c47f19171e9c5f54b8795f2076c51a4b278bbe2c9a154cf2b05522e1a0ebca2d020e075a27dc4fb0a792d9e26684d116cd32262e5818098fb2ed426f8b7898eb03f40e8490d8baa243463a48b38dc22caa458c8b1116635f416d8c7c91670b5c16c8ca89163330c6ca82d51c7918964588625116531d630d80810f7131ce5bb8be90dee2df25bbc6f516ed241e3708f5c914f229c2d28f8d120d310629d815a97eb18846204bef9276243c24a893e97532d7c5c74b8987b60f8a5bfc0531f652d7e53e849517152d7661d8d8304b63902163ccaf1c8e0b1c6f44b4b9c2e368412b8c52848b091400b802101b12c065a58b0116ba0adc1688d6496bb35c41628d5c96032d2c5f782d717512ab613f8f1e94ff0f342434a51816a0aba3bcc6cf171100a60148f22859718cc3bc42b98596294453f82b918e529fe5288de5059e324a528c2d105a60aec64549f1804e27c2527c0cf02a128160b986cb0fee3da2500c023002e061a4ffc1731e621b2a23dc10703a90ad615a89fe851f06ec3c2828f09b611ec49449ff9bb227fc16c8f6093ff31d41608c8893fb27f45af84d916b927f626d84e116fd27c600d80d88d871a9436149e580323a424d0c693101525ee026821c92c71e9c53f43c98c9e0f2247ac105160123ce34486be90a7076c55c483f94222b340ed8a728223019c0898111041235da3a1c7430f4500460088ef8905b1c1417881898e121c140c447fd81ca16e2395c6b5165115060c987fc882f196c20b44a98e562652219c98b149e0774556439f8912121c75483db105a1784011801b014a2332082c39f074614bc082844f05d60422082c1050a5e0e7c219820908c110ce219839f157110ce1d1839f132a077452b410587460e7c22a8105021304244bd89f0821304244bd8962821307847a341059eae0e7c1d183950a7614bc22a84471e8a14d458b810513fa27fc50286f509c221dc72b88eb0e12215420e8a010aca27940ea861f0bc22c6c4d04105888e0e7c7ab8b1707460e5429d852f08aa3d141f085350566146430e8853020a079c5288a59031e18d437a84e110ee3f9472b8bf51c5a36ec4758709045a08bc42a883f095216c420e8540820b28b447988f5132e25ac4c686f509c2268472b8e2d0e12070c0ea8105021210cc69b4f5788fe0e7c1d184551eae25ee4bd81e103b625aa4bdc97b03ce28ea7abc96308fe27c47a3c1dd13c93d161cf83a308aa1e9c7a28a05132e079c52c4f45940626540f0847f15713cce22a8333014d34f665d81c11a793cb6228845716d62d8c5b48a7307f22de2620c199036d22163b18c411109376615a8d711bb20afc64f4f2b9ece3e821b8c3710a5119e61ab80670b82051478d454d8cf201042a64f1b816e0442009c08300263b7278bc67504b63a32784c6cf06520a5a779c0351f153bbe0ed8a629db71a2413d86be9d9b0e740ad4ebf915e005c6104ebb83ba27da410c199117a2082744c1a70f013a1e0ee89ce9cd3076c5774e6783b62b8a732c1e71c7f076c4c24e3188da34ba704c01b014901d600880749ba707a44fd46af89221aba471c18311c536261438f6c8cbb00f40e681c10cb908ce18f82328b131a1c2c44d818b16227a6b6c42108c5355e2b586c69a83094c6a04d4d84ce3be2119c69f046535263bb831f04a20a7a6a1c27f1f65350634e8c788eef0c7c3bb4d3b849a26aa1f6c46707d9337602f8123010d199e18e86669933))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa438643cd89a21d8c3d48b9f173a2e6430a86f914be16943ca86b10b7a2e4c2ae809d167904060808161017213443c585190f620f0c68385cd03d626ec22b8599132907260f5844b137506460b3851482c31b8c0b080b90f5207240f489fb0c4e0bb45198a23032228ba0e4c0b90f1614643d887a903d227ec50e86270ff22cda0b0c1e9142104060f589ac8173077c0b08101031a0f0c05c81c916aa2b5c571884d05520e2e2258adc85531854260822f886a084e3d685088393063430a81eb02c202e408083c31376278447e88f913962614366819908961eb40eb89c302fa115c35e8765098226544c884250efd02e60b08101078608bc1c580b910360fea05cc3c302020584117838b01722b5c4268acd09962b741bc87ad093614a205cc1610202063430a83c30a320aa41e686ad0bce02740b48209117a12fc33084950376152c1bc852910ba084c44481c90be202e42a3815b0b3a0a1422e8f750829198649d8b8b082b05ec44b43cd8c4e0584080818d0c2a0f0c1e684950a962dd420a845717ae2f6459485d1117d152e7968b6916121304284c5b7084b3ac43f744158d6a0de4261852910be218442a8691083a2c943b28bb28553189c0c087a5182e341c3fc82a8879b28d45b5438b8a322bec5d18b7d133e1ec422b83791a0e2cbc598422f878607ac0808161137627844e58985135a1b345b284c310361eb44e1852910b6217c2898855045e115c4ca416183be374c3718a37089a1eb451b816103d2206c4fd41618dc604040c686151ba6189c0f48a23084a284450e8a3309821d941bc86f70a52216c42f85130e162154117877f083a280c3588a2b0c3e179c04f85a10f1228ba080c1df082a07ac0c686150786152c0b08507130a2bec56b891912362b74284810115ea2bdc2e884350eca1eb42db86b7071623643db86910dc21cec0d286f1072e0f320b0c3c3082a152c3d681608a970bb41fdc44b15ad058620a81a708ce07ac0c6861507860fec33b891715ae2b3456e84c90eca2bd41bc849b0a52070c45b822b08ae1d2c55c85b704521adc46888d311b2144c4448819085a05842f8825f032a20d42a587d10109126e42d885f0a262154117843588ae2ae21fdc9e115f6256c1fd8ba2882b077c0f5851903d228e44b389fb16ae10d440e82ed0c4e142c3d686f10c16284451981d5145e0de406e87c70e7e28ac5b3846287f718bc0b38aca8787077c5f2818d0f5a2ccc3b285f50d6e1ad4359861502e61d3c24d872707660fec0f5866107862b742288ab88787069c1f0839903fe1d3c3d6851917ce2d541e184b7082a34bc0d887b11872206c045845d0f963cb47898379046e37fc1358db287870bb433b83c317592f9e4ca8451138519861f08399031a1eb43a78173093614640c18d2f1a9e119422f84b7097a1ec42828d3517ce19841d085211a452f9e28c87ad07c20e640c6874f02e6060c6a787b11036117a5f2c7a90ec62f6e0c68b3382e62cca45fc6b71c4918ae379873b117e1c2c189862a978b128443e4bb580aa034a5afc24d1d3d11e63c284788d5f1abc5af4b478ce62d1a2d4c2d90b5116ae01c8f168a9b16ac2a64905827a24121acc07106b11b0602a86c08b470d2c0a385a28a73173c29c461188221842326c7a70c9911e626c84788a57184c29549438c3a250a2d4c0ad0b512e1e0588fd88f8f1eb43e34b7b80f63f125bcc1fb1f7d2dd65cc8b930f8e2e7251acbc3177e1f1c5de47db9a520704654472b8d6e1caa1e6c7db095e0a741e680f706c5267e51a8b7d09862f1a3cac6f9133e1e525b3c6b1185515162a28c88964b1bdc5924b37946628bc51584cd1d7928d62688a348cc307a4330456d83761e142b64b2f8896115c28a862f145a03e40a281471df6225c0fb86708e1b1c3411480c10df2321a3f8c6f30fe12b860b3862f01f23c9c44b4acb81f2225e0cc83b70c4e060444b4ac1881a2fd244bc093006205f45fa40fb83d6261207bc0fb01ee33dc10c8896937f133426389be946f07a451c4a35898e2daa108c2110fdd1e4e3c281bb0f8622044748b9905962e722b6c793059623a2286c50d05d50aa6310819912da22f40e883b70282051c0a28bf50ada05f4206841108ae00c43638f630551127624e81a48fff157c2e787fe94630ab400c822092c314440ec8a2d030211ea246c50b0919255602483e901a5254e1838b7f0615112632d8448915308a46d6484d892a2b8a0ebc51103ad1e262ae8f888f0f2b044fd466183d61982371c1e903d6259a366c495139519860ef896088eb2f0c5de87f1177d11263308706884b125451142918ece201a0c8c5a50ba21bd431a81bb11521e146ae418d8dc6062c3b48291089225340ef842503be06445f087ad0e122f9c0c6837915f218bc3d88d07028e38520c6cb7b16ea2b2c5b38f4f031910963138af883232de457c8677084a06445e283790f5a130c294885b10be144c42a84748323109404d8bf508ae05a45e283790f5a130c294885b10ba144c4238213106e2ed44a98955173e1d940c844758f5a130c5da822f165d112614886e30ed2062c4a681df08a211243d687b115f21fe4313884d0d8e1c245f38e7e8893206c57c4425892a2f12148c7690dc625340ef8b5515f108be11486cd0b6d064624a81bb09920ed474e844907ee3a6421284750322) (ReplayFast.packedGroup 6 0x13fe16e833f075504460a7834b0b82168c7e583af09fe04423dac2dd067e1b5c5184795850a23d41d74793867e1b5c3c4478f80be0494076478985c22492359c0670d6509d603582750e4d1d7601c8eeb0b551d2e159873f84ee088239dc43d0c1d164e03480a50b0a164c7eb47278092052c78346fb815a1bea386c2dd10a11bee08f86648df3093c371cfc71002080a366c0ad1a82018c63b46b3828a0292332c5710b4e19cc765466194da2a7c0738a448cbf02b408c80c28c6b17b4698457b8c2615ea315c2551c81189644486fa8c37170446744cd8c362fb454884cd15010ec615983b08c372a2454b84d9150511c628884708bef186c2fb8a670982299230dca8914d2135454145f78986132454045f18c3e35922dfc5bf13d517be07080e314dd174e27e853c8b7f078402d89748b7b1ad44c145bb94ea1bdc55345b99546152454e42bf857e32ba2dac5f70f8916664bb81e5152915b6579854915f1152e263897e898b152c5e784c51781032e0658a4112d207b44f140cb819625d40f1895e8a97134c26e8bb88a4725e437a896e8a13069427bc6e11541139e4bb8a4903c227b2268ca2f03b62bd2265c0bb01822762259c1dd13f5126e02d8aee8787169437985d107850f36014849b15b50f0e31a8841110623a43c785b4877b00a475d896482db0f341e1816d03be0ef217fc4f70a7905b61e181df034e1ec40b6818303160e640b78d2f03b62b1431382ff0b5e20ea17fc70918e634b20b6cc0b034e05b40c182ff03160e641fdc74f1a5d0bfe0d3818302da00a41cc8e3083bf0f0c0ef82ff056612f425d81db03ce26ec1fd82ed15ad0fee5d18ad71136189c40e80dd17062d8c5cc8d3717390bfe1fd82ff078605b40d381df056612ec29b82ed03060e646a7842d83b62b121fdce8907850bfe1e181df05fe10b41fd818c885b0acc259802905da076c57842ff85fe0f0e1e181df079a134426582b3085a139c3ab86eb18962e645c980c11826176c3da8b9d0bca32f44658e5c89cf0acc62586eb03ba0acc06b8399136e2b3c0608cca89a3132c2168ad705661bac6258f3b0976113c5c1876717161364147888d1c55132e0c581830732285415986eb02e6296c6a384a38dc228ba24ec6e117990f361e681de88e706ec0f543cd856600a425e846d07321ec472543c383be0f0c2398ba3031606e45028be287872e8c1e183cd031628e45e3844f07f22eda1e1c3cd15f63cec51c41df83be076c0ef849d0786128c0ef81a5089e062c0ee84cb095a266c4dd8b8317161e4c29b87c08997062c21689bb17061d5c2718b9917262b4c2ed875d11761f042f285311c51128e50a849d034a062c1cc818302e6296c3658d2f111612b41898f5314450f0e5d181df093a28e422783c2893b00a402d8e86893707744e0449580523a1a239c02900b63c02212c61d0d6e1efa1dec1a7084907ae2e888a683bf077c1de81ea884b062c0c1816f1a610ef61de8ad7077a109457d4435853a3c6a212c18b07f71d8c4ce43c397fa0fea1dec3bd1d110e2e2ea861b0ece1bcc2af862483d7077c0f58029034e0bfc0c6818308da0e640b78d2f05da12da072c6f90ba603947a6422f85da117a0efc1a503be08bc1e1850d07150f0e014850d15dd0e2e22789fa845f08bc1c583c3086a109456b8add0ece0fea21acafb084b0c445a843c38786285c50f83fa871708bc014846d0f622c3a117c29d045e0e2c283802915a22b6c014850715e21d9c5998aec845f0a74117838b89de12b4244422f805228a450c876714262ccc51241df845e0e2c0ef8425089e00a45c74425889e00a41e68bbb16da1e1426d87ed11d222243658bd2879b00a45ea41df83be0ef44fd438b8716113c01482ed15dd0e2e17689fa845f08bc1c583cd084a10d45c18763174a2da449488e911121b2c0c54435885a27f45b1818b0c2a065422c8b10885b1d8c1fd4425976e2e8c20ac76507f72ccc0c543cd845e28e41e1ca1d142a2204511438b80520e2c1e18adb15be2bc44408ad087871454104438b805228845098a19110228a2117c22f0f023cec0c58afb0ec62ccc56b42a991c6062a117c02908e62f4c5998b8e845b128c2dc41eb80522bba0f4c0bd1641077e0148a2683931ac467141958ec626cc27385b6832300e40448f0b0b55059e0be86bc82c3060407f891c820317bc7ce88c681f708b40ca842c81ef16fc4ac40b98baa1ad4315408f913e3fb45fa402983be0f0c080816115ae0e2c1e1816115ae2be4080802915c621341544029820203ec0b0891b12320f0c56b8af9005202e43d4878b0a32059c0c8848f093a148c22b80f7072e023c2f387b10d8e2acc708419195ae133430a822e811f023c0ac40fb81f60586080802907862d540e481eb017200a4080850716aa253430a87a9137e272c4ec81bb0f0a3ce43e288e9059627740858ea30d6a2752080cdd300521b8c40e81e90c4e063405c8a33144606ec3c28f3911d20b2c517402981721e2c1e1851902c204040148acd125e2d8c225862f01f2225c0c88a2c8053058408080b90f1614643d88d070ff200a42e685bb15e500a605c84d10f520f0c0cc8627041222f40e8802905da112c5cf8b8b173a15b45cc402981ba189c05c878b0786146428a83cd08ae2b840b38efb095e225c0d2865f0cca25244a78937123e)) (q (ReplayFast.packedGroup 6 0x3ce447884a5098e00a44bb808d071214a203ac0f90f4a123c04d80cb005208bc16f80751492189c5528095013f206c54240958052244c487861d0eca025452b8213121a12fc1e58a9a812b243c04a809f12c22a6c2fa8a7285bf01d40658029137d01d6065807513f9032e29b8a9500ea026c16f80cb0a6e03e43d28aef0f62206c3138ba717a206343b2818f0c3a01ec0b789d503562f2c3e4809f11ba16da16fc0750a6e26da065c537144d026e04d81cb00ea1e94065409b80ea14dc04d87a50b7d026e0e580750a6e1e941de4075813600a403a85370f4a12dc4a187b08137026c03a8537091e12dc54a87a50a9605b204dc0750a6e12dc3d88677144901d629b80f90f4a01d401482df0136027402d86c70e9a027444f8a9b1f4e2a8452485db156e396a16fc075005214dc07c87a5091e1ec44bb838f05be292455486151036082454284bf0eca084c2948a5710be028442a89d085bf01d401485370b3101d629b80f900ea026c04e8771152a03e404e889f0a6e1e940c6809d01361b1c24d8bcb179a2adc7bc40758a6e2a5429b822f139e01d433b899e80eb14dc11789cf0c4203e425c83fd033206345e680bd0bba075c0e88d6b103608243cc879b0a2201d465f8b6d190a0dec1948c9b05be323a0ebc199139e24fc4a08d8108ae3db459186b7071a28a404c881b03ae2e9c5b683af1dee303a514cbcd179625542a48cb48b6f16dc59143fd8a6e0ff2512c9a9139d288657380291485287e0ed8af29433079c51c4a1392f2078452549f79cca1ce24e8c41d153522165558a9b110a2a923f8cbd517a62f2c5e887f117991e1e0ed8afa8ebf28bc5118a3908e628ca39cc78713d917d637b875e8ac315845fc8c008ac304dc093813117ed13763288c28852b020414a43cd93a20e0e26e8980845f14dc3d840f981f20e0c29b8a9481f314dc07c83830f4a12dc1e68561045e056a2b0c4b7091e077c2a5c67709350f3607c8537096e0e0c1e6845f0a960bb4767454b8f4a152a1e6c0f90a6e123c3d281df096e0e0c2b089b50cee06342fa8b330d6e1d941e6898e8ac3123c1c180f90a6e1e940ef84b70cee0774568818d0bea2ccc35b876515620f3622883cc8a9707740f389f714260bb450c876517b50ff64cf89ce81f30e0c29b8a950a6e1ce407c854a82b739a451340f988ce1ce429b8a1f0e7210340c683fd0a6e0e0c3d28941127e1ec425c8a2703b62bbc313881b111e2f445d384630eca063c1d089d51796179c2b0815b01f233da50fc3830f4a2b0424d4a178f0a13642c84a0590a207522a5c3830f4a1ec424d8bbb0c4e207428584af17a22f345b681d5169a1b842a549d58c662c7a4e0c1e7144d1ce629b8383139e1ce44db481380b6290223dca2d08f51ce6560899e8a9703741b787388a3303042e88e71029a3322269c76510251236269854a870700a41c185190f4a1ec424689438cee2702246c0290a3212dc56089c087070e0c4fe80290a321e943d88aa11286142c1768b5703aa2a143b28aa91e7a29f4257885107fa12324a1c029121e14643d887a5091e12e454781ed12ee189c5528943140a2a6a4a1c0290c4e2a94319861d0c3e179c40d8aa9150a17ac2608943042614a452b837913aa1582502c7c714e625841cb80fd149d27f601489ec819700a428c805b0195250e42f885510b600a44a18f9703922a6a4a3c5dd0dc2251a4f5ca6b017229ba4eac0fd14e517ee4df89ec870700a41c189ec839315742fd81c90b410ef60ed805b0779137626e89c69383292402d8598937f07b44bb49b7933a273a4d9ce69152926a654a899f83ba2bba4ceca2703ce2a524cdc029153522fe02f877885c715dc78785aa854f0b8c19c88bf054d0a7e14f82348e77006c0288b88887710ec39d498380762d1a4bac029131d04d66f08d150bda379a095c12b026a25d24bfc04d044504ae0958c5892eb339408f8df88257325c0958ca687af006c1eb4135826a0474675451b816a146a4b4cc67194a17b465642d985b232ba4b2c06b035e113c0da8f7c92b71aac1a8800e84b309646b48c2704b637ea134c2690b2a013473c48bf8c9e194445f8242929f0134035888318ca0292068c01701a1253605a82e71da920ee538883b024233924a4c125126124ee09c8e34926f1a842e08ea8926326a4014896e925f05341a585c11d7d1a9649980690d4922060308880925310447e84917922e31640908bfa924b115477846a98e12003c42886a8923f087c10e865114f50f9e1f38d08923b1a2458543d38f263d541e987a092371c5c3918e428d531aa42e24555864e37920c2c64f0309154e2aa8553002e193c12145c38b8638f2160cddf1af20b047154917823604b4601479799da316416c8cd48b8735f41608de280e733541608ce080df1e5c05b891700de01cc2e184190225246671a8d7b05b2329a48bcf1b021a170c305841891f3295c5398229150923d60af80148707078c524437f8d120bc21b6c38306da0dfc58248e385ce3ab20c2c185048522fe01082ac917b21ac07948a79f7a188c23048978aea3372441c04d1e49220601a808690c309fc426c6891e1921067728b80907704dc53042cd859a38f22c9c06b0092052c2c9425984b2304412e8d7c84b3096412b8c34827704ec71a47ef863e3b4a3f6c34d12611ede024814900d1) (ReplayFast.packedGroup 6 0x11fc39583cb074612b40de8193158906f60de8e811c1e05cc365871f08ea222c1fc870b1766231c5d541938e9e3e4445d8b930eca064c2bd43cb80ea341c2e6808d01c611643e0818b0ff212ec37581a51eaa117c37089070de239ec5968101165103e604680e3019603e217ac4f903161fe423f82f508b220445cc8fe1175d0bd61e581db145d085e3b28b3281970fac07184b10956038417c8075011a123c22a86eb034a062c3fc847f088e085c57189fb0ada032a10bc7f908e23eb40dc86370dc2062c30a85eb0ff215242068217146628743b282f488e3076c51543eb87d6115407143eb81c60384046847f09a10be623880e305f20fac22780e10316125425684af096f26ec4e583f9138512be07184ad011a11fc070848f017a077456b853715c5125623883eb01c21bac06b845f034a0e640608f65159e1b84665447181c60384046847f095e276222fc53501c50fae071845505f3038c070808d03af11fc4fb40e381c202340eb8075096e0be4455802901c61f041de8d070b9a063416f805b097a2f3217cc0e103ae12dc046807501c6069c24a802905f1075e070818d07d6075c070802900ea117c23887c1077a016c68385cd097b18541bd852d17961c44080447183ae1254070445f88be03821f5c0e103ae072c0adc02902b5075e070818d03ae0b7c03a83eb15822adc68343eb80ea1fe431380e108be00a41bd8a2708ee2f2a0ebc2df01c200a4046807507d62b04683845f03ae02f44e741d78052075a22fc02917990fae0708029136d0f2e74489f885f30b7c33b8a26837b2e4c5ce86b505f1038607081bd0796023403a818b0ff203e43e08a7d15422a6c3a786b505f22a920dec47101c1038e31f845e81c325dc04683eb09f211fc03a84bd150a14e45478a49037a03840718a7311422a9229cc3cb14f912f61f584bd095a069225ec2b3079612ec25e8aa10566035c4bb8b410a6a3d9225ec2b3079612f2296cc331796228c5e841018a92184c2af810088e7254454943cb954201d4296818b0962142437583cb0ff2023454d8fa70c2a176c35a82170f062a9210bc5db0bca11cc72e82170ff514b61e5847188e2254454a43cb87d612c429c84711542152c22781a50a121bac06b8a8f12ee0f2c54280bf0a5a135c658454b8396139a29cc4ab07d72a541f5847088e71ad42ed8fa51d6d0f2e1e5897688e301d4550808d08e629243fc847f08e22a543138a7315361f1c55244739492023423f8a9500ea02342478aa10f7a22ac4bb8a8f150a1eb42608765071e14a442d885f0e16215420e8a9b0be22a9423887fd14e50f2e06b86eb1eca06921dec5e71a0d0c0624a82de85fb076c16f42f58b4a157c2e784b510f616b2147c785151d032e0dd8300811b0a3c1e58075077a02343fc818b08e60bf468387c10b9a032c30a8be317ba16942a4855f0d6a239417a8ba30dc22d0a17ec47307960ef4046818b00ea1fe41478be317ba28e42a4816f127a222c448870b10ae0bf41cc8ba303061d3c0ed8d3915f614d444f86270a722fa217ec48f095612c45e382fd03761032239c7a7051d0236046846f051d0ef614783cb00520ef2206c54906010a3e24783cb02da01d4206828f0a9612ac258818b0ff205b40d28bdd17c62f1c2a481bb0602115451c430182de24f43fb8e26851f0f2c206854b00ea123c0b684b1095611540d2818b0ff21bac14783010c4e17942cc8a2b0946176c739430188e60c043af4473977a11cc5ec428f8ec628bc5eb84d1177e1ad41478a0716e216bc5d7459982de287c2c081db112a2b8c3ee81bb1c4d152e1e5802917a60f2c014840d091e05b403a854b1a0e126c55b8ac08a9700a4513816f1366189c3fc87f0881b02344ef83cb091e05b42a58455011a0f2c247816d0a9612c40d284cb01ae01d44b3816f081a31c22a5c3cb011a12e601489ce8797023403a897715562a843fc83cb13da1f043d3888487972aa43fc8a9b0f4e0c063b18f42845f1eb41de41df83ce084a046c08d0602062c24783cb045e02f425c81df0f4e2e8c4ff81b903762bec79d8bc68a6f06ec4ff44b9811a1154180422f891e2f8c1178763091e12ac2588bbf034a1e9c1478b51095f077457a43cb811a0c040c58aab08aa0e6453e874f0f4e01d429a8e17166a04dc0988c531ad6333a180c3cb0426079c18043cb8602286418083cb017a1d8c08b808d091e05b425880d7095601d40d281e714460a3c0ee89fb111a32cc26c844714390c0655587a7011a062c1e58763011a0c0453e8f3d13d90c0603a84b106010f2e55081e7145d02360468bd50f4e123c1e5808d095e12e454a8bcd017a30cc4cf80750c5e023c5608d6b197112e63d3816d152912be3d383cb00ea023454a8bcd03ba17c45778763041218bc25f80dd100e2f42046c08d07fb00a4555408d87960ff425b848f0f5200a408b808d151d0ff603a83fd0f5214dc014854b097212bc54d8df714f9152e0148aa88a6f00a455583fd0ec61ea401480750796045c2f88511041218bc25f80dd100e2a92288c02907d60b7a25cc7a900520c0608b80d7034a142418043fd80522a821e5c99d03da27f2180c6eb06010ef63d38bd486f72a940148bd085bf2bbc0148a48845f1e9c0ef42138f4e28e207cc4f90f01032e3d38be8813700fc4d540958ec63cf2046c0291556))) (q (q (ReplayFast.packedGroup 6 0x17a42e587050446014c2b0846f0b3104262308603073217c445380530ac22b3c4dd817313ba26b44c280e719a1037e2308d0701be17a44bb85cb0ac21c14029822281bf17c4453870900a61584291896f08de0dd470a406d88c206bc02682230c9e194c3b9806d1ea2183a04cc333004614c40c5852f09e612b423086211ece02640d889e514023a2c08684090ac221a44ca409988c218847b38d07073202640db80df0212044c30887a703ba265a089c6bb13290426084861103ba11ba084c39916962b3c0ee8ac481bf295c1cc886901be11041f18a7c813311840d7809912aa173c2ac8a7d07ca10ca04cc0990b0a3dec0df4023895a008c08481890256044a0c4c3ff05ba1212089c1c7021214ec082802308aa0ccc25681131dfa3c6411f8f55002e0084273818916ba034c2c94113838e042429d818b020a008c22a8333095a091c2738113031318440ed82128227044c2448b5d05c2164a089c2b3102e1b1c2f8861f0226122431d82e10b120622123c1c7021214ec082802308aa0ccc256879f0f421224302876d05c218ec30d8ea91d461b1c2738247122e1adc4d142478d8e26442d241c7821214ec0c5802308aa12b42ad833305663ccc6bb8ef71ee217c430f88750302121c244863b0b7e100c1ff82a51ee63db46c0869702c60624308821303c211ba0c4c24709ce071c2c9863482c7129c3cf4109804612b4084812b8802121a086ce8b1f85042601184550666042408684ad0a7a1e940118455066604ac77d816307fe1214173856112ce38fc4bb4163848208fc1e48efb083e0ecc0b182990311058e77d823f044e058c14cc4cf0ac1058e4af865d12e104ae2568333004614f408687af0f4a11540c5816308260ffc461848505ce04ac0c4856102263e540ee8afb15660a62095c7af08aa04ac2b0838d0d6e044c5ad8f950d8e3ea20b1cc0d10d21a0c36381bf061e01547ca81630312077457d82998ec618543bf88d10626079c2db41899c7e259a0b1cc0d0c2604ac30a838d0c9a19c453784e5148d043625683330046115429e87af021204341ff8486825714ac309410d9aee21d477b830f07ca1a0c309852b0c7220e42ee8aa080470ccc25682b308c2188401182a3025614ec0828d0703160e6424384891ece0b847b982dd031206b40d88a0102c6197c641810d082e1c5414c861108de245c0ee89631cfa1c4438b83f11b290a661cc8599160e30fc56281dd039a23e466f41899a0e18840c48603036e066c0cb810d07b6037c20b87150b9631ca0c4c3991ee23db46c082990c2211bc0c485cf07b6105c1f581dd14f90fae0ee83eb1cf906263088399031217bc0ee89628bdf1d3c73e42998732091c5678ac503ba0a6453e83eb9a1a0dce35c8a9a853307742f881890bde242c681870f19fd091e6e88d4f1a0a39641f58cce825712b4151833308c2008c29e87a503160dcc0958a01047e10247458561132a2b3c1cc82470b5a26b414c89c282570ccc0954373866611840d8812b825612b429e87a5132a062c35d8a56825712b419984610c4204ac0db819b08123d9c29e87a500460dcc2b0860c86e711843108f6706e61b1c43482e709111026204810c86e7118431081b703363d9c3018f6b06e6014c4534373873221a434180df037e1cec02a8f950e121b3441d8a7d17462d8c37a837303863482366c399159e25f44d282991361156618783e31eb60f6a095c33308c23bdc01184ad0a7a1e9415188751ee218e4306812b0ab20e640e281c303ba2b1463746bb83ba16b22acc18b0f4a29f4491855911a20c4c5558a8510ee29ca306c399159e091c0b6860d038631ba123c2470a5714ac4b8460d838a05b2123c2471389168e32983da8047188419984ad0f5e1e7c29e87a11a0e121c244860d0eda3cfc32f85a3036e008c00d8ea91d46029232fc74702c513a6120823f0cb6008c1ed429989be0a62123c987137a26bc4ef862909d2091a295c96f06ea14aa32ec6b70855192635b83751c1d13ee26f822909f6137c1148fb88c27284c4f746118f4e2bea305cb7309be2ec22fac6bb0db9173e0118e088b7f01d453f45b793ea21dc4f945ad95ae085c56e43b78c461b1a03fc07f0f71035e15980d6873f08a46df4079813a1ab43118199076e115c0be817b08963d9c03c41bf873e0c3a03cc031037e01e22d2c9a30fb516665678399187d164e0e181c518e114de7f2853683a7182c0e9457b892e2eea2b6c4e11c05152e0148ba6841f01d4107448d8a16123229cc02909322eea29bca111406259c3248a1c8a5708a42708da489f714ec6dd448d96ae28147e441018b9e04021c1c48d070512f622c896484e309c42c944bb823a1b32258c6130f6508463d58210895f14ac3ff44ab8f0a37c224ac125117d0d5e1ab893686db0acc1b6448f806a197a05cc7a7017111d603a84fa88e3099c441445f85061eda20fc075083d103629886108423131c10843fd84aa3bca1dfc491077d0fae198865c820f042c0c08106832b13840ca43cb82ce258217cc7f31e710bd626c84db1419097e1fe8bd4837b16bc77a8a6e83271adc50341798d72020412f40f99a3e381c2f68e1281c70dbc1c08b0481c3135c54440cb918a1aec03f88d91032097a046c7e902f101d603a80e305f21fe404680f908b21b1c3e080e101960bd427c83990316) (ReplayFast.packedGroup 6 0x2f0a084c6150ff21e945118ba51cce2f1c760819516d5039e22a802308fe399c511406d801a062c01180e700da118427c81a3031501b60118115089e01b45d28fe11715039e0118a8e817b0f5c1ec400d8666042405e800d035e039c22381b881cf06b405e800d0046042458e819b02da1e940d781a70316060c0b781db01cd06e60f3898c81cf01d41cc84611a5e039c56241af9406113c58a41ad817a0034084847f09f22abc0ee898c82130ccc05e800d021206b422a8a0303ce26520d6c1930315066e24b8b1083270fe45884109801a04160118b1c817b0ccc05e40e7820a066a05ec00d14ad025e3d3819280db09242fa400d8492008c04b806d0a5e14ec1ca800d08aa111c4fb847f1fca042405e81e714722874508821305ea3eda006c00d031601d40d180e7089e012c0f389bb08de125c15440e78f02082407341a397162f1c3a781730ec617ca006c18b08fe003407341098346272a036c097004604240368447089e06b40f381ae836f076c56b8611092e05b20d7c44f035e066c25941af889e111c3d2816d0346125c0f38a14835b259c4dd89cb092e05b43d2819b1c7d01b60848097004601b422a80bd0346115450c81df03ce1e1450e84d90d6e1f1430a818a8347079c51140bd93c2270c4b389cb08de064a036c109012e01d401181a300da14f40c584bf035a02f43d387850c2a164205ec0bd174506b65c58ba5178e1e9c10b406d8046025c0848249034601d43d2853102da06b424b8ba3170613641c686b71c0207740e18ad71a36103403641ad971610545d241a3896e062a0cdc07505fd04263d7800d012e042422a81d6821311fc04b80230316039e25b80e7017a077456b40bd8376125c1fc89ff017a2eba073c9cb03ba2b8a04bc023012e14bc29d839502120584084824901ce139c0cd8447151e3f940c488f91b75066e175878081cf062c1248455089e188410483991ece2aac0738ae50e9e3962084c47f151e139c22a844f12ee29cc53e8a851eee292204bc109012e05863d38aaa812f04243d280750ba6025a095c00d08c1025e084819b0f4a092400684610c42062c1cc8f67012e092453e88f90e9e36aa084c16108aa008c0958109035a12fc27e8aab051e062c4f686170b2104260958161088e09240118097034606b4213810911f236b20d6c0750a79068e0b0819b88aa11fc273412b82c2111c22a80230f5e04ac0cd8aab13da064c542419b93d225cc54881af0c3a0e3435b864d033504ae3d78531088e092404b812a82c3008c0b08075034613d40d641af93d225cc0f08a3e835b11d40c58a7d151e2a142408a488347008c0b087af0346113c555897713da0e3435b861d03c219345248a551549068e3d78023151e2aac53e8a85051e1adc20784d90b69066e56a8a8c82c3025c0b0844f034600340cd41a3812e058422787af03372a3c5558a73084a27b20b0c24908c218840b08a73150a3d9c45441618a621ebc0b04189821a299426d8a8682c30924095ca73150a043411481139b4a21b477e8efb1baa380c1978ce6821321b477e8efb0212376a086c10d09aa1384548410d94ce136453a41099c2a0cbc67440cb8452032a073ca7714c613ec51e40df8f4e27ba04bc375071a25ba025c213021227b2011ca5d0046226c06e84ad09e211fc17683330096041429e87a5012e189c5958b0916622c545968b1711fd025e011804b1e760ccc254404b804610640d18607113613c419982ed08fe3cec256804b0a760e8c31d848709120b8416e84350bc2029c23086c70802025c06f87a7160e2d742c98a8509c229ca06fc9e103ce2aaa04bc6c704262d742c989ec8097008c20c81a3113212b4278855b06660bb47f2847f1e7614f43d2846101be058467b80f504320c3c341868b10d2025c025841f07ca0ecc54288f913da1d3421540df80463cec176833309e212b429e87a508fe062c06f85370f76185c073819503ce2a12073c1951385037e4f08a191555008e19984ad00460e8c04c80df14ae214c0c58a03166211542278b170f4e2ccc58840df81be12b401183a30132062c07384ed088e14f43d280950f0e05bc3b1842d116d0256555809514f9039e01180df095a0e8c04c8333021a1e1c0ed8add159a039c377410d94922a1447c8a731556138c26980e7881623ac3d3887681bf008c0c584ad0746026406f80e709da111c227853d0f4a042651c8a1514b605cc3b188b681cf008c25683a30132037c0c580e713f6115430885ac81cf0ccc01184ad0746026406f818b0bd618dc0dc810908aa284451c8a1d1f5a137c3148e190c2a211410a883d039e157406e80e7146617942e24109874611841cc81150d8e04245fe87a716662d8c5c18b931732137c1ba8b3e82132e8c5be874f0c91037e0c589ed08aa045453e8aab15422a6c3d38df6813313cc3d7853c8047008c04c81e7013238fc0114099804625dc0f08a488047008c22787388047008c22a89f709cd01b60868683003206fa011c0230a6214bc2798333095a11841cc86211a0e026403680df035a27945008e8b1ede10242b0864f0ca61a3c3448acf0ee6183c46f8e7c81bf0ccc01184f308c218842988d07013201b47b3818b0a5e12b40db819b081211843018d0701be295c08485e90b961c1411180530ac2265206fc4610c06341c06f81090d8e)) (q (ReplayFast.packedGroup 6 0x2ebc0ca81db16e23b0457a421581821b8468f83d5193d06ae0068381034901b600686eb034a1b1c35b8381001a069468e8517047d00be0c58005147205bc1998075001a06945f180c103b62bec7608b7d06d600bc24f849917462f1c22384f11fca2edc114848708023442017cd1907aa325a002c459000a295c22a8399031600343758075000a0694012849f0e9e22cc722400588aa001400ec00d0dd5001603680050f4a00bc00e8249001a06941de8d070d8e05344588223110e0dcc40882011e5d01b600287a5045600bc00e839d049200340d281ab042a006c02b805308aa2334741821f123e113c297865318d20f6c24283bd1a0e08240c5814715ca1e7c57d860b00da07340608aff110e317210ac00d0492115410e41ab803a0034492400588aa0012086c10d1b2a0af46f6410d85ae0b146b14005845600bc00e839d04920014227853b187618841de8f670d8e18ac6da4005849200340868e9b003a04340a68247045600bc1ce800d034a0854311859d0b4214bc29d8603000a3c8479481aa800b122405a8004842b091c122800d04460692086c247048a08ac017801d001a069410a853b02190856124800d034a3b5c47086031e6a088a086c249021a08540fe82d51832359c12a82a71ab5091e017801d049200340d28ef104b2091c36281fc84b309242c6801d001a3bc4017839d034a1b143c4853b0355091600e839d049200340d28245048e096474d8d9884b307fc16b8ca31cf61b543c442478a760072122c2490a7600340d28cc705b60b5473d8e831b3108ae00e814f0a76341a049c093123107ae71982db1975024e0f582d705b631ea017c535003b01d400e82490eae1b1a00ec02f089e1154124800d003a1d4c10e821f123e006c32984ef07b6121a00ec455049200340d28093003a08ac04e84bd047e221c1008223191a354a11fc23f1afa0b346fd422b8126007400681a504b208ac11fc23f05920b5c706423f9b2a0b446b7422b812600bc434844f0492002c12c80b508aa00340d282230c4622742cf42238492221c24f8372812700bc22a8249001a069464e809310d220cc0a84093849202740d8888704020dcc24f83e6803b007c0178455003a113c00680b5044627c404942238492003443486e9048900be22a8249001a00bc375802c8157003405581a480470f8424f802284332ba40148a44842b085415e82be842b360c1618c8083fb07f46c18c8105b636720fec1fd05b2391a0fec2d705aa33320f5cd8f05aa32f20f0c57507f9075e34e81b6839f1b845d741c78dc22efa0dfc6e115e9061e3d4849105f100b61838b010349007603a866903ee00b400e865703fa24d40c3875b07c5012e3b3804a837b193c68b418180ea142c18140d5803e07ec4cc409594c600a45b0402f9d06087402981b8804b00945c7802b805229f2012c459162200340d280750eae2e643758b9f110e1b1c5c986e10a92241c75b8e61029a21fc458401f837a06042a186630caa25044ab800d034a1bb44a5801f0f5e249c6ac88fd01aa02fc4a38cb70bc215244a2401f8302007c017802b004a025431387c11cc63d2a04ac8fd128200340d28075003e198c32a86e71296035404a873f1ec906f60148912812b0694331802b035e1e4404a82ac83730ae418581a4836f07345c341af861a1a8c0d2409980ea02620d6cd7506e106ae69381ab1b3a0b146b341ab857a0b5c6f941a380ee10ea0cdc7190e2636546e4824d1899064e38787131cdd06265588029147505565828029149904565bd8c4307be0552086cbff1902096c6634105858a334a073c0e718aa0b6c66c40e785ae0b5462f40df867a0eaa055c7911e422c0204bc79101b62c0204ac33f067a1512036c189021a2a02025c4e101c9008e3d287af02d90036199800d0046012c52b806d03b6062c04a87f916562ae43138b2908ee2cb204ac1bb0f5e2cc459581db03d62ae43138b2c80db295c0c581af03261154501404b820a008e006818b0046012c036809502de111c06f80ab012e2edc5d58baf0f4e08aa04bc18f01ce0a5404b8bdc815706ec3fc861f0bce1e945fe810901562edc5d781eb176504262f38745105a235a055c6b7031e05bc30a85eb140e1dfc5f488d111a6236c31984b5111202ac2ae893d101a06aa073c09717c5037e0b7847f0f5e1fe40ed8add15ea2bcc0c78294812b111c22a83a30c2a02541098a1d142e28e204ac0750f5e1fe429e86c709fa28745178a2b1422152435b822906ea36a42a98e0480db012c2238455004600344f683a300da2a1404b8aaa80db01d423f87af0ff214f427e8a85107e292454d88f90eca1b6c1ba81791032210a025c023001a01b4025809508c213e40c5816f0c2a060c03a839901be2e8c35b81b70f4e1efc2d78b6281bf125c1fd404b8316118427c804a812b118427c818b01be13e40b080950315037e30a89e70e9e27bc3c280df0d6e235461e87bf13c61bcc0de406d804600340c583a3089e0454036844f01ce2ff430a86b71d1e2e0c5d1878509b22d4a073c3990d8e113c03a847f0f5e1f0429e84bf09fa039c7c8864916d1039e0dd83f917322b5c5ce854116c501b653e86150e9a1d3c542877d15362a8431288d2804700340c5802300da2a3c22384550046039c0848a23174a1d940c78bc7177a1e9c4ea8e670c4e) (ReplayFast.packedGroup 6 0x1d403982a50156100a039c01d001a01d429787a1066601cc0d78459067e18143b6863b1d52179415c4073866614bc00e847f001a01d41e9810501ae1fe409f86c700e63a84086422580a60892160c72b0581116679b800d05ea1e72229c14d01ad113e01c89aa88831b5c369802c886b243c014893e8867019c017442d84c60d141d7437186e20b32022c53f008a260c7e9886688572d9456389ce871b2d944e7838d164502fe05f84cb1541003e19f800e844b003411284530441109e68082d719b5106e392871908310b066268c35058a309215ec7af0045058e0b18e3c820b0af4160407388d601cc16b810508d5100e06b800c82c7058c64882db1bd9058e16282c31985009e213853b004e109c006852f02c6035c0a682f38c7618143cf4163804e106c0064027884e003403a801d03fa06bc21583331162009c01182b90e461c5c19f8418804f0ccc29781fb001a01d43d082f5067e0bcc36b81630c7e121c15c8019004e1fe420188c8885714bc00682850b1a1b1c16c87f903aa0ae420a833f0f41109e0068075084e0ab41524427801a109406b80ab801a01d401180990a7a13f415680aa884b003420fc7af0837008c06b40bf899602fc4bb44199992390c16a8d9a882f06fc3708afd09451056237816103ba1842207c21308de079c0b0410d821a170a206c00d06660aca205c02b14f110264ed8caa81cf039c3cb421d843a087c00d85a2857b102416282bd1b0d10266b082d71bd5025620489a50816282c0028094881710244d2802b16c2008c23f8eef15851026531809503ce282c5a881dd15850ff606e81d080ff175403f4187898e061a0c9c71103250fee18e84ba87e3001402d43df808e3e0a15ac1f907bd026604c802285470ad4151406f80de00321f5c2890d4908f611e894e87cf1a3446188cb054b1e4415243e5953600a45e543e3805225da1e3c465078e118a1efc0b300e200ba1edc06100661dda1bac27d06e90f6621884e887af01c4618436386c610dc1b043d5801a05521e2c539078906560ca81d0878b0f1454a43c988220ffc44743c589262a3a159c2b312410ece1598a50875b0acc24643ab85663a6a06fc2b301bd025e1598096834b20c40d2400d801a0692107c20f03490ea615986a881a30acc06843a38566146a1d0c2b31e390e5e159892e80df0acc0374395856623821c9c2b311490e1e1598a308703254c0d24375856625ea1b9c2b315590dc615989a086d70acc482436985660e1a189c2b30a2d0c3e159841a861b0acc7ea430b856621fa184c2b30c610c1e1598ef0860b0acc405430385663e6206dc2b301b50bfe1598f1485f70acc78f42f985663ab217ac2b31d2d0aae15982aa85e70acc60d42ef85662142175c2b3115d0b9e1598e9285c30acc62542dd85660f1216cc2b305f50b4e159847c80cb0acc03242d185663b5a112c2b304490b3e17381a4859b0bcc0d242c985ba069215fc2e103490a8615081a4843f0acc10f42218566088210ec2b304390aee15983a885730acc1d542b785660eb2157c39703490ab615986ea81b30acc06c42a985660aba153c2b305590a9618781a485470c240d2429d860a069214cc3a103490a561c981a484c30a740d240cd819a0692067c0cf034909660248051186e091e0d48d2a826b1d4409a82bb169238ba122cccb19861dd4666422b848a08ac7064245856e0b446f64215831603e610a80f9059e0b4411fccb7199617b463640f981f20b6c5ad422b858a375a111cf13108108563a8896905a634ac71785ed1c8907fe787820a803f007c4104163803e058a03cc01f00f106ae00f847a832b007c3c64179803e2de207ac01f01e905be00f86fc8213007c2534031803e19aa017c01f0061008e00686eb005e062c0ff816f02f2008c1ce81090e120da403a8005001a069463981ab032a1b845eb80b917bd07fe0bc802302120da40028a33147202e451541ab97d22f8c63986e10a3106566a28e4307aa0714664410980460e94084800d0046179437583a50d8e189c0178005034a06ac59486b5032a2caa0d5c6b70356065426841ab943e28aa0cac5db0dc239aa017c023074a0e74006802f02f206540d585e50c4e1b1c1b981610a121bac7358e7b0a66394c0ff84e514d63adc53641ff948a176c52141ab80460e740ca8179005e0e941b4800d0a121bac38486c706e6058473b86f513d5065601183a514ad05e60bc8022805f008c01781798a761fe2017c18b000a27bc30b8023074a29641ce8369001a069454e80810d722a8c2dc85db0dc215fc3f588c10e6e1cf437885bb0f4a179447b863a8047008c55580230666295c0118333001a069401785e70212142437583811c1601b658c8aa0805f008c19980050d8e0dcc0d58161153627b4708853100ea37ec00681a5010230b43b1841d11b22064348817904c2089c0ff82d71d6608fc64e873505de04f47ac40238666062c03a8005001a06940178a03166205bc011853d0ff22ca459581db0b022ae44458c1d111a211c2558b1c80470ccc0028a03166200340d2853100462c442238b1503b62ae4760862716122ddc384836f0ad900be03a8005001a06940178a2f0dd6128c1c08215038637f2017c02f0ff201d40c5816f066601b2017c18b0c2e05bc0178005001a06943d280230dd606ac10a8b99088e)))) (q (q (q (ReplayFast.packedGroup 6 0x23bc568411580ea0b5c01c8ceb1a7636ba082ce3705ae3642012c02b01360cfc03a87130e520414157823f022a00940f4410580ea0cfc04d802b0e261ca40c98339067a04941d881048327003429d823f022b392416b8d9e8057026c19c833d067e049408a81930056039e01383b0805708fc03a839d0336039c20c85b30c823e1c0158b8c83370e7411f8125029200ac58681eb039e09345a7819a839f366c0e78cd883d7301c62881cf8b66066e2e38b8c8327026c08a823f06720cf419f8125067601d46c78e351c9e370c049802707620524622851d049a2c3208ac33d067e003415782bf020a33cc65e811b039d041600681cf0bba177c2ec8b911d4e2e5204dc339067a0cfc09281150326041415782c9057e0de404d87191992373c680811f049e262a04dc6751ce2370c6798cbd049e026a082c339067a0cfc0928115032601d46af819b06f20b540f58e711b8632f438b824f1ce6041429d820782920ec20f5c37900ea106c38c872d1d0a373c29d824f07620524082419b86160dd42ce8886832701d419f8d5f0e4a064c16b82db06f20eac1f24193867e1c9419e870f19ea0ce46e280630d3a0c441648379049e3024103411580ea0cfc6af8339067a0494188819b057237047368cf100c6064c34f853b03d60b2415f8d8d197600fc33d89ab041a04544008f130472108422d81b11a7a102a0f5c245075607aa15cc71319fa0ae416d82450756331215cc2c9057e365c662803f0cf616a4602820c83370ce419e833f024a0cec7358cfb1ca639dc38e8e7b0a76066c15782bf1986047c0e7c02b1369066e73b8e6b00ea357c0cd830b07560dd42ce8e611986073c2d385731721066e38e8e7b0a760ec403a88b10292066c28e8b0c824b01d4124828505060e6c13b82951abe041445881cf048a39ac67d8d951cee372409280390b6626ac4dc866d0d023a9445a8e60820b0de416b8675057231140828e71089e33ca15cc67505ae1c642138c5100be049401c857703fd091616b8382839f31340018713189d036e02a80da817f09dc1d84027817e00340138333043d02fe15e800d08b202fc1998394817f01cc03a84590d261a3c344800d06161944327802301ae103417383330a5e0ae405f8e7d069613fc38181d518d23e5420a82c11d02073c68240bf83161d3c00680d705c202fc1224459803a0af422c80750ca201cc011800d01ae0a940d782d9042701cc011846f02c210540f3862f0425116603a80730046003406b81fc884b179c2ab42f597aa138c57740ef87660bd4152400981de0024078440d9186085215ec01d081a109400e853b001a01d419982d105660c4c10a82bd1299085610a800c85cb1b5c17244539bfa10be71e871b1c85109629d8075003a10940dc441f80e23daa1fac7250e6237f21f9c3f307ea35fa206c075001a14ec20f82a487f31e145dd43e5997a32ec3878cbe87a71e6c77e8db6879b016c51043bd864e07821ccc28307610dbe03085750076021c1b78a0f0f950e0e6c687131b2d0de61bc87250e32366a1bccd8f0e1e3642039c7af00e50c3e35a86190af10c0614a821a85fb196c32982990d7d0bce2f689de85470a141d8410982121e8a10bc53b050a11720f4c53b1f1d056e014837914e5043e0f4898e81ef2e3c54a815b17a60e64236817301ee0dec10b849717760a8c4e785d91a7e060c4f28a010cee0b7c0878c1e85472f3454a8b8f042e125c5dd815b17a61b2c445870b01ee0dec0b9846d073217442578d3f07ca060c1de86770f4a126a10bc15b17a603dc1bd846d073201d471c85d11799056e0ad80f717a5056e5c78a9500ea0dec5e9839908da05cc10b8a2703063a24697815b0af5085e54a8173042e0b7c51283f10bce2f343fa8bca842f1884365888b0e16173433b8bbb07f22e9c4ac88ad0aba1bc443e8bcc82b72a5417682fc81ef2e3c54a86cb0e9e2224469821702b603dc5dd87a507f23e7c5d38b2308a20bca10bcb8f0e9e2a540b98399152a1ec41178d4f0546060c3e089ce81ef0e645c7874f152a05cc03a815b1776125c1fc8d2f174e060c683876f0c4203da0adcb8f152a2f4c0ad8ba71d12085c51387a50cee1f04180415b952a0bb416f815b06021f043d283f085e700a451382fd0052189c4db42a380522e3c0b6849717762f4c10b8ba705da26a211fc27f061d08762188265043902de05b80b3054508ae40a87e51dc508960fb81fb0059073e0e681210b79071e24e802909ed06fe1bd85d507c9058e78180a2826b0e0c4e683cc825710bc2188366821b25d44b5410382060742082cd5505ae370a055c53b056d026613b82850d2d01ce00680730666026429787a101560dfc2298073001a0ccc27c80990a5e1e8400e847f00ea04d43fc8005020a04ac36b83ff18d2122c086872b02c504d6039800d06660c4c0c584f9013214bc3d080ab1186103400e847f00ea0ae427f870118d217a430f84890f3e18242cf82e707fe043423489c9047d04360e381cf09ae06fa082c073001a0ccc05580990a5e1e8400e847f00ea1fe4002839d0bca06f41c3810502c6128c0df81db09ed0416199872a8157026429782f28133003403983330626230c206801d00ea0854006807306660c4c461840d003a0dcc1128651080601d4006809907661fe40c5872b045604d46504073803a) (ReplayFast.packedGroup 6 0x1ee03a8dfd005633b4045807b01b235fc01680ef0cce00e40238c3701e3354471740ef80ea149c2908e471c560d5417240d980ea01ec045802b19da37f406c8c3702b2054412886c1059e38bc6f2803b1f8e1f2c66e856b04fe247206cc08b05020dfa03dc075011637f403d8251049630dc17f8d7e80f701d40458dfd005633b403d8c3705fe00b4152844101de0be40a5881d06aa042471582bd0a4207341448ab080f701d404586a1005633b46fe831d00c6045c03d815902a21b04717803b01e2020c0d381a91a560dcc6bf802d088203bc34082f908ce0d547158521039a0364400820b01ff0f840c140d98fbe213c06c40f180ea022c015807b02a21a846768dfd063a018c08b87cb0fbe213c1b9802d088203bc17c846706aa38ac29081cd01b313ac078878b0b621c0a045c075005633b46fe831d00c638f46a088150fca045c06c8de5016203b42d882530d3a2e1c0dc802d00a63c4c41387d1101e3bb40db8e2b01fe052c61b872f1c8e1e6c09e8391052e078c364808b0e06193c11f413d80ea052c61b80531bfa38f4129811706de38bc34a842481ff01d409e8dfc81b301d46fe8e3d01b230dc07f813f829604f63988e3481ff01d46fe802b19da350440a87e5063a018c08b8cab015a0fec07485b1039a38ac1aa87090f361cbc72340d980ea01ec36b8dfd005633b46a0880f1006054405a80d90a4238ac1aa82a711c616ac6bf40d980ea02d40158ced1a823c4c4138253063a045c1c8836f01b238ba015c075022e00ac6fe80ff028a050461b81b9027a04fc30d835706be0bbc2e0882f0d3238f47158db104ba1484030831b053d04fe03a80ff028a30dc0a08cab006a00ac1528dfd022e390c229868910c236c400981a916b234aa009c25100c20c7c009413d80ea03fc0158141037237f4723813d0e3e390a09ec0751c8e0d5c3978e3c81ff01d40158dfd01fe230c01682a500aa04f409f861f1f463b7c3278687119e10ba09fc07507cd03fe0158109057a050c07f861f028e07ac09f4147805200ac08482bd179904fe03a802b021238d46fe87211c860af40a180ff0f621e6c30f80291c5e169c2e88cab027a3e542cd81d315d503fe03a8e3500560fd471e8dfd0e42390c7178109057a1e9407f813f0799050e03a8e3500560fd471e8dfd0e42390c0848143028e03fe07f80fd1a65051e03a802b021238d46fe87211c860fd471e81431c5e0af409f84731441050e03a86a1057a00ac6fe81430f6201d415e87a50f3638ac2908812828701d415e80ff01fa066c40d88cf1a263f242fb8e2a827f01d401585730ae230dc71e813d0d8e0a04152410980ea38d46fe87331c8d00ae03a81471c6a0b140158e470ff21b1c3968e3c805701d416282191afe042419e81471c6a050c61b8117027e14ec71e82bb04b600ac0308db106ba357a09fc075058a08646bf8109028630dc09f8cab006a045c6878db1049a0b54320856b11021f2c3e68f131006081474683e10c7a08dc210821685ab163416c42c58212051c14c82ef050a0b0e03a8d5e84f709ac6d8421980ea042409f8cab028e38d40a18c37104a0b243868db105b201843288659043238bc168827b1abd086603a82c5006a045c2b980850f9a21647d78edb1c79042603a813f1956051c71a8143186e045c0d781f705860c44157839b06960d0c76680fd068e0b446d88e2b1c5e07842d38e3d0d12086436c848902121312161c075028e38d40a18c37058615ac2bb86411c790b0e03a813f1956379405781af028630dc01a81471c6a045c16182d51c5e16742d3886104f61a246d882c500c202143e683bb018e0b5e05d82ba85ab01d409f88c3035d0b1603a81a91a5609dc7b742c380ea06bc1618ee71c5d0b0e03a8cab1c6a169c54c802901762f22160c07504ba095c71e82fb1afd0ae61898d2a848b01d45a28e350b4e2f8403a891508222d2472240d980aa036211fc0750ad615d42ab8e2e842b01d4128825d1b62343c71e40bb857a01d40068e4700e6008c05d87a712f2035c20440bb80e6008c00680d700ea01cc0068e47195602ec0b041eb83b600a402d87a5144e18ec3fc87c1031a173430a852c83d301d41d640e3870a038a049cba90d5e024a0e7c1cf1be60b6c64a41cf85860b14666419d80ea08520cdc3c10e11064e02480b3086504960358e20822b165c21d410584fa25fa04dc321039a148456440938af62a52015c03905c5009614c82af07a9000e03a833f013600ac0128003001a14ec11f81050e2238ec16b8d9280070094015809b06720cf419f8125067601d404982c9057e000c71b8e511b2232fc33d803f041a20243eb81151cea147c5c7411583d2190410b819d0c4615ac2b3854d0d7e1a1c72f400386221c4408a867b000633e462d81e90c82085c01f819d0c4615ac106856710121afc3eb86870a9a33ba001c67b0e220c440018cc11b8e00fc031869f041a200478989110471000e33d81e90c82085c0ce86230ad6000c642803f0ace083435f88090d0e1f5c2a68dbc8007085c21086410622018c34f8b5f0472000c4078fd10b1e200c545820c822b31ec6c98cd71aaa07a4320821700c61a7c0ce86230ad610842b382390d7e203c34388590a9a362a049c12500ea1b7c11f83b10126052400181050e2204546c28d9319ae35ec0e681e90a3a)) (q (ReplayFast.packedGroup 6 0x1744330408d80ea0084040800d000e24a461b408180ea00840038c37029e38d4124800b195600ac67682e705fe0b4471e8e2f0df6070404d404580ea00840038c37029e38d4124800b195600ac67682c905fe0b4471e8e2f0df6070415c400780ea09240158ced001632ac056802100be00d40038e3d0d1201146f282c9104a1ed41688307044236c47218e2f0032015c0f8869f0a7e34ac15983ff1c8a387c33e815f0e82212c3ac86c9106a0fb4154404580ea001c71e868904922d646958045010239142f680d88103104c18a404580ea001c71e8689049221346d88b591a5600840228081011a0bf43aa408d80ea21346d8868916b234ac0408f111c5e0084157802b19da0c9c04a800b195600d402f80ad022e391433e808d02d6030c3ec886b0aa221cc2a7408d80ea14fc0f9802b19da002c65580ad080e1d6443388230a9e0bdc2b5891d1c85020603a8021055e00340158ced064e002c655803507c20ffc70f815f0102192c49680c90052023440f408182be07cc01a805f015a101c3ea81c1091d011603a80071c7a1a241248b591a5607cc0058cab006a00ac676805f015a00841688307056638bc1f083ff1c8a14fc70f815f080e1f9c4338177010203ca003c075001632ac01a8249005633b4056802104aa36c44128de500ca00ec157807b1c3e011478880951c5e14fc3398575000e153c4338ee51fa60ee4149400780ea3c44717853f00420abc0158ced104a37940328095001a001c03d8e1f03e6002c655803500be02b408b80e31a5606cc0c28f6e81c7057c0b98870808b01d4010802b19da20946f2803b055e01ec70f8411082634ac722815f008a03664618e2e808b17b4022407b87fe0f6201dc07505a20acc1898e2f1c8a34ac2f6804502be387c1ff821c801701d4010802b19da045c0a4814d186e38d402f80bb001624241668e3d007601ec1248255057636c41ff833905a60d146f284690ef2390a03dc0750042052461b800b007601ec01b809b882234aa03dc0750042053471a8149186e002c4848e3d0aee0b3405d802b19da017c08b80870f963c4c03d82bb062221946af83451b6101ee0108277001500ee166837106160c1404c83aa80673b646d8400b80ea00840a48c371afe00e40a68e35005633b408b803300760c4403d800b1b62026c6f287930676390c71585b31db2073440a87e50011026e03a8021029230dc01c803300f6002c6d88311017600ac676805f029a38d408b80b1013638ac1a48c991c85026e058803900be06dc0e6863d01d21f8c7688ec30f9e082c118808307c210840d3845a801701d401082af062200ac6768149186e017c0a68e35022e07e419c82d3068a37947158e43016207342d9849501d211a43f1812b0f9e002c04185c904b206ac55a407b80ea008415780330176053471a8149186e00ac676824d04b636c471e833905a60d143538de51c8612542338469025608ec63083b708c500ee03a8d7f006602ec0108149186e00ac67682bb057e3794032803b02a9019603a832f064e0cac7218db1127238aa01dc075049a096c6d88e3d1c42190478c861f034500ce03a8021029230dc01c802b19da017c0a68e35022e09241cd8299050a0b0c13582f91c7a36c46f2869d0aee00cc75c402180ea00ac67681171bfa00ec72180650042092404d8db11db2203c40180d900f635fc01680e3186e0a2c01c83db0ad601d405a87211c6a1b0471784dd054e080a071c07501c503be3908e3480f701d406c8021049200ac676803b1c86026c6d88ed9102a1f944078eed00c637f4191811700f6379405882f701da16cc71a827f0279036603a80d8813701d4010803b04e6114a010c0750076114c03a80211b6201d404d8c3701c737f401d8e430e4238d40a580d9854a01ec0dc409b80ea00ac67680651bfa00ec721832304a21c7c72382bd01c60f52010c07500ca00ac6768dfd0076390c19186a704863c3477c88610042194461b8d7f005a0a9c12b83d480cb01d401d8e431bfa00ac67680651afe00b415287210e3e38d4723814b057a30dc12b809b01b236c41a68e2b0a4207340ea8ab081b301d404d80651afe0a9401d8e431bfa1c8471a814b186e00e412b8453022e355c1ed409b80ea01946bf803b08a60a947218dfd0e4238d43608e2f0d02052c61b803904ae00ac676802d022e09cc6d883651db20f6c00989ab101e15ac0d383e109ba140440183b304050196015803b00ca0d8403dc0751bfa00ec721872108a638d413f808b1eda01ea045c2fb059d01ee015815080cb01d401d886108a500ee03a807b1b62019443080751c7a01d4032807b1b6237f404581b9027e01d4032807b1b6200ac6768dfd186e097401d835b1c56075429081cd0e5e391c15e8265156100ee03a8dfd00ca01ec6d8808b1bca30dc0158159013606e402981bd00761094717403b80ea37f4032807b1b62022c6f28c370056056404d86ab0e0e1b240de825d19da017c0dc80b1062e045c01d8575010e1f2c772829704ca0e8204dc07504ba00ac676805f01620c5c08b85b10bc603b477387e31c5e1f3c01d889681171aac1a8882f11c635347bf406580ea01ec6d886ab1bfa08940158ced005a0a942208351016a256c03280cf056200340ca808b01363eec2828e2a811701d403d8db1005a20bc01585e502b1) (ReplayFast.packedGroup 6 0x1d40d782a50006003c1368019867202ec1d7400f80ea35fc71e8675195600fc15280031b623b644d5880f07c2200c44980270731002e03a8e3d054a32ac6bf8003001630dc027858b05063b1c6d8811b049e02ec086400b80ea35fc655803f054a000c12d800b0f961f3478988031db22e142d58db107c209ac073400b80ea32ac6bf825b1202091c03a8d7f04b632ac48081a70232017c01f800311f619d405681ef00b2002c6d88ed91356203c1f0886302ba05fa005c0751afe096c6558119035e0a94001826b0672262419b83a71c55001603a86f1000a357a004c5c71325001603a8005186e000c6768cab1c6a047c2d986f1000e38bc2d385c713ad001e2c78640800b01d46768e350b6632ac08f80ad0de21c6471e800500ea33b46558e35023e000c71789d30b4e3a944eb400580ea38d43438005049209347868db0800b01d46768095064a36c2001c075001230dc040802b19da017c00280031c7a002c65580071afe00fc056811702a617340078019001a16ac3ae880110121f7c77087d1018e021c48081550ade15d40ed80eb0dee21ba00cc075001e002461b808105ae0082007c009001600ac0a9863900ea008414c83a5001632ac72387ad179a030454a400980420a0c03a8021029e38d400280031c7a002c00381af005633b465580ad022e00246d880951c860064012800e803301d4010800b000e06bc08b802b19da32ac0568005029e38d40048db1012a390c19f80031c7a018c6bf80190e120096012872d1c8d009603a80210016001c0d7833f000a00ac676853b0f360aec71583310049006632d864f03f600fc05681170b6205bc1d4800d1126200411787df00b603aa004c0750042053c0018064800b01d40018e3d000e35fc010825b049e30dc0468db0800701d40108003008a193c0028db104de090412180770876187c363400580ea00ac6768009186e017c00180450d0e38bc29f86851c8a19b4328800b1956001c6bf803f03de06bc0568021049a026c401886318ae3b245d0815d07c20a9c695809900320aec002817e813701d40158ced001632ac0038d7f007e000c022866d0d0e38bc0048c37049a026c71a880f1db2390c2f281bc813715cc2d387d31d69002603a809b0012390a04dc02b0042000c0228287037a3a8c363400980ea000c02286871c5e002c6558021029e38d42d381251b6200ac67686f1066a16cc5b78f870c81000e03a800b1956001c6bf803f035e00ac67680ad0042045c18882af067e0cec19c8e431c5636c434f8063010230dc0a78e35039a02542d9800904021f8c3f080031d860eec11c84231c3e100469581c1018a169c078408180ea00ac676800b000e06bc01083391b62018c19d8e2b067e390c1888d7f195602b408b8057849a08ac76e404580420a1403a802b19da00841928db100c6002c65580ad022e011461b814f1c6a0bc4721869f066a16cc076871d0fc6391c761853b0c8208e404e8d6c808b01d40158ced00420c946d88063000e35fc0058cab015a045c12682f11c860cd476c88150fa21f9448080e9039a078c715852f160900ee031833518fd001e03a8057000e1a2443080451b61001e03a8057007634ac0108e3d01b201d402b80e3013600ac6768081186e001c0058cab0d2a38bc2ba8eb50f9a21647d785e51c69015e03a8109001632ac0408c37006a00ac676805f007634ac02b8007015a008408b8311055e0e6c076822105a21f8c3448e2f0f9e38f42ba8086821301d401d8d2b004216c404d80e3055e0e6c18940e380ea390c0408c37001632ac0158ced022e038c6d88045066a1a543448e2f03c238f2071c0751c86001c010802b19da098c412884d1bca38f4197891b1c8e14ec0aa409b80ea00ec6958021013606f406cc0451b62098c7b740458042036414c804481b301d401d8d2b00ae1d2c010409b80ea020461b803b1a56015c0058cab004200ac6768117055e0e6c19f834505a208846f28db11c5e1a241de8e3c810301d4003802b19da002c65580ad0042045c0a78e35010236c404a8e4301b2026c2d880e31bca0424157834905fe38ac0eb8e3c821301d401080811b6209e402240e3957e0cfc3278ea881b301d408b802b19da002c65580ad000e00840a78e35010236c404a8e4304f20c4419383311bca38ac16482ab075213cc15d409b80ea00ac67680811b62018c003800b195602b4010811701da1f8c3f08ec31dda08d4322869d1c7a1a2417f8abf052e379204ac063066a3262040c0750042053c13c884d00c900ee03a80210102098c426803b011b053c032c9031abd00ee03a80210102098c4128de5000e00ec03a800b195600ac67681c100ca293201dc075186e00840408263104a213471e8de5005633b401d82ae810301d4003802b19da002c65580ad0042045c6d88063010238d40a78c37038206a405d89010f963c4c3ef8ed91c860234188839b069208c40748f9b14a5023603a80211b6209dc022408180ea36c4005802b0b9a054c03a802b19da002c65580ad0042045c13c81c1008a0abc17f82d11c7a1994717404580ea02ec0038021005633b415d815505921552003c075005633b40058cab015a008408b8007186e053c71a80451bca0204157808d1a5600f40e080c30faa3b943ef82f71c86240c6d88063064e03b407485b10396))) (q (q (ReplayFast.packedGroup 6 0x36c41a1882516720d6403d8de50c9e38ac70f848508d207cc36780af1ede0cb44d3829b125634ac03e802191ea207a009c0750492000c0098dfd00170b3400583b0802701d4029824904ba094471e8db10d122dfc0388f05056a2d640d0400780ea092400281f70006019c02680a5000e02cc0c9800f1bfa008471e859500ea00141248007001e37f405981f7032600840098e3c804301d40018249009a3d7c0cb8067014a188c1298db106b23df4516843b0aca17fa009c005000601347af8067014a188c2c38b1a801f02ec10382cc800f09240028003000e004c00780751956001400380130492000c05d83b1059237940578e351b623c244118ee100ea3954695803d02663ba2009c0751956000c124804d1ebe019c05286231bfa06e406a8197002636c41298e3d0b1e09147174013869e0042003c0751956000c1248005009a3d7c03380a50c4616542c28e3d000e37f40dc82531b6210ec6ee400780ea0924002800301760ec41648de5015e001c007c343167208f477d400780ea0014124800301760ec41648de500ce0134052858b1c5e15ac6d88f09122a395440f8e45117a34aa002c0751afe0014003800f0492004c61b806700420a9401981ae804301d412487271c7a093c01f401380ea096c12b824d0055003e03a800f054a00b46fe8225000a000c02180131b62107c0108193056a30dc0288259026e2fd44b34021883e28b41e88ff1111d004e03a80130042011461b402180ea003c1528dfd000e35fc3bb86d10041011603a800f000a0a9405b800310e9010e03a8013001e0a940168dfd044a001c0028d7f0de20c441a7835304c236c47158521008630dc0c98a2d008a203c40182031c5e1b04229404580ea000c6fe8521008a010c61b800d0de208cc0238ab10512114a023c1dd01c1011600683911302271c41584d71d8608ca021c1371a91004e03a8005001e0a940168dfd1afe000c0218e2f008e1a04022834f1b620dac61b8777026e203c0098803034e06a410580ff1a55011603a8d7f0006001415280431c5e011c0168dfd060603447b582ed05ba0bac1d18db104b230dc09b8012801f011400780bb00060ada00cc0750d3e1a6c00c400f80ea0114001800f0f2a38f2007c075001a003c61b8d7f0b5620243e8804f008a000c1d7827b00ea32ac09686b51101013e03a8045001e30dc0038d7f009e003401082bf100237941118db104d6000c1d7404f8006002c15b404580ea35fc188800f186e00141a18db11dba203c40180390006001c19e81af0042010c717868104160f8401388150fa23794367869f008a391c38b8e3d050a0c32022c0751c5e14fc42c880300c200e40f780030f4a14ec1518e3d0cea2e142ba8983109202243b08f3c80870154175400f80ea02ec00380051afe000c72a8283073234ac02183af06860cf46d88de504463db440088931c79001e03a80050de2003c61b80450506001c6af404580ea1112003c0751afe39546958043000602ec1cc80071c5e1a0401981af0092120c1f5856b043639141f986ff01e500ce05d8003067a0eba015cdfd003338f41468db0801f006403a8033001e37f471a80051afe0a346d8824d005601146f2402b849a003401c8223005620040d3820507c23e3a022c075050a003471a8003057e32ac097810c806701d40078dfd000a1bc4001801900660cf4142806f076100ce03a8003035e0a1420183b080570ca476e88150fa2018404485df0105006603a8f40801f01d4077400580ea003c6fe80ef00ea33b40078dfd003230dc0918d7f04ae00e402f80050056069c00980831b621f344018033004100ae03a8ced001e37f400c8c37024635fc12b8039000a00b405a800312ce00ac06d8e2f0d0200cc6d889ab072601d40018d2b02e2277a019c075001e37f438d8e3d04e601d4001871f06d20af4723402b80ea37f4091825700be0c8c37880211002200c78988290fde0e446d8845300ea37f429087ed1c55008603a85ab040638f43608e2e803301d40078dfd01de01d40028049001e00b405a8dfd19da35fc00180191b62018c12587ef101e200c0108203176a38ba010c075001e000c04b401980ea001400786f104ea114a007c075000a33b46bf800f186e006415f8de505ee207c76180211c6a00cc015803f84e236c2019c075049209b4019402b80ea3b64012c24f1eda38f2010c075001e30dc0028019057e1c6471e82870176012400183af00423bfc763858702290086378800306ce117c49986410872201200cc075001e30dc00180bb0731003e03a800519da35fc00180d700ea0afc6f280b1065e0bdc40f88231da21f942d58e3d001e080c71786c11c6a16cc3c7400f80ea0afc6f282f7103e3b442d58e3d065e002c01c8003049a36c4353800f041a0f7c33f8e2f1c8a1b0418089491c69003e03a824d1b6209243538abd1bca0f8422e843d086e10c42348495190638d2005c0030805001603a8ced1afe32ac15281af000a002c0078c37017601d408c800300323eac6d883351261006603a805f023202b4188833b067238ac02b8db0801f01d41528d89001701d40d782a51afe000c71e800b0492093c00c8db0801701d40058e2f1c7a35fc33a8cab007e06bc1528003001e30dc08c805f0aea3ad40ff8b9b0f960f8478980271db236c419c82b6801f) (ReplayFast.packedGroup 6 0x1e03a8e22800b01d40e782c68007067c1a38a2c8003000400180bb000a273a000c0750176001c03a8003017600140008e4300121eb44e7400b857a1ec2004c6471c8d001e7158075000614846fe8007056e0ebc1248285050609ac13b8e3d186e36c46bf869d00c200e4449867510022d7c78984c90469001e03a85211bfa00140008e4306220d2c1a2833f19da36c46f281cd00c602c400380e90fc61f847618eed01923d2432284c10471001e03a80011c86000c1848ced056e0cfc6f283451b620ec41248005170e1a741518e3c800b01d40028dfd001201d4003800b1ad633b2005c075000a049c6fe400780ea001c0028dfd0002390c65581b9023a19e46764009826e30da003c075000a04ec6fe4005817601d40028007186d001603a8005025a32aa003c075000e33b400280011c86002433c811104f206ba004c075000a32ac0998e34800f01d4002811b1955001603a8003000a001c6768121073230da003c075000a000472183971c6a04e41b58c36800b01d40028db10002390c0038c37001238d40948ced0696000c14183ae801301d41668d7f0002390c3c98de500060024676828300160fa45da8e2f004a1b8a005c0750b2a162c71e86f91c5d0026033834b0b823082003c0750002390c0018139024238d4676834b0b822822002c0750002390c0018903186e02ec002842d000e0484676400780ea1aac59d861b035d001603a80011c86240c49d8c36800301d40038e3508860004001801304ee0012000c075000e38d40058cab026601d40028009186e00340008003001e09e4086400f80ea001c222400980ea001c71a80091b62110c03a80050592003c6f2400980ea00240088dfd051a01d40038e951c69004603a800701dd002603a800b1956001c71a8001000a1bc40018ced015a16cc08f803b1b62002461b805f12ba379416484428013099c004400b80ea001c71a8005059a110a003c075000e30dc0058dfd026e00440008003021a01d400580050de209fc229401180ea001c61b800b1bfa000400182bd026e391c03987a70666265a003c0bb000a09f403a801100ce002c00381b90de21c9c229401180ea002c00381b9007e01d46768dfd1bca0c643678001000a1bc400182270d3e0d84337827d0029001e03a800b1bfa00040028011059e32ac00b8db10d3e09f400c8ced18f20474056880f0776001a00cc075009a09f46858e4500061acc7af858b036238bc695813105e5005e03a800500161bc4001826908a50046002827d002100561b68988802301d40058dfd002204c40938cab06d633b2008c00100060432005c0bb000a002c1648003017d002e03a800b1bc9001e03a8001000a000c4c78029000d003e03a8001000a0b345cb80af1955002e03a800b186e001413b807501760004002800307620b34655812d0219002e03a8001000a07dc001804d04f202ec00783b119560044676811b12ea002a008c0110052043a008ca5312d607940c483af068e06aa005c075015e001417b811b10463b84003c0c300823b14717400180ea09240018011001602ec1d8800719da00141648de505ee208c770800f195602b408d8015000212e4061401580ea0924008800b0176000c0038ced000a003c655811b07620b246f2832f05ee208c3f280ad01d2072c28889ce801701d40088005002a002c1648de4801701d400280110492001c676800b002a30dc65580350232017c00180b1065e0bdc4ae881f104616c42d987cf1dc21f9471a848f01d217a42b581db010900561248003002702ec1d8400b8006002a008c075000e33b41248005000637f40098011186e017c091825d058223ec71e82cf07021a245ac8de507fe34ac0f980b105ee387c01b8020802301d4002801300a637f40038ced04921bc4001801108e2029c6d882531c7a022c2ca81631c6a171c1f74011800a004c001894d00ea06d41248003000a004c02980691bfa001c3788de5002a38f41298db100d600441b18f7c802b01d40d88d2b036a092400180050026014c0348d0b1c8a001c676868905f60fac17b8b130d86207c717856b1179004e03a8005002630dc026800719da37f4655811d0492000c00b8019020a3dbc1f083ff1a56387c0e0815f03ea00f408e88fb015a1dac3ec87e9002a05d402e81a70145006603a80050de21a24229401780ea2454124800306260b4407c89de802701d40038ced1bfa32ac08e81b906460924002800300be097412880351c7a36c434486a70fda2d640098221043e0df400b8f05088e273a009c0751a5609240038ced195602b400281f70de2000c006893104c20a84018801307fe10c405e401380ea38ac00188fb1c3e07d40af88630fc203a40e581350e861d22003c075049200140038c37002600646fe82150371006603a8005000e30dc0098249005623cc03a8003000a02ec1d88c37051a36c403080191956196c00d8311067a0d1c6f28e2b0d9e02bc14b881f1d8608e421084231c3e0ffc55d8d42803701d432c80050d1230dc1468db100c232ac01a80331bca1b3c0578329005a006a019c387059100b600183ce803701d432d868916b234ac1468db103e2000c01683ff1a86009c00d8def07ba08241e3402d80ea379470f848508d2057c14d892b1a4900ae03a8007186e00140098cab006a09240018e3d04aa)) (q (ReplayFast.packedGroup 6 0xfc002807100720004014800500e2141c0354005800200740148005008a000401485af00ad00160008029002200ec5aa80010052010c31080670ece007402d800515a6201c45c803101ba15742f3809d1f26054a008c0670002004440e81db00b5004600e8029006a01e40dd87c311d2010c1658768800301bc01b800113da078c0f6805b00e2189c02e801114e616bc226881d01fa2a140338a8f00aa0a3c3d58d7307160abc01885e702b2004c0ab4011806e00044f681ed00e2078c02d862700ba0c44008806702b602e4005803280230c4401b800113da07b403881e300b6189c02e803d1036187c2f38a850f5a056c37b8aa100da2aa40c787650c3a00b42f580090aba07242d088e711b100263198bc50c01001e2ce859b0d6215742144001806e069c029807103ca016c0cc800114e60ddc00f806900562a3c02884c30082019c01e881b0ad6013c3d68a8515421d94294816901520ed400485dd10b621740128017000e00440d680a10a2620dc3cc80ab0b06005407d83f703220062020c037003e01a40158a8f00a601c40008a7306ee061a015c00114e600dc029807103ca00ac02d401f800229cc01b805300e2079402d801f005719dc1048067097e00ac017c04900b900ae01b805300e2079402d82ed150a19dc03387ab000229cc0258aa0803f112c0008a73006e2a3c261805300e20ddc0f2805b03321884550801f007a115c02387ad004623e47b385dd0d6e044c6d68da7005636a200fc001006e014c03881e500b601041044001806e014c03881e500b6141c54780010046007c018802100ce1eac017844b150a1f0c4758855118900be01b805300e2079402d801f0042019c2838a8f0002008c1c4818700d1007e01b805300e2079402d801f0a1a2a1200fcaa1006e014c03881e500b6141c5478199020601bc260804d0a4a1abc0b3896101a6019c3b3801f033e0374085880700b9007e0d58199020600bc08380910ad20d0400f404d806e0004011805300e2079402d8507151e06640378009009a0f2c033404d842200da004c4210099000601b805300e2079402d8507151e0664081862108a2115c542806900a20ed403080a1009e05940008015052a3a2c0044061806e014c03881e500b6141c22b805100d211445428a8f0062008403387ab0f8611e4476862d094218bc06e810b0bae0172029c05300b6254401b40538332014c031806118ea29ca031c03700de00f440d80270ff21ab454280690f4a2aa40b48b0280c300dc54784c30c4e01745508067051e1eac1fe822c80a7189c02e8aa1006e19dc17682090c5e019c54284bf01ba1eac148404980162c9c2f8803080571e642c14001855a01d40004009826e04b4004401f82a215840384013819a01240ca400d83320744028817d02f60194037801f020e3fc422b8411008e00aa001c06300a200a40cc84570046187c029806117ea10fc35e81d11ad63df40068229007e041c0bc80030792004a03ec06b00e30f8c038400f8452003a03dc1db0075001600282f480f300141fc4077800a03da03ac005038d01ce002838c80e300144e7406f800a10d2035c005135101a6002840a80cf001412f4065800a0f12031c0050a950186002853880bf0014296405d800a0dea02dc00505bd016600289b680af001424d4055800a1332029c00517dd01460028092809f00143bd404d800a1172023c005075d01160028ba6808700145e64041800a145201fc00516d900ce3fc8030805b001404e85028043001401e8a95000a00f40188021005a273c0198a1b138100ce002803d16da00c4010802d139e1e9435a80f70f7a2e9c5e681e71866289c31081990c5e023c22b83d700461b1c1cf402d800a189c226837b179a2db40c686f702010086002803d00621ad407b80210082289c310803f174e00b4313896d08ae0dec5b680230d8e3d9c26a86f70452372c1e98dcc805b001401e8041144e00fc5d380f70062273c016837b03b210ac5b680cb006500b630c855f08ae008c4628eaf005901060028031007a2f340f389cf0c4e0dec23b8bd2807b1eb401e8029013d00fe2878208807b00140148aa90eca008426080310c32119c01f8093083a234446c851310f201044bb81ed13da010c1bd81d914e600f4550404380fe00ca020c00500621d94313837b037e157c7d3830e807f008401880290eca130420e88dd094a14a41c7815b089a25da01ec7650d6a12c422b85fd0c86008a010c03f007a00a433b80210bf500fe01e8029151d00f6002803d139e00845dd403d806a142c1048039807200ee0028a268073079c01bc005152900d60028bba8043001433b850b15b20084313881d05da07a40ea8b5701ea033c46784490dca060410784628067115c0114031933600145e5402d8d72177c2be4023800a008c52b402792da01e2011c029164500360e1800c803b0014117400d838a318a002c00500e6008a002c2bd08060074013845500e60014006840f0059001600e803108060af4006800500e6009c237816108aa077a018c333001a0acc20182d105d20c4c0ce852f0316009c22a82bd01be084c0ea8417080900b603a81fc805701d40d2402580ea0efa010c0751f91006e03a8e48803301d470e401780ea386a00ac075185d004e03a829c802301d46fa400f80ea368a004c075192d) (ReplayFast.packedGroup 4 0x80290006001403880070622004402e8009021618bc01c4009800200a4002807c800f00140388001005201ac0008029007e00140388003000200a400e80670ec601641048043097e039401740058006002c0008029003a019c002803f0dea001c02d86270ff20174384803100861da47ef81c30035001e01483f100f50016001800100520074002805d0c4e015a001c0010052000c03880070042003c0008029000e00c402185db0042016c30c800300e21da40ed803b07e21f0402e805f0e220402003c00300e2179c30f8001005201dc0378043001a189c3fc844d1036009c02e87a5007e011401d87690c66174437b8765031e18742f5802d000e00242a3855d127a2cf444486b111a6158a006c0010052000c038800d001f1e9402b400d80061fe40384003800200a40358001005201dc00180130089000e01081170002108400c8677001e0034001400f8842008430f8001005201dc037819902ce115c4b0802300e63d9c023800f007d00460008029007e0044000801d00ce00140388029008a176400a803500f206ec3e188ed0942005a00cc001005200e200bc6f30052010c43e85f9078500560008029000a01c40ee805b0a0e00e2008c001003a004400a805102d900560008029007e00140388013889600e2008c0010052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30955 : (runProg 6 (evenMask 217) (s30955,get4 s30955 0) p30955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h62 h78 h92 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,Z4943,Z894,Z894⟩,⟨(R u92 Z1336 92),Z6736,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2225 43),Z7662,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z161,Z3680,Z161,Z161⟩,⟨Z1031,(R Z5127 u78 78),Z1031,Z1031⟩,⟨Z1497,Z6945,Z1497,Z1497⟩,⟨(R u49 Z2532 49),Z7848,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z336,(R (R Z4116 u62 62) u126 126),Z336,Z336⟩,⟨Z1140,(R (R Z5325 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1609,Z7167,Z1609,Z1609⟩,Z2833⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4774,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u56 Z1214 56),(R Z5590 u102 102),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1866,Z7459,Z1866,Z1866⟩,(R u60 (R Z3078 u28 28) 60)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3522,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,Z5002,Z932,Z932⟩,⟨Z1360,Z6803,Z1360,Z1360⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7703,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z187,Z3735,Z187,Z187⟩,⟨Z1072,(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),Z1072,Z1072⟩,⟨Z1540,Z6980,Z1540,Z1540⟩,(R u113 Z2602 113)⟩,⟨⟨(R u16 Z358 16),(R Z4337 u102 102),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1156,(R Z5374 u102 102),Z1156,Z1156⟩,⟨(R u16 Z1633 16),Z7235,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u56 Z2850 56)⟩,⟨⟨(R u107 Z554 107),(R (R Z4811 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1239,(R Z5642 u106 106),Z1239,Z1239⟩,⟨Z1888,Z7488,Z1888,Z1888⟩,(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R Z5063 u78 78),Z984,Z984⟩,⟨Z1398,Z6863,Z1398,Z1398⟩,⟨(R u49 Z2492 49),Z7790,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3828,Z267,Z267⟩,⟨Z1102,Z5221,Z1102,Z1102⟩,⟨Z1573,Z7026,Z1573,Z1573⟩,(R Z2677 u120 120)⟩,⟨⟨Z383,(R (R Z4584 u62 62) u126 126),Z383,Z383⟩,⟨Z1179,(R Z5435 u102 102),Z1179,Z1179⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7284,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u16 Z682 16),Z4839,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1278,(R Z5731 u102 102),Z1278,Z1278⟩,⟨Z2032,Z7552,Z2032,Z2032⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1015 u28 28),(R (R (R Z5100 u62 62) u78 78) u126 126),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R u92 Z1463 92) u124 124),Z6902,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u113 Z2515 113),Z7823,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨Z1124,(R Z5262 u106 106),Z1124,Z1124⟩,⟨Z1590,Z7098,Z1590,Z1590⟩,(R u56 Z2750 56)⟩,⟨⟨(R u1 Z420 1),Z4734,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1197,Z5511,Z1197,Z1197⟩,⟨(R u43 Z1792 43),Z7415,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u16 Z782 16),(R (R Z4903 u62 62) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1307,(R (R (R (R Z5826 u62 62) u102 102) u106 106) u126 126),Z1307,Z1307⟩,⟨(R u112 Z2080 112),Z7598,(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z906,(R (R Z4964 u62 62) u126 126),Z906,Z906⟩,⟨Z1342,Z6758,Z1342,Z1342⟩,⟨(R u107 Z2238 107),Z7673,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z165,Z3686,Z165,Z165⟩,⟨(R u92 Z1035 92),(R Z5138 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R (R Z1516 u77 77) u125 125),Z6959,(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨(R u113 Z2552 113),Z7852,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z344,(R Z4144 u78 78),Z344,Z344⟩,⟨Z1144,(R (R Z5338 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1613,Z7193,Z1613,Z1613⟩,(R Z2837 u120 120)⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4785,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1218,(R Z5602 u106 106),Z1218,Z1218⟩,⟨Z1875,Z7467,Z1875,Z1875⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,Z5020,Z941,Z941⟩,⟨(R Z1383 u28 28),Z6821,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2308 45),Z7770,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z193,Z3765,Z193,Z193⟩,⟨Z1089,(R (R (R (R Z5181 u62 62) u78 78) u106 106) u126 126),Z1089,Z1089⟩,⟨(R Z1545 u62 62),Z7004,(R Z1545 u62 62),(R Z1545 u62 62)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u16 Z362 16),Z4371,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1161,(R (R Z5388 u62 62) u126 126),Z1161,Z1161⟩,⟨(R Z1647 u28 28),Z7260,(R Z1647 u28 28),(R Z1647 u28 28)⟩,(R u56 Z2854 56)⟩,⟨⟨(R u16 Z576 16),Z4816,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1249 u120 120),Z5671,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1959,Z7507,Z1959,Z1959⟩,(R u60 Z3271 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R (R Z5071 u62 62) u78 78) u126 126),Z989,Z989⟩,⟨(R u92 Z1441 92),Z6872,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u49 Z2499 49),Z7795,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z272,Z3842,Z272,Z272⟩,⟨Z1106,Z5225,Z1106,Z1106⟩,⟨Z1577,Z7031,Z1577,Z1577⟩,Z2681⟩,⟨⟨Z391,(R (R (R Z4642 u62 62) u102 102) u126 126),Z391,Z391⟩,⟨Z1183,(R (R Z5462 u62 62) u126 126),Z1183,Z1183⟩,⟨Z1742,Z7289,Z1742,Z1742⟩,(R (R Z2942 u105 105) u125 125)⟩,⟨⟨(R Z696 u46 46),(R Z4851 u102 102),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1283,(R Z5753 u102 102),Z1283,Z1283⟩,⟨(R Z2047 u111 111),Z7557,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,(R Z5105 u78 78),Z1019,Z1019⟩,⟨Z1467,Z6910,Z1467,Z1467⟩,⟨(R u113 Z2519 113),Z7831,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z321,Z3882,Z321,Z321⟩,⟨Z1128,(R Z5269 u102 102),Z1128,Z1128⟩,⟨Z1594,Z7117,Z1594,Z1594⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z459,(R Z4751 u78 78),Z459,Z459⟩,⟨Z1201,(R (R Z5530 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u107 Z1819 107),Z7425,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u16 Z789 16),(R Z4910 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1315,(R (R Z5852 u62 62) u126 126),Z1315,Z1315⟩,⟨(R (R Z2098 u102 102) u120 120),Z7604,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z921,(R (R Z4977 u62 62) u126 126),Z921,Z921⟩,⟨(R u92 Z1347 92),Z6784,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2242,Z7681,Z2242,Z2242⟩⟩,⟨⟨Z176,Z3712,Z176,Z176⟩,⟨Z1056,(R Z5147 u78 78),Z1056,Z1056⟩,⟨Z1520,Z6966,Z1520,Z1520⟩,(R u113 Z2556 113)⟩,⟨⟨Z349,(R (R (R Z4183 u62 62) u78 78) u126 126),Z349,Z349⟩,⟨Z1148,(R (R Z5350 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1618,Z7203,Z1618,Z1618⟩,(R u56 Z2842 56)⟩,⟨⟨(R u43 Z528 43),Z4790,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1222,(R Z5617 u102 102),Z1222,Z1222⟩,⟨Z1880,Z7476,Z1880,Z1880⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,(R Z5036 u106 106),Z957,Z957⟩,⟨(R u92 Z1388 92),Z6833,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R u45 Z2312 45) u46 46),Z7781,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1094,Z5198,Z1094,Z1094⟩,⟨Z1556,Z7012,Z1556,Z1556⟩,Z2628⟩,⟨⟨(R u16 Z367 16),(R (R Z4416 u62 62) u126 126),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1165,(R (R Z5417 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u92 Z1658 92),Z7264,(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R u56 Z2859 56)⟩,⟨⟨(R u92 Z605 92),Z4826,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1253 u120 120),(R Z5686 u102 102),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1996,Z7535,Z1996,Z1996⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,(R Z5076 u78 78),Z995,Z995⟩,⟨(R u92 Z1447 92),Z6878,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u113 Z2507 113),Z7805,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3858,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1110,Z5237,Z1110,Z1110⟩,⟨Z1581,Z7051,Z1581,Z1581⟩,(R u49 Z2700 49)⟩,⟨⟨(R Z400 u80 80),(R (R Z4668 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1187,(R Z5481 u102 102),Z1187,Z1187⟩,⟨Z1756,Z7399,Z1756,Z1756⟩,(R Z2971 u62 62)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z4867,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1292,(R (R Z5772 u62 62) u126 126),Z1292,Z1292⟩,⟨(R u56 Z2052 56),Z7566,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1023 92),(R (R Z5109 u78 78) u106 106),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1475,Z6916,Z1475,Z1475⟩,⟨(R u49 Z2524 49),Z7837,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z325,Z3886,Z325,Z325⟩,⟨Z1132,Z5276,Z1132,Z1132⟩,⟨Z1601,Z7158,Z1601,Z1601⟩,Z2787⟩,⟨⟨Z475,(R Z4756 u78 78),Z475,Z475⟩,⟨Z1206,(R (R (R Z5564 u62 62) u102 102) u126 126),Z1206,Z1206⟩,⟨Z1849,Z7430,Z1849,Z1849⟩,(R u107 Z3045 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4921,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1325,Z6231,Z1325,Z1325⟩,⟨(R Z2177 u46 46),Z7626,(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z4992,Z926,Z926⟩,⟨Z1351,Z6792,Z1351,Z1351⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7697,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z182,Z3718,Z182,Z182⟩,⟨Z1067,(R (R Z5157 u78 78) u102 102),Z1067,Z1067⟩,⟨Z1527,Z6975,Z1527,Z1527⟩,Z2575⟩,⟨⟨Z354,(R (R Z4246 u62 62) u126 126),Z354,Z354⟩,⟨Z1152,Z5364,Z1152,Z1152⟩,⟨Z1625,Z7229,Z1625,Z1625⟩,(R u56 Z2846 56)⟩,⟨⟨(R u107 Z545 107),Z4799,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1232,(R (R (R Z5630 u62 62) u102 102) u126 126),Z1232,Z1232⟩,⟨Z1884,Z7482,Z1884,Z1884⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,(R (R Z5056 u62 62) u126 126),Z962,Z962⟩,⟨(R u92 Z1393 92),Z6854,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u112 (R u110 Z2475 110) 112),Z7785,(R u112 (R u110 Z2475 110) 112),(R u112 (R u110 Z2475 110) 112)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨Z1098,(R (R Z5206 u62 62) u126 126),Z1098,Z1098⟩,⟨(R (R Z1569 u78 78) u126 126),Z7021,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u56 Z2647 56)⟩,⟨⟨(R u16 Z371 16),(R (R Z4508 u62 62) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1175,(R (R Z5429 u62 62) u126 126),Z1175,Z1175⟩,⟨Z1666,Z7276,Z1666,Z1666⟩,(R u56 Z2864 56)⟩,⟨⟨(R u45 Z622 45),Z4831,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1260,(R Z5709 u102 102),Z1260,Z1260⟩,⟨Z2020,Z7544,Z2020,Z2020⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,(R Z5087 u78 78),Z1002,Z1002⟩,⟨(R u92 Z1456 92),Z6892,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u113 Z2511 113),Z7817,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3862,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z1585,Z7078,Z1585,Z1585⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨(R Z404 u80 80),(R Z4692 u106 106),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1191,(R (R (R Z5497 u62 62) u106 106) u126 126),Z1191,Z1191⟩,⟨(R Z1781 u106 106),Z7408,(R Z1781 u106 106),(R Z1781 u106 106)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R (R Z4881 u62 62) u102 102) u126 126),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1302,(R (R Z5800 u62 62) u126 126),Z1302,Z1302⟩,⟨(R u56 Z2059 56),Z7574,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3375⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,⟨Z1027,(R Z5117 u78 78),Z1027,Z1027⟩,⟨Z1489,Z6939,Z1489,Z1489⟩,⟨(R u49 Z2528 49),Z7844,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,(R (R Z4042 u62 62) u126 126),Z331,Z331⟩,⟨Z1136,(R (R (R Z5301 u62 62) u106 106) u126 126),Z1136,Z1136⟩,⟨Z1605,Z7162,Z1605,Z1605⟩,Z2807⟩,⟨⟨Z484,(R Z4767 u78 78),Z484,Z484⟩,⟨(R u56 Z1210 56),(R (R (R Z5575 u62 62) u106 106) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1858,Z7453,Z1858,Z1858⟩,(R u60 (R Z3074 u28 28) 60)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4929 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1330 u28 28),Z6719,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2216 43),Z7654,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z898,(R (R Z4950 u62 62) u126 126),Z898,Z898⟩,⟨(R u92 Z1337 92),Z6739,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2228 107),Z7664,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z162,Z3682,Z162,Z162⟩,⟨(R u92 Z1032 92),(R Z5128 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1503,Z6950,Z1503,Z1503⟩,⟨(R u113 Z2549 113),Z7849,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z4120,Z340,Z340⟩,⟨Z1141,Z5327,Z1141,Z1141⟩,⟨Z1610,Z7169,Z1610,Z1610⟩,(R Z2834 u120 120)⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4775,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1215,(R (R Z5596 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1869,Z7460,Z1869,Z1869⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,(R (R Z5010 u62 62) u126 126),Z933,Z933⟩,⟨Z1371,Z6812,Z1371,Z1371⟩,⟨(R u107 Z2277 107),Z7704,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z188,Z3739,Z188,Z188⟩,⟨Z1076,(R (R Z5171 u78 78) u102 102),Z1076,Z1076⟩,⟨(R Z1541 u62 62),Z7001,(R Z1541 u62 62),(R Z1541 u62 62)⟩,(R u113 Z2603 113)⟩,⟨⟨Z359,(R Z4338 u102 102),Z359,Z359⟩,⟨Z1158,(R (R Z5380 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u16 Z1639 16),Z7236,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u56 Z2851 56)⟩,⟨⟨(R u107 Z556 107),Z4812,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1241,(R (R Z5652 u62 62) u126 126),Z1241,Z1241⟩,⟨Z1889,Z7503,Z1889,Z1889⟩,(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z5064 u78 78),Z985,Z985⟩,⟨Z1401,Z6869,Z1401,Z1401⟩,⟨(R u49 Z2493 49),Z7791,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z268,Z3829,Z268,Z268⟩,⟨Z1103,Z5222,Z1103,Z1103⟩,⟨Z1574,Z7027,Z1574,Z1574⟩,(R Z2678 u124 124)⟩,⟨⟨Z385,Z4588,Z385,Z385⟩,⟨Z1180,(R (R Z5441 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7286,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z683 16),(R (R Z4847 u62 62) u126 126),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1279,(R (R Z5736 u62 62) u126 126),Z1279,Z1279⟩,⟨(R (R Z2043 u101 101) u111 111),Z7553,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,(R Z5102 u78 78),Z1016,Z1016⟩,⟨(R (R u92 Z1464 92) u124 124),Z6903,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u113 Z2516 113),Z7824,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨Z1125,(R (R Z5266 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1591,Z7103,Z1591,Z1591⟩,(R Z2759 u62 62)⟩,⟨⟨(R u65 Z440 65),Z4735,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1198,(R (R Z5519 u62 62) u126 126),Z1198,Z1198⟩,⟨Z1807,Z7418,Z1807,Z1807⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u16 Z783 16),(R Z4904 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1312,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1312,Z1312⟩,⟨Z2082,Z7600,Z2082,Z2082⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,Z4966,Z907,Z907⟩,⟨(R u92 Z1344 92),Z6763,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2239 107),Z7674,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z166,Z3707,Z166,Z166⟩,⟨Z1038,(R (R Z5140 u78 78) u102 102),Z1038,Z1038⟩,⟨(R (R Z1517 u77 77) u125 125),Z6962,(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,(R u113 Z2553 113)⟩,⟨⟨Z346,(R (R Z4168 u78 78) u106 106),Z346,Z346⟩,⟨Z1145,Z5341,Z1145,Z1145⟩,⟨Z1614,Z7195,Z1614,Z1614⟩,(R Z2838 u120 120)⟩,⟨⟨Z512,Z4786,Z512,Z512⟩,⟨(R u56 Z1219 56),(R (R Z5606 u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1876,Z7468,Z1876,Z1876⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z945,(R (R Z5027 u62 62) u126 126),Z945,Z945⟩,⟨(R Z1384 u28 28),Z6823,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2309 45),Z7772,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z1090,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1090,Z1090⟩,⟨Z1546,Z7005,Z1546,Z1546⟩,(R u113 Z2614 113)⟩,⟨⟨Z363,Z4379,Z363,Z363⟩,⟨Z1162,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1162,Z1162⟩,⟨(R u92 Z1652 92),Z7261,(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u56 Z2855 56)⟩,⟨⟨(R Z589 u28 28),Z4819,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1250 u120 120),(R (R Z5678 u62 62) u126 126),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1962,Z7510,Z1962,Z1962⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R Z5072 u78 78),Z990,Z990⟩,⟨(R u92 Z1442 92),Z6873,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u49 Z2500 49),Z7796,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z273,Z3847,Z273,Z273⟩,⟨Z1107,(R Z5229 u106 106),Z1107,Z1107⟩,⟨Z1578,Z7032,Z1578,Z1578⟩,(R u49 Z2682 49)⟩,⟨⟨Z392,(R (R (R Z4644 u62 62) u102 102) u126 126),Z392,Z392⟩,⟨Z1184,(R Z5465 u102 102),Z1184,Z1184⟩,⟨Z1749,Z7290,Z1749,Z1749⟩,(R u60 Z2949 60)⟩,⟨⟨Z724,(R (R Z4857 u62 62) u126 126),Z724,Z724⟩,⟨Z1284,(R (R Z5759 u62 62) u126 126),Z1284,Z1284⟩,⟨(R (R Z2048 u101 101) u111 111),Z7558,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1020 92),(R Z5106 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1468,Z6912,Z1468,Z1468⟩,⟨(R u113 Z2521 113),Z7833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z322,Z3883,Z322,Z322⟩,⟨Z1129,Z5270,Z1129,Z1129⟩,⟨Z1596,Z7139,Z1596,Z1596⟩,(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,⟨⟨Z465,(R Z4752 u78 78),Z465,Z465⟩,⟨Z1202,(R (R Z5540 u62 62) u126 126),Z1202,Z1202⟩,⟨Z1837,Z7426,Z1837,Z1837⟩,(R u107 Z3041 107)⟩,⟨⟨(R u16 Z791 16),(R Z4911 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1316,(R (R (R Z5862 u62 62) u106 106) u126 126),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7608,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,Z4981,Z922,Z922⟩,⟨(R u92 Z1348 92),Z6787,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2244 43),Z7683,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z178,Z3713,Z178,Z178⟩,⟨Z1063,(R Z5148 u78 78),Z1063,Z1063⟩,⟨Z1521,Z6967,Z1521,Z1521⟩,(R u113 Z2557 113)⟩,⟨⟨Z350,(R (R (R Z4184 u62 62) u78 78) u126 126),Z350,Z350⟩,⟨Z1149,(R Z5357 u106 106),Z1149,Z1149⟩,⟨Z1619,Z7206,Z1619,Z1619⟩,(R u56 Z2843 56)⟩,⟨⟨(R u43 Z531 43),Z4792,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1228,(R (R Z5623 u62 62) u126 126),Z1228,Z1228⟩,⟨Z1881,Z7478,Z1881,Z1881⟩,Z3235⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨Z958,(R (R Z5040 u62 62) u126 126),Z958,Z958⟩,⟨(R u92 Z1389 92),Z6850,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7782,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z5199,Z1095,Z1095⟩,⟨(R Z1566 u78 78),Z7015,(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u16 Z368 16),Z4420,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1166,Z5418,Z1166,Z1166⟩,⟨Z1660,Z7269,Z1660,Z1660⟩,(R u56 Z2860 56)⟩,⟨⟨(R u92 Z607 92),Z4827,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1254,(R (R Z5691 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2006,Z7537,Z2006,Z2006⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3606,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,(R Z5078 u78 78),Z996,Z996⟩,⟨(R u92 Z1450 92),Z6883,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u113 Z2508 113),Z7808,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3859,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1111,(R Z5239 u102 102),Z1111,Z1111⟩,⟨Z1582,Z7069,Z1582,Z1582⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4685 u62 62) u106 106) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1188,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1188,Z1188⟩,⟨(R (R Z1778 u102 102) u106 106),Z7402,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z4868 u102 102),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z1293,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1293,Z1293⟩,⟨Z2053,Z7569,Z2053,Z2053⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1024 92),(R (R (R Z5113 u62 62) u78 78) u126 126),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1477,Z6933,Z1477,Z1477⟩,⟨(R u49 Z2525 49),Z7839,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z326,Z3986,Z326,Z326⟩,⟨Z1133,(R (R Z5283 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1602,Z7159,Z1602,Z1602⟩,(R u56 Z2795 56)⟩,⟨⟨Z478,(R Z4757 u78 78),Z478,Z478⟩,⟨Z1207,(R Z5565 u102 102),Z1207,Z1207⟩,⟨Z1850,Z7435,Z1850,Z1850⟩,(R Z3047 u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4923,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1326,Z6609,Z1326,Z1326⟩,⟨(R Z2178 u46 46),Z7629,(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R Z4996 u106 106),Z929,Z929⟩,⟨Z1352,Z6794,Z1352,Z1352⟩,⟨(R u43 Z2251 43),Z7699,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z184,Z3719,Z184,Z184⟩,⟨Z1068,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1068,Z1068⟩,⟨Z1531,Z6976,Z1531,Z1531⟩,(R u49 Z2576 49)⟩,⟨⟨(R u16 Z355 16),(R (R Z4248 u62 62) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1153,(R Z5367 u106 106),Z1153,Z1153⟩,⟨Z1627,Z7230,Z1627,Z1627⟩,(R u56 Z2847 56)⟩,⟨⟨(R u107 Z547 107),Z4801,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1233,(R Z5632 u106 106),Z1233,Z1233⟩,⟨Z1885,Z7483,Z1885,Z1885⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z968,(R Z5057 u78 78),Z968,Z968⟩,⟨(R u92 Z1394 92),Z6855,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z7786,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z261,Z3820,Z261,Z261⟩,⟨Z1099,Z5208,Z1099,Z1099⟩,⟨(R (R Z1570 u78 78) u126 126),Z7022,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u60 Z2648 60)⟩,⟨⟨(R u16 Z373 16),(R (R Z4546 u62 62) u126 126),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1176,Z5430,Z1176,Z1176⟩,⟨(R u92 Z1669 92),Z7277,(R u92 Z1669 92),(R u92 Z1669 92)⟩,(R u56 Z2865 56)⟩,⟨⟨(R u45 Z628 45),(R (R Z4836 u62 62) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1261,(R (R Z5715 u62 62) u126 126),Z1261,Z1261⟩,⟨Z2021,Z7545,Z2021,Z2021⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R Z5088 u78 78),Z1005,Z1005⟩,⟨(R u92 Z1460 92),Z6895,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u113 Z2512 113),Z7818,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3863,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1115,Z5248,Z1115,Z1115⟩,⟨Z1587,Z7079,Z1587,Z1587⟩,(R u56 Z2737 56)⟩,⟨⟨(R Z405 u80 80),(R (R Z4730 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1192,(R (R Z5508 u62 62) u126 126),Z1192,Z1192⟩,⟨(R (R Z1782 u102 102) u106 106),Z7410,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R u16 Z778 16),(R Z4882 u102 102),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1304,(R (R (R Z5805 u62 62) u106 106) u126 126),Z1304,Z1304⟩,⟨(R u56 Z2061 56),Z7577,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨Z1028,(R (R Z5119 u78 78) u102 102),Z1028,Z1028⟩,⟨Z1490,Z6940,Z1490,Z1490⟩,⟨(R u49 Z2529 49),Z7845,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z332,(R (R Z4043 u62 62) u126 126),Z332,Z332⟩,⟨Z1137,(R (R Z5312 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1606,Z7163,Z1606,Z1606⟩,Z2813⟩,⟨⟨Z488,Z4768,Z488,Z488⟩,⟨(R u56 Z1211 56),(R Z5576 u106 106),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1859,Z7455,Z1859,Z1859⟩,(R u60 (R Z3075 u28 28) 60)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4935 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1333 u28 28),Z6722,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2222 43),Z7655,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,Z4951,Z904,Z904⟩,⟨Z1338,Z6742,Z1338,Z1338⟩,⟨(R u107 Z2229 107),Z7668,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z163,Z3683,Z163,Z163⟩,⟨(R u92 Z1033 92),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1514 u125 125),Z6953,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u113 Z2550 113),Z7850,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z341,(R Z4128 u78 78),Z341,Z341⟩,⟨Z1142,Z5330,Z1142,Z1142⟩,⟨Z1611,Z7172,Z1611,Z1611⟩,(R Z2835 u120 120)⟩,⟨⟨(R Z509 u106 106),(R (R Z4782 u62 62) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u56 Z1216 56),Z5597,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1870,Z7462,Z1870,Z1870⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R Z5015 u106 106),Z934,Z934⟩,⟨(R Z1381 u28 28),Z6813,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2306 45),Z7708,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z190,Z3756,Z190,Z190⟩,⟨Z1077,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1077,Z1077⟩,⟨(R Z1543 u62 62),Z7002,(R Z1543 u62 62),(R Z1543 u62 62)⟩,(R u113 Z2604 113)⟩,⟨⟨Z360,(R Z4339 u102 102),Z360,Z360⟩,⟨Z1159,(R Z5382 u102 102),Z1159,Z1159⟩,⟨(R u16 Z1641 16),Z7239,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u56 Z2852 56)⟩,⟨⟨(R u107 Z557 107),Z4813,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1244,(R (R Z5661 u62 62) u126 126),Z1244,Z1244⟩,⟨(R u45 Z1892 45),Z7504,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R (R Z5065 u78 78) u102 102),Z986,Z986⟩,⟨Z1412,Z6870,Z1412,Z1412⟩,⟨(R u49 Z2495 49),Z7792,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨Z1104,Z5223,Z1104,Z1104⟩,⟨Z1575,Z7028,Z1575,Z1575⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z386,(R (R Z4616 u62 62) u126 126),Z386,Z386⟩,⟨Z1181,(R Z5446 u102 102),Z1181,Z1181⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7287,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z685 16),Z4848,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1280,(R (R (R Z5741 u62 62) u106 106) u126 126),Z1280,Z1280⟩,⟨(R (R Z2044 u101 101) u111 111),Z7554,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 Z1017 92),(R Z5103 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R u92 Z1465 92) u124 124),Z6905,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u113 Z2517 113),Z7826,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z310,Z3880,Z310,Z310⟩,⟨Z1126,Z5267,Z1126,Z1126⟩,⟨Z1592,Z7109,Z1592,Z1592⟩,(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,⟨⟨(R u65 Z446 65),Z4741,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1199,Z5521,Z1199,Z1199⟩,⟨(R u107 Z1815 107),Z7419,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u16 Z785 16),(R Z4905 u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1313,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1313,Z1313⟩,⟨(R u112 Z2084 112),Z7601,(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,Z4967,Z908,Z908⟩,⟨(R u92 Z1345 92),Z6779,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2240 107),Z7678,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z167,Z3708,Z167,Z167⟩,⟨Z1042,(R Z5141 u78 78),Z1042,Z1042⟩,⟨(R (R Z1518 u77 77) u125 125),Z6963,(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,(R u113 Z2554 113)⟩,⟨⟨Z347,(R (R (R Z4181 u62 62) u78 78) u126 126),Z347,Z347⟩,⟨Z1146,Z5342,Z1146,Z1146⟩,⟨Z1615,Z7197,Z1615,Z1615⟩,Z2839⟩,⟨⟨(R u43 Z519 43),Z4787,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u56 Z1220 56),Z5610,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1877,Z7474,Z1877,Z1877⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,Z5028,Z953,Z953⟩,⟨(R Z1385 u28 28),Z6824,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2310 45),Z7775,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5195,Z1091,Z1091⟩,⟨Z1547,Z7007,Z1547,Z1547⟩,(R u113 Z2616 113)⟩,⟨⟨(R u16 Z364 16),Z4383,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1163,(R (R Z5401 u62 62) u126 126),Z1163,Z1163⟩,⟨Z1653,Z7262,Z1653,Z1653⟩,(R u56 Z2857 56)⟩,⟨⟨(R u92 Z594 92),(R (R Z4824 u62 62) u126 126),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1251 u120 120),Z5679,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1964 u46 46),Z7511,(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R u60 (R u56 Z3282 56) 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R Z5074 u78 78),Z992,Z992⟩,⟨(R u92 Z1444 92),Z6874,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u49 Z2505 49),Z7803,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3848,Z276,Z276⟩,⟨Z1108,(R (R Z5233 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1579,Z7033,Z1579,Z1579⟩,(R u49 Z2688 49)⟩,⟨⟨Z395,(R Z4648 u102 102),Z395,Z395⟩,⟨Z1185,(R (R Z5471 u62 62) u126 126),Z1185,Z1185⟩,⟨Z1754,Z7291,Z1754,Z1754⟩,(R u60 Z2960 60)⟩,⟨⟨(R u16 Z732 16),Z4858,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1286,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1286,Z1286⟩,⟨Z2049,Z7560,Z2049,Z2049⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,(R (R Z5107 u78 78) u102 102),Z1021,Z1021⟩,⟨Z1471,Z6913,Z1471,Z1471⟩,⟨Z2522,Z7834,Z2522,Z2522⟩⟩,⟨⟨Z323,Z3884,Z323,Z323⟩,⟨Z1130,(R Z5271 u106 106),Z1130,Z1130⟩,⟨Z1599,Z7141,Z1599,Z1599⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z471,(R Z4753 u78 78),Z471,Z471⟩,⟨Z1204,(R (R Z5549 u62 62) u126 126),Z1204,Z1204⟩,⟨Z1841,Z7428,Z1841,Z1841⟩,(R u107 Z3042 107)⟩,⟨⟨(R u16 Z794 16),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1317,Z6005,Z1317,Z1317⟩,⟨Z2175,Z7623,Z2175,Z2175⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R Z4989 u62 62) u126 126),Z924,Z924⟩,⟨(R u92 Z1349 92),Z6788,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7686,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z179,Z3715,Z179,Z179⟩,⟨Z1064,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1064,Z1064⟩,⟨Z1522,Z6970,Z1522,Z1522⟩,(R u113 Z2558 113)⟩,⟨⟨Z351,(R Z4188 u78 78),Z351,Z351⟩,⟨Z1150,(R (R Z5361 u62 62) u126 126),Z1150,Z1150⟩,⟨Z1620,Z7218,Z1620,Z1620⟩,(R u56 Z2844 56)⟩,⟨⟨(R u43 Z532 43),(R (R Z4797 u62 62) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1229,(R Z5625 u102 102),Z1229,Z1229⟩,⟨Z1882,Z7479,Z1882,Z1882⟩,Z3236⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,(R (R (R Z5045 u62 62) u106 106) u126 126),Z959,Z959⟩,⟨(R u92 Z1390 92),Z6851,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7783,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,Z5201,Z1096,Z1096⟩,⟨(R Z1567 u126 126),Z7017,(R Z1567 u126 126),(R Z1567 u126 126)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z369,(R (R Z4462 u62 62) u126 126),Z369,Z369⟩,⟨Z1167,Z5420,Z1167,Z1167⟩,⟨(R u92 Z1662 92),Z7270,(R u92 Z1662 92),(R u92 Z1662 92)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u92 Z611 92),Z4828,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1255,(R (R (R Z5696 u62 62) u106 106) u126 126),Z1255,Z1255⟩,⟨Z2017,Z7538,Z2017,Z2017⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3608,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R Z5079 u78 78),Z999,Z999⟩,⟨(R u92 Z1451 92),Z6886,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u113 Z2509 113),Z7811,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3860,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1112,(R Z5241 u106 106),Z1112,Z1112⟩,⟨Z1583,Z7073,Z1583,Z1583⟩,(R u113 Z2714 113)⟩,⟨⟨Z402,(R (R (R Z4687 u62 62) u106 106) u126 126),Z402,Z402⟩,⟨Z1189,(R Z5487 u102 102),Z1189,Z1189⟩,⟨(R (R Z1779 u102 102) u106 106),Z7405,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R Z4874 u62 62) u126 126),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1299,(R (R Z5788 u62 62) u126 126),Z1299,Z1299⟩,⟨(R u56 Z2055 56),Z7570,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R Z5114 u78 78),Z1025,Z1025⟩,⟨Z1487,Z6934,Z1487,Z1487⟩,⟨(R u49 Z2526 49),Z7841,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z328,Z3988,Z328,Z328⟩,⟨Z1134,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1134,Z1134⟩,⟨Z1603,Z7160,Z1603,Z1603⟩,(R u56 Z2796 56)⟩,⟨⟨Z480,(R Z4758 u78 78),Z480,Z480⟩,⟨(R u56 Z1208 56),(R Z5566 u106 106),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1853,Z7442,Z1853,Z1853⟩,(R u60 Z3063 60)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4925,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1327,Z6625,Z1327,Z1327⟩,⟨(R u43 Z2213 43),Z7634,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,(R (R Z5000 u62 62) u126 126),Z930,Z930⟩,⟨Z1353,Z6800,Z1353,Z1353⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7700,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z185,Z3721,Z185,Z185⟩,⟨Z1070,(R Z5164 u78 78),Z1070,Z1070⟩,⟨Z1533,Z6977,Z1533,Z1533⟩,(R u49 Z2579 49)⟩,⟨⟨Z356,Z4280,Z356,Z356⟩,⟨Z1154,(R (R Z5371 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u16 Z1628 16),Z7233,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u56 Z2848 56)⟩,⟨⟨(R u107 Z548 107),(R Z4805 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1235,(R (R Z5636 u62 62) u126 126),Z1235,Z1235⟩,⟨Z1886,Z7485,Z1886,Z1886⟩,(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R Z5060 u78 78),Z971,Z971⟩,⟨(R u92 Z1395 92),Z6857,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u49 Z2490 49),Z7787,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3823,Z262,Z262⟩,⟨Z1100,(R Z5214 u102 102),Z1100,Z1100⟩,⟨(R (R Z1571 u78 78) u126 126),Z7023,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z380,(R (R Z4548 u62 62) u126 126),Z380,Z380⟩,⟨Z1177,Z5432,Z1177,Z1177⟩,⟨(R Z1675 u80 80),Z7278,(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u56 Z2866 56)⟩,⟨⟨(R u45 Z634 45),Z4837,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1275,(R (R Z5723 u62 62) u126 126),Z1275,Z1275⟩,⟨Z2022,Z7546,Z2022,Z2022⟩,Z3322⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z1008,(R Z5089 u78 78),Z1008,Z1008⟩,⟨(R (R u92 Z1461 92) u124 124),Z6896,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u113 Z2513 113),Z7819,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1122,(R (R Z5256 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1588,Z7091,Z1588,Z1588⟩,(R u56 Z2746 56)⟩,⟨⟨Z406,(R (R Z4732 u62 62) u126 126),Z406,Z406⟩,⟨Z1193,Z5509,Z1193,Z1193⟩,⟨Z1784,Z7411,Z1784,Z1784⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u16 Z779 16),(R (R Z4887 u62 62) u126 126),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1305,(R (R Z5816 u62 62) u126 126),Z1305,Z1305⟩,⟨(R u56 Z2065 56),Z7584,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3378⟩⟩,⟨⟨⟨Z147,Z3672,Z147,Z147⟩,⟨(R u92 Z1029 92),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1493,Z6941,Z1493,Z1493⟩,⟨(R u49 Z2530 49),Z7846,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z334,(R (R Z4044 u62 62) u126 126),Z334,Z334⟩,⟨Z1138,(R Z5319 u102 102),Z1138,Z1138⟩,⟨Z1607,Z7164,Z1607,Z1607⟩,Z2827⟩,⟨⟨Z499,Z4771,Z499,Z499⟩,⟨Z1212,(R (R Z5586 u62 62) u126 126),Z1212,Z1212⟩,⟨Z1862,Z7456,Z1862,Z1862⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4938,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1334 92),Z6725,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2223 43),Z7656,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,Z4952,Z905,Z905⟩,⟨Z1341,Z6744,Z1341,Z1341⟩,⟨(R u107 Z2230 107),Z7669,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z164,Z3684,Z164,Z164⟩,⟨Z1034,(R Z5137 u78 78),Z1034,Z1034⟩,⟨(R (R Z1515 u77 77) u125 125),Z6956,(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,⟨(R u113 Z2551 113),Z7851,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,(R Z4136 u78 78),Z343,Z343⟩,⟨Z1143,(R Z5332 u102 102),Z1143,Z1143⟩,⟨Z1612,Z7191,Z1612,Z1612⟩,(R Z2836 u120 120)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4783,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u56 Z1217 56),Z5598,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1873,Z7464,Z1873,Z1873⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5019 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1382 u28 28),Z6820,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2307 45),Z7732,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z192,Z3763,Z192,Z192⟩,⟨Z1083,(R Z5177 u78 78),Z1083,Z1083⟩,⟨(R Z1544 u62 62),Z7003,(R Z1544 u62 62),(R Z1544 u62 62)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u16 Z361 16),(R (R Z4364 u62 62) u126 126),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1160,(R Z5384 u106 106),Z1160,Z1160⟩,⟨(R u16 Z1645 16),Z7246,(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u56 Z2853 56)⟩,⟨⟨Z565,Z4815,Z565,Z565⟩,⟨Z1248,(R (R Z5670 u62 62) u126 126),Z1248,Z1248⟩,⟨Z1956,Z7506,Z1956,Z1956⟩,(R u60 (R u56 Z3269 56) 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R Z5066 u78 78),Z988,Z988⟩,⟨(R u92 Z1440 92),Z6871,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2496 49),Z7793,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z270,Z3831,Z270,Z270⟩,⟨Z1105,Z5224,Z1105,Z1105⟩,⟨Z1576,Z7030,Z1576,Z1576⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z389,Z4620,Z389,Z389⟩,⟨Z1182,(R (R Z5452 u62 62) u126 126),Z1182,Z1182⟩,⟨Z1731,Z7288,Z1731,Z1731⟩,(R u113 Z2934 113)⟩,⟨⟨Z688,Z4849,Z688,Z688⟩,⟨Z1281,(R (R Z5752 u62 62) u126 126),Z1281,Z1281⟩,⟨(R (R Z2046 u101 101) u111 111),Z7556,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R Z5104 u78 78),Z1018,Z1018⟩,⟨Z1466,Z6908,Z1466,Z1466⟩,⟨(R u113 Z2518 113),Z7829,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨Z1127,Z5268,Z1127,Z1127⟩,⟨Z1593,Z7110,Z1593,Z1593⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z4749 u62 62) u126 126),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨Z1200,(R Z5526 u106 106),Z1200,Z1200⟩,⟨(R u107 Z1818 107),Z7422,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u16 Z788 16),(R Z4908 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1314,(R Z5842 u106 106),Z1314,Z1314⟩,⟨(R u112 Z2093 112),Z7603,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z920,(R Z4973 u106 106),Z920,Z920⟩,⟨(R u92 Z1346 92),Z6781,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7680,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩⟩,⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z1044,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1044,Z1044⟩,⟨Z1519,Z6965,Z1519,Z1519⟩,(R u113 Z2555 113)⟩,⟨⟨Z348,(R (R (R Z4182 u62 62) u78 78) u126 126),Z348,Z348⟩,⟨Z1147,Z5343,Z1147,Z1147⟩,⟨Z1617,Z7200,Z1617,Z1617⟩,(R u56 Z2841 56)⟩,⟨⟨(R u43 Z522 43),Z4789,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u56 Z1221 56),(R (R Z5615 u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1879,Z7475,Z1879,Z1879⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R (R (R Z5034 u62 62) u102 102) u126 126),Z954,Z954⟩,⟨(R u92 Z1387 92),Z6830,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2311 45),Z7778,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,Z5196,Z1093,Z1093⟩,⟨Z1550,Z7008,Z1550,Z1550⟩,(R u113 Z2617 113)⟩,⟨⟨Z366,(R (R Z4414 u62 62) u126 126),Z366,Z366⟩,⟨Z1164,(R (R (R Z5406 u62 62) u106 106) u126 126),Z1164,Z1164⟩,⟨(R u92 Z1656 92),Z7263,(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u56 Z2858 56)⟩,⟨⟨(R u92 Z599 92),Z4825,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1252 u120 120),(R (R (R Z5685 u62 62) u102 102) u126 126),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1965 u46 46),Z7533,(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R Z5075 u78 78),Z993,Z993⟩,⟨(R u92 Z1445 92),Z6875,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2506 113),Z7804,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨Z1109,Z5235,Z1109,Z1109⟩,⟨Z1580,Z7036,Z1580,Z1580⟩,(R u49 Z2694 49)⟩,⟨⟨Z398,(R (R Z4666 u62 62) u126 126),Z398,Z398⟩,⟨Z1186,(R (R Z5479 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1755,Z7292,Z1755,Z1755⟩,(R u60 Z2962 60)⟩,⟨⟨Z750,(R (R Z4866 u62 62) u126 126),Z750,Z750⟩,⟨Z1287,(R Z5767 u102 102),Z1287,Z1287⟩,⟨Z2050,Z7561,Z2050,Z2050⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1022,(R Z5108 u78 78),Z1022,Z1022⟩,⟨Z1474,Z6915,Z1474,Z1474⟩,⟨(R u49 Z2523 49),Z7836,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z324,Z3885,Z324,Z324⟩,⟨Z1131,(R (R Z5275 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1600,Z7152,Z1600,Z1600⟩,(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,⟨⟨Z472,(R Z4754 u78 78),Z472,Z472⟩,⟨(R u56 Z1205 56),(R Z5559 u102 102),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1847,Z7429,Z1847,Z1847⟩,(R u107 Z3044 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1324,Z6007,Z1324,Z1324⟩,⟨(R Z2176 u46 46),Z7625,(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,Z4990,Z925,Z925⟩,⟨Z1350,Z6790,Z1350,Z1350⟩,⟨(R u43 Z2246 43),Z7687,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z180,Z3716,Z180,Z180⟩,⟨Z1065,(R Z5156 u78 78),Z1065,Z1065⟩,⟨Z1525,Z6973,Z1525,Z1525⟩,Z2574⟩,⟨⟨Z353,(R (R Z4245 u62 62) u126 126),Z353,Z353⟩,⟨Z1151,Z5362,Z1151,Z1151⟩,⟨Z1624,Z7225,Z1624,Z1624⟩,(R u56 Z2845 56)⟩,⟨⟨(R u107 Z542 107),Z4798,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1230,(R (R Z5626 u102 102) u106 106),Z1230,Z1230⟩,⟨Z1883,Z7480,Z1883,Z1883⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R Z5046 u106 106),Z960,Z960⟩,⟨(R u92 Z1391 92),Z6852,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7784,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1097,(R Z5202 u106 106),Z1097,Z1097⟩,⟨(R (R Z1568 u78 78) u126 126),Z7018,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u16 Z370 16),(R (R Z4506 u62 62) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1168,(R Z5423 u102 102),Z1168,Z1168⟩,⟨(R u92 Z1664 92),Z7271,(R u92 Z1664 92),(R u92 Z1664 92)⟩,(R u56 Z2863 56)⟩,⟨⟨(R Z613 u80 80),(R Z4830 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1258,(R (R Z5707 u62 62) u126 126),Z1258,Z1258⟩,⟨Z2018,Z7541,Z2018,Z2018⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨(R u92 Z1453 92),Z6889,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u113 Z2510 113),Z7816,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3861,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1113,(R (R Z5245 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1584,Z7076,Z1584,Z1584⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z403 u80 80),(R (R (R Z4688 u62 62) u106 106) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1190,(R (R Z5492 u62 62) u126 126),Z1190,Z1190⟩,⟨(R Z1780 u102 102),Z7406,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4876 u102 102),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1301,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1301,Z1301⟩,⟨Z2056,Z7573,Z2056,Z2056⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1026 92),(R Z5115 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1488,Z6937,Z1488,Z1488⟩,⟨(R u49 Z2527 49),Z7843,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z329,Z3991,Z329,Z329⟩,⟨Z1135,(R (R Z5296 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1604,Z7161,Z1604,Z1604⟩,(R u56 Z2797 56)⟩,⟨⟨Z483,(R (R (R Z4766 u62 62) u78 78) u126 126),Z483,Z483⟩,⟨Z1209,(R (R Z5570 u62 62) u126 126),Z1209,Z1209⟩,⟨Z1856,Z7443,Z1856,Z1856⟩,(R u60 Z3073 60)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4927,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1328 u28 28),Z6713,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2214 43),Z7653,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z5001,Z931,Z931⟩,⟨Z1358,Z6801,Z1358,Z1358⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7701,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z186,Z3722,Z186,Z186⟩,⟨Z1071,(R (R Z5165 u78 78) u102 102),Z1071,Z1071⟩,⟨Z1536,Z6978,Z1536,Z1536⟩,(R u49 Z2588 49)⟩,⟨⟨Z357,(R (R Z4306 u62 62) u126 126),Z357,Z357⟩,⟨Z1155,Z5373,Z1155,Z1155⟩,⟨Z1629,Z7234,Z1629,Z1629⟩,(R u56 Z2849 56)⟩,⟨⟨(R u107 Z551 107),Z4806,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1238,(R (R (R Z5641 u62 62) u106 106) u126 126),Z1238,Z1238⟩,⟨Z1887,Z7487,Z1887,Z1887⟩,(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R Z5062 u78 78),Z983,Z983⟩,⟨Z1397,Z6862,Z1397,Z1397⟩,⟨(R u49 Z2491 49),Z7788,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3826,Z263,Z263⟩,⟨Z1101,(R (R Z5220 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1572,Z7024,Z1572,Z1572⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z382,(R (R Z4582 u62 62) u126 126),Z382,Z382⟩,⟨Z1178,Z5433,Z1178,Z1178⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7281,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2893⟩,⟨⟨(R u45 Z637 45),Z4838,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1276,(R (R (R Z5730 u62 62) u102 102) u126 126),Z1276,Z1276⟩,⟨Z2028,Z7547,Z2028,Z2028⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u28 28),(R Z5092 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R u92 Z1462 92) u124 124),Z6897,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u113 Z2514 113),Z7820,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,⟨Z1123,Z5258,Z1123,Z1123⟩,⟨Z1589,Z7094,Z1589,Z1589⟩,(R u56 Z2747 56)⟩,⟨⟨(R u1 Z414 1),(R Z4733 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1194,Z5510,Z1194,Z1194⟩,⟨(R u43 Z1789 43),Z7414,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2999⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4892 u62 62) u106 106) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1306,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1306,Z1306⟩,⟨(R u56 Z2068 56),Z7597,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3382⟩⟩,⟨⟨⟨Z160,Z3675,Z160,Z160⟩,⟨(R u92 Z1030 92),(R Z5126 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1494,Z6942,Z1494,Z1494⟩,⟨(R u49 Z2531 49),Z7847,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z335,(R Z4100 u106 106),Z335,Z335⟩,⟨Z1139,(R Z5321 u106 106),Z1139,Z1139⟩,⟨Z1608,Z7166,Z1608,Z1608⟩,Z2830⟩,⟨⟨(R Z506 u78 78),Z4773,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1213,Z5587,Z1213,Z1213⟩,⟨Z1863,Z7457,Z1863,Z1863⟩,(R u60 (R Z3077 u28 28) 60)⟩,⟨⟨Z883,Z4940,Z883,Z883⟩,⟨(R u92 Z1335 92),Z6730,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2224 43),Z7658,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30955 ok30955)

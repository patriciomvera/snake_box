import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 639588119879991308) (lf 57349)) (node (lf 2080595987) (lf 1135019269370642508) (lf 2080595987) (lf 2080595987)) (node (lf 1581217) (lf 12885426216) (lf 1581217) (lf 1581217)) (node (lf 1843297) (lf 950352989259120652) (lf 1843297) (lf 1843297))) (node (node (lf 40134926082057) (lf 3375445) (lf 747685509006147604) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 954846689523630104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772246155) (lf 1080987067414872160) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 122607358967856) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593097067841052682) (lf 3506559) (lf 936853186835775550) (lf 9961593097067841052682)) (node (lf 1080969475564863632) (lf 9371810764144247308312) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535523123217) (lf 9297978767246163886132) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695761) (lf 122606955954218) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 1597480) (lf 7674728333653995716650) (lf 10403094675)) (node (lf 8254873643) (lf 1135012667535654940) (lf 8254873643) (lf 8254873643)) (node (lf 1728663) (lf 9372080998813587701818) (lf 1728663) (lf 1728663)) (node (lf 14093884496544365527102) (lf 6493893499862860808200) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335435) (lf 3260715) (lf 765688909446594572) (lf 1335435)) (node (lf 10551960982613777367054) (lf 1144046259834699888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 864793387331960872) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 116007872921612) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609030) (lf 3375457) (lf 8781442893991406600212) (lf 900803498022609030)) (node (lf 57727112241161) (lf 837753097467265048) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 112162400469046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 14966587508) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 129753110446188) (lf 9346855575561)) (node (lf 133603213598867) (lf 100059182333980) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595533) (lf 9298077846437966217268) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057660081) (lf 122607358607408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190675) (lf 13087801408) (lf 8707746005082144538672) (lf 99516071190675)) (node (lf 8389140539) (lf 10603528222) (lf 8389140539) (lf 8389140539)) (node (lf 1007699) (lf 9298113881832055013440) (lf 1007699) (lf 1007699)) (node (lf 16980385985) (lf 6125057697579801018376) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 10000343173) (lf 3178813) (lf 1071933684510949388) (lf 10000343173)) (node (lf 106113677910161) (lf 100065222246416) (lf 106113677910161) (lf 106113677910161)) (node (lf 13490512007) (lf 1080980466318344232) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1004417075643023374) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3178861) (lf 90170691846180) (lf 11476885643)) (node (lf 1053944578863022218) (lf 98966247473176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629901) (lf 113262583201856) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 950352991003951142) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 97316511015053) (lf 1597468) (lf 792723702155706404) (lf 97316511015053)) (node (lf 12148170901) (lf 12482723868) (lf 12148170901) (lf 12148170901)) (node (lf 8855446076609906966728) (lf 7527109351664846848054) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13724936101521842143284) (lf 1071972722542493758) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3691192343) (lf 837768497676632116) (lf 8707746012778725933118) (lf 3691192343)) (node (lf 35738356211743) (lf 113260301500446) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 1004380791356112904) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 8781397851398063046664) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 7674611224670521081870) (lf 9597689991)) (node (lf 1368227) (lf 9298023783451228373008) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1080962878159061044) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 950363984912433172) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 3228021) (lf 1062942981286101034) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 9371756720948718764056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405666967695) (lf 139651802185806) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 122606687518758) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114910844559497) (lf 878300893987373086) (lf 7010555472807673069606) (lf 114910844559497)) (node (lf 12953510069) (lf 864791188308672540) (lf 12953510069) (lf 12953510069)) (node (lf 120960574963908) (lf 9372080996614564446262) (lf 120960574963908) (lf 120960574963908)) (node (lf 17114816699) (lf 129757338239080) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330573011789929414664) (lf 918839888039215168) (lf 1071986461471785068) (lf 10330573011789929414664)) (node (lf 864796144299327646) (lf 9297978755151535980574) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 936823495659749384) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 855758702970912776) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 747685508469276684) (lf 155659)) (node (lf 10671579275) (lf 1080980471888609364) (lf 10671579275) (lf 10671579275)) (node (lf 581699) (lf 14227767336) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1004400582834143244) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605869319544422404) (lf 3490133) (lf 1062937482922655764) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 86871619387416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 102266661453876) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 116011228725310) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 79169333723152) (lf 104464343007294) (lf 87420906365063)) (node (lf 92484965266054652776169490) (lf 9372026936926361485336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 8264979113515059462196) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 1004407182319927344) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 139648916504616) (lf 8781587021274110623786) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 954875276826345500) (lf 105015911211163) (lf 105015911211163)) (node (lf 122059885166742) (lf 8855337980866691924032) (lf 122059885166742) (lf 122059885166742)) (node (lf 17114816703) (lf 7674512142180183867400) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 792710507210866700) (lf 7158066364012550996100)) (node (lf 88521357582479) (lf 9663905808) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747289221) (lf 918839882200645672) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 122606285078542) (lf 1876131) (lf 1876131))) (node (node (lf 1812045835) (lf 3490145) (lf 8781532965983954173972) (lf 1812045835)) (node (lf 57727649128457) (lf 1134990677302902808) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871749) (lf 131953610063926) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788193594314358860) (lf 950356289404665892) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 44531361898505) (lf 878307490654584856) (lf 7674593222366639472676) (lf 44531361898505)) (node (lf 8929061900174174208146) (lf 116553870016540) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858284177) (lf 8265096207105371308084) (lf 114912858284177) (lf 114912858284177)) (node (lf 8255348851) (lf 116010422960178) (lf 8255348851) (lf 8255348851))) (node (node (lf 117110136316053) (lf 14228676692) (lf 8707800048277673082928) (lf 117110136316053)) (node (lf 4362510365) (lf 864777994169024542) (lf 4362510365) (lf 4362510365)) (node (lf 1007643) (lf 7600977402648716738632) (lf 1007643) (lf 1007643)) (node (lf 1144052859925168320) (lf 7010501413119470108680) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 11074117765) (lf 3309885) (lf 720657313769357326) (lf 11074117765)) (node (lf 123705863905425) (lf 131951059927056) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486430125394151096454) (lf 12081004596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 1062972117136277518) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143932939) (lf 3309933) (lf 855775199403425830) (lf 42333143932939)) (node (lf 95119232770189) (lf 116558433779736) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 138551351017536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 950363986120392742) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114908697059465) (lf 107215269134364) (lf 8707718976887310499876) (lf 114908697059465)) (node (lf 1499191) (lf 13825064988) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 7527136373262611120182) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056315) (lf 116011630919748) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 900827140072210486) (lf 8707800059272789360708) (lf 10268893319)) (node (lf 69823216705591) (lf 138549069316126) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 1004392885984198664) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 7010555456314998652936) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 7231916388498450808846) (lf 10134610055)) (node (lf 10773132748219717271556) (lf 8265069165716397735952) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 936859236700815496) (lf 1008906383632629814) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911047) (lf 116008409694228) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 882802294725836848) (lf 7527046280383705464964)) (node (lf 62125695639569) (lf 9297978751853001097240) (lf 62125695639569) (lf 62125695639569)) (node (lf 8781650092566125297862) (lf 139652204838996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374758) (lf 950363986388828202) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7674638247921714299016) (lf 864780749256523806) (lf 8781442903887011250214) (lf 7674638247921714299016)) (node (lf 1581239) (lf 864793387331960860) (lf 1581239) (lf 1581239)) (node (lf 990909030104334484) (lf 9371810782835944980538) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 14966227048) (lf 2072701) (lf 2072701))) (node (node (lf 88520954929289) (lf 1008911880586788928) (lf 88520954929289) (lf 88520954929289)) (node (lf 1144019871287656606) (lf 7822284265248361283614) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980353237) (lf 1062965519663857672) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 936823496263729160) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 87970326315020) (lf 1204357)) (node (lf 837756402512576650) (lf 1144030866671910996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 17046683688) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 1004410478438940684) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 84122371432581) (lf 3424599) (lf 6567779561946705330196) (lf 84122371432581)) (node (lf 126455045701766) (lf 7084261376612771282968) (lf 126455045701766) (lf 126455045701766)) (node (lf 51132458639373) (lf 113261777895476) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846282987) (lf 116012436684880) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 864780748316999696) (lf 114359947558992) (lf 113810124955783)) (node (lf 102816619602099) (lf 10603446300) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395921) (lf 7527136372163099492404) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194349) (lf 96764003246128) (lf 16175194349) (lf 16175194349))) (node (node (lf 29139004497941) (lf 12080930868) (lf 8781451916583824146480) (lf 29139004497941)) (node (lf 855786745484361882) (lf 1008919572671741980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288969) (lf 9298077853035035983936) (lf 6510288969) (lf 6510288969)) (node (lf 17114833137) (lf 747685508200841224) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 801717706465624076) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 918813493921382416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412634141899923931268) (lf 1135012667535654952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1004393985898496014) (lf 1892515) (lf 1892515))) (node (node (lf 2885902347) (lf 3195235) (lf 747687708834709540) (lf 2885902347)) (node (lf 1342130965958639626) (lf 819749700382408728) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306155323589) (lf 113262180548666) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 950363985986175012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398541) (lf 1135014318682636312) (lf 765702103586127908) (lf 44533509398541)) (node (lf 3557187605) (lf 139646432772124) (lf 3557187605) (lf 3557187605)) (node (lf 132505178579145) (lf 8855446060660679245876) (lf 132505178579145) (lf 132505178579145)) (node (lf 16846315699) (lf 116010423058482) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813074) (lf 16107044899) (lf 1071953475720249392) (lf 954862087250813074)) (node (lf 1423172670513905692) (lf 11544018974) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1810635) (lf 8855365009061525962828) (lf 1810635) (lf 1810635)) (node (lf 3252619) (lf 8781388844198808289288) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3244351) (lf 882793497424855054) (lf 13221798021)) (node (lf 1008911880453079184) (lf 8855247882485865283600) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120437257) (lf 13691617356) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 122606285127700) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797105876965343236) (lf 3342703) (lf 1062940782262845478) (lf 9887797105876965343236)) (node (lf 130304007577765) (lf 139648178307096) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 113263388508236) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 1004417077253636134) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520417976457) (lf 116561319460892) (lf 8707800041680603316260) (lf 88520417976457)) (node (lf 12819292339) (lf 16912449564) (lf 12819292339) (lf 12819292339)) (node (lf 1728707) (lf 9298059833138968330294) (lf 1728707) (lf 1728707)) (node (lf 8523833451) (lf 116012436226128) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671546503) (lf 1144021519950659638) (lf 1062957271984472132) (lf 10671546503)) (node (lf 11732696719620923932726) (lf 7527082316872943042590) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 8389402717) (lf 1004396184519131144) (lf 8389402717) (lf 8389402717)) (node (lf 3293453) (lf 8707655911099364409352) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 7674728318260832927758) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 711652306021744664) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 954865387127341114) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 116008409792532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43431850270731) (lf 3391869) (lf 1071953479075741744) (lf 43431850270731)) (node (lf 1369155862660448272) (lf 7822257240352062128152) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8781650092016033906830) (lf 138554572243056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 950373881993625642) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1204243) (lf 954870333990141982) (lf 936839988938145830) (lf 1204243)) (node (lf 1482905) (lf 1080966172666970140) (lf 1482905) (lf 1482905)) (node (lf 680007) (lf 9298077849736501100602) (lf 680007) (lf 680007)) (node (lf 8389566557) (lf 130856044626030) (lf 8389566557) (lf 8389566557))) (node (node (lf 10268876937) (lf 1135014321366990912) (lf 10268876937) (lf 10268876937)) (node (lf 12953575601) (lf 8855392005370522796062) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 116007604486152) (lf 794719) (lf 794719)) (node (lf 3522841) (lf 1062924286098735112) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 738667311682322444) (lf 1204359)) (node (lf 1302559) (lf 1135039055815114787) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 1080962874132037672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 122604942589964) (lf 942183) (lf 942183))) (node (node (lf 684626317392527492) (lf 3440987) (lf 8707628896098669903892) (lf 684626317392527492)) (node (lf 22542605918217) (lf 9371657641756916432920) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 138550545711156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 129756533358700) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394321764490) (lf 1134986279256612880) (lf 129753110380648) (lf 927828394321764490)) (node (lf 133602810945683) (lf 954849988058529820) (lf 133602810945683) (lf 133602810945683)) (node (lf 62127843385361) (lf 9298023803242437673012) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194289) (lf 1062972119417978928) (lf 16175194289) (lf 16175194289))) (node (node (lf 46732801187861) (lf 13087752250) (lf 8707718983484380266544) (lf 46732801187861)) (node (lf 1126002723126591642) (lf 1144030862041055260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007709) (lf 9298086860234290741312) (lf 1007709) (lf 1007709)) (node (lf 2089153) (lf 936836692550746120) (lf 2089153) (lf 2089153)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 936825695286984716) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 1134986279256391696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 1008916274136809512) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 950363984509779982) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3178857) (lf 936838893184614436) (lf 11476770955)) (node (lf 129204227498123) (lf 954857689203769368) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306155323533) (lf 138550948364346) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 116009483436068) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605750792) (lf 13086556188) (lf 7674638258362913259556) (lf 10035389090457605750792)) (node (lf 7852171301) (lf 116559775957020) (lf 7852171301) (lf 7852171301)) (node (lf 132506252353737) (lf 9372026952319524274228) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727329169461) (lf 1004417078864248894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 16912449603) (lf 8781505960878864318514) (lf 1237015)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 9371954912317672259668) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 7010510420318724866056) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 87970460631054) (lf 2617319431)) (node (lf 319523) (lf 7084387473004291375120) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 17047060606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 950352989795991572) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3457393) (lf 801734202898137130) (lf 95117487743115)) (node (lf 1062946280693907620) (lf 7527082313574408159256) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 139651667968076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541573198) (lf 1062972118746890278) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 114909770817677) (lf 138546787147804) (lf 90167738957860) (lf 114909770817677)) (node (lf 12282290327) (lf 918833285130780700) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 9371873831031705026614) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 1071972723750453328) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 1080971125435793466) (lf 8781713142954398154832) (lf 1253401)) (node (lf 105015911309471) (lf 9297969747952281223198) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820701) (lf 1004407179635572744) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 8707664918298619166728) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 1062927584633618446) (lf 13745036271621)) (node (lf 810742502000967812) (lf 819738698689249304) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893214411) (lf 1008922876307046484) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960348811304) (lf 122606687879206) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 43432789794823) (lf 3383707) (lf 97867273142322) (lf 43432789794823)) (node (lf 132504104607917) (lf 9371783742546483036184) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 7527091336166825705524) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 1062965521945559082) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3422740499) (lf 1134996726899245086) (lf 91267250585638) (lf 3422740499)) (node (lf 4228341811) (lf 927847081589604380) (lf 4228341811) (lf 4228341811)) (node (lf 581655) (lf 9371900854828492554298) (lf 581655) (lf 581655)) (node (lf 139105000063196) (lf 7674476113383164837896) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 2080612379) (lf 954873085252239432) (lf 2080612379) (lf 2080612379)) (node (lf 12953575601) (lf 116559775957032) (lf 12953575601) (lf 12953575601)) (node (lf 1843423) (lf 122606285062156) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 1062924286635638792) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 8781289767206029213708) (lf 90117)) (node (lf 2080595979) (lf 1144026468625399884) (lf 2080595979) (lf 2080595979)) (node (lf 12953460897) (lf 13422362664) (lf 12953460897) (lf 12953460897)) (node (lf 12986944728738600517712) (lf 950356287794053132) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 792721505279934484) (lf 79790579942186610048679940)) (node (lf 10846928731713944436742) (lf 1008889885857382424) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8634004080183119200394) (lf 1144037462198173792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255299691) (lf 116010423418930) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593097067841052678) (lf 3539327) (lf 104464342908990) (lf 9961593097067841052678)) (node (lf 131954281685136) (lf 8265096191712208519192) (lf 131954281685136) (lf 131954281685136)) (node (lf 62128917192783) (lf 9371765743541136310324) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 950357389721616432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 107215269134376) (lf 882798992432857130) (lf 12013707411)) (node (lf 34638576115755) (lf 1144019866924613660) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 7527172407557188288576) (lf 1827015) (lf 1827015)) (node (lf 14093884494345342271550) (lf 7674485120582419595272) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597579) (lf 3309867) (lf 7010555458514021908492) (lf 1597579)) (node (lf 88521357615255) (lf 1144052856904466556) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377215173) (lf 954865381221548072) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 122604942688268) (lf 1925349) (lf 1925349))) (node (node (lf 900803498022609028) (lf 3408225) (lf 792714906062684180) (lf 900803498022609028)) (node (lf 26940786647049) (lf 918817891967893528) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 113261912113206) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788193594314408036) (lf 950350791846445092) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 26939175854093) (lf 13087473688) (lf 6272640672762163413028) (lf 26939175854093)) (node (lf 6863008549520194945170) (lf 102258474024988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858316945) (lf 9371864822732938641460) (lf 114912858316945) (lf 114912858316945)) (node (lf 16174948529) (lf 950363986925699122) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235091) (lf 13423370312) (lf 8781532981377116962864) (lf 117108257235091)) (node (lf 3959857181) (lf 810734797835272222) (lf 3959857181) (lf 3959857181)) (node (lf 679963) (lf 9371900858127027437632) (lf 679963) (lf 679963)) (node (lf 1974497) (lf 6272631650169745866760) (lf 1974497) (lf 1974497)))) (node (node (node (lf 11074084997) (lf 3195197) (lf 76973599424524) (lf 11074084997)) (node (lf 123705863954577) (lf 102264245534736) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503843527) (lf 1135023662652096552) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 116008007041038) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3195245) (lf 765703206855852070) (lf 13624500363)) (node (lf 97318390292645) (lf 100065759117336) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 116561118134336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 1004396186532397094) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114908697059469) (lf 100066497314844) (lf 8707664933691781955620) (lf 114908697059469)) (node (lf 99517816152213) (lf 12885426204) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265082710607389065360) (lf 8264979114614571089974) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800691) (lf 1071979319612260414) (lf 8523800691) (lf 8523800691))) (node (node (lf 3691241495) (lf 1080962877555081268) (lf 936853183077679166) (lf 3691241495)) (node (lf 69823350956087) (lf 116558836432926) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 950340894362599432) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 7231889363602151653384) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 765690008958222350) (lf 10134560903)) (node (lf 1400995) (lf 7600977371862391160848) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 1135006073687605300) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 1004407180440879124) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3277173) (lf 1071950180540858410) (lf 112711552835717)) (node (lf 1450033) (lf 6863008534118911098904) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 123159530176596) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 950356289807319082) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114910844690577) (lf 819744752982736926) (lf 7674638259462424887334) (lf 114910844690577)) (node (lf 12282405017) (lf 918834384642424860) (lf 12282405017) (lf 12282405017)) (node (lf 990909030104334484) (lf 7822284280641524072506) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315707) (lf 130856044576872) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261056275853262856) (lf 918841539252813888) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1144019871287689398) (lf 9371765731446508404766) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305037) (lf 1004417075240370184) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 8707718961494147710984) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 765699906978791436) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 1135023662652096547) (lf 12550660251) (lf 12550660251)) (node (lf 614467) (lf 15033172008) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 950363984375562252) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432583) (lf 3539285) (lf 1071944682177413140) (lf 84122371432583)) (node (lf 10847144912192639614982) (lf 6641539518842936737816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 105565196386356) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 122608298491966) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431687) (lf 107212047613968) (lf 936856485370658884) (lf 113809185431687)) (node (lf 92487031319406406334308386) (lf 9372080980121890029592) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418185) (lf 8855274923874838855732) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 950367285326413872) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 139651063988264) (lf 1062942978333311018) (lf 1220629)) (node (lf 138001528610987) (lf 1008918473160097820) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 9298059838636526469184) (lf 6510288981) (lf 6510288981)) (node (lf 17114718399) (lf 8707529810309797806088) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1089541) (lf 3244337) (lf 8707655913298387664908) (lf 1089541)) (node (lf 105014166282383) (lf 837748699420655632) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377182341) (lf 954868679756480552) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 950349690858405902) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3514795) (lf 8707800032884510294036) (lf 2885787659)) (node (lf 1400875) (lf 1143997876691861528) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 138550679928886) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 1004399484933111844) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44533509398543) (lf 900827138058944536) (lf 747687705076613156) (lf 44533509398543)) (node (lf 8929061901273685835922) (lf 123151745089564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573265) (lf 8855392017465150701620) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 1062965522482430002) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283269) (lf 15033172003) (lf 8781587024572645507120) (lf 117110136283269)) (node (lf 8389140533) (lf 954849988058611742) (lf 8389140533) (lf 8389140533)) (node (lf 104576584825608356753915930) (lf 8265060189303468556360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 7674584199774221926408) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3326269) (lf 765699907113009166) (lf 13221601413)) (node (lf 864779649745617040) (lf 138548129792016) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1646665) (lf 12215222326) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1071979316391034894) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3342701) (lf 882796797167697958) (lf 42333143965709)) (node (lf 130303739125925) (lf 123155503644696) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 139650862661696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1004407181648838694) (lf 1957999) (lf 1957999))) (node (node (lf 97317584773263) (lf 109964249595932) (lf 8781505953182282924068) (lf 97317584773263)) (node (lf 34638307680295) (lf 14227767324) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 7822284278442500816950) (lf 696403) (lf 696403)) (node (lf 8523849851) (lf 1062965523690389572) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282175639) (lf 918841538581725238) (lf 8781587035567761784900) (lf 12282175639)) (node (lf 69823216705567) (lf 139648580960286) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 950350789967396872) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7231916385199915925512) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 7674638246268285353998) (lf 11208351879)) (node (lf 10773348927599102173218) (lf 8855364976076177129488) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 110514207752328) (lf 1080963977670688822) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911015) (lf 122605479460884) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3187075) (lf 936845490254381104) (lf 918828891447050372)) (node (lf 62126769446929) (lf 9371765728147973521432) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191291231262545068174) (lf 131956428636256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913796814) (lf 1004407181917274154) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7674638256168252850316) (lf 878307491057238046) (lf 792724801667334182) (lf 7674638256168252850316)) (node (lf 1499289) (lf 918836583665713180) (lf 1499289) (lf 1499289)) (node (lf 729159) (lf 8265042167208377647162) (lf 729159) (lf 729159)) (node (lf 8389615733) (lf 1071986467847127148) (lf 8389615733) (lf 8389615733))) (node (node (lf 10268893321) (lf 1008913531800387648) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 1062972116733624328) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 8707800026287440527368) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1062937482385784844) (lf 1335429)) (node (lf 1946378253) (lf 1135030264486920288) (lf 1946378253) (lf 1946378253)) (node (lf 1613893) (lf 900818886352863272) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 950373879980359692) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 3490135) (lf 738671709728833556) (lf 110510650499205)) (node (lf 1035927981061849222) (lf 7526983234382605828120) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 116560312827956) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 122609506451536) (lf 16040943819) (lf 16040943819))) (node (node (lf 711647915559436422) (lf 878307490117713936) (lf 1062963872007028816) (lf 711647915559436422)) (node (lf 100617462112403) (lf 819741997224149020) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843418129) (lf 7822284277342989189172) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107217) (lf 116010288742448) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190542357) (lf 13087703092) (lf 801737498480230448) (lf 46731190542357)) (node (lf 1126004372998078634) (lf 1144027563506122780) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 9371864829330008408128) (lf 6510288921) (lf 6510288921)) (node (lf 17114833089) (lf 765699906710355976) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 855760901994168332) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 927820693310341136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 1144019866924613672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 950352989393338382) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3228003) (lf 765702107344224292) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 837764098891923480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724033677) (lf 116560715481146) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 1004407181514620964) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398537) (lf 1144021517937393688) (lf 6567833613938326896676) (lf 44533509398537)) (node (lf 7852171315) (lf 1409052) (lf 7852171315) (lf 7852171315)) (node (lf 114912724066449) (lf 9298167918430513791028) (lf 114912724066449) (lf 114912724066449)) (node (lf 137455262646450) (lf 122607492825138) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 7822230218758660702340) (lf 16107044931) (lf 96764808724528) (lf 7822230218758660702340)) (node (lf 1423205656265441332) (lf 810742501530304542) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 2056413) (lf 8855446073854818779212) (lf 2056413) (lf 2056413)) (node (lf 3285391) (lf 738665113464373256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 936836692953399310) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 9371756716550672252944) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729259970569) (lf 14228488276) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 950349691261059092) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797112474236461066) (lf 3375473) (lf 1071947981517602854) (lf 9887797112474236461066)) (node (lf 130304007577741) (lf 6715425574329711493144) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556295) (lf 116561923440716) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438291535) (lf 116009617653798) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 97316510998665) (lf 123156241842204) (lf 8781587017975575740452) (lf 97316510998665)) (node (lf 12282388647) (lf 17046683676) (lf 12282388647) (lf 12282388647)) (node (lf 1990867) (lf 9371846809433940754486) (lf 1990867) (lf 1990867)) (node (lf 8523833403) (lf 114356189388880) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282224791) (lf 864793393975787578) (lf 1062963868517335120) (lf 12282224791)) (node (lf 106115691405495) (lf 7822230222052832739358) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321693) (lf 950356287525617672) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 8781442887394336833544) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 936826794798612494) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 83565568294936) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302231115) (lf 1080966176693944378) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040680) (lf 116009483894820) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 43431850270727) (lf 3416479) (lf 96767761612848) (lf 43431850270727)) (node (lf 1369155863667154960) (lf 8264979098121896673304) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1004417077522071594) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1008913529518686238) (lf 8707800042780114944038) (lf 1543675923)) (node (lf 1581209) (lf 1135009369000722460) (lf 1581209) (lf 1581209)) (node (lf 974931) (lf 9298086856935755857978) (lf 974931) (lf 974931)) (node (lf 14020088513050675347548) (lf 5239505895649074839560) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805780617) (lf 1144021520621748288) (lf 10805780617) (lf 10805780617)) (node (lf 12953575585) (lf 9371900839435329765406) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 1004380791624548364) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 1071931485487693832) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 8707601870102859120652) (lf 1335431)) (node (lf 10551960965571011592206) (lf 1135039055815114819) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 1144013269854748712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 1062965519932293132) (lf 942187) (lf 942187))) (node (node (lf 7379382255801213173892) (lf 3473755) (lf 7674638249566820237332) (lf 7379382255801213173892)) (node (lf 57727112241189) (lf 10200875032) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 139650057355316) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 129757338665068) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394321764486) (lf 1144021517400522768) (lf 130852622024808) (lf 927828394321764486)) (node (lf 102816619585683) (lf 1008893184392282140) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192721) (lf 8855337974269622157364) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 1071972721602969648) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83417800140907063963435012) (lf 12885426211) (lf 8781505959779352690736) (lf 83417800140907063963435012)) (node (lf 9224227823600260169882) (lf 1135030259721961500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761883) (lf 9371873836529263165504) (lf 761883) (lf 761883)) (node (lf 2072817) (lf 87970057879560) (lf 2072817) (lf 2072817)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 8707800028486463782924) (lf 4630683653)) (node (lf 88521357598865) (lf 11543904272) (lf 88521357598865) (lf 88521357598865)) (node (lf 98531217785703672605851654) (lf 1135017065582231592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1004407180038225934) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3211625) (lf 90170691747876) (lf 13624254603)) (node (lf 837764100167843978) (lf 1008900884732313624) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960629957) (lf 139650460008506) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 122606553202724) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605734408) (lf 13087637532) (lf 792723701350400036) (lf 10035389090457605734408)) (node (lf 7852171285) (lf 131952938975260) (lf 7852171285) (lf 7852171285)) (node (lf 123709085524113) (lf 9372080995515052818484) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936101522781798452) (lf 116011228266558) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1677910035) (lf 16913031292) (lf 8707746006181656166450) (lf 1677910035)) (node (lf 35738356244535) (lf 102265185058846) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826971) (lf 9372081013107238862932) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 6493992582353198022670) (lf 4764803079)) (node (lf 352291) (lf 8264979093723850162192) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 819754099771097140) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 129757741613220) (lf 950356288330924052) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 112709673787531) (lf 3482023) (lf 855777398426681386) (lf 112709673787531)) (node (lf 8707655931444491223180) (lf 7600869289869380583448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 116562057658446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 1071972720931880998) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114910844559501) (lf 138551552344092) (lf 8781713118765142343716) (lf 114910844559501)) (node (lf 105015642841255) (lf 954862082686615580) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 8265096208204882935862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980598971) (lf 1071979320820219984) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261021641035644936) (lf 1135014320964337722) (lf 1062963869054238800) (lf 1261021641035644936)) (node (lf 140200551866551) (lf 6863008537417445982238) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369933) (lf 950367282642059272) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 801715508247674888) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3408207) (lf 8781713106670514438158) (lf 22541666230281)) (node (lf 1026919682631049378) (lf 864774695634042904) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772262603) (lf 1080980470345105492) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960214593576) (lf 116009886548010) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9961376916589078724614) (lf 3408255) (lf 1062947379332612146) (lf 9961376916589078724614)) (node (lf 132503030833297) (lf 7527136356769936703512) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523155985) (lf 7600878312461798129716) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 1071972721200316458) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422773267) (lf 1134993975838007326) (lf 1062940779310055462) (lf 3422773267)) (node (lf 4228341803) (lf 954868679756480540) (lf 4228341803) (lf 4228341803)) (node (lf 974871) (lf 8855446063959214129210) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 630578721601978376) (lf 2089087) (lf 2089087))) (node (node (lf 1946378259) (lf 1135017070347386952) (lf 1946378259) (lf 1946378259)) (node (lf 12953575585) (lf 12080021544) (lf 12953575585) (lf 12953575585)) (node (lf 1827023) (lf 1004392886252634124) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 720654015100207116) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 666609717644263436) (lf 90119)) (node (lf 3959676955) (lf 1144027565989544014) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 13690830888) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1004399483322499084) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 936836693356052500) (lf 79791760533807327459983364)) (node (lf 10847144912192706764834) (lf 1143997876691763224) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1679437) (lf 1135039059036438640) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 122607493185586) (lf 7449960523) (lf 7449960523))) (node (node (lf 87420906365067) (lf 1597475) (lf 1062953976402378814) (lf 87420906365067)) (node (lf 1080969475564863632) (lf 8855446045267516456984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750412305) (lf 7084387492795500675124) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 1004400585250062384) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013723795) (lf 116561319460904) (lf 8707746001783609655338) (lf 12013723795)) (node (lf 105015911276715) (lf 1135017065582231580) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 7600959383852160712768) (lf 1826967) (lf 1826967)) (node (lf 115457101795695841518534718) (lf 8707502788712033533960) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3326251) (lf 7231916387398939181068) (lf 1335443)) (node (lf 88521357615247) (lf 6862873421732043227152) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111478853765) (lf 1135009369000722472) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 950340894765252622) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3440993) (lf 801722105317441556) (lf 1138699)) (node (lf 57727649128485) (lf 954846689523728408) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323595) (lf 116560447045686) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429734148749317144652) (lf 1004393987374891044) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 44531361898509) (lf 878301993096364056) (lf 6494001601647080685604) (lf 44531361898509)) (node (lf 8929061901273753084066) (lf 105557411561500) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085573321) (lf 8855364995867386429492) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919390896) (lf 950367285460631602) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136283283) (lf 13691805772) (lf 882802291773046832) (lf 117110136283283)) (node (lf 8389091381) (lf 819741997224230942) (lf 8389091381) (lf 8389091381)) (node (lf 1007691) (lf 9298167925027583557696) (lf 1007691) (lf 1007691)) (node (lf 1974465) (lf 6493992579054663139336) (lf 1974465) (lf 1974465)))) (node (node (node (lf 13221568645) (lf 3244349) (lf 8781713105571002810380) (lf 13221568645)) (node (lf 123708011454623) (lf 105562780467216) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893165191) (lf 1144037459110920232) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 122605076807694) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 792724804620124198) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 102264782405656) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 123158187999296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 1004399485067329574) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520417992841) (lf 107214597963804) (lf 801730901410463780) (lf 88520417992841)) (node (lf 12148056213) (lf 13422362652) (lf 12148056213) (lf 12148056213)) (node (lf 8855446076609906966672) (lf 9297996782744185028662) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800679) (lf 122608298131518) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 864791194952532022) (lf 8781587032269226901566) (lf 10268893331)) (node (lf 69823350956063) (lf 123155906297886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 122606285029384) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 7674611221371986198536) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 8781415869095107444750) (lf 11208302727)) (node (lf 1466531) (lf 8265060158517142978576) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 1144013272942362676) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 950367283447365652) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 3309941) (lf 801737501433020464) (lf 774698310208405636)) (node (lf 35737416572945) (lf 7084369463003828371480) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532717199) (lf 131955623329876) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 1004399485335765034) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6493974569610265067656) (lf 878301993499017246) (lf 792724800862027814) (lf 6493974569610265067656)) (node (lf 1499317) (lf 954863182198259740) (lf 1499317) (lf 1499317)) (node (lf 120960574963860) (lf 8265006138411358617658) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846250171) (lf 130856849883240) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261056275853246472) (lf 927847087293972544) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9371810785588751548574) (lf 7084387480700872769566) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16980386013) (lf 116007604387848) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 7674728314962298044424) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 792721504743063564) (lf 1106053)) (node (lf 12550627475) (lf 1135023662652096579) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 16107044904) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 1004407179904008204) (lf 15101305041) (lf 15101305041))) (node (node (lf 110510650499207) (lf 3359063) (lf 87970863284244) (lf 110510650499207)) (node (lf 100066766635142) (lf 6715326495137909162008) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 109963242962996) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 116011631378500) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 878288798419763216) (lf 107762877792324) (lf 113810124972175)) (node (lf 92487031301390908245950482) (lf 86864103194652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 9297996781644673400884) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488242360368) (lf 950373882396278832) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 15944596496403) (lf 100067101294627) (lf 7674647272159237783600) (lf 15944596496403)) (node (lf 102816351084699) (lf 1135019264605519900) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 7600977398250670227520) (lf 5973385289) (lf 5973385289)) (node (lf 1148555359906676926) (lf 8781316786604770230280) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 872488965) (lf 3309873) (lf 8781442889593360089100) (lf 872488965)) (node (lf 105014032031895) (lf 1134986279256293392) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412670172896167502018) (lf 1008911876090232872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1004392886386851854) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3539297) (lf 1062930883168501780) (lf 5033271307)) (node (lf 1342104577679573002) (lf 11543969816) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130305886871693) (lf 139650191573046) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 950357388916310052) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175837705) (lf 918841536568459288) (lf 8707610890496253411364) (lf 26939175837705)) (node (lf 1482805) (lf 131948911853596) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 9298113875234985246772) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896947) (lf 1071972721737187378) (lf 7986896947) (lf 7986896947))) (node (node (lf 810731505810817156) (lf 15033172035) (lf 936845487301591088) (lf 810731505810817156)) (node (lf 8389140509) (lf 1134993975837786142) (lf 8389140509) (lf 8389140509)) (node (lf 1827037) (lf 8265069196502723313736) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 738665112659066888) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3162431) (lf 792721504877281294) (lf 11074183301)) (node (lf 1008894837821472912) (lf 139647641436176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 40136939708425) (lf 12483657786) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 116008007139342) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887580933094851559428) (lf 3162479) (lf 936839992696242214) (lf 9887580933094851559428)) (node (lf 130303739125901) (lf 131951596797976) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 116561655005256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574827) (lf 950367284655325222) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114909770817679) (lf 112161125400604) (lf 882795693897973796) (lf 114909770817679)) (node (lf 11437512784544503578646) (lf 15033171996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 679955) (lf 9298023804341949300790) (lf 679955) (lf 679955)) (node (lf 8389615675) (lf 116011631018052) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546515) (lf 954870335600754742) (lf 1071964470836527172) (lf 10671546515)) (node (lf 69823216672799) (lf 6715425577628246376478) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1004393985495842824) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 7674638242969750470664) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 792711606722494478) (lf 13355835527)) (node (lf 10773348921001831055364) (lf 8855446040869469945872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114362699792520) (lf 1135007173199233078) (lf 114362699792520) (lf 114362699792520)) (node (lf 15503777959) (lf 1062965520469164052) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 3219847) (lf 96767761514544) (lf 918828891648401540)) (node (lf 1369129474381381648) (lf 7084387477402337886232) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8781650092566125297806) (lf 138553498501216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374734) (lf 950367284923760682) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7674638256168252850312) (lf 900827138461597726) (lf 855775195645329446) (lf 7674638256168252850312)) (node (lf 12953493657) (lf 954865381221548060) (lf 12953493657) (lf 12953493657)) (node (lf 974937) (lf 9298059835337991585850) (lf 974937) (lf 974937)) (node (lf 8389615725) (lf 1071986468652433516) (lf 8389615725) (lf 8389615725))) (node (node (lf 88520954912905) (lf 1080969474624847936) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362592305) (lf 9371810767442782191646) (lf 4362592305) (lf 4362592305)) (node (lf 1135030266232471756) (lf 1071972718918615048) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3424537) (lf 8781587002582412951560) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 6125057699778824273932) (lf 1597573)) (node (lf 1946329101) (lf 1144037461594194016) (lf 1946329101) (lf 1946329101)) (node (lf 46734412161093) (lf 954862082686615592) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 1004417075508805644) (lf 876645) (lf 876645))) (node (node (lf 110511187370117) (lf 3359067) (lf 738671710534139924) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 8855148807692109463576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468941) (lf 123157382692916) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 14161281128) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600770206283894702214) (lf 1008913528579162128) (lf 1071971071261786192) (lf 7600770206283894702214)) (node (lf 102816485367955) (lf 864777994168942620) (lf 102816485367955) (lf 102816485367955)) (node (lf 62128917192777) (lf 8265006135112823734324) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 122607358509104) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46730922074117) (lf 13087719478) (lf 7674701315354766327856) (lf 46730922074117)) (node (lf 1126004372998078618) (lf 1080980466318344220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973286937) (lf 8265069192104676802624) (lf 5973286937) (lf 5973286937)) (node (lf 2089201) (lf 792721504474628104) (lf 2089201) (lf 2089201)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 882782499758440460) (lf 2483134469)) (node (lf 8191210140627843104910) (lf 1008885487810969616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172895966150788) (lf 918844280247222312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1004399483456716814) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3309923) (lf 792723705108496420) (lf 9597722763)) (node (lf 102815948431499) (lf 900814493675225112) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306960662733) (lf 123157785346106) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091597) (lf 950373881590972452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035389073414974177288) (lf 89620801110044) (lf 7010555471708161441828) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 100067101294620) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556881) (lf 9371954894725486215220) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727329415253) (lf 1004410481794383934) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087049461892) (lf 16107724912) (lf 8781713125362212110384) (lf 954862087049461892)) (node (lf 1423205655862738972) (lf 819749700785061918) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 1810587) (lf 8855446074954330406990) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 6272640657369000624136) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3375425) (lf 87970460532750) (lf 1105927)) (node (lf 1008911880453030032) (lf 6863008529720864587792) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729796874249) (lf 15033794656) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 950350790772703252) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474035109892) (lf 3408241) (lf 91270203473958) (lf 9887797112474035109892)) (node (lf 130303739076749) (lf 6862999526919656341528) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 123158993305676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573222) (lf 122606687420454) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114908697043081) (lf 123158389325852) (lf 1062939679261524004) (lf 114908697043081)) (node (lf 12282388631) (lf 837768490630152220) (lf 12282388631) (lf 12282388631)) (node (lf 1728659) (lf 9298077847537477845046) (lf 1728659) (lf 1728659)) (node (lf 17114833147) (lf 1062965524495695952) (lf 17114833147) (lf 17114833147))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 1071971067906293840) (lf 12282159239)) (node (lf 106115691405471) (lf 8264952079822667284510) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 1004399483054063624) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 792708308992917512) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3440973) (lf 8707800029585975410702) (lf 1122313)) (node (lf 125906229502117) (lf 10200776728) (lf 125906229502117) (lf 125906229502117)) (node (lf 7181279307) (lf 954873083708735560) (lf 7181279307) (lf 7181279307)) (node (lf 108807456308923179341512744) (lf 122606553661476) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789811215) (lf 3506557) (lf 855781796473192498) (lf 43432789811215)) (node (lf 11216124835161333628944) (lf 8855274908481676066840) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 44535523156041) (lf 139654889193596) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 116009886089258) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812111379) (lf 1080971123556745246) (lf 1062940778773151782) (lf 1812111379)) (node (lf 105565331554456) (lf 1144016568389681180) (lf 105565331554456) (lf 105565331554456)) (node (lf 778263) (lf 8265096210403906191418) (lf 778263) (lf 778263)) (node (lf 16980599021) (lf 720652915320127496) (lf 16980599021) (lf 16980599021))) (node (node (lf 720660063086346376) (lf 918844288233209928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581247) (lf 9372080983420424912926) (lf 1581247) (lf 1581247)) (node (lf 1040479) (lf 950340894631034892) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 74774576168968) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 747674510937079820) (lf 1597575)) (node (lf 10551960982613777399830) (lf 1135039060579942512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 1135007169977434152) (lf 117111747322053) (lf 117111747322053)) (node (lf 942115) (lf 1071972719187050508) (lf 942115) (lf 942115))) (node (node (lf 900799099506311300) (lf 3539291) (lf 792714905257377812) (lf 900799099506311300)) (node (lf 26940786663433) (lf 810731499300388888) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 102266795671606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 130856850292846) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 89620398440472) (lf 10738368616) (lf 927828394254614662)) (node (lf 133603213631667) (lf 327708) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 9298059832039456702516) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175177937) (lf 1071979318672736304) (lf 16175177937) (lf 16175177937))) (node (node (lf 83418980840616371454885892) (lf 12886237248) (lf 7674728336952530599984) (lf 83418980840616371454885892)) (node (lf 4362559541) (lf 1144037459110920220) (lf 4362559541) (lf 4362559541)) (node (lf 778315) (lf 8265096213702441074752) (lf 778315) (lf 778315)) (node (lf 2072801) (lf 1062937482117349384) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 8781587004781436207116) (lf 4630814725)) (node (lf 106113677910169) (lf 819749699845537808) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893181639) (lf 1008918473160097832) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 950367283044712462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3309929) (lf 1062939682751217700) (lf 11476787339)) (node (lf 1053944578930204834) (lf 1080958478770372632) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121509793800333) (lf 109964048269376) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 1062965521542905892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 1335324) (lf 8707655926492527198244) (lf 79724190736521)) (node (lf 64324987297813) (lf 12080021532) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178546321) (lf 7084387493895012302902) (lf 132505178546321) (lf 132505178546321)) (node (lf 13724904574675183108148) (lf 122608298033214) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080579607) (lf 17046986878) (lf 7674728344649111994430) (lf 2080579607)) (node (lf 35738356244511) (lf 105563719991326) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 9372081028500401651824) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 747672311913824264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 738668411193950222) (lf 2617368583)) (node (lf 417827) (lf 7379562399781945344016) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 837768498280611892) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1004399483859370004) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3506545) (lf 936842191719497770) (lf 112711552835723)) (node (lf 1062946280693907596) (lf 8855247886883911794712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131405666967751) (lf 123159127523406) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 1071979318001647654) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97317584773257) (lf 139651063988252) (lf 1062939679798427684) (lf 97317584773257)) (node (lf 105015642841239) (lf 1135006070465789980) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 9298167919530025418806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816755) (lf 116012436324432) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573011789929414664) (lf 900825489529700416) (lf 1071986461069115496) (lf 10330573011789929414664)) (node (lf 140200551866527) (lf 7084369466302363254814) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 936823494854443016) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 7231979435594699227144) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 1062927585170522126) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 918817891967795224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 1135023665873649748) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 122606956314666) (lf 1925227) (lf 1925227))) (node (node (lf 81605370651179753903570950) (lf 3441023) (lf 1071954578587369522) (lf 81605370651179753903570950)) (node (lf 105564995944592) (lf 7822284261949826400280) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412361) (lf 7822239241346715402292) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 1071979318270083114) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 82814444134824463330082835) (lf 1135014319085289502) (lf 7674638261661448142890) (lf 82814444134824463330082835)) (node (lf 3959840811) (lf 1008911876090232860) (lf 3959840811) (lf 3959840811)) (node (lf 103367511432038938879508502) (lf 9298167921729048674362) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884496544902529118) (lf 8707493781512778776584) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1946378251) (lf 927853686511222860) (lf 1946378251) (lf 1946378251)) (node (lf 12953460897) (lf 12214255656) (lf 12953460897) (lf 12953460897)) (node (lf 2089183) (lf 950350790235832332) (lf 2089183) (lf 2089183)) (node (lf 3440927) (lf 6493893502061884063756) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 8707529812508821061644) (lf 155655)) (node (lf 10671579283) (lf 1008922877850550356) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 13825065000) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 950357387305697292) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 79791760605864921497911300) (lf 3473749) (lf 87970863185940) (lf 79791760605864921497911300)) (node (lf 10847144904496058220550) (lf 711652306692849688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 42336231399437) (lf 100067638165556) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 104464342736958) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431691) (lf 107214597963811) (lf 1071961175657136190) (lf 113809185431691)) (node (lf 1466419) (lf 9298239960631389061144) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 7527109350565335220276) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 950363986791481392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 131954482479144) (lf 936842187961401386) (lf 12013756563)) (node (lf 138001528610995) (lf 927853678659469340) (lf 138001528610995) (lf 138001528610995)) (node (lf 1630359) (lf 7822320312737077985344) (lf 1630359) (lf 1630359)) (node (lf 17114816751) (lf 720657313366704136) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1597587) (lf 3178801) (lf 7674638245168773726220) (lf 1597587)) (node (lf 105014166282395) (lf 9297843639466133225488) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377247941) (lf 1144016568389681192) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 116009215311886) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3473761) (lf 8707745989688981749780) (lf 1006739467)) (node (lf 57727112224777) (lf 1008889885857480728) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 123157516910646) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944845590604) (lf 950352990869733412) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 26939175854089) (lf 864780748853870616) (lf 7010510435711887654948) (lf 26939175854089)) (node (lf 8929043885775664726162) (lf 112155286634524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178595529) (lf 9298086853637220974644) (lf 132505178595529) (lf 132505178595529)) (node (lf 1990771) (lf 950373882530496562) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235077) (lf 13826023502) (lf 936845486496284720) (lf 117108257235077)) (node (lf 8389091357) (lf 837756396002148382) (lf 8389091357) (lf 8389091357)) (node (lf 614427) (lf 9298239982621621616704) (lf 614427) (lf 614427)) (node (lf 1843393) (lf 6567779555349635563528) (lf 1843393) (lf 1843393)))) (node (node (node (lf 10000375941) (lf 3277117) (lf 1062926485658894348) (lf 10000375941)) (node (lf 106113677861009) (lf 116557896908816) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503777927) (lf 1135039055815114792) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 1062965520066510862) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3260781) (lf 801732003874881574) (lf 1155085)) (node (lf 130304007577771) (lf 105563317338136) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 131954281152576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 950357389050527782) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 97316511015049) (lf 107214866432028) (lf 855774096133701668) (lf 97316511015049)) (node (lf 99517749035156) (lf 13690830876) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906933904) (lf 9371783759039157452854) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800631) (lf 950373883738456132) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671562903) (lf 878307492667850806) (lf 936856481612562500) (lf 10671562903)) (node (lf 34638576148511) (lf 131951999451166) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 950349690455752712) (lf 2056347) (lf 2056347)) (node (lf 3293449) (lf 765686710423339016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 7010555459613533536270) (lf 13355786375)) (node (lf 1351717) (lf 8855355968876922372112) (lf 1351717) (lf 1351717)) (node (lf 114362699792580) (lf 837769597792239670) (lf 114362699792580) (lf 114362699792580)) (node (lf 6912794663) (lf 950373880517230612) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 3252619) (lf 855780696961564720) (lf 918813498284261508)) (node (lf 62126769446953) (lf 8264961083723387158552) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405532684431) (lf 138552693194836) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 950357389318963242) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7674566190327676371080) (lf 878304192522305566) (lf 8707655927592038826022) (lf 7674566190327676371080)) (node (lf 12953510041) (lf 1144014369366392860) (lf 12953510041) (lf 12953510041)) (node (lf 117112082825364) (lf 9298023806540972556346) (lf 117112082825364) (lf 117112082825364)) (node (lf 9372081034555501134010) (lf 14160920680) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 84122774184073) (lf 954870336271843392) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287689374) (lf 7527136360068471586846) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832804045) (lf 122604674154504) (lf 14832804045) (lf 14832804045)) (node (lf 3293461) (lf 882780301540491272) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 936836692819181580) (lf 1138821)) (node (lf 12550627467) (lf 1135023667417153620) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 16912449576) (lf 1630403) (lf 1630403)) (node (lf 15101206689) (lf 950367282910494732) (lf 15101206689) (lf 15101206689))) (node (node (lf 110511187370119) (lf 3408215) (lf 6493992585651732906004) (lf 110511187370119)) (node (lf 126456052375714) (lf 6862900447727854010392) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928820162573) (lf 112162266251316) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 122608701145156) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 13087408144) (lf 1062957274937262148) (lf 113810124955787)) (node (lf 92487031319405306755432466) (lf 94568603435036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192781) (lf 9371783757939645825076) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 1004417077924724784) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46730922074131) (lf 139651064365182) (lf 801737497674924080) (lf 46730922074131)) (node (lf 138001260109995) (lf 954876376337989660) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385241) (lf 8265060184905422045248) (lf 5973385241) (lf 5973385241)) (node (lf 2089213) (lf 738678308946083848) (lf 2089213) (lf 2089213)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 792710508016173068) (lf 2483101701)) (node (lf 105014032031887) (lf 9664004112) (lf 105014032031887) (lf 105014032031887)) (node (lf 7822338331541218279556) (lf 1080969471201902632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 950350790370050062) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3162467) (lf 81371645935636) (lf 2885804043)) (node (lf 1342130966965346338) (lf 810742501127651352) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 121510062301381) (lf 105565599039546) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 1004400584444756004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361882121) (lf 1080971123154092056) (lf 8781397866791225835556) (lf 44531361882121)) (node (lf 3557187621) (lf 138546786926620) (lf 3557187621) (lf 3557187621)) (node (lf 123709085556937) (lf 9371900851529957670964) (lf 123709085556937) (lf 123709085556937)) (node (lf 8255332403) (lf 1071979318806954034) (lf 8255332403) (lf 8255332403))) (node (node (lf 954846693886673028) (lf 15033983072) (lf 1062946276331290672) (lf 954846693886673028)) (node (lf 8389042205) (lf 1144001175226744862) (lf 8389042205) (lf 8389042205)) (node (lf 1810643) (lf 8265069198701746569292) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 8707601867903835865096) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3211583) (lf 801728704132038670) (lf 13221666949)) (node (lf 1008911880453079192) (lf 6862999522521609830416) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874309) (lf 12886310976) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 116009215361044) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 91270203375654) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 138548666662936) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 138551887888456) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1004410480183771174) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114910844559503) (lf 116559171977244) (lf 936838889426518052) (lf 114910844559503)) (node (lf 11437512784544503480342) (lf 16107044892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1745107) (lf 9371810780636921724982) (lf 1745107) (lf 1745107)) (node (lf 8523833459) (lf 114356189290576) (lf 8523833459) (lf 8523833459))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 107759925002308) (lf 12282159251)) (node (lf 11732417495893935570974) (lf 6862999530218191224862) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510321741) (lf 950352988990685192) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 792708308187611144) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3490121) (lf 8707655914397899292686) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 9298239956233342550032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362699776136) (lf 1144014372453990454) (lf 114362699776136) (lf 114362699776136)) (node (lf 130857387475110) (lf 1071972719723921428) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1171471) (lf 3375485) (lf 1062946279820984368) (lf 1171471)) (node (lf 1369155863667154984) (lf 7527109335172172431384) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8781650092566125265038) (lf 139653010145376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788341966) (lf 1004410480452206634) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7674638256168252833928) (lf 918841536971112478) (lf 882796793409601574) (lf 7674638256168252833928)) (node (lf 1581237) (lf 1008908577555300380) (lf 1581237) (lf 1581237)) (node (lf 729111) (lf 8265060181606887161914) (lf 729111) (lf 729111)) (node (lf 8389566573) (lf 129756532998252) (lf 8389566573) (lf 8389566573))) (node (node (lf 10805780629) (lf 1080971125838446656) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028272) (lf 8265096195010743402526) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 1071979315988381704) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 936823497069035528) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 6493992581253686394892) (lf 1138823)) (node (lf 10478164980977407000588) (lf 1144037463741677664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 1008905279020367912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 116007872823308) (lf 876647) (lf 876647))) (node (node (lf 110511187435657) (lf 3391835) (lf 8707610881700160389140) (lf 110511187435657)) (node (lf 26940786663461) (lf 9297870665461944008728) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947140) (lf 131953475846196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 14966587496) (lf 16846250155) (lf 16846250155))) (node (node (lf 927820697673220230) (lf 1134986279256350736) (lf 114359947657296) (lf 927820697673220230)) (node (lf 133603213615283) (lf 918821190502694940) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750363153) (lf 8855301945472603127860) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194321) (lf 1062965522348212272) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801155093) (lf 12483584058) (lf 855780693203468336) (lf 46732801155093)) (node (lf 1126004372998013082) (lf 1135023662652096540) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761931) (lf 8855365002464456196160) (lf 761931) (lf 761931)) (node (lf 2089185) (lf 801728703729385480) (lf 2089185) (lf 2089185)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 8707745985290935238668) (lf 4630618117)) (node (lf 8191210140627843072142) (lf 1080943082922639376) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 927851479636181032) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 950357387439915022) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3342691) (lf 801730904363253796) (lf 10403029131)) (node (lf 129205167038635) (lf 918828892184739864) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301325) (lf 131953878499386) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091565) (lf 1004417077119418404) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389090457605750796) (lf 107212987154460) (lf 7231916400593078714404) (lf 10035389090457605750796)) (node (lf 3557072917) (lf 112161729380380) (lf 3557072917) (lf 3557072917)) (node (lf 132505178579089) (lf 9298239976024551850036) (lf 132505178579089) (lf 132505178579089)) (node (lf 68727329300565) (lf 950373883335802942) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954862087250813060) (lf 16912769148) (lf 1062946276868194352) (lf 954862087250813060)) (node (lf 1423205656265392156) (lf 98966650126366) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 1827019) (lf 9298167936022699835476) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 6494001586253917896712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1062937482520002574) (lf 1006706695)) (node (lf 303139) (lf 9297978747454954586128) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 16912842876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 1004393986301149204) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797112474236461060) (lf 3441009) (lf 792727003643379754) (lf 9887797112474236461060)) (node (lf 792728653582860428) (lf 7084360455804573614104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100948774286038799349235726) (lf 138552156323916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 1062965521677123622) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 97317584773261) (lf 131954482479132) (lf 1071946878650482724) (lf 97317584773261)) (node (lf 12819292327) (lf 864790088797028380) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 9298086854736732602422) (lf 1744981) (lf 1744981)) (node (lf 16980599027) (lf 1062972121565462608) (lf 16980599027) (lf 16980599027))) (node (node (lf 6715326495144419672198) (lf 918841538850160698) (lf 114356994768976) (lf 6715326495144419672198)) (node (lf 106115691372703) (lf 8855247890182446678046) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 950357387037261832) (lf 8389369941) (lf 8389369941)) (node (lf 3293455) (lf 7674647250169005228040) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13745036271623) (lf 3457357) (lf 8781587005880947834894) (lf 13745036271623)) (node (lf 125905692565637) (lf 810731499300290584) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181295691) (lf 1080976072298594380) (lf 7181295691) (lf 7181295691)) (node (lf 13282128667113555558440) (lf 116009618112550) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789794827) (lf 3359103) (lf 936846589766008882) (lf 43432789794827)) (node (lf 106114751766673) (lf 9297996766251510611992) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412365) (lf 6863008549512073887796) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 122606955855914) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3422724115) (lf 1134993975837745182) (lf 1071947978162110502) (lf 3422724115)) (node (lf 1531963) (lf 918839882200645660) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 9298113878533520130106) (lf 974919) (lf 974919)) (node (lf 16980484317) (lf 6493884492663606050824) (lf 16980484317) (lf 16980484317))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1409064) (lf 106115691323553) (lf 106115691323553)) (node (lf 778271) (lf 116009215295500) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 8781713103371979554824) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 8707610877302113878028) (lf 1204363)) (node (lf 10551960982613777399822) (lf 1144046257687216240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 1144014369366392872) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1071979316256817164) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 3318163) (lf 8707655917696434176020) (lf 900803497552822404)) (node (lf 57727649128487) (lf 819738698689347608) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939107644646129676) (lf 105565330604086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930661) (lf 14161281140) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187857) (lf 107212584484888) (lf 1071986464424575084) (lf 1187857)) (node (lf 133602945163411) (lf 98959536488476) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573325) (lf 8855355988668131672116) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177905) (lf 116010288840752) (lf 16175177905) (lf 16175177905))) (node (node (lf 83418980840616371656237060) (lf 12885450816) (lf 882802290967740464) (lf 83418980840616371656237060)) (node (lf 4362559517) (lf 1135039055815114780) (lf 4362559517) (lf 4362559517)) (node (lf 680011) (lf 8855392024062220468288) (lf 680011) (lf 680011)) (node (lf 2072769) (lf 87970057977864) (lf 2072769) (lf 2072769)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 1062926485121990668) (lf 9463472261)) (node (lf 123705863954585) (lf 98965710602256) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503794375) (lf 1008919572671741992) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1004410478573158414) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3342697) (lf 1071946882005975076) (lf 13624270987)) (node (lf 1053936882281627786) (lf 1144008873553674264) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 122606553301028) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520417992845) (lf 548892) (lf 8781442902787499622436) (lf 88520417992845)) (node (lf 12148170917) (lf 12214255644) (lf 12148170917) (lf 12148170917)) (node (lf 132506252353681) (lf 7379535399074901999670) (lf 132506252353681) (lf 132506252353681)) (node (lf 112434676543674628493180980) (lf 1062972120357503038) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910023) (lf 17047249022) (lf 882809987549134910) (lf 1677910023)) (node (lf 69823350956091) (lf 112160789856286) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 950337595827666952) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 8707610875103090622472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 8707601871202370748430) (lf 4765048839)) (node (lf 1351843) (lf 7600923328666862616592) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 1008905284121002036) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 950357387842568212) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3178869) (lf 93469226631210) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 9297969744653746339864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858267791) (lf 138552290541646) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 116009617752102) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114909770817673) (lf 13087522846) (lf 765703203097755686) (lf 114909770817673)) (node (lf 855784546461073558) (lf 837769590141796380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330671253) (lf 9371954895824997842998) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816747) (lf 129756532932712) (lf 17114816747) (lf 17114816747))) (node (node (lf 1261056275853262868) (lf 900827140743299136) (lf 129750157590632) (lf 1261056275853262868)) (node (lf 140200551833759) (lf 7822239229252087496734) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369885) (lf 950373879711924232) (lf 8389369885) (lf 8389369885)) (node (lf 3391763) (lf 7674701293364533772296) (lf 3391763) (lf 3391763)))) (node (node (node (lf 40134926016521) (lf 3539279) (lf 738678309751390228) (lf 40134926016521)) (node (lf 1026919682161262724) (lf 927825091356753944) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893197963) (lf 1144030865128407124) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 116010289201200) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 97867273240626) (lf 9961593089371192508422)) (node (lf 131954281685164) (lf 9298023787849274884120) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843434569) (lf 8264961099116549947444) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 116009886187562) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 792727000690589738) (lf 10134659219)) (node (lf 3959775259) (lf 1080969471201902620) (lf 3959775259) (lf 3959775259)) (node (lf 1728711) (lf 9298239979323086733370) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902398014) (lf 720654014831771656) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3959660571) (lf 1080976073842098252) (lf 3959660571) (lf 3959660571)) (node (lf 1581233) (lf 12482723880) (lf 1581233) (lf 1581233)) (node (lf 1826975) (lf 1004393985764278284) (lf 1826975) (lf 1826975)) (node (lf 3473695) (lf 7674485122781442850828) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p33168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c354873f090a4a3a91cc66b180a097c91c52958cfe197c35192938c3e230447588aea52330647f78feb0ede3e246028d17067e3f5c0bb9290a47348e418652918e5609743b7864906de0d943ca873b11be1eb4417830f06ee0de41f18fde9a2f3e247f78c051bbe49d47f285590ace34b260ccfef180a097c1a2827f0cae3fa47f5876f18321e6c64c4c199fde3fac3b7837f1f9a1c0c1a28c051a6e306414f8fbb0f3e0d14602837f1f9a345c1f68fdf1f320d5c0f7837497f32fe436385e70ad130562b38c14a51f155c2ac84351fc91ece055825b1082211c3d687b310361f3c15880d50cfa1a1c2428fed0e221b02946c40d08694a2e0388588a513238439d52879fde3fac3b7864906fe3f3435487031fd14a16203841b0e7e4a0e4329281919e238a931c6a324c6231293fc2e91801492e340825b249549f603582908f971f2c4768828a4f30a3414780170c560b0293bc25f06ee0aea628c2d51ef201347c48215005602ac12d8c0506fe3f34921925910360b943d687c9019930167f7832d04be301413f804d24f93016628927704be195c6028fc506fa49e47eb524b8156124c925527986ee0cb41bd8fdf06a20c8c0c19278a4fb0cec7c4524b8d4a23043d6924a9197139c2c447bb8f76232a93dc8eb1021314612d8fc5065a097c6028657059609ea602cc51180a3fba93bc32d04be49dc32b827f009a49e67c4833b1fdd49de7f78c51180a3f147f5864906fe3f347f487030ede47f446087ad1036490a93ac25f00a2196413f4c519fd60cb412f924104f23f940248c511ef130167f5832d06fe3f3412f82c91ef20ccc19d8fd71f12013413f86250cb247947f48fe5098e0d4c2498fbb053e301240ac7b1102922de30f87bb116d49ce0f78f98a4e31a04157526f8d8249b6345868d0b9149ae34486e8a4d320444758826a4cf007c15a8328a487490c1578f790d020b547f5524381560ab21bfc37f24854996476881ca4c71ec44708740a4c320bc3d688410761497e34782bea4bb05dc184525b842a2cca41ac7b31069496610a80ab07620ab49238840a4af097c13e4c51898e124c6285255a48e1f22929c40d00a219642185249881a014432c84328fcf204414247b78f6e1f9a923c8eb103520c64768830a4730d2414747d184be09e2266c1571f31131e26685b1098d0dfe12f82d1059e0b0c7f58f791f8a492491c8fe50cb20dfc13f47bf88fa1322244c22b04950dfe91c8fe50cb20b447f582cf1ef20b0c7e2924901560cb49238fef0c923fbc3b78f8900660854055868104b637846ee8ddf24a61eb440d82b307020dfc24486a701aa232424ac89f0fa1122610a840d090a125424484350b5622542b287bf0bd2178445086091735494e0198215081a1f2446f80d5090a10d42ab8740a4a300cc10a840d0156096c1be81770566206c3d687c90fc203540ce84850aae10d2923c32d0d02096c1a18fd71fde0df4324876f0e560acc40d87ad11be1cea91cc2cf1ef20b0c7e280ab05a23fac340825b0c96124c91c92471fae0df4159881b0f5a2304353876f1fdd491e01b84070686491c7c4524f8f9a49364738862a4730b3c7bc803705a23fac249864b080e0b0c7e2924901561a0412d825f04fe18947f7876f0d4e230446287ad0f62206c43182b308360ddc1be85591fae48e47c4524b90360ac2924c0ab005601440268fe51f12101c3258493248f085406a87cd0f62218c20d85591fdd490e12f92411fca490c007802b009201347bc8f89248e09ec196833f1fae3fbc12e81770e56156410a819d0fc21eb4417830f06ee0df415d8fc4a48f01347c480491ef200ac007840704be188c31f86571fd63fbc24985590836218c3d887cd057e49167e280ab042a0352921d2411fca097c13c827d065a0d1419f86230c7e195c7c48fd71fde3fac0bb855904ba1cac3b7873f11be1eb4417830f06ee0df415e8fc4a483097c028865904f948fe462923d91ce202291dc64d007209c291cc183065122ce3d888b30c3d48de05e92358d2a0afa919c81b11d62302364c5e10c211b1e36386230d9148c612d805d050d046e47c87f88233046400b811aa45f3eac19b8f88a1270ce419d9092a45b016433082869fcf101c01e841b082e3f9c22785591f113f9e7f7844f1fcd48ae06185c8a45302fc2e45227817a1a3c16052258cd6488e34486f0a4430df4626521f8e460c0a90ec5f92437153c2c44fad853e0a5c7d652198bf2147c23c84eaa40b17ec902521781720b1407252158d2a1baa705ce0b1c1a1622909c5fd07d23aca908c3990ecb1d943b1863ca41f47ec11c8693841200a2348c6930d221722906c8a30cf723cc44146798cf6184c33c4885841203123fbc5d90ab6085c44288e90fed482e2e982170c0a1fd447988a2a41317f42c445758af615d43bf52078bf610f423c851d09d5481621e84eea4071d6c3bc46ef8d2a0b02376c6ef0c561bb2900c7f911f21fa28ffc77f07272004455890087230e4c2e38390a3fb1a0435146d78cbe1a1c36b51fb839a081c11c51f985d6144c0658136a3ef17dc0fc91f0a3eb1ab435d863ca3e7082c11951f1878247b28f7c5f10b16173430351ed838608728f5cfed1fd61be47e651e98be2146c2c9860a8177164c30140b7816e02ec2e451e784b60dec15751e583060c9a8f1c25704d9) (ReplayFast.packedGroup 6 0x23ac1e88265113a4a84160801f06ca0caa950cf79103605cc7d582571f8a02ac066811f05624a84340868706f63fac7f68fdf0e2a0fc4181489d9ef20d047c48215254e05cc7d582571fde1944196803904e2202c46787e51012239c42287cd118a2014475881b10220f4433e889d090a4aa4066811f25560ac47e252ab8cfa05cc7d586510d1e3fac3b786a3076e1bcc1f58302a55318d431181731f5600e41328257000a0024055819d1f8a155c2ac86951fca3fb421a866500220a241a4832a913b19f40b98fab0ca203540558fc50d1e227293bc6f524ed4a5e0b98fab0ca21bcc38c871f252d4a9e1e8832d06823e249228feea52b1bd494a52a5888200a2922c7270c6618940b98fab04ae194401c82711016233c471880911ce1f3439d873d0ed21dbc2ac8feb1fca1c7c36086c3090a12fc16392451ef14a7605580d4a52f3fb47f5876f24ed1fc6203855908310f467e681731f560f441528fe887a33f341e8929706a60994952828d06ee0d4c13281731f56003400b801900d60c9c7c1832d1fde1fc44028807101223ac47688e7103620a4422929d1f8a4a660579298a53b0e147ef83ed253a0bb47f5811f02463de416680e4a54b0d4c1328ddf1bc618b414a92a380e24a7e0378588a52f0f441a98265252218b4147529184ca0d4c1958019051947ae132862b0c660a5400c832aa3cf1a1c8f3484d84ca2132602c21517f1213600b801f052a18b419543d187a223ac40287f182e63eac7f787b384ae194419c826a87a33eec7e6826502e63eac12b83d10f660cb41a08f891fde21343f88fc525420dec7ef91eb1fda19943438c04a3d70fd494847f182e63eac12b803904d2202447388c50ca24a5c34a868f0fe247aa94bc1731f56095c7e6803904d2202447387cd252e3de410a8bf91f0602f4160529781720b028f5cfeb1fda47ac93bc67f0d452fe60538123019921360b98fab04ae3f347c4803904d220244738845100e23b44148fef10363eec6ef8377253a4a847f58fc50d1e0e1494f8fdf0caa0fb47f282ef07620ecc2ac86f3042a1da47bc82cd17f10f46426881b102209940b98fab04ae0d2493b83510506197430986170cca3f7c000800500ba3fb47c1826d0562201c7e288ed0d2a02f441482c106ee0fb417783d10de61dec37447b39f763f34132929706463fbc0b98fab06ee095c9508fc5070a3f7c1f683390f654a8640d8811055e0ab430b8005050d4a7e1bb83851fbe0fb417783b107661bcc10a87690d860b347bc529d86ee05cc7d5825724e23f141c28fdf07da1dbc1d9529b82ea10d294cc25705594a5e0b98fab03063e247f7833d17f54a1637986c0a4ef05cc7d5825706920d4c7dd82970509498e3288feea4733fa440281731f5600d46f0c2570c8e37766428270852701c41494d178cda1622642c1731f56314619c8fee9833083c1068028982b096c1bd83ed24b1301612d881110360a1c00282b0913b3fac3b786a6905f207c40a92308fe31dbc7f547ab8f56002a3f1c12305d91ef610683948f67322c2008f988f5b239c42247298cbe19ce37e867289231a5c2e4437f91ce231213dc40d097e10d213cc4070c9e156420d4175897612a42e441739fde09e4008802b009201440268f791fca3e240b9876f1fd6195c7f78279002200ac0248f7900a23f940268f8902e61dbc7f58769042a30141bf8fcd04be1244393872b02ea3f5c7ef833f06520fb413d837705960ec43d98fc4892309e40268f891fde01447f2855900923de410a802b001e30142488273067e3f5c12e8177033a1f843d6882f061e0df493b8fc489233fbc13c8011005601247bc80511fca01347c481730ede3fac3b48559042a30141bf8fcd04be09ec1658fc504b61ecc3948fdf09223f5c0bb837d033a0c3c3f087b191d620ba394c3ed06f60ec2248cfef04f2004401580491ef201447f2804d1f1205cc3b78feb05963f142ac8c0504be377c1a8832306ee314460a41738ab2193c10a8c0506fe3f3412f8de11bba05cc1db83b507da0ddc7ef817511ca05dc7eb833f06a20c8a0bac25f0e4e1cac7eb833f06a20c9a0b9c5590c9e101c42287b10fc6218c470819d033e106420d873f02e605d42ca8491090e1ca42d5889d0c37078c13ec7bd0fe109e67f78d171fd61dbc3248c191f1230141bf8fcd04f2186c3958fd7067e49d47f285591fd21c0c93142799fde345c7f5876f0c9230647c48c0506fe3f3412f827d1fae0cfc93a82791fca156401d92851fd21cfc249870311c23de43d882c9118a47f47e2427d9a2e32147f78feb0ede192460c8f89180a0dfc7e6825d02ee48e43d6882f061e0c341bb837906923f7c1fa827d0cb23fa47f28703080e4a547f692918f160f8a13ecc0518323e240bb825d24721eb4417830f06fa3f147f78d171fd61dbc324825f04fa0b247bc8215006623942ab85591fca103421a928f8bd64a1e3bc92438b861322472c73f033a1edc47252399fde345c7f5876f0c9230647c48c051182237c39f85570ab23f942068659086a12149434d1798323e247f78c0504be195c13e827f05960cfc7e28fd704b60df43958177061e490c41988e7103d321660c8f891fde30141bf8fcd1fd619243b792911fd21c0c68b8a1b190a28646238a1d067e09d414f8fd71f761cac0bb92951fda48e441787ad1182)) (q (ReplayFast.packedGroup 6 0x485e2fa874707861dfa906c8a123dd479e2fa8747079a1dfa809c3d903a647ca7f7c5930c0d23c647988f09fcf17dc1de820504393f9606586a120253eee2a5858b0aba48348f74de18aba077c441c88311e61faa6efc21d0af61dfa642c7f911f222843034801915620023fac8f30fe9318e3fc8c5191f22152471c1c723e51b262fc86c8913b17a42b24867841208ca136c03d04d920462f3841d0ac51f06043881111d61f02423c6950dd10a4e130866d052505c613085890cda05c240ec6370c560194148481b8c9a1a923f7c8ab0fdd202633586e88fcf03042e447ad8f5a202238ac68905bd184e34384348ad308641f0438780ba095c2b482870c26185c1358387086915a612b8811102623ac4768805103a09ac30a8434899b01a42c44481919e211a21ac0af0561106e132835b051d0f4611583e0860317842b2417180e20a42076c3d107fe03b41a98fbb06a23f7c3f3831106920f440b8841b1f8a05cc9178f8906ee0c0440488e7108a3fbc62482c7058a3fac7bc876f042a0ed2180c1731f563e2401c8300883705cc7d58f890072095c240417181da0d4c7dd83511fbe0d241e881731f56095c0b8841b058e0b4c7e28f79086a23ac91c44818602201447584359022206c955441b81da1f9c18881731f563144624417182e63eac12b80ed06923fac20d880511d6206c1a98fbb06a23f7c40892ab1f8a1f9c1c78311063605c47bc8035101a227c433880911ce1f34462864d086a13342408fe5098e124c65f8c8f01aa0eac00286a70c2e0a2a240c04f036910d60b98fab006a3fac3268557060a3f942af8fef0ef20ce43b78c98883705cc7d580ed0fce0c6c1888301006a05c47bc4305880e124c20d4171808e49cc0d640ed82e63eac1828f79006a03b47f581711fde19443f3837704ca095c642876f04e2202440588e7119e211447183b5042a13347c4855706824794393873e860b03b47f581731f563fbc32887e706ee0f4412b8305058a3f14642848101da3fac1e88305058a3f143408fef0ede32140b98fab0ca21f9c1bb826504ae000c01c82b31f12207c1a091e511ce1c9c944430581da3fac7f7826502e63eac182802b007a00e47f28f89081a0d048f286250e6232143b78c630ef217ac2f48434860b32140768feb02e63eac7f786510fce0ddc1e8825704e2202447388c5108a1dbc1d983eb1f324a5c0ab830489031a042408270870f491c40240ed82e63eac7f786510fce0ddc1e88257070e03b4107838d04163f14642856904e22014475881b055a02ac0578f791f060b4c0a080e5001a044a2b4c1731f5600ac01e80351fca3de425f82d301d50e1e0b887e706ee0f4413281731f56095c3458731071e1d6c1c383271f8a3f7c19683411f123fbc01c865104e2201440688eb113e206c43391e71fda1c5444e82d31ef215a4156489d82e63eac7f786510d861b1c32a84851fca3f9c7f440ed87a209940b98fab1bbe378c076848502ea12b47f28f790ca600f42b4889d02e63eac01e8653080e05c412b8c85099a09c42ab880d0836377644f8866913b05cc7d5825701aa37743e64569814a02ac7e282c724bd133610a8f891f320d040f781b081db1f9c1bb83d102e63eac12b80ed058e0b4c7e28f7901560ab40b98fab006a207c473880906030c047f440ed87a209946ef8de301da1a3c15f80c30b921c7c3bb86c681db03b40158fc50fce0ddc1e8839707e20bfc0b98fab04ae1c547f48fed06021a1c240c80511d6206c157430182e637847d540ed87a21f9c7e2837701da3de4931921707a21f9c1cb83f101da3de4011817104ca377c7cc8301029603142d884810d8a189432a83271fde0d047c48569113a085459c40ed87a2133407652179f8a0f4490b8f79099a03a290bc1731f561f9c1bb83d104ae00d40559291242e1b1a948c1731f5600d40b887e706ee0f441328ddf1bc61da4931929b0d8a18cc31a868d064e17241a085e91f123fbc44e929116714a6e0b887e706ee0f4413281731f56095c312863f064e0cb41a082711f12202494888e7108a0ed2931c0ab02e63eac01a8257242f1c547f692170d0e0acc40f8ddd91ce20246ee44ad895a13042e4521782e6498c7d5417182e6060c7c487e7062a05c4008801f06ee0f4491792171fd64a447f781731f5600e412b865104e2202440588e7119e21143f2819b076207641f58374a52308547cc8f7902ae0b4c0725217830605cc9178f890022007c3f3837707a23eac12b864d2476202447388c5108a3fbc3b783b5042a3e647bc8157242e039c7e284852521491614d8fba913b377c6f185570ab23f9432a929a8fcf0f440b98fab113a09943f383251fde0c8c0c18f89067a49123f3cfef1fd205cc7d583531f760d24330829b0f66201447587e6a543060c02381ac8fcf05cc7d582570fcd22760b98fab1fde19441a08f8900720cb41e8826504ae09c440288eb1022206c953889d25420cac1a4835106a63f7c7dd92ab1f8a0b1405c82baa5570dec15782ad0c2e001414552a182e63eac12b8651065a00e4138880911ce231400f80111f32055c90b80e501ce3f1416992a0a55312f42e452a1890a3fac3b792918d021a9a44ed2a702e63eac9488fbb113a0a6c7f4489d9ef20d047c48215254e05cc7d582571fde1944196803904e2202447387cd100a) (ReplayFast.packedGroup 6 0x23e4447485390a6234244cc853117d21a642988688877227c21d47d7913e1f5a3e3c89f0f8d1f9646787e48c3f23ac30f47ab91d61eaa44bc8eb11991f5647587d48c3f22bc30f4895916a187a449c8b10c3d16ae44d85aa912322642d5488f912a16aa435c8970b5515f6448857c8fbf224c2be47b9911e15f221dc86b087505f63ef817c80171ee400547af8f5e002a98ac6610513096414446038be2180a989c1c3043b17dc10e53118b2618162f88604a55b179c95647838bea1e0a8f8c5f723e115862f48560a58b17e496248678bfe219a471c5ff11c509e601d82788c27096c309527d84c249f2913c263244d3f5e33592148ddf098c377428184be0a0213fc25f04fd10b6206842c8867103421947338aa61cca0c4c55503110a5613082948577098c15d46118bf21842148c26105210a3e130828e851b098414645638a9e158a241c411090510be206842e8863103421844eb8bf613aa224c40f08910b0613182c0857b098c15e42bf84c60afa276c5fb09d913a62fd84e889df17ec27744f18bf613c23c6c5fd0f193eae0b98faa81db03b47eb432984ca0ca2195c26506550c9e132832686470994191432584ca0c928f2c26523c908de2ff8236846317fc11851f38bfe47ca119c5ff046508d62ff8234a5e30f6497851fb8bfe47ea987c045013108e62ff8238a61b10fc2c4530b882a1162984c21b0b4e135a983c473092d02ee0e085930be2078c95f80baa60b11e4264461b8c3622b2981d26300514c0601f80988ac3153c2b052638bfe498a97fc5591e3d48de2fc85e30a5e1842431c5f1246d0dfe1bf8862911307e495e486d911221b242fc85f11e93fbe2f88feea5fb04140848028a5db071c96946078be2181a973c4790bc6147c26152e38bee06f410e52b398a20fba3abc7590eae18f26f0c5b50b8e1de26efc8e910d9321695f81da989b16540f147f98ff2313c1cf8c4c91ef23e42fa88f70efd20ce473883299071d4c2fa83c90e8e1dfa63dc5d30ea607fc1e58c699bbe15bc2b691fe98cb15542c44c638bfe10f429492b28ab7152c2ad47f98f3a1fe255fc1931bc12ade2fb92e2956b16f42c447d990da23a43ec4ab18872116a46bc5dd25d9222647488d68ff322245fb8c4f18c62ac455d81bd156a1fe447c88550f1e1e6c6418c81078a4bea55ac1f90bee08741e2878f19052ac66318889189e17dc2e98ab10ade15b42c585930b222ae455a85e9255a2adc3c7879b157e2af41e292e70a1e23e44508608956322246278c6307522ac43c78c6906ca3192634c3a9078a4be41b28aae956322246278c6315621e3c55f8c6f07824be2558c5d303f217dc1e2860725f2228455888f90ff247c2631c889189e07e42fb8bf718f60dac3cd8c69190247c41e082e718c531ee1b58c850b16222462783a90ba607e463d879b25fa15943c78c7ea5fb17dc62d83c111524bf263dcc850b162fdc4448c4f0752174c0fc85f7078a22a43cd92fd0aca4bec63d52fd97ee318497dc2e707dd32164448c4f06d6174c0fc85f7190a0ea41b88c5a990b32148f847b58016227c3da52f98ba607e4963c5f7258d48d61319234a3db06f40ef4fc1841e11f42e44bb18bee0f348f648898f3a2ec242fc8ab11111f7642f87dc9f633fcc7d8829b1f8121e647c887883cb1d6c36e41db83ca15bc0ed52f7a45e234a956c54f255920462a7881091b3236c46c523783824b025d8c78f17611586211856098b348dc95a4bb198b2313c5d892fb25ee1d6c10592f907294bde97b8c54a5f74bec62a52d78b1e4b5a97dc3d925ed15962a785e90ac94bde97b8c4b0bea2ab40e092c10316064c44e8c52a5ef0dc497b52f986224bde1d48c48a5eb153c2b252378ec20f6c105923725e147fe2fa91fea5e706ac0d28028a5e317fc0e9820b04714bbe2f48778a5db032c10b52eb88f21722974c5c509954b562f885d10e964b52973c7f911ee08742d4877ea3ff47fc10e52e58b6616d41ca50138bfe404a971c21d18c7318c1f752e189c2046241dc8f91075223647c888d0af94b7e42083b4a4bf497c1f752dd8b52479a42ec85f10b94b6e47f887d91b621f296cc07d03c54b5e0c981dea57b17dc1e692bca5ab1dfc91c8606a46f48dc1cb52d38bfe0f748f9456583521592301c5910a2a180a968c5530b9102de05b8028a59f1d2c8f352cd8af20772965c07d03b94a462ff9290a57b1d2c95e91eca593164428b8604a5230f548f9489d8a9e22727f7c5d31fdd22a642a885b11f222ac3fc88a925220872180c54f06014b1e7f781bd115a0874401c85f10054b162f185350c214b0e1a6883d91d220f2960c5d30b263fbc0ef92bf914a1fb647487ec9fcf1d4c7f392bd8726479a95dc85510b623e445587f9115208742cd860698a3314447b48e18e76211447388e0a4e749cc3fc52b989c21baa3aec75f0eba18f295bc5530eba1cca2b3c54f0acd4ad62fe876107ba1e32959c10d09d54ac62a785e70ac94abe2a78564a55b10742b04fe783863f9a953c54f0ac14a6e45588a8a40348040ef40a383a211042c440a18142003405152978d961c32948c56f0c0d4a2618883908dbb0c441ca46db8db61b7431e4ddf8bea377a939c8f91141377e30388a111f21fe447b8ddea4c7082408282309bc3163c2a58de0a4bf22a4455885aa4732284917c8f911ed))) (q (q (ReplayFast.packedGroup 6 0x19d444c880ea7cf140c45b53e5a1ca0df486b53e38b86130a989c20b04694b7696e9312a7c3111408584eaa7bf1d1c96a53dd840e073411948d18e7223429edc74706994e669cc8416a583081c96053d9837a23b245ec675010e1f1c45e53d7838228f29eac4e10a894f4e01f80e6a7a313dc9e7c47309b14c9e0e89326a477142c239843924754f360c9858f03f248029e5c3af19cd4f2629d846c957f17640e08abea78f01d423453c589061722900c1c324024c4a3afc75f0f194f0e91e87cca7830b5c91382e0a77f05fc0eb53bda77a2ee41e58c9ca77b0f241e68bbaa77706f490092e2a773013c94653b58b32181a961c78324721812637c87309391eb63d683b698db31b463752658e8e22de45b860498db0ccc63642818cae0b5414050ff8382077a637cc6f21fd3cce20a855a9d7f0f346524eaf801e0afa640c0af055931be19790c098db0ce485b4c6b98d63ccc19c8eae98d70ccc1978ebe98ab0adc31e4bb58e8e4b0c47e4abda4ca20a255dcffb1efe04b48264aad8a361822056c0ad18a528f60c888ec931b06440ef40ad989e1e9c05648b791ee228235ac07b03b506de2f586b5098506c60db80110361224e28880cb11b502b66278369166602b462788930f4a2af2449c1930f4a32044318c6a815b02b43d38c4e81cb0124072484f817a00a2056cc4f0f3e02b20dfc8b700ee002a056cc53015a2ab20ddc6a1093902b60568369189d02b69da8abb166631540c98c4f176a02b44318c6c815b313c3cc85d903263fbc451867b0aba1cd42ad864f080e1fd4450922f0be2152c4278217006e1dac44780ad276e263451e8c6f277215ec0dd81bf0efa1ed436786cd1129213e2ec81931fde228c33d855d0e6a0e9c2ad864f080e228491785a9276e263451e8c6f277215ec96a877d0d9e1b34449884f079d4ee60c98fef114a1fb40ee807b17ed4ede0c98862976b064c120886317694ed66298b33155a31549d9c1bd2763064c47653afa68e2282980c06526014eb620885c8a75722b43ee8138a753173430253a78dc213a296ed27323dd0e4e1c98782907f1a6406182be900320fc41e880111fa4b720f2c20b03c94e9610283cb0ea631a29d1c6890c794e86188939f8ec20e529b5c0f526d613629b0c0f5043531e6102936095772aec55c859318f12aee2c7858b15754e7603d80baa73709c49ccc869101d4e5e37286e30c794e5632a8430976307e45d8539383f20872224c4490b114e4694d8606a71f03d4829538d8ec21e329c5c43d09d14e269b388a2a70f4a6c3045385809610ba9c1c5c509914e0607a821ea6ff10e4933537d821600a29bdc06b05294de69ad8778a6ef0c74399529781de049c94b84f0a6eb19649465373a222433414d90b8a6e321f4453536f89ee499a9b6c3c7040a4c4a9b5c5a704354da63fa8216a6cf032c9a6536587be08ca9b1c87d11fe1e0a9b0c3cb25c5217e42f87728fbf17d40e087470fbe24043be52db89aa4b6c3be535f8a4e4cda93cd2790ab911666ef8458a59b117422d855925994d7624e85a50ee54d6e2e184caa6b3183c12a535787be1e329aac019035915f647e81c10af94d4e43e87fea6a31d2c3be534f808a00fc263534d8bba1fd443982170b4e12629a5c5a50ef94d262d4877ea68f046c91792dda5ba2ec29a2c67f0c8219d4352889b913622ea9a1c38f0b914d061058238a67f007c0d64313839e0c4a99ec0bd24694cbe1e6932f23cd4cee44e818b254e0774209857908b14ce634884e509054cde21e84eaa66b11f426253338872135a998c045085d3eee23d85c883ab07547dd532f92022004110532d8ba6181c0fc932b9142046c10d53298ab619ec4518604a64f07340145325846e4c8e118820b07c54c86350870aa63f164c305531d818a00a2189c31303114c6e365931988f213a298bc47309ad4c262d384d6a593191c8f152c1839a062295dc66b05294aae34886eaa4f3220c0ee52778d421c22938c11b1142182a933c47309a949762e99310a4b34a9c95781ab0861494623c84ea894b12942e4523b8da213523d7c7af0f9948b6030806709d5484e02080450ac5483e0338588a417109c9534fbb839e00a27d6c49709aa21e443848f986624942479c5f3261123b62f892c091d717c495d48a98be222a2474c2592555096e12d925891cf17fc90747f78a961fda46dc5f1241523462e68fba919f17fc90948cd8be24b22136c65304d9028e2ff80a29187098c93c48bf8c8249da21ac25908690c163258304916b0a747d648b18042499a457c25d24b922ae150922c913f096c93845f784ae48ea10fc5f7043d0a0e12c82828c1717c4305430d84ba0c32185c25d06150c3e12e830e86130974184428784b20a1a145c25905150a1612c82848563096c15842ad84b60ab2159c25b05650abe12d82ae882f101c20b4419880e1062135c25704d509c612b827089af17cc26b455d8a961572304c5f10c111dfe2fa877e843717dc10d42218bee08823c0c5f50f011df62fa877c8f0b17d43c244db8be6136a26ac5f309a913662f984d884df095c137426984ae09a23efc8ab0fbd1f6e45587da90df22ac43747af91ce1eba3e2c8e70f89224e4768892908723b4421480791da201a44dc8ed118521de46d88768afb23a42be486b91e621aa0bec8f302f921ce4798872911f) (ReplayFast.packedGroup 6 0x1954218844b1e1e3842704c32d1c1209aa708c655009612fc77b868704f60cb42fc85ff100a202c92387e5056202940018e111cd606a4073811f05da0fac1278e969e1f191c37e865f27d209aa780c6fd0cbe19d2767c06b016a047271fc11f01cd388e2fd85ff1dde184c1588e3f014a00146fd94451d9d384602584bf04f6155c77b82af05620294004819d01ce047c1cf82ec9c1319443238f688f6720ac413923d248e09a413580030c2a191c328864d1ec20b341588f0087f305e41718c35289a0cb417082d707f21bcc704882b247a1ecc1354e098bf217fc17782f107d6047c6fc8c2786e2094a1fcc32d0b0617f42c285ff0f6609ac1fc880d100e37744148c2707d60fb47058365070a0f92613c5fb0bf20bbc17686ff023e38542a385450962112c2428e11007a105a3d9c6511c450fe6196826b10164a04704832d1c461cac14487690e750a262fe85f906de1ea20bccc35065a160c2fe85850bfe51ec0bc8c27100a49ec3d982c51c160a246ff83f91c1b0d5c1f44289858a17ec2fe85ff051237cc02e8ce11c3e1bb470c82f9262a0d241f44ce180ba37ea144c2c50bf617f42ff80bd0232047417b82fb00aa0fa437683491c3e199414447b3865a30d40bc8c27100a491ca3d85fb0bfe1ecc7068eeb28f23d0c30994751c751ece1fc876d8bfa17fc67083e882f330d4a26832d0bf617fc702817905b23b943d98805101e49ec92388990eda3c743098e35016a047403580551bf63b123b6c5fb0bfa17fc34486ed244a1bc478a86f30e263b1432e86470cea3c3c1c384551c6a3754397c13d023105e6a3d8e05186a0b340bc472d80ca00a20bccf090bfa17fc0bc83490e5a0fa20bcc5ff174217f40bc8c108e5b0fec7404179865a3c64326826b100a1ec478485fd0bfe1db41f583e706ee0e14782830b06121cb43978179040247fa3b6c32d1e321934135880b09023c242fe85f90bfe2ff43b6836107cd1db61bb83d307620ecc66285df03f21db4634547b8b7616e41dc947b072a0c44a42c5fd0bfe520e5fe948197420f34608547f878e32ea3d9c7b31e4151ee2fe85ff17fe30441e58ba0984f09ac323864d28f52e9e6108ba7078a309aa3ec05d050d51ee7b082d31c3151e62fd85fd28ef1c64376547582820462a39c363049d51c640a8286a8cb51545ff4dfb8cca0a1a670d46507cd29362fd85fd0bfe2f2c67080f5149930d6a268dfb186a0db475d85830bf217fc73a825102a205646e48eb708da51be22a8c02a77b17fc9de4cb18bf617fc5dd8cb101ea290a61cc6f3287130de357863c986b3aec2fd85830bf217fc73a824d01c205640a88eb708da372422a8c39186e13dc61a546d80ba1984143546b8bf617f4a30c69528c151662fe8c10987b02f43774a358bf617e461f84fb187928ce2fd85f9146628d4a2c85030d7228daa34c8a1275151962dd85b928c9519e08c8e40a753162c9d4546586220e62a31c5fb0bfe2e8407a8c06a8c319ac378544da89a1004a2fc5f90bfe51761b8824e9033226440c545b80c20452a2cc5fb0bf228d451984f7146151562fe85f90bfe5152a2bc76f165d51366fc82c905aa5132a2acc111742302c63d8b1ca8a717ec2fe94518de61bb2a27c66b24f9513674d8e7d0b7616e42d6833f1d0a0e64750877906fa1dbc612544b806a09a2a24c5fb0bfe511e05e944580d604720f3c1e7277d033e01b8417249e033a038c07100d613aaa1fc64d287e48fc35254418cbe5102a21c0ab1579510632393e9287d4ae6344866b0e264ae2a1fc03523c52af634382f1157a0ac2a1ec05d28791f2e17887cb01a150f6330926985e249a4143543b887213f426b540b807e04f4a05435d830a0d741934da98a1e36a26d5c4f909fe36aa6d4c5030a2a36a2a1cc6890d8150de2f492a6a86b1b7c22184e88d63179c23c85210d62109c261410f821e2212a19c59109fa1812a18c59127fd50be2c8860aa52b190494a542d80d65002a15c56b0af21814939821c87af074c1eb8241046d50a628186d111fe1df42b685770c0a4dc426a48ff91fe240443e929b09aa15ac30253638da248ec3a39362812302440d381f4857b0af416080b905c11b16347865705961b1288fd11f21e21c0c88d40eb8592012407551258bd217ac9464fb783e206b27d0cfb7054a0a7c1548fa09f6f4494153829b1f6d44968928fa4a3cb40c48f29004a84f3e6c867829921755096007801f035d508e0068019035d508625c8544a83f195c92b541d85360a7c89a541b8fba22b2a0cc0cb0275505e34a82bca24b0a84892537b8cd64deaa0ac4d92827165c302540d8b0e07340e8940d09d550462e7850f0c09503e088940d821e00a2a05c0b501cd502605c80e6a80f01340288562a80b18bc31a86eaa807188c3755401852a19ac3c653afa75e181a637cc6f11454ffe2e88604a6d31fec06585dd26d14ff62d284d4a7f723fc43e923aa7f317849fad2a727ea4aba9fbd2af254e060c9fac04f03592ec62d985b5072d0e4e1e6839317614fce68b8294a3f747ec9f8823911ce171422284eaa7e3161c0e884eb08fe00a29f7c68d09052256023804b0ac51a4e9ee92fd08eb4f7411b823503a21a4a140c049050110ee05a81168377144c0dd405b8b3e11cc23a888d112a016c21d53ed8b26181a9f5c76f09390c963128324a7d3)) (q (ReplayFast.packedGroup 6 0x17f42ff83e88e7b0cb40588b271cea512c4059281100a1ec475086510e561cf41d6873a8e7b1cac2fe85f90bfe2cac5868b31184e1cf42e693a5275e0c2a613c58b0e792c9e2dd85b90bfa17fc593833f072a30861b283e897cb3a041f68e8a975312540664ba7842a2c72593cb27184217e461685fd186617fc5d48c7b16492c9e2ff8bff073e2c341a285f90bfa2cac59893a50b9e173459392b1165128d65ff839f0bfa17fc5868b311fce2c82519c5fd0bfe2e9c2fe85ff14662ea41e58c32946717f42ff83bd077e2eba44bc3cd07922f9240dc5fd0bfe1c4e6578bbd0796332a30bc0591bf517be1e38d6887f3188c160426b80ca094e335829082f31cac18540b3815e0ac2058cc35289a0cb42fd85fd02f20b8c05880b3005e09a4402880f100e49ec92388991052094c13582e11c3e1a3c70c86470dda1bc437987130cba0e1c70a426b82f202c4059832d186a00bc134880524f6201c414944d248e094c166826a870f115433a42ed8b7217f42fc85ad070d09ae2dc85fd0bf216b413582ed05e20fac37983878ef21ea2135c5fb0bfe047c09381190bf217fc7258e2928a60bbc1f58c2684a70b8c12b82d905ae09ac1c383f90bde094c0938e45115638c2129c6890bf617f42fc82f10de61b9c32e825311561c1c76884b91cf205642a245ef80ea17ec2c185f90c2e0bc437985ef01c204fc0a1846d1d2636a46d58c3e8bdf28cc2f746178bf617fc3d945ef8bfe17ec05a811500aa1a242fe85f90dce19741438ed109724f521fcc5fb0bfa17e42ff8edd00b20a0c14383490c2e0abc1bb837b1e860f941f582ed05de047c09986f310350e1e2fd85ff1d9e17f42ff83871c96049c94c82ed06ee0df41bd83eb1e5e3d0c1ad83e4870f17ec2fe86890cd61b9c379871305e2049c0998e4084d717ec2fe8efd1dee22ac9128ec2816702c40bc82e3186a513419680b305b20b5c2f78efd1bde0fe43978e4b070e3b742fd85fd0bf217fc7b2864704d62014403924710524a641bb837d06f63cbc7a1835b07ca0fac17786f30e0e206ea108f5a8e5f17ec2ff872e8bdf17ec2ff85ef1dee379c40d872f1c89206e2fd85fd070e489476a45ef8bf617f4323826b100e20a42f78dd1103637041c392251b99206e2fd85fd28a217ec2ff82f10f67047c08c45ef8bf617fc3d988970e5e191c1358807105217bc40d82ee912f17ec2fc84b90e2605542a245ef8c8e09ac40388290bde0bc440dc7071de639041c38ed08f6717ec2fe92248bdf047c6d640b3816230d419680b3059a387c70c864704d6201493d85ef28d637fa2f7c5fb0bfe1984143805500ba37cc05e811c816702c40bc82e3186a513419682e11c12201c41480b28a8717ec2ff8061023902ce059811f05e2514c6f783f982a23a72059c0b305de514c7b687031ec90e062fd85fd0dd9094e76a947d1c8902ce1f685ff0bf604641f5832d0bfa382440285ef24f60f9c1f482b7069202cca3586ed0de21bcc32e82f1050a225a059c5f90bfe094c74e40b182f230d419685fb0bfe0fe43d980b1059a02cc1c081190a850e0608f838105e21be46f5425386c6094a2f7c5f90bfe3a2c51a8dd88a8730d40bc83f9065a1ecc05882cd016617e42ff881b070217bc2a182ef07d63824402927b19c2378a704c26b0c8e19347b04dad87d617e42ff8dad0256378e51a8e289b5b17e42ff8e93146b07cc1294381823e05541c082f0912f518c718481b9b8237ac37c946305e1150e61a817907f20cb43d980b1059a17bc177854305e117be37c86fd1ec1150e0bc83f90162518c1f685fd0bfe0fac2a18e311c1a38ea2a1c5fb0bfe046409f94491cf102ce166832d0f6617ec2ff80b307020bc408f81270266519a1c0c6ff0df23d5a059c32d005e09a440787bb101a1f1c6ee80b9059a1ecc059844b1e1e0e042a1811f02860bc404386f900ae39222a1c5fb0bf2151437982ef07d617e42ff8c271d2d0e0601785fb0bfe121407084b307020bc404386f900aa015c2a14381805e17ec2fc85ff024e0e04128824d07d6076417780890df201542a1c1151c910e0674d8e8f0c9a105a059c5fb0bf217fc059848501c2151c37982ef07d6094474d867f103502ce2fd85f90a860e042a040b1865a30d40bc83f90f660b8ca2682d91c122014406927b248e225c6ee87c71c22388c329803d016202cc51a84511b5a12e42f74dad8bf617fc77986870c260ac472080a5000a37eca228ed0946b17ec2ff8417090a17bc51a811f024e04cc72080b5022a01540358dfb1da128d617880870dfe001477986d98d0e0ac22f7c5fb0bf2150436c83818de6047c17840b380ea160c23540b19c4600f4329869d0f6602cc2258f0f016102ce1c08417146a1bfc05984b901c217ba51ac3810bf617e4178811f0db217bc28085171b6a1ae46d746d98bf617e425c85428bdf17ec2ff85ee870317ec2fc85ff090a02cc178811f0a860e042f7cef31bc61a1c30982b11c820294a2d43818bf617e428884fb0a1a36b2059c5fb0bf217fc37986ff0a823bcc6f186870c260ac472080a5027a516a058ce230896106420b854b0baa12142f78ef70d0e184c15782b1016602c436c86ff093a21c41c0888e8db317bc1788a35093a21c443c888f0ea61b6436a866309ad28d62888a349c47388c3438eee9c233824196804b097e) (q (ReplayFast.packedGroup 6 0xbd62dd85b90e5d0a261b2808305da0bd414485fd0bfe0f4c14b86d307d23b2c1f686dc8da70bb404182f507a60a5c14483eb0da61b7619685bb0b723b2c6168377072a0ecc1a088451dc2395c91e8651007209c21e9c08305da0b8c36e840107a51b762fe85ff07d2206c46746d385c61b4a17ac6dd051a019417a8ebb186b0aa46e442f5854a0a8c17a46dd86c20d5c36e8bbb1d660a9479e42f9806a09c2176c36f0bfa17fc176836507d23c2461a8da905f130ce40787bb0d4521265dd8e8a85db17fc17682fb051217f438f8c210b5a30cc2dc8e8b17761b743bc8848975347f4919861285db020c2dd85b9157a0bb416882c706ca0e5c5dd8eb31e7a0a6c1538ba9048e37625ffc6d119bd2936335828e909317f42ff8cf517920f346554843892a212217bc6d116910a2617b82888f870cfc1ca42898ed20a222a1c06b05190bde17b8843010616ec2dc87c317fe31142a18e31052e38b41b0833f07ea38ec1ca8c2c8a873114041884305ee1f0c5ff85bb0b7202c42a18361067e0fd4397c395185a29322a1c083016209d413985ff0bf60464397854300c2052405e82dd0d72160c2d6836d068a027c957928d08cd3116041884305ee1f0c5ff8e351d8a0fac1968f1501620a846ea833f068a1cbc2a18f051cba381405e83f51dca3c241c1825a97ff31145ff8e34988b2ffc72282a91b820d841234bff80d60d841464a4d9bb20aa479e47c38b7616e45268abd0f860e5c5ff8083188a2ea414f8bbb1e793116035836505192ea62dd85b9072e2eec76547c397fe29340419449017a150c5d482cb0f860a7414f8de697ff293455e82f701062ffca2480bd1d8a150c6ea82a11e292ffe78485bb0b720e5c5ddcbbb05f12ea65d48297053a37225d4cdcd05463a92526c2f71086293455ec5ff0bfa3082526ce351c76206e1f682f98bfa17fc665881b0dba30d217bc84305ee17fc2fd82fb02320be46198e2885ef210c3b485fd0bf21ea42fd85ff05ee04642018e2890872af45d48a4d1086100c7454843957a29345d487690b7616e42fe85f917fe0e5c42185fb0bfe32c41d08bbd198203d45224bff865a160c2c282c3058e0b147598f3f1c16193401a827105da1c8c38c880f0de63ce47a187bb091e19fc3524a4d97522af42fe85ff17fe1b745268c35179632b41e08cca986b2f045de83c317712f061e283cd193d29362fd82f7149a2f041e68ca301ea29025e0c5fb0bfa0be437682f7149a17fc5e04bff8bf617f42ff8bbb10360bdc17c8cb1149a1bb41e58bc197822f1c36884031d392eee2fe85ff17fe32ec1e28bba97ff17f42ff83bd077e2f2a5d4cabd0b7616e45d4839717fe30d47844bff957a2ea42dd85b9072e2ffc61ac365185b17f42ff93bd179651fc6564bff957a020c5ff8c079d960a7c79e4bff957a2ea4775876917fe3d0c309882510a63d143b78f3f05121bcc38e8f3d1e721b5e26886d697ff17ec2fe922517cb3cfc3b78f4497530d9455e8ba8975f0e9c65a4ba9810616ec2dc836f06e22ea41a2834101620e544614ba98bf216b49578b2717522f946624ba997ca2d0c64f8ac717434edc6614b278bf217fc12746dd8b7616e436e4abd8bfa17fc1fa8c20946700cc10a8ba890870bec3d447c39db21dbc770473d80ca0a42369c3f307a73a0473a8297054a0a8c73c82f5851a01946f3424780ca0a32058c0b1048e3a941528ed4848f0a7c14b8eba81633aac78a829b1d89020e058873d010628cc5938a2f05ea091c1fd85fb0bfa1bb4063871702d5091e058873d010628cc17a8b27145e1f0c42180c7048e059458e8e9d28b20ee42fd85f90bfe2e846058c0728aa03e497c86d317fe2a6c740926907a6022c1468e78848f1cf40418b27145e0ee42fc85ff048e2e846058b1d25f22a6a421c3fb0bf617f437986ed10850bd639e80830bf617f41fd82f50dda3034421ce9d0bf617f44218c1085eb02c406380830e7a0fec5198b27145e0fac37985fb0bfe3a0417a882b102a2af408e854300d605bc6e28e790e2e185c74e4abd9d021bcc05280bd05ba39f43888abd1d392c9e2fd85ff023e518c08c87c29467020c39e85fb0bfe0bdc1fb8119145e518c71448438da2301a3e1c3fb1c51020e39e83eb016216ec2dc85fd0bf217fca328377072a0c44a4288430f862c9c5198083188a2ebc97c8aaa964f16e42dd9465072a0c44a42839706ee1cf41f580b1065a16b41d88845247a512c75982cb1e7e1de4a2b8f44810707642fd85ff042a3a2c7318247068607b408c8eb31bb238ec01a812100ae020a421c32d100e210ca2583b11d6608541a18e62946716e42dd9465072a0c4439e85ff17422ff458e81f9257a1e7c607476d8dfa0bba2a0c44b0a811cf6600873d164e02c406385f90bfe1db416b8a3328ba2f92519c5fd0bfe0e141f3476d985a1db42dd85b9072e28cc6c38d691d1530b61638c2d186a30ca616c2c7164e02c42fd85fd1cea30b4a3b8e9c985b3a6c33f82ed0de630b26c3cc331d151cf639e8c00946b16446c3473d8b7616e439e8c27072a28d25edc5ff1b560f141e183bf17b536ae2fe85ff1b532f2c1e08cac9ad317ec2fe82fb02c6052c51986ed1e863ce471d84d1180d1cf62fc873d0bfe51ca61fd3c3019930d617d82ec986717e42ff82508e7b1cf47424c2d8e4650fc2478e92984f) (ReplayFast.packedGroup 6 0x2254a038052a62b13d49bf53018afe172295bc41d08dd4a9625185c8a53314ec3644427884e381222cc459114949a62e886069a1b0f0465544dd89ba16225aecb5d1a19492e1d683a116a948e61d483ab16a148ce1d483ab073a2dca912d225167a479e1d691e6a44b0eac8f3520185d629028f3cc9907522d425aec39f16b947561d48c98a2ef2cf40c98ac0a2cb13dc98b4ec39d861722074c2c901d144be1ed938ca25719542164fe7818e0b5a7dec8150f993d969298f6508613ec61e28ad09d871d8476183971f5b1a642414f6d8eca17227b5c6cb27190d561aa85889ed3103c952449f8ee6169424f4f658caa0b627adc87311e24d727abc2eb19e1357e42c83ee988b104c7024c0b878a0f046af483199d60b9c6054813902620c41874817873231141cb47b58f6a205a7a2c6bb0ef13cfe29492049e0b18847824df38c5e103c31a84111be53cf605a8f3c8d8f0b1c3634f3d80c2044a79cd22f0f053cd602893749e670d14026827e9e5f060c1944f1d851a0a3c0378d169e33030c16044a184be098c16b449b8936165c2504f1583060d04193468d8caa1a343604f0f8cae09fa784c68f0d813c1631586c09dfb1a3c1604ef781ea135a779c06101313bbe16a86c69dd70d6c1954ee5858a03a2770c2d30d8d3b7631286330d8123fe47f87829d670f3475940e9817203a2083c10726f93b6615a83969dab11142784ed18bf610f490d4ecf8b9e181a765cd3f00fa2952355c6ab0c793b1632a93b89b8310f46e04ec38bfa1d8491583969d774afc9f64eb785ce0bac51c4eb38382077c90087e90b5248bc8f34ea5840a0ef455b4ea1a3b642ac2ac91c89d3b3c5c7af86fd1ed529a606c80df0051259618a81c5031101ce0e4807292a3144c28784f914d117562a585d510d5253e4a78951005125164a289430051258e4b18965005125e64bc897d00513a6e29493369d2f0efc1dd8b669d1f14ac3084e7d8baa3cca73cc29f287939d62e993ae931b07044c64e6b83864cba2a6c3db274105f62a6817c9cc717f47054e5d8e96485a0f3c06303cd043e23f810e81d702e40754e5783a64d920f2c3d903c909b612b826c860b00dc1824e4b8c6618b437587310f1939262c585cd265138c60e38e309c8b0c5c95b4e418da24ff43c04e3b8e960f146344e358c06145445388d90e1d38c611e92909c5b13f421c84d49c47172405f93389c3f11cc7d64e19841617fc3ad85eb0b91385610582309c2311cca1d4e0b8aa2103c2c44e098ea650a2436c08110d938162f092a69bf3104431a840f0c5e14ac6fc4de79bce3ec415082a7225d37fe2998dd49bf7474c8d386f923a937e637484e89be71ba42784def936a37ae36889be9bcf3fcc8bb829922ad374629e8dd4916b3e846e888b522560a8c7de4de387961dfc4fec57b043906de29b81b687130e242e449f787964e024fac4f31b9a06dc4fa84f70a1227da4fac9fd09fa27d20dbc40d082206da6ecc877114d3756206840f012e11a26e8cfa11f9e44ec14c91649b9b103420784669b93154420781cb0b1137164f1841513cd21b627f8ab110da1c3a6e0c10708fe13aa42fc5d710be15726d5c513264133867f79239190531f62fc85ff049930d63049273043d300e2cc85a9258d2c9e40189030f0109ee025865504f52c3e006800f023926de4db89bb0c790afe6d582be8107020c1378c4e9157099413183988bdf1a6c31e45ad80ba49a217ec259115509be5938b0f07d6020c137815705f909be5938b0f07d6020c137815305f909be2d68b27161e0fac041858305fe0bf40ad81410bde30d4236871f0e3231f41378ebb1b9251bc75b426f8b0611b4196864d1d263714017826f100a49ec60184551daa39146708f6498fb160c2368f611eae51bc6f54c35986a3a9475d82a11b9130d661a8dcd0536379a61ac299054e3b522d6c5ad07d6020c2dd85b90bfa17fc1b283e9051e0a343158017057e0e5a5f6c15326012f960328098964f020c5fb8b270bde0d94123872f97da1cba5ddc5bb0b7217f42ff8e0d07292c9e61a83650b5a0fac2dd85b90bfa17fc058833f1ad116b61f585fd0bfe0f9c61a8b0f07d62eec7458b2703e607bc6ec8e630b5a3acc1538f3c8b5b020c2dc85ad0092490492b92a71e6a3d1432b85590ef22f9463e4dad8092507a6d5c62324ad2eee1f58bba957b162c9d742bb81720aea424c15104a117be55e83eb0b7616e42fc85ff067e0e5442485ef28ba3a2a424c3eb157a16e42dd833f072a17e42ff8363049e212255ec3eb157936a634382ae9b0f1cac1874d6987d20e5269ec2a517ed2c3e58783eb28bd206e01a881a99bf08149714cb18086495a622c31107d130d60418bf6985b123c59b4c27810e301e3e3880c966b1c7c17f4b0f9bf20fac04185bb0b7217fc1b28c271d162c3c2f78215072a0d047284b0f961e0f0459a4c058bfa17e439187a885f3194417c4bed97da379c1518eba97db0a9461a4bdb80663012467c4730e9650a244bc035014e206e61f82708e5f3aac6ea82a71e291b7607a8e288bdf17f42ff8bdb0dba225c2f78bec8dbb2f6c2fe85ff17ba353c1e58d3c85eb192c92542ed8e5605dc186428980ca0a52041c08305da0a241b282f50b7616e419f86d3072a30b460346d38bfa17fc1e942f58bfa17fc1468065067e0bd41e9c3f507d1))))) (q (q (q (ReplayFast.packedGroup 6 0x36ac46994d990f248bc93394d78aee1df2a6ac59325a9534e2878608a9a3010c04c4fbb9f7618f2a67c51f29314ed626d88a0a69321549da88a9245e15b49a454cd8b22145438788dd2536516a22cc59108721162a65c0dd01c600a2a64c78d289e0d7aa63c39f189d20be4178434a98b1e2c37645ef8aa2154c2de85bf0bdd1d06327874081671a0405952838916114420b47418ab21fc49418740a9870d4c14754c19d163a242c4532386b205c286dc37906fa436a94fc681056548fe35c84c6a28b0a4c94f8294a14b48fc13843e9a6460fa284ac017001e0272848d091066e0ce419790a4a1234244198833b228942468488333212952fe092900c84af005c007809881930cf412b864f04e215642038805101620343d587e51bba06740648278861b1cac1864c078062301c04342b1815e184c07f87d710450a1e1438005056147168e2860f220d4b662ca92d8a97b018421d523b840e08c22b9c6a108e6177c368874b0bea10e491d92db10f615cc439886b0426127273ec52b1cf952ee0e4823b021208c299ac0970bce10744088533262e11a40d18f6901b64cd20cdc1770335292652482e505d2331a524ca4905ce2912a5cc019003e045a108c18104212e262e685cf0ba62e22995c1f926561822603cc0704d952de16c877924061d6416040739e3a01caa5ad27508d532561d78c94986b07e461a4c6f88e613dc3508c6f0c11506e8f58137a83604daa59cf0f05ba1f42a58c5550a9e06d2a53c057005a0484043548f8c82198422a87010ce950b60f98098a85702f41604ec387ba082c3b085fd1d85116e2b7857908b55006a00942d03a208e2a0ace911d2617222bdc57b11ed136e43c922f09b548d691a93f1802e0a429ddc033042a03329a5c0a701a14c26032809e8893345c22452718e8e0d3a8f5c5cf0a2218227b6c181035915c628b8f6c89a715c4269886a89b7136c26c8577269539f60868e7d048616c42da84eb0b0e08c22cbc50510fa2284a5385969e33315c1d68b329d1f064c9dd487f8ba6181a110c3c5245e046c110487d90f2046ca4747ff8ffe505443e856b09b5165e304860b0b2e21fa10fd3091142087a66fd27119bd39f61218e8e8d1b12a4346484d8b1a39f234cc6991e3116761ad8385109a47ac160405b8b3a016a99dc5e926754b362ca92cca52f04a494b4e3b8ba238ea93cc1cd27e127de2c7927889af0f2c10280f50a0a27dca1584d68d3711ec34d54af8ede3f526f1c205245e046c3a98de2a95b0f1436889fca82717f4a0954a18cd6211a77bc1c32941087e07a85052956182c2cd85970ad6087c9a98ef690ff15bc43f54a78b36182243fc0f510fe13629b5c0f50a0a52ac30483b911421e3408d88790d964daa2bad347294d088610f82210b5215d2a55c5050c124c2445048f38d7214c426448cd8a0a03d42c888cd0872228426b887911e523de47b885493fb046c91787810f0616a44fe53b5878a215442d88eb245e4a6c9da85749c6b19c471a54a985ba3c3c16b54a791421822939d2730c113ffe7ff812d20d552962aa8553064d4d969b2873aa9471e0c2bb8e40a3ff1fa43f6811b114a47faa42c44309d53b563f481e29b2f11e476a4d89a90a365c6c454858a2a52129f6c07b03c547fe9f6859b25c5300e2c981bd079a1d1c9d78c030b3647faa50c74723fd527e9c389008177020405d530990f2046c07a8221043e15e4984549d8b2649a26e0c5291b8103a602480e8a93711f406253ad85d632da79cc5512759361679c88a094bb29742828d8494bf145c27e8a5ea93311e427654978d7e1de2a4ac7e510c9524e2aa855306554c0623c930109e1524623c852109911ac62a785fb08f21484a1a86b0a5d717ec975548d8852158a9b5d48d0a0a4daaa47c0f526d652362bc84da91670ba403f8fce90a322cc428517d86f645f2a45c4790a3a4e2aa09c4790dca4b427b6c07d0271135e3ff811b10fa2284a0984d68d631ac47b652d18c7a1d9496854158ffe046c43e88a128294e9e29693a6a9130c6c0c4445989fa1164a194d978a2a365aa43cfe9229e0a648b854858a06361205bc581039202daa3fc4430b1151ee6459479874632baa3bc37d21bd51d63688b78804b064c2ae4013802600940d65473842a126a2eac4870ba9365e27e8d96a8cf195494654658306518e02681b4a8bf228408d91f7158534c61d48d30a8bb046ca17c515285d516e28a860aa85f2284a1752df8f624b7a463c481118d4dbe21c942f114221e49b754598752326a65dc39f19754e469c8885aa8af0ea464b545585ce4df24b2c1a112c951361d48c86a893070c1e08220a62f069c98b544584ca09841af4d0987523422a1fcb4d287b0ea464a543b853a185a56ec3a915b950863c59100a83f0994131839087b70f6c9c6835f1fae0e6a9fec3a71ac54fa632a92a6a77b0ebc6454d15875e345243fc87f1006086a928c52324a14e861d38cae899b01b426652c78ba24b1a9c2c06100514e060de81c315d11fde06584150fed2e165cb8b85082a2e324b2c20d12c93d5e7ab8a4aa6ff12cc9c2537d8782070c55b537585ce303a9b2c61f11bd0afe02480b905920afa686cd0d25f14d761d38ac4a67314dc0b553378c8e09c25cacb9505ce2ca2997c65304e14ca61d08b40a6430f0459f4c45988a125a98bc4252426) (ReplayFast.packedGroup 6 0x24cc450922f1cb9086e2e981f90a0a03d43ff887d043525ce011801d1293045c978491b8c6a18e43178627136d1b0e26184c501c21b0a486c18b03262044507460b8bd2103495345cd89f64e3a26bcdeb1441134ea0893712629115e28193a9114a377c45188730b9a164421c8473082a115c9b7423d8a6e038491f4205aab226843cc890d09ae08f4102879f126108164d3956b047a081426995670a0a164c30588a1245e320c6f1890d09ae244c3cf8915a726273a489c79f12f924361d3894091b7064c4d444d7934e0814ab385052ab255ac11e84d309ae27c42e893a5293e236c4b544d7aace08f4aac89290b2608144d385052ad6134c206943713ce17349d484d7114225ac9178c8311b74e4c4e34803a1b643d2269c933142e14144ae8593081a07fc92e88a30fea242c46b83a711b6280c51180c726f2263a102c20509a6200ca34490b881a062c0c985671421240e27e8503129655844ab48038f32134e102955913e655644a483a70f1e27c2102c23d2ad655644d3840d0ea6134c4f589291226164c102896b2726271c3a383c9129225549f393df13de27c44fa9561286e277c4f38593081a07fc0c988db1c92031c6e283a713e24de4a634205847a556426989292ad608144f544d389a6200cab646dda7262652269c8030dba559c48789412ad6269c3a985930e8e0f244aa93e7120607042f981ff27be27d498888a1114648bc3c284d3111a152c4bc824107ea3a1a481cce112ad200e36e956b135e08161e582050b264b1c971811b1006228448189a72abe47bc30589f52ac51b76491823d9c1253d436e83f504791b76ab589550dba38244d39575121a1b74aba95732ad638244aa89a712e624544858c7b123525ce9b688031206320ca558a16921b25cc486897f0a0a527aabac79929e955ce1e383c912fd53d6aac89a72ad61b7470489132ae625ac0e394f513d614144aa949fa93e320aab9c9eb0a0a0f1c10f46dd9c1255acaac89a7004600741b98913138e37249c9896b022a094436e423d8046007411e81c7022e08daab8c7a5136925e62068015004e008c00e8971286e25e2ab3d56b135d2556ab389550bbe17645034e09aad6269caac83731c1155be20689f9286e27eaab3c5d12acd55b64ca939312bd51a64ae879f074e288a704c40d13d655b44f8943713ce1734a3489df1bfe37444f189ef08e638243c789f2a8d327ac206956d13e250dc4f385cd28d2046c91795712ade25aaab8d393038e271c64194f4a8d327ac27e946913cd55be9b693a5138e072ca7a556d874e2522962c243258955aeaac95698f4e2682495d4330c1224ac2798dccaacf174c2e6955aaacb071c73149f5934e13f427989f51b9a27eaab1c40d141250dc50e55618a7a3732aafc7530da21e02aaec40d142250dc5114a07881a281a509c6d12115281e5099437140d556e2068015004e008c00e894f286e256aaacc39f12813ce63ad8f38aaaf4ad43ca94049e7317fc1058f38aaab501489753938bfe074c705536983f24da49c955538b7e16e42c446ab8d661aaaaa8c64308a61fc2aa7c2c3196155363ce8cf0aa97048c7ba48779f260df47cb449990ee1262aa4c3a719e9551e5a883a5167955165a69543874e33b2192c32504fd55067258326aa7f17ac975553d8da253629dac5030da24ed2a9dc1c12a7301f42ca95379abe078a8fcc0ef23f14d96012855b0c9e4d92a8ac1a90acd4836a8a920caa6b06a495848018386200493854a3a45e21e4368850729451ebe3d780ccaa6721c424e52cb878a3a3a945c59525950466115811888934a2c224456f803a009c0eb8e0a8437086c450856f0c0954c629984c8989b0204626552fa1620a94867552d854a449aa95c35714993a3e0fc858f1d1d54a62c9898caa4f164c0e093ec8d63179c35855258a224e7295fd2bf21fd548e27586f0a463086407d48198cc219d440c92308fe300ec3f8549584f200ec2ac9494aa43018c0f580989b0f05dc6c3510f8ab2443aa8fc04527295256a4a819eaa3b112c04d551b8ab200ec472c1770e560cd4472551985ca0fbaa8bc243202554561e289fcaa2715b40f1551180d6045a0dfc079037d543e72b85c726ad4f3612a8251038e4d02432c3c1279918769938588880f1d4c3c0417d880e193c20b886110ca4a0439d861d0e5605f43d553b5a76a4ea2a86d5091e2d542e37c87031ec554263b78f1e8ab7064c2ad5343878a4be26c2cd851fdd0e361c69342804b176401255078bb2064c10b5505866605e2a81d2f3255d54062f485c89c7707e471d54ff8416071c11d8232a9fb071c11d8e14a60317ac9804137826e18226afc7ed1abd4de62f586bf26f153ee27086eca303082c3b083dd072d0a1e3328687050d41c683891290542521a838c267054e521a7c1d0731f06114c8384fc5a302114c7e254f9949a1e32a7bc2d7189d53d673189f2990b3214303537d83f24df2a79c47d022d53c69e180d4a9df0994131839aa9db154c1944457892e1bd422b40bf817e045aa75d00d02423e52a0ed24f01a94586a0e916087070e0c1a58c9c816f071405b4f198f4e313c3ce8f18a9d34af467641e180f60782a73c20904614e6e01e939b082d3b660148c191db1539611d92eca9c717ac35f9202a9c318f43b294df862e1ccaa6ed3231e39536e36885070e96)) (q (ReplayFast.packedGroup 6 0x4544d3890f0c6a18bc3cf87990dce093407a896f12ea25fc0db897c849b14146f790768437189c31a86c113ae276c4b389d901ea1a8483a40f381e203cc10d879f1235086e4d080f1049a13f44d3890f0a0a180420680150c6a008c31783cf286e2e24073821b0806151437384770c12228426989ff13960f0ca5144d38a0a25040658def207911de00a802301ce14145018a2112ba032c6f5903c88071e6c1e7c0f101e6246a126c4fd01e6269c300840d081e1e543c79565256a151450e8a0112621b2c2c984d308ce27ea079c4fd0ed203cc300824d079e555c3d443cf80460074466424d849a180407985450ba2269c4878505002a18d4011862f079e1e6437380e708ee27fc4968a0326221b4445084db207a100c09191aa88ef26d42e881b718de032c4ae43cf879e03cc4d389e313de06dcaab89f2879f093430083eb04a909363b480f30c02559471887a881e71e944d08769134e081448787a5049a174428287950c1222844b9922f079e03cc3ff847713a254944c544778a0a174430488a1245e39744ca43cf940639744e5424d93aa0eb44a3421b8bfe404c6e48254836f173c46740f1836e243c4d381b70c0203c4079824d079e11dc128856f12ba086c3d284d68adf06dc126860101e611dc12887a5134e15bc2cb447781e6257a1e7c79904a1093607989a7049a06e40be85050c02257c4aa932b128109364d380f302fa00740db8023022a38a4705417d81ea257a079c5ff038e382a078c92301e206dc00e84fd049a008c4a48593134e141430089550c0a22943f68015004e27d40d781b7003a026c07986f30a8e05f40e089a9079e4b644a543cf914a1fb44ef417d802a009c011801d139225144e6807d03263e22079c015004e06bc00e809b0c02008c0798ca9139225144e6807d03263e1c3d2825481e7164c282860112aa181445287ed114217cc00a8027004600740e080f3129e252c4ab854b08721e54446874712b903ce0e0859321fe064c96c89f881e309342c989a70a0a180443e939312aa181445287ed01e232a40e093ed130d03c62c989a70a0a180427e824d10fa4e4c30189550c0a22943f688a30cf6228491786350c5e06dc12a87990dce0f541f58015004e27d40d7844b0822154470c8219090a0814206890329461b4426d80ef01e603c49a081b9079e256c4868a0f122a42a40ee80252a52236c03c85a902f90f3e3688593080a00540138023003a1d2c9a888db28521d143a18945120e27341e78477004a1cdc4284903942225749db89d0919b0f5408b93128c0709349c9887d09fa164c4d385050c0200540138023003a25544fa8605035e22943f68603119a2514a938938919b064c4e695271309180e4d39557280a37bc845456f8da226d2126c4fd036e18044d38015004e008c00e811512aa27d412681af0c0621f4466893712e2064c4958e512aaa15ba466c5930a0a18044aa86051142046c2068015004e008c00e80f5037a4d84828904903f2253c2ac90588c07164c28286051142046c00a8027035e1804126801d0136180c0de9361119a07e44a5460392da24dc4b8807d0c05236e36887470ef921f62988dcc8c07064c7c341b7836e13f61028998836f180c1b58601127606dc489824e84df55844da41b7802a279c01389f5035e269c31a862f036e14dc3738941137e26d4368908b11b6248a0dbc01513ce009c4fa81af0c0209bc4aa89a70c6a18bc0db86e7120621f445188a50fea1fb427e8503210a4454368890b126513f649784fd1411240e481895d12ae1b4488a41b793ea18044aa81b7128221f445188a50fea1fb449084fd1351248649989311c761e9449444fd8b1607e40de950703264cb40ee80c701de01d40b3426f9276279c30189a7002a009c49b826f06d624844fa8971035e064c49595610a6e25b427e9084925725fc4d386350c5e1b9c5098974923f19c4558426f9276180c137891386d2180a137c9370c0225ac1278dc904de0ea44b0460393ce18044d38015004e008c00e89550c06244c481895d128a0f343a3892b0e9622dc2c8891e925718044aa8abd2ab5244e301860112aa279c4d38913138e24ac4e781b712c5271e0fc89d11446557496e83c10f3e27ca4b1c60112aa10344958ca9139e258c3689437138e48344e6492b83f20f3473a934718064b742c888a1125637fcab749638f3e273a489c60303f2279c4df92bd1329180e300895513ce24ec4d38015004e008c00e893712fe258c3a38a1712d6244c30187a512e9180e368935112024a6c7f78603124237fc4b64a178e8e18044aa83c3142e37fc4b684390b2213f4a1992d5114225f443c922f036e39044ba49e79276279c4af4a17926e24844fa81c1276225c24fac40d13d7179c953421d83f208740dc8e6293cf1e5430089550f32269ca02912f134225044ca89b5131f47dc28192729277269c49d95572026265420885511c32263c4a086350c7218bc31389eb13ce26da4f5c9f31c6224cc485886293cf1d1c3a589a11c62248c7f788a1245e1df46f59570931f263c4a0491f9296164c6ff891e931f10442a88e19075a246a49dc6350c5e24ec4c786eb2569277e0c990fe931f24ec12086010822154470c87a89277103411e8241189e103411e84110aa2386449d8925875a315a43ecfef12551ffe498892b124a) (ReplayFast.packedGroup 6 0x9e1c58388803b082c9cf401582fa00543cb8026802b009c4da80f1002a104431a840f004618bc313801d0dd21d0c37384e90226243c28f89a501362684122879d13761b0448689408137009c37380f1081e104431a862f0dd213a400e80230e86044c31c862712820eb44db860d1e7204da013c9b501e2104431a840f0c5e26bc04d8027134204543748743137e13a4077810d0a52257c4d18221285d04563c78114826f0e7c4cc41159376009c4d0809b0c4e18d44da89af01e21044207811512be043463184f109d6268c36584f30a46242ca1889a50d82229c46c824c822b009c4d0809b136a26bc0788411081e04544d18515026e269429186c309d625044cc80ef077a087209bc6270c6a26d44d789bb0136009c4d0811513461454a1888a711b2228408d80f10822103c24283a10d421b044cc8137027213c4365824d8e121c2c20780f1082213c4350878b07da23fa09cc0f101de1384a24912f132904de078840d0822103c27584e92226472436581450e12114c7f5411581e2104409b4027813626bc0788411004e257c08a81378a523a6c6ea80ef1246164c0de932d12810456013895f013618bc31a89b5135e03c4208840f134614542c887990dd21d0c4df84e901de148c4d285cf275e26544a088c906ce06f44914027813603c420886350c72009c20780230c5e189c00e810d04820f5c1fa84f109d61d0c98982950656148c3c982c1137650e4485824c813726d407884110c6a103c3178115026e026c4d2854909d204e4374409b822a24143178635136a04dc2e880ef120e1ba44df89af121e268c2f988ad0fba250445287ed1bbe228c33d88a1245e146c00a8027003a15c44898923013627d403e89a9035e064c0128f8d0dfa4b32489c0f10bf637247188995190626622b8c57106e6248a483c7990229241608a8023003a044c2e8c7990e8504e63c989bb0d42174209bc9b5121e241c4d7890f136a146c078840d081e244c077894112aa241409b88ad01961f744d281390a3a4f1a489c9af121e04544da80f10e86481c4d291eb114e23643c989bb01e2104420784f1240e1b2c6d589a4822b26bc4d089b501e217ec08a89a923de2284456811b10ba25044898dc9132a26048fb92fb12be0f0cab289be9227240c08a89a9128200540138923035e09540c983032105045608a89a0921b039c7f24115881a50dc08a46c381e2104420784eb021a257c31786270c6a26bc27486e901de10344dd86c3128216d42f389a90b160ebc9968993038615344ca490b81e2104420793a70a4626d435089a48ba31b2c48789af0a36174448288a711b21c2c483c2e91301241630489ae920726844da82eb121d23fe20691c1082203c420784eb1d36268c2298fe302be4412471c45308311eb63d68270919f02d40a184e12a2123361e293488e8300ec3a040c980720322464c5d3265509b601e826c916f193ca8d487d8b9e54922adc58f0ab5214632592828fff0574a1647f1866a361a3e8c13d1e7900962c780248bef0cdc2fb47af8c9e1fc23a2c04326111d0e6f980f08dcf37e407846e385aa36b236ec0c31f59102e2f3920a80b7102c02d46058dc6504a301c59526750f6e3b083da8be71644a2d45cd8b2647b22d0c5112835165e0e380910d2515de3b1937686ff1a0405588611bba21a492388c90fa60acc35383a701a90c163228493060a1c0c1bf86a884db194c9cc826c8adf01341a287d089fb0fd41f144d78f1653ea269c425084217b223bc5e72919115e22b847722720a7c8a7447785360a5c8d34457a2e2458c1529128846717fc2e485810465101627b8a6a8807444c249910a8707447c1c186f90dfa44621c1d0ef0dea43b2137c7d50f91093688290fb21c20e0c868421f8d0e0df4157421d8ba630d210dc3d5021a4c4a102c6b90a6e1c92100c5e91e7103de9e6931281e7183c7c440f181e203ccab489ae81e703cc3ce811481e726bc078c0f701e213f4aab89be81e313f407880f301ee26944d384f70b9e11cc10086dd0e8e23fc3a3820109ee173c2f986d10436164c0e08605116e22842d0888d0872081210dc21b0b2213dc2e78605114221e470880ef29fa248a10dc923136a37444d14201a7260ee410d89950786080210dc4f70b9e4c4c471892301de164c30288a110f2136c70886d1040b09bc4d14201848226820dbc4f70b9e15b42bb860526e2499a07cc0ef09b503de07889a5040a2664079817d136a06dc4af811f0f1e1e644d39405225e4e341dc89bb0d4213dc2e78473080a182463788a11146046c439821d092e26844828995006e51248f880f901ee08043d741b7936a269c4af81b709ee173c30488a1134252b44df41b7937e18e431386350c5e269c0db879f136d05f63d289a10f3604564dd83ad128103ce07889a7121e03cc08a817d0f2a26fa0bec50512be087c1e287a5134104564d3890f0c021034207854502fa1da408a80f512de25d44bc845708ce25b208ac17d049a18042a2801d004604544d3890f0a0a18d431784030f1e1b9c83b86d112fe086c50144038c0225d44ff821b84a217320bec24d0c02151400e8023022a269c4878505040a18d431386c104360f3c3b0817d20ea100c4ba89ff0b9e4daa201c5050806087c2cb83b91ed5100e4b786a112f90f3e30087a8849b18042a2801d0046))) (q (q (ReplayFast.packedGroup 6 0x3b9c1cc8eff0dc63be43bc876f061a39ec1f98ee906f235dc0c98af6861b067c771819b00723a9c3718ef90ede315c3248089065a153c45b83b71dda212c79a87bb090a03843548a2d05d22cba0cdc08906de067c771808900723a9c0cd827300862fdc2b88dce8337153c2aa819b035e380472c82150b8216bc044819f1dc600e475385bf0b7a153c19f8ee707323bfc19e8eed1e6a492418684651dea3bc426492410e0e1ae435f8b7f173e0e845b8430d8a9e00e47538e590b82380410a8089067e3b9c2df83991dfe0cf47768f35090a4924395817704ba00cc0cf8ee3065a373c09680d70f9a1f24419830f061a0de41a48ee9070e0f4473d4387833e3b8c7008dcf025a38cc02b80a70f5624242998168867b156445b8b6d07422dea0cdc19f1dc63804044832d00723a9c2e085bf0b02076419e8e590066085419f83631dce0e6477f817703361cac3f087e50f621f3c1878bf906f238cc774871507a207d219ec08900720d1475340898aaa154c2df85c101120e1c1cc40898aa615541948ee7067a154c2aa83291dce15bc70080891b9e067c7718ef505520fc2306c54f0afe11ac23684b31e69022601c8ea705020cf477c80391d4e16fc2a785af011249d477f87791cb23bb43b785d18ab234b22b7c19f00723a9c063856f1b9e010ca59456f818e154c2aa83291dce067c01c8ea7067a174402694a90add17460cf8ee31cb2085458f857185523bd21fec54f0aaa518a1f8cef500ea00e4753857f24ea3bb423584531825067e01c8ea70b8216fc2a98555033e0cfc1948387864e0bf61a88396833f00e475382fd05a23be41678e01033e373c2e085bf0b7a153c2d78ee707320e1c1a28e591dfe1de410a876f16e622dc1bc8eed1dd23cd492485d1099214cc516438780723a9c17e8ee7067a16fc2e0839905a23be41678e010b7a16bc93a8eed0996124c683838706f234441f88ee8870f16bc2de927509960e7c5ac433d86663bfa17eceff05fa00e42b78ea685fb3bd472c80391d4e49047768559033e373c2a7857f08a611ac63a41b38ede2d420cfc0391d4e16fc2d78eff033e32c432b86151df1067e01c8ea70112396477f85bf0b7a153c2d782cf05a2380477c87790ede08545cb85591dda3cd4924846509910226021854f0aaa0d140f881b2807300e41c38e5880733bfc044819f0072051473d426d808a519a01cc19f00723bd4323833d04e220346ee808904da0bf477687af089e3bc40af8e7a85fb022430685c10b7a15442aa804507fa3b04130806514d24c72136c19f04da02220cfc0391dea191c19e8271100a49ec0cf8eed0ae20bf476043fd9dea198414d8089008a203c44c880524f61834133854f1dc651f471986270866112c23283fd0e0e3bc2313c6290caa02d416d42fd9dea198414d82fd28fa38ca17ec089008a0bf22b8c089008a019438a809887fb191c14d86610ce9067e01c8ef50c8e0cf4138880d1bba202c3f280890ab209e43d7844b090a153c52380a1212a07640cf80cb27a638021c3c089008215c217ec7151de509b60ae8e7a8113373c30682671dea022422a862f108e3bc2044cef51b9e00bc1538905101e2264323826d1de2022477d865f0ced09b63138dcf005e0a9c482880f1132191c17e8ee30c1a04bc0948e011c660b4c77c8701291e19d4760865d24f9022677a8627023e373c01782a7120a20343e382fd1dc60e1c1368e3300ae022473d81d907fa0952136c2fd1dc61c6c77a8627023e373c15383870c1a099c2bf84e127aa151c136846b09620b7a313cdcf005e0bf47718647054e241440687c7101e22643138ef10c1a099c374862f108f241c16f46e98c4e3bc404380571c6619e60a783ff243d189e22a808700ae01647198ec124fa513c32e8efb0df619d217ecdcf0cf2373c17182fd0dd23bd217ecdcf005e0a8c482880d0f8e0b8c3138e3305fa3804096808700b23b044238ef485fb373c77a82a3005e241440687c70c4e38cc4078899100a49ec3238f011df6233c17e8ec0908f3b8c30682671c020b6c95c8efb0dfa5102374c60d04ce18bc48382da870f0e1c3748dce84db1214259826d1dd91ba677188470cf300bc1518905101e22647788ef505461c1c22a8678870f373c1c383ff0dd1241e2a7844b08a63bb4258912a870f00bc379871f1df2193477a82a7120a203c44c87190e463bec778865f070d1ba63748302920b478c3288efe8dd31ba4423c60f1cf51ba66e7857f1de21ba477a93c928dd1ba66e782a71de918be2a7862e8c1b183442386e90b7e16bc59a8778919315442aa826100ca00a42e085bd17da02640a380c48c1b3bfc464860c91ff0d5c12348c98dd21c7c464460d8c1a3be2464c84705fe1ba2423c6e907fa39ea3c9d25f23dd1c560f98e7a8dd33b8c69e8ef48d870b5c05646358d121baa317c44b08a61154776937f1de1189e02b8127010d011e02394b08c2b1de4306c76f18ad1746090812d1c6639ec1eb8ee28ae315c473d40b5807e15442aa80b5270915c62a7855503da06ba274c3a91a75138e1d68ce687ef0eb466b43d787ee052c11582510f460c0a1c4c58f10bd0d9e2498f46849b188431186e8848b123c7a5422184ea0b7a10ec5fb0afe138c2e4417d87de31443c041399b1610546d041378dd2211c38a41158c2a0aca04dc44b2729) (ReplayFast.packedGroup 6 0xab417180c7067e0b5c10a871716750ab600382ab05c6031c17c80070516096c1b680ad0de602ac19685530aaa0cfc31793bb182a1f24758924706a2135c1958e2b06ee3202145c0ab065a00d414586150c4e18bc738865104e220144069247092a0ab4066462f85d22fda313c03504ce0cb430c880d092a34f405582ab05c6031c74a93bb08020baca7b4619a66e09c43288f668c2b099c15582e31fcd0a2e133836d000e02b415582e3018e0cb42e085bf05ae1c5c30c881f247a512c14b861506ee0e5ca95828b1ca9185659d85530aaa0cac30a8c728c332cec156c0070156154c2aa82ad06ee0cac30ac361298d0fee01a80331ca50f962a7857f0c290db60038265015a02ac06385bd0aa615442d783e51cce04c41b686891cd21c1c1fd8485098a195431e865d0cd6395414f82f10f9620ac000947087f7001c05683e506da399c15580c70a9e15fc1fd848d1cca1856a33912b008a11b21fdce671cd21c1c17182f90e2231da1b6ce67018e16bc05582ab05c616f416e8e6d09921a042478705166e393c73486410d4a2304923929f06f60db4a6343e5842a031c2d782ab05c60f9416e85bd09922cdc1fd8614848b123412246159ea2123c7af43fb865a031c2d782ab05c60f9416e85bd09922cdc00385bf067e1de462b83fb1eaa15a63b78f5c87f700cc0558131091e4eec75e87cd247a4cda1f2c007015a02ac155832d07ca3d4460a8f37067e085401982e3018e0b5c75a9337101a1c4424a8b3b27760bac74883fb29ed0f9600380ad042a02ac0198131019a1f3491e80c7065a30541f285690e0e1c4459d4569865a3cec19f8eb904d20a5ca958ed287cb0aac17182f9867e0b5a003c0ad000e02ac15582e3018e154c2a88e5f042a0be479381312776125441683e50d1215a416b827504be18f43358f291d8e1c1c14f82f08ad31c44794870716750f9679380c70b7a16bc79582dd099230b217cc007065a397c0568c151e46085401980ab05f24eec3e687c9248e0f9479580b31c6e1384244c71729890f96794923d065a0f9499b8eac87cb1a242a9855104be195c31e866b1d8e0f4614f8b1c85f3047c0918e371d0608ac97040ad85f202b400380ab07a23cb472f8ec70db200cc10a881f1046205424a943b27762fe46eb8e83023e38dc030808887a30cfc17c436d87f6398217cc2ab05c6031c16b82f924b6394a17cc2e3018e0aac05682d717ee0a5c179c2a51da502b600380ab015a0fac1f682f30066085417c8f2d1e463a0c36c8823092a4eec5fc812d1c6e375c0f9830a85f3085415582e3018e0cfc16b8b3285e7001c055832d1cbe39bc36c833f103e394c738923d05f10bbe3288270815b001c05580ad1cbe39bc73486d90dfa491c41382ef054a096e19f8e52815b02ac1968033182a085412d837705e61b6405688231e4612545fc8e37067b0d5c2a142f38aa61554179425b865a096a179cf2d1dd63d02056c5530aaa0d4c195400786fa170406385bf05560c1c1cc833d05c6154c2a8854f000e39541308e4f05e619ac1e8848906da02b41f282d68913154c2a88c4f29ee0f9613a93a305b90f46179837d0b8216fc155830707320cf40038e5507da54ac73042f386fa170406385bf05560c1c1cc833d07a2389409185bd018a02ac0038e55055a393c9238827104a214c3dd88230fae12542bf8e6f09e20bcc1f583ed1cc20d5c1f280550ad203ea1f2c12304c202ac2a88555005200ac73480d117f21bf424283ad28861b5c45f82a91cce39b46e1815f0e3a183c2a243d186fa17042df82ab060e0e6419e80ab000e39541568e4f248e209c035944f1cde0f941f583ed1cc20d5c1e843e585560b8c063854f05e6047c0968dc3011207cc36142f385e61bf4734433d865a08541458b228613210c1d8428b81560ab412d882305ca28ca003c5bf0b820aac183839906fa02ac19682ad10461254003821504b64eec1728b22800f0cb41be80ab055a207c4198815000e0d2c1a488230fae16fc2e082ab060e0e64730828b1cde50ec6e183091c9e07cc185833d1c490c2e115861485170a2c184c3f31c9d0a2e196837d01560ab440f8833102a001c1a480c707ca047c09681231b86389472781f30911001e184830b000e186414543e586fa0ab441187d70b7e170415583070732189c712805d01f608643c583e48c4f16fc2e082ab060e0e641be82e30aa21554910899714860f8416b827325f918560a2824a8c1b08ac12745718cca0a121f8c6870db21bf432f882510a61b521dbc29f1d710cf61f0812300ba48c2186c81f10661fc20cdc7f1106a20841564089808650b201cc0391d4e02241a2819a833f1bcc777419b833e00e4753819b0dc63be43b78efe833f067c77183b71df20cf472c80391d4e066c02480890b8216fc2d7833f1dce0e6477f87790ae20fc4186839f1cf607cc0a8809900ca3bd4760829f165d0c361f880391d4e02241db85af0b7e1de477f833f1dce0cf472c854f1b420c340c9871515fd0fc61db85bf0b5e1de40cd83f11de915c6324819f1dc600e4753854f0fe2359c6bb8c2510720b9c2ac87bb0d523bb42428f348adf0fb41bc8d6687e3373c0cf8ee300723a9c154862f0c1a30ea1dbc19b00721b8c753433d867a39621c3d261115d0cf61f5819b011200e475385c10b7e153c2d7833f06da)) (q (ReplayFast.packedGroup 6 0x3d52056c64d214a1a9202ec22b029a0942003c0d1000e00e402e8267068d017619680ad01a20fec08c8269101e226402e82831e823cec3238728850702b402e85bf0f1a0a0c14283490b8216042a1823929010a161b28bfc85070cb405680d107f604641348807105201741418edb1da60fb43b64283865a02b406883fb023209a4402927b00ba0a0c2b882850cc23d8a141c0ad06de30441e18c0084cf154c2aa838506a20caa12cc377244d06ce315927c8233034472980ad174d0346056805d000e00e45fb82cb01a239a47af82152a160962068c05d015a001c01c8bf70596046412c82151cde39b40d9865f0c82034444d867284b3153c5948b2d0f361e543d287a3165e2cc45928b2b07da162c9ef8365164106ce2a78e6f1cda399432f8f3524921214225934482330b8c3818e9c81f739b47b785591e9502b602e8007007215fc05680fb02320a0c0d940fb83660a0c0d9829f04b2017419f8e691ec63ca47b382150cca1cac07d41b3836602b406385bd0a9e16bc133828b1e6a49242648ed308ca0aa46e5428b815a099c76b8e5500ba3b6c766864b09260344462924d04f23b7a133c1b3015a017400380390afe04663378118836702b414540d18df219fc24986a4815b0344056832d042a04dc123834904ce0d4c1ab8ead03663ac2133c349054a0d4c1ab8f291e7606ce1bc83ed070d04de09b82a50546379209bcdc705523ae2068c00700720344056805d026e085408c82630b7e16bc3bc93f104ce37a40d98df084cf15442aa80430e59096e3b78f66826f085408c85bf0b5e04b415487791ece0b8c2a78f631ebe0cfc37c876f1e5222dc5cf8a2d1e921c9429b8f348233098c2a985510d1e195c31e40d1815a017400380390a9e197406882a91ec60cfc7948f6704ba1cac10a80fb0596490459c85591e9103ee7b385bf0b5e1de47af86f90cfe1dbc32486a312b24a4a068c0ad00ba001c01c85bf0b5e03446f68de5042a0cfc6eb8df104ba1cac07d82cb1bd21de43b78959252903ee2a79241167215646ed40d18c4202b402e80070072098c17185510aaa010c032925700520b2c05e82b5118603447238e9d042a048c07d40d1800e00e4310804324ae15442aa826300ca00a415a88c3017a0b2c2df85af01a20cfc1ab83611c6e1de47268e390ede15ba068c0070072188402192570aa21554131806500520ad446182cb015a0174171812301a23d8c37c821501f728a45a787250a7a0d8c3a240d1800e00e4310804324ae15442aa826300ca00a415a88c3014a02b402e8349065a0cfc1b08123042a4eec3e687d310661eec0688f2d05da3dc2068c8bf26522d0a056c05d000e00e42df85af1cde02b413380d10c4239a4154825b1b86397c0218e7104ba1cac92b82cb1cda1de43b789b92529034639e8dc3055239a2056ce53054a39a202ec0ad01a2394c02e8297054639541358dc280bb001c01c80ad07f6034472980fb1c4a1b2c13182e3018e0cb42e085530aa209a4402880d100e49ec3ea84951052017472a866b02320aac17086ab026e153452640fb81a2393c20080ad01a2394ca278e55052e03ec1f68c0081f702b40688007007230f47308385068d03460038039015a034461e944f06ee0fec10a80fb163a0a0e14b83b681f70cb407d8ea304d2202c24083b107d60fb473b8ec904561e2c61040fba89e0a2a068c0ad042a034407d82831c5638bc151866b0e7a36fa141c0ad07f62fe43e6923d05050a2e1798ea285070cb41a386191d4603fe1a98a4c81f7034405683fb000e00e419680fb17f21f343e7923d0902512c75182ab06ee0ec41a383ed0b3a3ac207dc32d1c5638bc13482ab10160ddc24083b1068e0fb42ce8e3881a30dbc05683fb01a20cb414b82691016120436588071052203424a880524f61f5402e8e430c8e0b8c0638d3d05c203ec3b4866101fe16f42bf87110f161bb409b87a909d6147c78240ff8b82160411c828b07da0ec458a83c7050903ee19687ad076a0fac1f683771c721e2c1b283e281a338ac5fc87cd102a3ae414f946c80bb029c091805d28fa2fe406882f10fc60a0c07d80ff0cce47dc23984f926a61352155c66b27e21bba08cc66b246902b615683b90b82031c2d7833f000e00e413186950b7e16f42a985510a9e0aac1848e691ce20a7c056933d187a0b2c13a8e6d0ef218f4381876f165e311c62186db0dbe393c08c83f3045605345d68d690992399c7478363091e2a8a056ce690cc20a7c71280ad024616b41658a3b0de61c1c3628e670a461222184c21506122ccc2df85af05961de458e829f03663d7a184c3d11ecd0aae156952b000e00e419f832d1dbe3954763821505564cf461e82cb06ee3b5c3f8876f25bd0aae10a82ab06ee00cc76f8ec71c5e1fc45fc82f9892a20da155c2150b7e16bc15594171dbe0b2c3bc81b31dad0ab619f800700720cb42e085bf0b020e5461e82ab06be0ab47648e551d8e38bc1f68033042a0de41848bf8855b16fc2e0839505f20ab40568e5f05960de41a58c6685f338e479d828b053e3ef4a3642ad842a0ab471b837906962d7a156c3ed042a00cc5fc87cf092a120441683b10fc60de414f8f2885571a5413185530aa219ac31e8275282d02b67128e69015a39b2145ce6117b638e2056c1230e0639e2003c36d000e02b4155828b04b6) (q (ReplayFast.packedGroup 6 0x176430388a10236219c0fc91f1190e0ebc6554867976e219c5e4490f8f1e0d8ca72858b0bb2181c450811b075a2f248fb8caa91a316d411848678332234211bc797046d1ebe1cf8af2846f24bc3d788670f1e08dc48f48678f1e08dc0c9858f10ce3fbc9d988a50fda43fc1d68be090cf243c5e2423787d609542fe89471276074c1ef950f1cae08dc43393dd0b8224b446581170dd601ac319835f06ca0ca249dc1930b1e24ea4a3c78f07d609541ee91f3037225160c983ad11da33b23d7c7970f5d21fe31986ea8f5f21fc3d7892e92830e7c562493b922a24e67f788a50fda0e7c87f8c9c8f5f064c2c787af0ef624dc7f788a50fda43fc1d684c8926f1e3c499c3ad19d924c60869250925f1e3c45f47af925e1ebc3c78920925f155c1b2892300551ebe2ab8193005619863c7843a85b713fc3d7402b87be1e3c0e99445023e17f41b2820b0ec24d048f992b518b206c409f810d029604240a28105029a03c41ed831b005200ac330892b125a1bac90a868905b60144263492d8cd21622495c5ed1c45198672d8dc31cce0d4c7388e691caa1c1c32182a908aa1982494c39f075a35fa48ac39f196921fe3c78797122a24a4544892b0b16517c43f492b83f22b9c1e0890a925324541b28744924706643434921873e0eb457b49158f2e245448f81930b1e2f147f788a50fda43fc5dc491f922a0d9448dc3a9075a2f6248ad3b30f2e24341b2890f90ca0eb46ae490d87520eb4699490b95864b74565470b8a1e1c2a21dc39f08751d161d4874492130eb45e448bf875a2b3a429c39f075a35da417c3dd01ed204e1cf8d748fc70e7c65947e1817e16222d0ccc300172d2c3cf8813117e002c7188bc30f320d942d0885319d116862d08ce7117e002c3cc87e10f4e38c44858bee8fc30dac00547a1a8120b62318c901253647aa2d0c7a119c515ce07785a080171e9c005413589f215ca03cc6310c6e1baa005c00b169501de06585a080171e7c564836f00161f8c671405b8cc6016a005cac9121224343f0836119a6404c1208a4701964bc407785dd121e14448f58593114622b443987dd026a01e403e8077105e282c5068d2d0322224c9b385a703f607f424e800b0c9621a420c490f86c236dc1d78d288fc32b24487879919c61f8467449138b8617141ca490f86c2204a486cb4b117f22fc659490b9ab622246dc49098f4e1214671874f1695241e2d985c3098924160308d96917b18dc014474f8e9e22f43a788bf8f3e0e9c67348bd873e330a3a7c74f169520a611d90128e9f32cc669874f105122be1d48cfc905320a4a718c5291374e1c42d482b875234aa3f2c6950cd21bc23a7c74f10561f947188bc30f3e214e2e981f91d7e31a43a58ce68e9f2d2c3a78cb290730c443b094c8905b0ea45e9474f8e9e2b2441688391051211e1d48c92907320e40f28c930752330a41cc3650f1e20e46d183a91a5d20e666193431785136e28184da905f0ebc649482d8e9e20ae1b0879f10274f2c649474f99a61d3c4098b4b1053339c1d68cc2902732944098b4a89e313c4413c5872681204e56488130fc9205625982e090273fbc450922f0ba61d1c673874b0efa1b2c3d28ce511b6336ca458ccd0a2a02ec60447e58f3233a210dc24104351d3e669879f0fca1d3c5a548038786164c3ef474f900632947f785eb0e9e358c63886bf10261e3c6bc4813914248bc90b87490ef11d3e196874f0f1e538c63f474f83823fbc456885d114a1fb4450922f1076164c3a38cc321fe0f0c90b8d8503c649c40c6834d07de185e3a7829d1026185a401caf129c62ae23f2cb4b15921f8e6528fef114a1fb4a948c928fc31f8c3f08bde8fc7300c5e147e19d7e4be23efc7d707de16649c847d7a566485a3e7c6dd004d1f2e92992a68b3f4b6c2cf87de8f7b1b443a585db0d4211cca6c887118891ebe2ca8081123d1eae5ff8cf4843b178c97540bf80da15fc2e4821d017d1cb6396876da4962d723a2cadf075a29da396cd051a320e9c5ab471b8b26321238ac5b507311ba6847833b22811b7e0f892ae8cc3016433088bc8db71d6c1cc46a988221aa236bc3150f791b5675792568d53103c35480f08d87007c2f493f48d570644694463b8a9e540218fc63b00520c7c39946a98a5a13aa343d177192519d606082308ce711e4a1a45638bd2158a332c1bd147906b602081ac8cbb0b8c09981271ffd19061558f6d278918be7c7829b1f21189e28d93ab23d11866844908b0dea421a30ac5e30c2116b668b873c8ae328dc51886a1147115be2f594968aa30134797862504fd135e40190db06f643621dbc5b50b660d5c1db44c999561e3c656448f8a1e49da244c3c324c910ee1d68cb888070ea464443fba6a24bdc384401d87ba00721f9c64b006e105a1f6c0bd022d0f461e8812b02663dfa1e8cf95025241321e3d0eb1f3204b480743b786a60e6a1c3c2d124810db632382a723c50d9e006928c869717ac2644141828210ea184c5e726090bce201900e85e3198441742ed801a4d52156c6b901c21322155c00f267d0a2ea5d930284d30a2c13483a70ec2322413483af05170a2c59e83a504d10a2e3b08b4084d31d541348b50850753741af426984d21d543b08282850b0e8c6b34283874632e2134c7551931099e0f792ae848b0a7460741198aaa53b2068c24506ce) (ReplayFast.packedGroup 6 0x242c04888648893218c1cf8d468123082c22481c7047652ec048926311be068c95844498bce153c29b85ff08b21ac40e9901307b24bc44138145256e11249fb835e8d6333bc3588ad10322326a358c829195911664fa820b06ca4ac40c589eb255a104c67785d3137a1ac44148aeb1aa6356460f808108b120a64318ad0805712140bd802b038e08ec41f87690f1e242caae854f0aca2274a1b8091034649d4414890f86d60fac1f189bd0d2520a60e3823b24c617fc10588290af23864a5d8f1d094600a450f8a15140a24dc4c4483f87d61ea424294e5107e54d448f483fa9ca1d3c6ba8371074634a2015c17b005620fc3c78cba907f17ac24285ff0f1e082c3ad890b0a9e1a46a1b8175240500ae015895912821214348891f2562062c41f854f0bfe074c0b8894e907f243c2c989388d2305ec4a2402b92b2082c24285ff02f60f743b092b529de209c078802b12ae153c2f3883f0d2224c437586690b120744993847725e61d124abc74f160500ae0bd895712620f7441380f104161d84a7792b5090a17fc01583ad2302007490a8e4b0cd21aac2a7858903a20734993832725e611da355c74f1b6d00ae1ee8827041612142a681d307b60c6c01585e727e900ae3a786ab005524c6070810508fa0ad44424827821a209c4984957890a05ec41f89458e9e338a41fc761041617fc2a785e70b9220fc8c0490b8e9e36e2468c8d10c2113a648683a91c76326211bc3ad09d105ee0bd879b046d24062e0823891bf26f4448c015005108de11b87ab86e2479a11bc17b0f4605ec3cd823723cd100e1d68cf4846f08dc1b28946846f08dc46f8403159e3974480929b23de2b2a201c1c1128905ee0bd879d080515e608694fc8807100c6759457046e33cc2c585d90af22f1c9d993af159a0dac654457982f615e41b88acc8af326c44d9823719e61da43d5839f1952079465b44038af2242c201823728b250fc1b5858b0bb20ea45db93af190d100e48584030af20dac0bd8579121608dca2c943d112247bc456885d07524bec5fd4891a3de22b43ee83b929fe2244a71895692bf0fac1e18bc11771255e1f583b9078603dc52091f91941224651d889118950e4e3a3839292170dc42bcc90b12b6242c2bc943d2766245e1d48bb6921715e448b8237151207e47d883651215245e0bd85790ed208dc4ab891712be4ecc1b28bb892bf4b2c5e2495799de4ecc5e545798af2255c201c39f0805255e2bc895712b70ea45604957846e15e4a2c8557036205ec3b48193122e255c1f5944d25e2404c0778255021a0ea49da8c9092af0fac65392f120260954086814b0dda3374368883121411a161cf8c9c8af315e4342839f12330d9464e48ed81c24de2342c23711be05ec3b48917073e1a14579457982f6079448c8579158648040bd8ca71482312c8f7851b29c622b465087dd283201ec5fe457982f6079448c8ac302f624640c981e5194e312c8f794e3114222b4650887910ba2ff417388ed07de06e42bc83b9268203bc0869165194524660bd8769046e237c48b83c3159647bc456885d25f62a6a48bc193038223b44d689ab0f55237e5688193038223b46774891a3de22b442e82eb07860fba441c39f0fb30ea46874785873e2be23a8c39f1a111cee1d48bd48d0b47bc456885d07864bec550417b88760eb48ea837102f51176289858d00fe19c420a94190fb21172341c51f08f201c414884430cd64c620bdc3ad23aa0d941bb82370a960eb43418dbd160e286c50c8ca90bea163c1e1874712be070455f87e90fd61fb4441883b245e223433d864f069a49c433383a90e56163c2fa85d90a964d9439d875111be1e143d88685061e05ec44847ab8bea152c0e0858f0e8e257c3f4888d078620ec9388667157e0d3439587eb0cf648bc2ec83a912ae485a341c3ad159e1eac1d6823719ea1a0c1758cab0786357c4af46838bea17642a58a271232245c52b858f12be070455f83c30e8e1a0a432c3ad10c91eae3d5843a90cb0e7c6c047ab8f560dac1d6823719ea21949658ace90cb256c3d5951712111eae1d68cab12b6219411b83ad19ea0ea43d5934710aa55341e1895da5f6303a3d5c7ab06e234da3d5c74707862f2473e87ab26ea4acc3c14865846e0eb467a8cab19e208dc4ad896112ba219456749618e8e0f0c73e87ab0f0623f43f68acf12bf163c4ef495d8e8e0f0c2fa85d90a9625dc4bd8a970b1e070455f89df0d071fa43f583a9107648bc446867b24e20d343bf87830cce1cac341936492b708dc4acc3eb0f51255e3a893648fef16343fb49558d7a30da4a7c1d307be0d041af483987be20e24a5c5e30a3e4c1241cc1d310724bc249bc50326e5220e2ec92d71106156a1cdc3dd04160e6a11bc795046d24be86290ed05423e5233ac6ef187a19d2491c4a7096e1722490c557124521fe3cd892090cf0e7c1d48bce846f1e5c11b46618c5a21fa11bc937046e1984497878f10cd24be3c78363125e251e1d68caa925f162c2ec86071142046c3c791f7121119863308237129624bc1f583dd0f1e03dc4a383a9075a0dac6804947a56a0f740e38349128e00724a5c371046d252617582e7145d251e2fe94a50b12139ca5c95409277345c93e490f873e0eb46be4661846e24dc4878660925f1e3c48fc3eb07521cb2487d4e50f1e243c433c36b0b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69e0d3847687ef174c56d898f15a508861b8822084cf4d0c97c83c11ac1063654b8be1031a2fd2110c02b126624241b281f90ba60eb41108b0715d20f0445492fb155108861d68d0c81470ea4694402b81461e7401540bf87861f5a015c17b0056028c3d584e3017e0eb48ea87a306ca2b3c7ab8e050602062c525822119560f0c3eb83ef0b52215c3fa88d719ad088620e8cab078654ec66740bf8f2e100a051c02b02f6028c110826707ee02fc3f1839f14860dac2b2868502ff22740c5839f286e104c2e983a90f363174685851b155a2284451922f26ce485c2b98d06817f0fdc2ff83eb04aa10ec2a785e9113a50dc305804f073e11249fb93f50556004c7b6801902fe08c42c48117017e110c3ac87570582102c9f4865901ce31b416f8c5c889322740c5839f286e104c1b284490b2e2b8c7f788a3114a377c3f6879b1952146c9b38d41255a34fc76586028b2f0e7c2e9886310fe2acc57a851b155a2284451922f26ce485c57785738e9215ba224ca5510c6289221dc3f7148e1d3c8f5839f15e222b43ee85110f364eb4a0c807b18450fde3a883f706ca0e7c6a143f78876204c1cf83f7038222740c583c308920baca9c87d707de35ac2d48857255a1fd446b8d6e88931e6c6bd443b873e296a133c43b0443028c015817b044211240e3875b041617fc2b9854f0bd2162405f82671c2915ce22483a906e2324a224c75b041617fc1f582550ae611241f5825520263292224c3eb04aa1d6c10585ff089215ce2a782010bd22274a1b848300260aac02793270fc23852224c3c306ee291c671874f23d622b442e95190752063455242218f5600ac1f582552026251c051893306ee0eb411083a9031a1d12110c377065a063456740a382f6028c11085970f1e11242b28882889315cc3c7844906ca220a224c78f113a062c22445978f1e0e7c6bc42218876028e01585ff02f6082c051854f04421e3c3ad85e9113a50dc24185c90316104c1d487791a6a294c3cd84a90ba634e4691851b27122ab22b9c78f19dd08860bd802b01460eb467a83ad0a9e17fc1f5882f256a460449985730b12071c110457380da139c1f642218f2a3d5c1f5882f01de09541108cd700ee292a1a7c7651f750d3627b870b27a10bfe975947f0ec90916212856684430f748f981d104161d84a7792b513ea102c2f382330c0a53ca051c0a30f1e33a2051ca4707d60eb46dd8db70d5620bc3ca80cb1eae15ca015c17b0056028c11092c5048639f43ce87a310a64a6412282ff06ca247a17fcca9075a35146ab8d551aa20efc9fd955e848b0eb41cf89291ae635c46b683c326c50886a8b879d0f461dec1f584e3048a32a411083a9075a3402110c5ff0f461e742f0820b258a0a0c12186c92532153c73e86ed0dce4964702862908560e0c349815b0f9e088417f424584864a649628e7d0f3a1e8c1e183ad048a0ea469b8d271a424d8c68e4245848617fc3d1879d0bc2082c96282830d924a642a7877b0dce39f43e592591c0a18a421586930f9e3c647b2815b05bd028e015817b069e028c122834d0c2e165c1cf869106d61c361d48cf68d230e7c1228ac48b2f185ca1b840d048a1dec1f58349073e0ea456a89c104760f8c2cb4617848a0e7c2b28ac487ef15943d7434d869e091448f834f048a0dc49ae8ace848b09141a6889d286e013c105875b0402071c11d94bb0346498c4558028869b0914241895a848b0ea41d688bf06e23262051c02b01460e7c1d48915031a2464644418d9fde22943f688a1245e20ec2c9874707860704401886324e2485c6c2834d03c6063430b40a383b205ec015834f0a9e17fc10583f7048a1d6c10085e9113a50dc05193f527ee1de4027817f072a1b6c0ba93951da21f3a122c3ad075232641b28245038232aa122ccab1fde22943f6859303c6228441d83c31006091493844838402028a1fbc20b03b205ec015834f0a9e17fc1fb83a9121a317c3ad85e9113a50dca7185c90ef24fd4155804f0d5a05fc9ca8ed109050fde0bd802b069e0eb450389330147082c2a785ff0eb6028c2f48690869f1f8c42384e3069e0794652434f86e22b240e083c30e8e338c40185931fde2284452883b0fda0d3c0f1829d181100ae01587970f3a100a141c54f27d249ba015c02b02f60fdc38687692aba33bc674854f0bd22274a1b804f050608ec0d1890f0993071c11d92630bfe082c3ad85792976172445e8482850732ec44e818b0bd2153c2ff80a327ea4fdc0bf82831052132457540a38eb6082c45580a285070f6414140a38bfe17a4105854f0eb6172444e9437009e480c0d29395014600a406183410db502ee28480ba8e1b0fdc201444988921e12385d3710c1113267f78593114a1fb464d898d19590fde3c787950876116401594e507ee1c2c26487448e174ad42a785ff03a64bc4496810d0d6348548c044c9921a0eb42648fef114a1fb4a948c9889a713ac07843f792660fdca7288be87ef1d841ee88390416500472292b50d9653bc1fb83ad124a460400e82b5062a33c41d68fef114e23642a7850f26ea1c3478a833f255e159c20686b1183a19c46a880a309a600a2358c50f075a3fbc45287ed0b26070443181e3042a303c03a82a1054e40547d0815b20e1108e211856688b305ec27140918d421c2a015d2c502f600ac3cd84850f2a) (ReplayFast.packedGroup 6 0x2c72409c013168920264049003025e41da017c02f054e1154613836c901304a4090903c85970b2c92040bb8b9e02ea401c689101120061ac85888ffb101453646d58d1e0b2c32b86d4875b069444e403180620eb2208c41112a51fee09e94bc8d0f1a1c490819714e91db6131847507d21db41f147f98eae1ccc8fa44d3808609fa208c01313d107360e6923a881f103c20884d28593004419142bb85920aea3f3c15127a5039605c82c901c9152622585488fc729140098a2889d313a45a747e1813e1f66031920e8faf16cc92147cf8b664d6a3e5c5b5270508e60e382388f8330bc0098b2c8f7f12ac95447bd998a004c5a647af88f201c20a0c06b02811c2e055870a8f57124c38541e983d21622318c631169d1e1600b800f013d182e36e87cf0c151db615a93268ec72924606461d8bfe18723acd32704711cc661e86950d32548a1c7c38f0e620caa07ac04317c9035e07a8b1081a7034c00180d6850f491c143473b80ca00fc0aa873a8ea3112c2184113823e044a3a2c03525391d0e0178c3f06d91ceea90809d08c61622202c40514cd1c3632b82d119611c2e01b941d082d033e227848d0c8a033a373c0a702420332355c4e124291aa601f8ef28d2351d45c143c987923a5c5ba83c316bd0f265b48b8307922d821ddcb4316820eec59f468596860efe5a083bf16a518c65a182eb14510bde17b8b5284df1a5ca1540fd84de03f207aca2901ea2d2230bc68f0d32182e3f382c089231a6424846058ab240da26ac4730da213e42fa886b10f623eca6b84d48c07090480941f983f253a465345a585f6038499c459f879a3bda2cbc0131981165666386d1198116460098cae87ef1d941fb443989fe16543a384388ae7004c664455b89f21ef221cc6d10872167a2a8c51f263513d63f5928a89d3004c66344e38026322a26dc013199511de0098ac688b30754768444981e204343548742888744bca2792f088771b4426d44038bb2177466943f798aa0e5a06dc3cd100102c606d80b087e748cc3b643ad8c8a238a1cdc76107350ea61a1855086db00bc1b6439f89260fca1c9c76329bd099e2ec855a844300c4428421780162dea05bc585016d081617d820483b701d4838418d8bf64c020bfcabb29d6049caa5417b9ed211b2096c20f08fa4b4208dc3152581041e0d58476816314dc3df40a388e610ea015c10d1e7d004e00987a3075a004c01583650f3a4752015c0130056028c1d6879d0bc24bd48ea40a3814607e401580130f2e0c043ce818b020e32a41e091f7075a1fec3fe8b071b7a1fd43f690ff1dee4df440081db0b2a166414e8217025a02c2083c01301461e743cb81f9020e0eb49c08d61078a112460e4107878247dc1d6811b10aa2572058d1f70ff61fd40fc83c11dee166410b83930ffa1fb49be880103b60164a1d802d0f81028e009879d044100ae009879d08b1004e0c6879b031a00ac0bd84430146041c0bf836b122e0ea444e818b0bd24fdc0099437081a013c15581d527b20e7c7b683eb0a9e2b542bb8aaf29c6480c36d93950d8a47d4163930d153a2eec058417f820e110c1b5889d002650dc206804f055607547b685e927ee0fac12782670ea22274a1b804f0bd2153c2bb817e84cf0ea462f417f881a538c90186db272a47d4163930d10623a02083c443108d028e015818d02f6110c05184e30f1e2274a1b804f04ce0fdc1cf81070e1a1e3c1cf81070fb2174c1d4857502fe342c527850f0805041e0fc85d3286e104c2f484e9078a31a42d2810719520ea43ad8c5b29c633e43bc850f0d3a18246ec8496820f0f1444e81a30ba650dc027840d0316070c1d48e75072615d42c886cb09ea270c6308d1b29c6347c9b484f714a234940838f3e89eb174c2ba83a90a1e3124a718c8e89d31e3c27483a91a0513a60fc85d307820ea44548d3925f6306a1fbc86707ee13a41d48bd689d32ee43ad85d30bd20f0c1d4877917661afc5e8850f09d22e8a1fbc78f1795099e2e9818b0bd2153c7b684f503f20e7c13383c5268631a456e874907ee2b8c3ad934307ee0ea456943f7a686174c1d4857507ee143c9758ad884cf099c33288631a0513d627a83a9179913d61d488631515138e39d8d3103f20ea467f9455182d028e22180a30ba61d3c416882b0a1e1824450811b23ee22ba221c36508861e3c27184f5113a062c2b2857326862b341e281f90ba631a43a49343119a15941f587f90ade165c97d8a9e8b2f23341e2857525f6143c551457383f2174c2b983c110c622a455592fb161115ce9ec8aea89eb22740c5856509ea15cc1cf860310c62a3c3ad85968c072a345d28fef05ce497a2cbc5d307d6218c54392fb0ff2216c2b7929b29a62a4a27ac565113a062c4af84f48ae732a44318a9489eb2f8c4318a9889c71e3c22185d30e9e13d42718ce489eb2f7c5f88bf31756143c1e184e991364bea271c5d30e9e143c30488a1023647dc652444386ca110a224c2e7156d110e3c78ce3178a302c0fc856508862b9c5829455154d110e0fc81bd10622ada11bc6311cb908860158908831b110c0c684e9031a08843ca823688870634015891a855b14dc156443b89ea4cca133c3a915c106361b28371005608843ca8933031a0eb41338ace831b0cb43ca839f075a0632110c22123cd100e4c88c8f190e4cd48fb945d1919)) (q (ReplayFast.packedGroup 6 0x4c466821b0056071c2e9823301de327c9a0874707720fb2119c0130ef6242a0d3c79b073503e61cd879b043607440158013079e086c3bd802b03a2174c0098d89034e27944ee891113da50cca7e86e701f222820d3c3df073617a410d802b0a9e50dc44e81a7009e068c2648232834f0f7c01581a7073603c410d820b113a068c145823287bf1dec1ef440b913a50dc0c5841326990f7e0e8802b0026086c1e781d1002629141cd821b00560744a7e80ef07bd0fb66c4859525850f7e009879b12150f6e522828b838e08ec14540f78b1618049da86d10a0603bc96183b901ed0f3e2bc8a44873707940e880131992074400993bc863b074426d421b8026074410d8cae846b297c52e423383a222a210dc1e5002607441d18c8a83ff1e8417041e586e200aa0e8c3730055064637a91aa827f1a642e4402b802600ac0c881d11fde04fc2c981fe827f180409f802b04aa404c0c8801328f10746015847683230794015c79f005505ee03d82e90c4d00ae10d81d102f63fbc45287ed0056064435a8c0e805700ac64c421b83a204fc52541d183a20ebc3d2817b0056174c64b851b06d2321c9ce8bfa83a30ebc09f802b147d05ee3cf817a827f04fc119821b03a2004c1cd85931fde22943f6898d0f1e0ebc6a6413f846a4bc40869013027e0534077821b041600ac0e8826926ae0f7c0e99445046617fc3ca878f07b6316418e83cf07da153c49686b087db3fbc451867b032203c4365801303620fb41a6874f075e099c6c8889b0826140c2638e67125a25521f6c013075e36621e7c013075e2bfa1cdc21b08ed08d60e882330436004c3c783a3075e359a119c02b09c6086e3cc81d083ff22943f681fe83bb10f455a935e83a307740e8802b09c61e6c00983af1991079601584e283bb1e940e8c1e503ba3fbc45287ed0b2607440158013191607fe4c68c9e83cb074427481d103ba0f3c7f788a110f2004c0f292f1202603bc0a6810d0dda1b9c2cb8503279e10ec26c8f591b2611c470c41e580560744009947a83bb004c56381d18f3e0904015817b0b263fbc45088a50fda074410583d50c06086c9488235037203bc0ee898d192e03bc64d843b192107767f788a1195228f4681843b19f507460bd8369005607447f788a50fda164c4c68c8919c20e9c69d41d18056321c1d18c9c82f700ac56083af159d02ee0098aed074e2bfa048c01327fa3682015c1ff0056245c1b781e50026120c0bd402b80561e5448a81ff0056460415a801d062e1d841b7820b07ba0ddc009839b122e3fbc45388d90bfe18040e88255105e4ad4969806907da139436581b90b0208cc9d880bb0bce07742b392f313de278c481809113e10776206932708564e5a0e8c1ff122a00ac1b788390026245c44381d119920ddc009839b003a4ad436581dd1fde228c4398983185e102c614850f0d420d044318567082651ca0eec1c11fde229c46c88a50fda164c00988630316078c9588cc7197e0244154848e83a30dbc0ff89170056004c41c817b9742221a05dc601125612143a7402b83fe18041b7802b04aa245c05d8fef114a1fb400987e32a4e300205dd013110d00ae48a802b03fe0d9448b836f03a2004c7f788a50fda07740e084490b2626746658cc91802102c9ef8863197e0ee40c581e301764abc03a8cbd25ca2ec429e8245062a0ad40bd41dd86ca327a0e8c88700262e82015c1ff122e0dbc009802b133a0d947f788a1245e164c0098c9f0892332c6648cc727be1d1c3a588db07724d4466086cb021a0742015c365122e3fbc45287ed114619ec450859306de17c444381c1245e004c6658cc9198e330c3a5874711b607749a88cc1197a1b2c015440b8a9e082c2ff89312562041c20592f3088e18722c8c14504a907fe48a836f12320d9448b8591002607fc44e878f03161d4c4318d4e8ea7004c6708c9e83ff07fc3c7801312364edc6a741ff8026330c3a98fef114619ec3fa81ff0ba617c4009854b2a0e099c43580c70826121c9bc8cbe9237004c6a58ce11b4524661b7801319920dbc00993a08817153c2f3840b07260d3a48bc36f08ed24561b7890f8026313a42ec01525e5215e27c953c8dcf1bcc42b46878aae1a1a207c40f24f11aa620791fa8c83004c990402d805a1b9a31cc00b10b904f609e86a885ff17ec17f44f1a9621902264cf39099104b6010812c88bb0ba422e434d8b9e0d3218fc639063d07469a084f103a216c423f9502921b150c14681d1268111362c58593150107762a5819304ce223422681dc921713a46658cc3276a3302484cbeb00262c6a471c5b525d115ce2b98b5091bf31ec5e448d7a13e46842ac91b6919b162c51a48bf8ab243a21cdc26504c60e6c4e9475d802a1d7245ec5170a22360a443c013193d126644385a7093122be0098cbe9153004c522489b9b4e004c5cf44398e9610e2348c69116fd1e0e03392188f031e043c1874b0ea61d1c6a2488380c6019c90e487f8b1e064c0ee487b80262d02433c013167921964f08013129921765f480131631216e52c80131455215e2ca8cca90a73e5487682a7216911666e0845890a31b4453f47678c5618b43b343bf80260efa423c013168d20fe0098b4e9077087408e48319f2a43a422990ec8afb17d43a3857d1cb920b609581311ee520ae0978ffc90530f1458848278026) (ReplayFast.packedGroup 6 0x7fe0ff8470846708cc2384023804611c207bc0f708e11ade35b84708d6b1ad423845a58b4a11c2349c69308e11d5e4768470840b0814238423d847a11c23a9d37908e11afea5b84708c7718ec23846bd916211c22ccc59908e11abe35784708d5b1ab423842d185a211c2139c27308e10b3e167847085a70b4c23842cd859a11c2071c0e308e10b0e1618470858f0b1c23842c5858a11c215bc2b708e10ae615c847081bb037423842fb85f611c235cc6b908e10b8617084708d771af423846b38d7611c22b7c6b308e109de13b847084eb09d423842d785ae11c206cc0d908e1037e06f8470856b0ad423840db8ade11c205fc6bf08e100969f5802480bf06f43a5858f268e036c05f805f0fd21d4a070c0e108e11d4e14e81e28e430f0c9ed46ff907e03c466346f9a9ce224237bc5e50ef1102e890910f21110a1e93d8286802b00542054325802a0c9236dc01529951b4600a940e81ef005407b4459802a116235bc0150ff11ad600a876c8c3b005430e46b1802a1d621a7c015069d04b600a812c8d2700544aa4687802a540a17fc01505fd199e00a9326816f005405b4665802a538231ec01525a118ee00a8a6883ab00540ea462d802a3062313c015281911d600a84748c1300549cb4603802a1d5a2eac0150ec9173600a88e68b3f00549084599802a47d22cbc0150c790b2600a82c8849b1e2c126458597ce004c58b4029802a16142c08069183248a401445119e164bfc72d44fb859e4902202c511080a165c27d85051b65165e3fe851192a21444281850714c914464a88a630a3636ba202cdb5080a14446d845958d6e11c22c5c013126915e62748013127913a6078899c89cb1c840c744e38026250a250c4a108e10b6616c847089b7098c1328391132d1366a71847089931884a01449d8b664f8a22ec01504c6213a1e0c4e31679070e0e183c10b161172248c593037a0f048ff81e2891f1054307910c8907124c66944779fa2114c8d042df8e962c9a16ec44f1fc1080e3a580be832b0b74238418f85be11c202fc74b0b1e152c06d857d1d664af4735805f0cce063c0ca82030f6a51f2238cb33002603c4627445d91d64bea1efc2e307be0fb2224cd8f00262e2a21dc013170d10ae281850f19a110362f48f448817098c62a4401872e0d4436d43ff8df61bdc8aa917505323fc21fbc82718010fd60c891a7235e1bdc8d8419183221c0437d91b4832306448d443ed9bf61bfc38291dc87bf1bf438391d887b7076ca4392451f550f568cf909d0ab246ca1e7c76f23a50f3610782b50db50e6e2c993fe871319ec3fa95070baa099a1b9d275254d0dbe2cc859e832f1ce40cb838883c307040f0436989220b021b0c3a5075e2d02192c765183200a41ca832107ed0b560e089f685931d8460c839681e31e9c3cf80f083470b2419240f183460b540788ced03460b540788bae85ab0dbc0d182d4863b2d34aa18cb485ab551c5a0428ba32e0de48c742458b8a16d426282d50985068e3cf81a283a3214c0e88f8f055242ea120c345255d08d6840829f210d068e3d381a2846712c440a421b851a0a4ca11806f243907e6147828d0c5a079600c832683bf3aec2e641a383be068c1b7821a83bf2d340d1c1a300ee2d4403b8b1d1c620f5403b836f06d229d4a0f8b3f0b2649a445287ed00ee0704a9381e303be0054514808103161a1c1208693168a091400541b783860f345da92ce83471e640d18b4d04360d840fc41a386e60ffc20083f50f3208cc1b783690346520c0db8a8717464f5c5d241b7a5f206dc54e41a383462a247f788a50fda2edca948bb8834708d40d183cd1586199464341a383460792119c37307fe10041fa879906d22c441198b53046a0f3459f4235a1ce3a247459103053e3c748644233966229cc5868c03164107e65e281f919dd086e64a8cec83cb34ec3328b0a8047008c0f24201853e3e420f2c017001e007c07b41d190a60a941518f9a836f0ebc55441a78bb61dca038c71728c201c412941a3875e326a0cccf9f0ede3e7207bd41f1db103c63cc80f1197203c41b780f681f3554c3c640f7875e3222078d54900ee0e9c46f402b80560c7203bc02b03a2004c1cd878f199500ae03b802b073603c48f585110196102c45140f181e201dc0e88013255a32fa015c077005603c410d81d100260e6c2f49317040203dc0d1889c81ef267410583da80ef07440098cc3034e086c01580f703a2004c66383df01f2032c28891ef114e236445687dd114621cc450922f0b1603c421e839b0ba60794645819911260dac2d385a9193e12743a3869d0efa480c37a86f90b6201dc94b941881f308cc0e888ae81ef07440098cc307361e6c11983df023e086c0e885d30026330465f8595198e06dc07b40f1843603e407882350516004c0e888bd0ba6182445181d1002632fc1cd80cb08150a2e2a784791c320e6a11ac1a7046603e40e88013197a07440098cc3198e32fc22e8c008467086c1cd81d129c6243a078c1a7043603e40e8811f002608d41cd875b0ba61824450887904161dec2ff86010a8e08cc31d847101e227944ee89ed0dce38b2078c21b04160e6c3ad85ff0c76174c30488a301e21dec01581c703a2004c3768595222a50dc44e84130316013c0d181ed26ce3fb465f847d095600a4404806d243508ce015836b03a2))) (q (q (ReplayFast.packedGroup 6 0x2445b683a1172e16541408f1f1cb61d0478540918b8216fc19f86d5073100ae02380d10e1a03c42e085bf0a9e1c2c044802b0daa039c048402b808e0344386870b0112153c0728403002603c42e085bf0f361e3c3ce86c50056368c6ce8639274a358c073c33f0731022628880070111034602380e50b7e153c2d7877901e2039c009870b035e1dbc6d08d91011216fc2d787790a9e004c6d080070a22032c068816114c106be70d82151cd9039e02380e501e216fc2d787790a9e039c6698b9707fa386c00380d1035e3c5a1fec3fd09261dbc7a643fd8ede3882073c047089603ec07380890b7e16bc023877901ca03ec22580e70ede2e34078800701a214440d7c161243d039e7a68e21006e0e7c3258493000e0dfc28882c3007102266fa85591c1d011e26e80431e1e011c07383fd035e13742e886db012e023c04486308e1739c410a8e208db703c42bf84dd08ce1b6c0af93588db70ff42e8804701ce06bc318cdf71d323a344178e9f0ede0c1226ec57f08d50cd65a782e716850a065ca8216835f153c72d8e030a223c7c19d821516b5039e2a7855528c615fc2358047089615fc021870d08ce03c4161827f02c200e431f80e7035e37dc74c8e8d1c9e02ac10a87aa835f06bc12a40e78086023c3ff80470afe119c386816101e2039c0d7c5390605039e16180391bee3a64746849309b9011e02382cf01e215fc07394b481d33d347b7864b0db5039e2bf846702aa039402480e701d200e412f80b50502112c13f82570c4218c439e82810ba2012413f863f0db60cd437983f7067639b40d78e24866b0a042a7836b0dfe529438189491e5639b407d83351a2518c62df85af0ef2153c72d8f172a12144431845d18b7e16bc3bc85c10a9e39a47b38f4904b60cec2e846db9ede1c0c0d78e4c8c633c7c19d8d2c835f1a042e085af016620943dd86a30eda096c14f881881cb03941fe85bd0b5e06bc26586310daa00e4434852f090a13762a78df71d1a3a7c72780ab09b9039607888690a5e14cc225857f06e20392318c0f110d214bc299857f0c621e9c235463190d214cc078852f04aa076412885bd0b5e06bc26582d1017e14c424286db0e1618c400980771a2a3692385ce5b1e163c7c701833b042a525236dc0f106e209520d7c25f0aaa15fc36d81af011e11aa0d7c0f110d214bc299844b0afe039623582551d1a121412f854f0aaa010c0d78e951c9e191401d841710c2491c38586e301ca02d474c80390166389a385ce8d090a16f42d784cb1bee1b5401c82150e1521a62de85af09861b8c262400b80162bf40098a8090cf219c56b485190a22a1242cc3411e5d215663683f690a70d4c144484f868e20fe84883f6907b419483186fb20c120e622a8451206918163029006905f3a3472785591d3d20b63ec8098880b1014a0a44e589ca0b5a415c86716ad20a60ea8c651121209e27b93068fbf0f0c3ef48158b264afca4e477f8dba4fbc16c45cf87ba4c4a2d4c5cf29a51646978859120250f160de83c507de2adc42a88590b5248bc3f695130efd10063ad840081af047c06b46b787d62d0a0eec5fb03b91ad6a5982d6857b0af416c45a3838231322bec03d265d102607886b485ef1acc35b41b785ee1bfa02fc58f0afa06dc204825d00bd15f695e85a30af91e7e3cf82d68e2b16cc38a4809823e02823fec29b1f711fd69948b508f3f1c7c0c7476d9dae1dbc76f425b8b7e16f412d87f48cbb018422e43e38eda0f8c7fd813120990f8e09594be87a30f448759053024e3e62094c12902e619741f18f8087d7004c4148b5287830fac1d583c0825304a43cf47f9817e131a3f4c62d073119763f4865d02e51fd67b08f5f0b911fa632e882c8f0701843c147dd9996327c5de888919911f4e14f952c83f30d6c0fc47b58896027a3d3c1ed04a91e963ae878c8f4322d40f8837487c704ac0928f76825304a41f1479f9ffe04cc4154781987e478a3a7c35303f1137601b80f104f2156443487d301aa004c3a78d9c896b17ec26e44a5896a12923bec1ef049d1db6875900f0246414a3abc01316cd1cc60098a8487374a6c1cd46078b26337a2d2c43722c90fde07883c087eb03c41fb43ed8f16528209fc3dd0f1204fa05dc0bb14f50ed65aa80131a090ece1da801307650f8e32e8fff0242409a1efd1b7235a1c048d9423d847a2e6c5be83a116dd08f60098d65074e3692058c0f101620f7c11e8533017e1e821efd2c50f5108f611e87568793199c118402b842e00ac6ce411b82360c4c1f1423da4924ac432c8f32840b0fd41ef870307d902c63b6853705f603840b485a5047608f43cf825f0bfe02c43c29249013e199c0f1c067243502c635c80e105f608f493a81950f4a1db429b816900ea169411d824301e2107423082050f4e0ad405885af0b961e5436585ff0e620d9498681b903c6004c03b877d074e35920f1c3c9169a113430388a1114a48bc3f6878103c62a123d3c76d0a6e0bec0708169011a1e7c12f872111211e9629b86b90f430384947479f8092010c0b447998cde165a3bec01300ee36923b6c1050212097c11e8051112249d4390c345067e4b022ccc8fd107a1c82238c6030b321de21e6c3cd08e110362068470802b0054238476591e611c2192c32508e1091612284708eb34f0423846db8db611c2156c2ad08e1) (ReplayFast.packedGroup 6 0x23ce078899e91db03c44cd48eb81e225a2127c0f1049d0dd60788374849703c412548e781e2249a46fc0f11a9d236e07889c4919f03c46c648cd81e23522463c0f116f122fe0788d9a917b03c46ca48bb81e22bea45cc0f115c922c60788b00915f03c45be47a981e21ea21f3c0f107cd22b60788cbe915303c4662489b81e22b1a449c0f117b9221e0788bbc910303c4548450d81e2332a1bfc50d06fd21ee18b87e890e322d41fa4119a84e0a9c08c486b836a12fc250486984c23c740ea817090c303c466040078a9e001c924485b90b6430419d907e90b70ce419b908c909b03c49924849812e0f2a41ac46f07951f7607887dc905f48dc1e5482388f2204e9c583ca900f3dfc828845320a91fd61d280130fe91ff613982e08fef03c443d8cae8fc7195c360423d81e21da400983a1047a14545b8433581e20cd2158d2b905611f0607887e28c0f0ef430343cb90261f0216fcc7907960b7a3e0c0f11979166672e81c10b3109560788254804b177c438888100490dfe0c9837e8f7b43cc45f9082874b03c41d247ab807e010c17047a781e22de42838b7e8e5303c442446d98c8e1ca445c88bb248e201c36c8003259107961a981e505291e660788c9e8f0303c4664476d8e2649aca4c476581e21ef23b1c0f116851d7e3af829d055245c23afd1a70542458a1f0c0f107c115c62b884568e8348540c743df87be475c38191da8e2711e4a4243bf877e1c4a396c0e106051c3646383b287ff379c1ff83da80df111c2c4806f0cdd1c2e38c94c48db702fc0c780e105b20c0e078879b06051b163b0826e8d2b0f7435842b18cd6233c355818e8003184c4118495014e134409280cd00020ac2349c0f1060518c619f874e8bdf337427c8cd487e71cb41f9804688333fd420c91588ba305d4a334335866a2c722cdc6671c29161601a87808163093c0588254850b45bc2499174808f011c1428b808af718a431b86c1036915d6a9b857b07dd15ce9e182708ae30f6c0ae937288d311a48a342dd85ba3f7c8de845323850b7616e8fdd08aa46fa16ec45105b9040e18a88908203040400281028ad30a6c8b344fba30a156484c44dd86865192265cf35246e492224cc2c10dde1d7a234d16d052e465a20cc29922f11056a138de70dea06bc85e44038afe154c3cc43fd87fa1c0437d915a87fb454437a915286df15d42cd836e874b331403b8b42873f24242878584870f0304915437f819617743fb884d082a1262198c2d70c2e0b8217ec6510ca6473a17cc2f91f660ccc7d342f9865e0ce47ed41b584be098c16c40f5836a03d2165cb7f16ee13e45bc42ad8542448a10fc4b300963b9210bc21722be0a647e34217854e0a6c7da41b5836a45b414c8fe0836b0a9c3fe41af854e0a6c7df41399f7e0a6c7f840f581ea451a095c55919a5046615090b081eb449c1508fa881d744b48aa82a11f5d036e06d8e5f066e3ab206dc331065e394a048c2bd01131a5434482d8808f0e941d78b6880570b3c023854f0aaa518c02382d10b8216fc2a985550056046419382c305f9011e1a2833f05a200ae2d785c10a9e001c92485bf0b7a132c3bc80f1058600e41cc802b008e0ff43b7870b1e620df45b540478a9e06bc79580fb06fa2db2015c54f000e492402380131b22359c09c802a808f153c0039249170a2dcc015c37d1e49001e02380f5067e00ac07880db0a9e3cd412f85c10b7e16f42d780070d7214c43b282ad2a1a0afc01c839901d61dbc7ae8f3106fa216c099812b011202d47264007805603d419f80f101b6153c79a825f0b8216fc003827b09660afc07080390732543404880eb9e563d541be885b026604ac6f480b51c8d02462b487050ec5001e07a833f01d6036c2a7802b1e6a1214048876f000e396c78b8e031e0600cc1658215007202ac1be80d501d30be43f8400781ea03ac04880db0ede00ac19f80f10a9e3cd412f8553000e37d470d8e0709620b2c349803906fa1fc441a8821043e38743358e171bfa03a414f87c081eb49d401540eb805601442a78555068a06d2023c02b01e2153c79a85bd0b5e0e1c27d804681d3001c3838e1281cb039438187071ea9039678687011e2d036e2a7802b1e6a16fc06d80d181e215ca023d5310eca0c0a015c047068a00aa044c76f1be100ee01b864b09260dfc1cf402b80560344044803b042e056474f403b8afe11ac06880891e9a00ac07580391e3e1b8c7b7864b1ce200ec225825f016a3934059881f249a10647b380e901ea07cc41740d1859e00aa044c02b01a2144407885bf0a9e16bc371877901123c5a068c02b01d600e4072825f0b7e16bc26e80f10dc61de47a586490ede0344201857123fa230492380b308d238f22b8c6f31d6e15c41748c3088d315fc05a846a842f097c2aa857f042e11a226ec64f005603ac01c825f0dc6034407d85590ede1a0426e80b51c4a02cc41287bb0d461c0c73445718ae229841738a6e880715542bf821708d2056441740eb81ca03aa068c02b008e097c2a7855501e21b8c15f827509ba085c52380d1080617441b880f48ba315fc38b866f0bdd100e2bf8466842f023431d40d181a20b941748d9e81a330ac1758c40805715fc015846a812338840038f1e81131dbc5cb80131b4100ae023844b01a21c3401580910a2202240038e2081231c34196854f042e)) (q (ReplayFast.packedGroup 6 0x954155c85b07ed075e6f085f90bca1bdc901891e814321641e681d7122217a404f8779240616e405041d7813e4c3c176889c814317a42a78de1255e0aac1b4409f879a2164022809f08624cc4206875b008a10c4311878501420b04488409f879a21640228461075a16bc04183650f1e20b404f80830b121f6441687ff1222051c20493bf030b06140eb43ad88c2020c1e68859008a0eb494686230ef2480c2df875506ca16243ec882d1222027c160815d028e007c20481d6830b06141a343ad879a4bbc3ad87550b860eb42b0854f08c211940418859008a1014046891104c6197431d860309d60b8417d86ed06ca230c3374405808a20b21e6c859008a1acc136951f224a153c2328461080a020c41683650b2a1bfc1fa879d079a098443284110a1e15c21e6c78f011a22741a083ad0106153c31d885d24360f343ba93bf070e041416b87ff09fa11d2202d51f08c2119402286b3224a09b42bc854f0b2a4abc1ba840508b213c43ba86ff0d863db4215861d27de1df4a0a44058af210141ba44f18d5a17e43ba84f0880b1654202921b0d860752202c5f90b6e16e42dd85fb18fa101242cc0450cb2449479a824109a5212e3ba87d6878f3e541e3812f201920e62de800709851746028862d0ba12086316926d0d4d192e7e2844f08aa3f0a228d187230611447e3446f88de0f2c41088390c963f3241cc44f08aa3f2a410c46f10420f2a412c7e10dfd1f9611187e49043469c7e78451233d207e3cd86fe8fcb089411385cc8b03160448047e18ce20fd221dc43b119d1f4e27f853c8f77231c28188ae8e0b11bc48d46f987a60c441f345258a4a0f2a124c2490f810c7e81491af0926467a189c0430032007c2698f33063e171c18946e780c2534209cc13901d51b6607382d688d311a43e991608d4f165c2ea887a864b507c19246a5a1d6445488890dd0db242e233acb130026224a0eec01314e1027e04f86ff05c203840aa82d901721f9c0ee911321d61c0c88841dd85b20b8405c80e10fce027c37f81dd21de1c1c88c41dd8e021c14876409f86e20b840aa82d9017206d439286ef06ca02e406f80e10fce502c33a81dd0f2a0f4c04183f5013e1f942c48e7f1d2a0a9473941dd83ce018c42783150c75027e0aa80df013e02349af81dd0c760614489409f813e1f842de93e08ceb199c2cd8674840b081437f42dd85ba20d2268c4d10a7911de23b91ae8c97467422991a68bdf0f2c902853d9692004c430453186ee21620dbc1b700261b9a235c46b079510ae21585ee8a1322f40098b90823b133408e44cb8a620f2a245c2eb121d10d63aa877888373e5c7c988771f363e7c7ce86810e061a8a1f1c16b07c61f021dac71d0f5105fe3c687a882cb05940bf87c086b7211c284876485df14f41e542af839a1be2110c33905dd07e636484ca81670b3c16882c3204240fc34082af24ea40d40fc9001016608847bd804302c209fc81c862109161cf480e86a70869088616182cf204207e480080af05a240fc110903106fa4a7c410848120861dbc19983b284430b3c0fc900101660b0c81082af24ea40d4168903f0d020c1c1ad83b5203a10d440f924d044240e40b1901086b70abc1fb40b3859e0abc059901d06b623a402690050676410a0fcc2af24ea0b3c20d8693059e1bcc0fc8723207107e616782af24ea106c059901d05a240fc81a864b05864084340848b0d4a23044629247249a08847bd804300c207e404e929f0896000c20b441b829e051c81c846f1ef620e41e542af85860b3c81082af06fa0cfc81842af85860b3c81082d1207e1a04157435b87ee0b0c167902105a240fc34086930de607e4157c925055d07e616782c320420b4481f868120861dbc32491fd1182491c21a8921200102ce16782c305a207e4059903106b60ed6818832d20860cec80283531e6618948f240b3a07e4084819837b060e02cc1c883b50666410a0fcc2cf05864084168903f0d261bcc0fc903106fa106a0fcc1f9065a0d6a20dc6810d46410a059c37d065a02cc4108481104902ce6d480b32082513c800435b859e0b0c81082d1207e410c3b7864906b640cc1bd83b310961eec8fe86f30d250d6e20d835b0d2619ac2a186f320822ea480048e9859e0b0c81082d1207e09fc312863f20861dbc34986f307ee47f419d833311824794818927b248e0d4c1a48351203a23a48194925904212041968825904a0eca490c37b20660f5c80846a78d4e20963b790428d4f20943dd86810d4e1924821491f8b7e0da248dc453079524661708f0905ad245e16884c6922b155430e4499a4be4c7a21ec43d07950ae624c82b928551c361d783f68d470ccc324876f0e1a1a8a45dca7d002622ea45fcb93002622fa423c8471159244616c8153031d20262258808877f08fc30840f181e20efa058c0f101610e7e078839e808f03c4023490f81e249fa165c0f10595219e07888668b2303c42c8482b81e220aa3d0c0f10f41046e078811a8efb03c43be490981e224221dac0f1076902ee07880ba882303c4208444981e2112235bc0f10d6d1a4607886908dcf03c4373486581e22192306c0f10c19242e0788e0c877703c41dd468581e21a121f9c0f107e50176078805c861703c418543e981e20fa240bc0f1102d020e0788082920703c460248fd81e22eea128c0f104a1) (q (ReplayFast.packedGroup 6 0x43b4091892f218a0a6c85a90f3008605e486b809f0dc6195c787900d1e660cb419f80ab210643949f28177006608543f88837092a1edc06a819d090a155c13687bc813f0a6c85a817921e6190c877876f0346439404f93e50e5623841d941a382f2065487990ef0ede435c0d1833f09a618940688de1240613642008bb128160d743c783e883470cfc3fb81a306f60d448734179a1e6010c36a82bf21de40343b780d102f2081419f83a924ea158c3de90e90ea6120a102c7f721e643bc3b780d11bc2097c73f8e8121ca0de487382050ef20da43aa826f002e0f9c20481d3055d0816879876f01a217ac2f48f3521d2124c4234179a1e643bc3b780d100ea480c26c85cb0bca17a479a90e90926112466987bd0ab213741a281f10e36027c43341239cfe3a04876812321ca08141a483570576439c1bc87f725ca0e740e890b500ca094c26b832f06f20b348068035266e20143d8817921e5135e170873b03fd0e7636a90ef21e6480c1ce43f180d6513ca238113070607fc29686fe840b048c8728247149a150c0e8816521e21b8c15f90ef07064f94879867f0d45048e1a98631048e0742062c2610dc60594032828900861ad43f4862d0b861d6c062889112ca02643da816b0a520bbc78240af8a8602bc3fb812306fa412a091c0af05761b4c3fb93e5024621dc154947682471fdca3b82a5149a1fdc091837d216600e487186e30e761bf41024123832a0fc4871812320150fc61be87f68247048c37e816b0e3a1bfa15dc4d705470e443fb40af8366436487287f709ae0cf482780af06ae0a3a057c0af0cd643f487c83f10ef60d5c27e41b3854606cca1542a38fee0a8c3a088ff21e90a8e1fa90e51f2e059415182bb216d06266f081888e830ee426b837711860de47428e8326451cc61a9835706b2554ca6087411002170474183950e611d0647e8e850e630de43fb472581c20bec29b824f02dd1c3635c87d68def119c04b83ca8dcf0aac30846df8bfa20a22f9c0810be6145433888a51bbe1fb422d8c4c8d8711e42b0456d808a10ba212c69d0ad9014e44a81ab2426501c21280528d7b1c8c2a3469585de20d2349c2ef0dfd0926124865d8a6a18521a5c0e1069518ee35c86fe8c37041415746038f461bfa2eec1051121174e22085888b7710dc985843c8b7309d420f865a8b6f14fc0fa45758f2a1bfa2b6c0e1098d0fbe2ba83ef0ada23da2d1c5270b2b10f4233458b887e119a2b8c43d09dd159621e83ca8ac310f4275411f823e547204ec11f0139152608f854888db047c2364099823e02622a2c11f0a89045e08f811684a3047c1284547823e1a4a12ac11f04a9092e08f824a82df05bc3e0416782ce1f020b5c16b0f8105b60b687c08a5314a43e044f189e21f02049c0930f810bbe17787c0811b02343e0453f90921f02070c0e10f8114de29b87c08a6b14d43e045238a461f02296c52d0f8114ae29587c08287050c3e0414d829a1f020acc1590f81058e0b187c082af055c3e0414f829e1f020adc15b0f81052e0a587c082bb05743e0453b8a7e1f020a4c1490f81057e0af87c082c305843e0415382a61f020aac1550f81090e12187c0821304243e0410b82161f02086c10d0f81041608287c081b303643e040df81be1f020a8c1510f81022e04587c0847708ec3e04145828a1f020a3c1470f810bee17d87c08a73176c7ad4533828a1b9a297cf831069046603a811884b7082c34a42078b5e096a08dc20702350b26a0f82c886bf01dc1af444b8b5e20e2023d233008d0bf632382fc843f056c10f434b817e0d2a04ec44b013911b62258546885b112c2164433889610ca217c44b085d0f2e23683ca88cf119c1e54425884a0f2a28ec51d0795149e29383ca88cb11941e5441d883a0f2a210c421079514a629983ca89e314a41e5409381260f2a231c4630795118623083ca88bf117c1e5441f883e0f2a046c08d0795023e04783ca812b02541e5444188820f2a21fc43f079513a62bc859689c723340098b6289ab22e40098a7883bb077444044598e6222c221ac75711bd10c64738013123910ae27188da8847162c475440d91e6004c49f413f8bfa04fa1b7c381255501c603894a086c752742c981c10c350d7e2068013110e0d8c3cc835f0fba14343cd836f0dfe1364287884686bf0fdc3c7835e881b004c44383630f32103406885651136300c3c7850c881b0dc41b180130f32221c3b487dd0ec239141fa801311363fbc45287ed114621cc97c83b909d2174c2d188630796062c40888470f2a1e3421185670dfe182420986a1104e14f21b1c36301a20d9438641cf839e52221b1c3630ba6004c1b5889d1136062c0ef43638026221a1afc3af01a10ca61af8363065110161e5853b0f81084e35084f908e617743a584d510ae084ca9943cda5460a421d6c53907950e763b780d086e718d43a043038bd602fc21a42ab8a5e0f2a12bc0510cb23cd4892824124e9081639286fe83ff1c941024129825205a60b487c0836f06dc37f41d7968202861ce8762813f439419990f2812f011404f80970cb23cd4892856506e5025e04f8097014209b204bc09f008a075c04b81ff012e0c0a0ebc09f266202862f486de813f011442c83cd013e028494686250362075c12b81b112221af441f41d783ae0aac3f3815d05c1075e9e9818f03ae) (ReplayFast.packedGroup 6 0x143211ac077047e07bc37983f5040b151c0244201811e22420f7c60300ed0796379854683a302fc6f041898392174a03bc01311520e9444380770b420d7c3fb8c7b0a1a06241af81a3874e1fda03bc013074a22a48f788a100ee226c44381a300261e3c0e841d5817e17ac070928683a31e041d781cf86e20fda0d1c50d268e0dac3cc40f18c420d9a03bc76500ee004c44381bd01e24ec42d040f18eca01dc009888725f20d7c3fb80f1074e06263c780d0807f13cc0c485ef09e600fc0d1809d00ce13ba0e5c1ef04a906b628281890f461d920d1c5170f4614220cecff70e023fca0c4c6ff030f13cc28c85710a0e14f206ac3a101a905e628b850882db10fc1e5413386ee1d62050c3a3014104c625887508257000c098816d026605ba032d0bf22360a6c869403b8a2e1d92001c187100a491c0bc83f500ca1bfc001812b0076437488893730ce209ac2c5911524fa184c8294187807642e4001910b007a088488b40d5874e1d8a032c03b0256019402482d90e221a92032c003033a00ec3798e911d261c7c0d18719222a05ec1308065051a0a4406a8d1682f7444401d90b90006442c01e812b21ba43349b98287100a4b22090c2d9097e0b5a001c19b007642e48888647025643740d686ff0fc2000c0c7900f0caa02ac01a8187039609c4406849502f64a349dc826d001a003c8428f99277604848298565022d05ee09590dd0076063c80780ab21724444323803504e22014923880b0902073c0c48265250205ec2ab803b2172444432387690d5a1bdc88b843f0e7e1c9c2cb417b8d9204ac86e803b015642e4323803504e22014923880b0902073c1bb880f11321bfca1c80d107e60c7488a83a707420dc432f8613103602ec0bd8676839f0acc1d9867d0ed21b020c3c003201e00ec095818f222206b437f87e12172191c7488e93090a1b6c25d84210dce1ea40d981870f1205d40e785790c59073e01d90b9006a04ac86e80ab0fee034402383a729e209c20c3c12b21ba4404164837b0fed000e88881ad0dfe1f84095803b1d223a4c02582d322261bd488a80030db6037425e84ab0dce1ea43c3878b0b920aec0c38265112206ce22087d90795000e0d682d322261bfc88886f5222a06cc02587e1251a1b240e580032202508438587a9087a1bda001c12b007642e486e837b00061dbc88b41cb807642e419c911680070ecc4228841247a491c0019336836704ac01d90b921ba445c3b78339049a44041bd83b3108a210491e92470442000e001929e835b04ac01d879f025600ec17d911121ba012c16991130d0205e40d6809d00c2019482990cd26e60bc20d6c6f3007605e47488e93035a0fd49b9828d06b216b20d6c03b21724444323812b21ba01840329053219a4dcc40c4179807605e485c403ba222066c1fa82d122260b3c807812b21ba06b4885803b0ce20bd20d6c19b0256437416891130d020b3c80780510cb249d4799833f210a23e487b419da2223e64382910a825704ac163819a825706b485c812b02f33e641fa82a722210486077812102cd04ae09581ad033a0b84889900f217200d43798547028e414c0bc880d092a4d2c35081b301a105e60d690b90c9a0674807803504e217dc196832f210a43dc02081788367121404b82f2835b0b0c0cd412b833a04ac1f182c3033a04ac1f182c70347444c37f900f217200d438c91150cfe445c326876f18660882095c6ff034643ac17d82c307ea444485c80bd26e60a9c03585431f32044c809812a83470b8c0cd419d858a066e02483f4831343741be90f682ef44bc3fb41319eea3e540b781311f3105b61e3816e824702e471f40d5807e072c0ea809901b103161a983570575027e1e8816c8093027c01980c5009254ba062c29f052e42ea057c18303e20d040d6404980660744123873d0cda1cc2019c0490066035436a82bb06ae0cf406280ae81ab00cc02480d5070619aca95944f05760afc39e816481ab00cc02480d502460afc47f82ba824703540198049024504ae40e82c082470654032804304be091c1ab812311220ad43fb81b304a60de412e910322124414883872b0ede103494a412380ca010c12f81230c5a1cf40e786211e65048e1ac8357032a1fdc0d9837922124414199876f07ee03441a2818881ab00cc024809f01aa06540b280bd0a8649f41f8862b202650aa06ac2bf08360aa488c911d21f205dc86f40338066027c02480d50256048c87c412b853e431c091c33307ed00ce04f80490256048c06a834504ea08d4019829f21a21dbc38186ff0f3603420bbc37d0d021a8a019d11921f200cc15f90df06fa0c3444f4033a2321dbc3248043202203440198215116e23948868557224a095c219877908ca212a095c12301aa010c37186571e1e3ccc19682350daa04ac14f901121be43e4055837d033504ae863900921861cac0bb80ab042a0df418788370f62125442093bb05ca0ec2024c09f067e18c4091804301aa3c3c02440d5a1aa0a7c88e4049867e027c024874f067e49d4091804301aa4464808910d0ede124c068875302f2421c2b1812a82f3060c7db40d5853e402486590d10ede0c142ab855909ba08d2024c33f013e012413f862101aa05e4091c123055208020bcc6250c420792091d0cf053a3e6a06ac09f01aa214c11a833b07ed03560f892a0813f))))) (q (q (q (ReplayFast.packedGroup 6 0x9401484cd0c5900a60be8067005203dc0a5896500a20384041800702ea06540dcc4cd08b903de070816f05a20b0c3e580e68053259432c805104be14a4257814d086600a40d481f4804b0fd4012814f029a0122012c17d01060144003825f004a16d4106862d005206e2012c06702fa020c028800704be05d407b802504ce0e5c3f483150bba1be2133c0e105860ad422e816f0dae02c4115883a804b042408588170586009207bc083000e133407b41b980da162207bc00702fa019c028825f01ee0cfc3f440f781c20b0c15a845d02de0c5436b801d10761832033c3f500ce051c0a28048811703840be808300a21964003825f0a7e2594045843301ee224408185e70186009a033c083000e05f40dc80e103c6099c0ba80510cb2097c03381032a9e0ad40ff88910f161b5a081c7e92936040a033c08300a21964046806300ce486c219426781c2014432c825f041618b43e5808d00c6019c04582d1086605ac90e824e83c7057c0b0819a83730fd40dc815f02c201220dcc2670106014412f81b90c5a018c0f141b98106097c003805102fa099c2f3827102ea06e401242718a464bac23c922d0c59099e070817d0106014432c800704be10cc294808d0c5a17440dc8025129654fc3d441b981c2097c0ae81470586205ca4d859a82fb020c0288659000e097c3a485c70ec217541b3841d087e0da407082710a521f5c36a8389105e092412183f50b120f2c0d981b900ea0514a4d921911220c541c883b9073a0e9c1d1817d08b2099c2c7953687471434443889b074616821d3c3f50dfe0b9c140850d110e226c1d1c58f13fa3b521cec6ff05fe0bc4173953707de163c133438986d209c41c443698cb2097c2ea8367087e020c028800706d206cc1e5837101310e263ad87610f510dfe28d85070a110da61b3875b0ec2132c15587a886cf1964028835f86b210ca1aed4af1fa10d6679992b084e3038429b870c822b1f343e4923d248e0454138433d899a044a097c12f10690b9617281ba825f192c228412589fa0acc37f848b024a151c8ca85130a320acc8cd81b7087a4c6442341258dfe122c27e82b3067a151c09291990e02465a092c4fd1e0e1bb437f8519087a0e043719023024a04bc87390671f9207a4299433d8dfe122c2a391948043008408b40138026206a19dc013112d0cd600987ba8667004c3d3400180260002186c0130b090c1600983348597004c16542ff80262142140c0130501035e00980d685eb004c35b42f380261132178c0130d210b560098742805b004c01640cf8026033a169c0130e890b2600983ba8567004c34242a980261eb214fc0130761033600980cc81a7004c069429780262cfa143c01316c909fe0098b8e84fb004c53a426f80262a0a133c013173109960098b5284c3004c5ce425d80262d2a11fc013162108d68c68379232908562938564842701a408941fb802607ea100c915112107f6009810701a220ac0fdc3ab0ec505e6280817883df14640f0c2550005075e2a382e0837f004c41594b101b504fe09f86b08377004c3b141a3a3660ccc8c741938a8e065209dc43f2aa504d612a819a820f004c41584d903ad03ce84990af066e4562009c01307ee0ebc13080d0812b025410040cb89f2387c21b83ca80ef037c3fe405391561992012c6ed03fd004e0128013020e221c03b879d01a2004c286888906ca1e62012c077004a004c02985350a76101429586ff0f2e1e7429e80d1115a04d42864053804a01dc065805300b5032e03b82430d9209ba029c02500a601dc2a587970f4601f429e86ff002622b4109850c80fb090c30885b1021a13ac2c388d080a701dc121865c804b01f400988ad03de041c012807701e601f437985f904c203441d387f7041609bc2f080530506064c0d280cb0b8601dc00985790a1a156c29e8525087a1b4427540cb80ee17842a7820b0d42032c28985f900261724286855b0a7a149423f813a83270c0403b413b9c7e40ea012c07d108e03cc0f7836500ee004c132840d11da1e640e081070a1a1d1c012805b8f3a0342012c5f50b1e064c06585130bb2152c350874b10be1cd439b805b0b4e07ec0fe8025037648bc446887526a2198c3f686cd037e21fa02dc74b0bea163c2ec854b2a0e0e243f987eb11f61ee4447887f00b64d42083c79700ed03ce03e823501e6004c44d85a106fe22b2079c1ef0a3201f411a836500ee17849578e050316104c009889b0f3222b40e0936709e901f613080d1034601dc07985df046a0d9408383010026226c2d0819300f9041e1b2823504c203442ef81a301e6062c1d387f7020e01f6009889b0f32168403e82d481e707bc11a825d04c203440d180f303160fd43b7851900260ba4338807f0e1e23743f7886f08b64a2c44d40f380ee14641fa880905d219c403f876f0e1e23743ed813b042a03ca083c1ef00ee068c130823506ca153c0838427041601dc2f18579047e147c23c862705fd068e03b827f06ca004c13781a3082609940c9858f04ce222c13e879903c20fd20d1c26101a2068c10580770556162c2f182870d5e1aec1c984e8850f127426188ab08f616e4332427f883a3812137c0130b41099611a8013113509863ce807684bb01dc3ce836503de08d403b85e30dce185428f823f81a201dc009889b0f3214f43cb80130872) (ReplayFast.packedGroup 6 0x20c1a3836529260e3c19585c90c4a12bc3a842078332003c0988547049906660078240802f039c12b82330e46039c12b82330a8e084410380e7009e04c412b84b3031e0ad4119811f0a4605841fa82e3009e04c4259818f002e084410a86210866066408383030dda06dc6f38365118506662a783f501a2240c1c3876704d20d9478e81190331085637f83f50ce248541488de7083206dc181821501a1095e1088207009e04c408f80e7085e1d442a78621048215242a085fb01b2087c17042418262039c13380d905f60b82108c04f095e157c2174207809e04c408f82070422093439185488423013c10387510c4a188421781310422047c073825705f614b4170815510e2090447e83531e29090607382fb10e2013c3a8862905b21dfc217854f071a4a8c12042578a9e15042fd821f0a9e0b840aa83cd10e1087e37f816107ea19c41e69426840f013c09882112406039c11986bd0a6e058437f83f50ce2240c027920307ea0344a1388690b82081a108c0e7009e04c408f821f04ae12cc0c7826305821bbc31186970866153c137846d25d6060410888910da2365a137c04f043e099e09882618e46093212bc5490ea238fc1fc84e4849b039c1198122843f013c09880e7043e12cc0ad875107f20b62120c85d10a9087e0278131023e039c170818f05c6058417d826305820fd437f86230c5618cc338843308e2153c0688903079a106410ac31d0ede1dc471a41318caa04c20fdc38b07cd047e3ce811f0c05048e17082d90096048a08fc6f303f6047c2a38534841f02f4104c061022d047e0fd82e301a213cc0738413023e012c02782090a56053c1fa8671108e1a842ed870f11aa21cc24b847310c20c041d5842d0c7e19540d4420983ca07ea08fc1fb0de6151c07387510caa047c06881bb075618fc0fd86f303c6053c1fa867103521dbc88e41a9a07e455419d9078823f1d44217865503f60b8c06884f301ce104c063821f02b638fc08f88ad0d42126c43988d50fc21c3a08fc0170bc24abc06883ab07ee06a408f80d107421fdc1d583f706820e4430780170c421bcc1268365052a10541fa41fb8de6039c11981f90caa0b8416c804b017238fc29581e302aa21c47eb838283f31d44025891883c705640b182e10caa24620e4c50d115a156c43041b98c5a167a0c4c24f000505f612885ff0fca17220b7c25102d70eac1d240e781ce49d2082c1fb01a1039e1b881bb01ce001c12b80d107ea3cd4082816b02050416073800704ae03441fa8f35020a02c40b5c2c307420cfc12081258e2a1fda082c00704ae1964028875101ce211c08287a9000e095c068833f0742007600e87f6820b03441fa82fb05de0d943ca810504c2116421a836300ea08541e588bf052613dc3af410584fa0a5c06883c30e8e53543b240e7800e3cd42f082408163093c024402585f61bfa003c0070cb201441ac843305561e8c1b880250f3a1e5c1b281250fee02c406883a10f46226c443850d01ce0b7c21e855081ef0e84073c89b110e0bc416f850c816314d412181f8800f0dc400380b1004a1fdc3c7802981aa0342003c02503360b0c003833f05760d941f0400783360b0c01480e100a2097c003866704120414a4d40078052097c02880e70106014432c800704be3ccc39092b111221624219844081cf005c30d402981ce0dc412a82c306e20094041802901ed04263ec809881ef03dc17186590fee0ee41fa833f06b221dc03d800b11361e4c13740f7867e0aea073c3710269022e8d780738ede46ca033c0d50fed009603982c3004a0cfc38a402580e60b0c0338965004a05f404180071f8203dc04587a304a2082c073408b80e6151c012407380ce097c0288965000e020c0be810911220094039808b04be01444488083000e1f62045c08b031104a628c8671234d042610780dd056a05d40ca407380ce259435c807301ee037415a819481ef1964028825f1122072407b835f012903de79981f480e71e8c02886b900ce2594012817d0106001c12f825104161efc0ca82b5112201cc25792a480e7020c3ec8073045604a2039c20b0f85019e012807307ea019c3d1810280cf01cc033802502fa020c00383f5011603dc08185e3105e3f04125820b25d617242558129099a045a081c255009103de155813481171bfc1fa82e900a21964219851900fe05cc2588fd125de52bc068407380ce00940be82cf05a20b0c2a387a300a2196403984330bce5244391817903c101ce38c869b04be132c3e58399062e05b42cb4067804a020c014c051000e202404c846503650096014802505f6019c0a2819a80cf019c07080510052009435c82fb032a0ad429b87a302fa097c0b780731122183436b407380ce00a401287a302121c92033c0e10052009417d80510d720654041800712ca06e2014c17d0106014432c800707ea00a42588529095e128c29a81e308661724977820b01a24bd41278199010209f2014c0e100a2097c014816b02d2019c35c87a30f96065404582b5049e096c058402981c205f404180510cb2097c17d82d10586019c3e583970732040c0b383110052178c2f38433088201cc12783dd016101ce003807280531f2c1cc8311062e097c028810301061964003834f088e01cc3e58167005202c41218816805346043cb824e804b020c028800704be)) (q (ReplayFast.packedGroup 6 0x131417a84790dda06dc3e991c48087087c070821d00f207ec2638907008617e412b85e305ae08b423c81b70dda1bfc1828234843b087c0fd81d4808707ec10f81d501c2091426386d5120e087c12383e707a60e6418d80e10bc6131423e8245120e095c10e82470bf21284061824100862242123c2430c29087e070807903f6084c34e87970dfe0c141fa8671042b53343b241fb81c2074e35c8212823b02fc10940c381c204740b4407981c201e410986b90186208c10a80e70242108425d84a903a617e4417824303f61e5c0db82f5048e0f9c11683d3070a0d940df41fb83a620bc12180e100f2084c10a80e70242030c41186b9043e06dc17a81fb048f0c148cd421f8f2e074e03c821501ce048406180e104261aec250821f0bfa09342df86c50eba05a421f853f0b12081c33781d3048d093610f85fd01c201e41098215095212ec073812101861ae437f878d060a085c116c0270c2d087e070807904261ae40ea421581c2095c48380c300f2084c35c86ff0d761abc05f84a1043e20d4046853f060a162c2cb84670b0608b42f1882f098a090c23e889104ce1fdc1f9824d06320852133c3210e6509361f08313066108b606180e100f2084c35c80bf01a2081c0ea817f00cf0f7403340c38186038403c82130d7208b43cb86ec845b030c41786c3087a05141e540c381c201e410986b901861b0c21e810d040e14fc1e5420781620fd2061c0e107ea030c07384c70b1618d2061c0e10dda087c37f807909420b8416b80bf1fae034422b8871066a023429f83a1075602c43fb83f70ec20ad41ee824c80f3099c0ae8147105e1b0c06182fb00f2024c29f814702ba1bfc3858475031205d63b285030a79030e133815d105e024c29f808d00ea038406187f9098e162c06886af0d760b1c0ba8207037508461a88374840f0e841d587f707ee460489786a7084610442188491085505d6133815d105e0bec0ea40c384ce057441780930a7e023407082fb083e107423081d5055a06ec13886af058e05d42fe88c9018505d62fe81750af244bc36f83650806007ca12821082eb19bc2fe83750af2100c103875d0d4e16240ba822d07c109c63c780d10fae1f2c0c780530cde07f41b2824684cf0bec133882304e20adc3cb81b6856f099c070828d055b039c48b428d87ea0a2e1e5816d1bce11041484271906a107c10f82fb03aa17f40dd8271017e0b1c25d80d1079605b42bf844107420eac3fb83f70af22082138c2fb03aa06ec41a841f01ce099c1fa86ff01c21f5c3e583ff031e09c4068816d00a509c62fe80e10696041c0f585bd0a9a3c720eac1d50f51014e1d083ab0fee0fdc15b805284df0adc3fb426785f603842b2883501ce05b41b9426182a2066a12bc5af0b7a1312126c6d71121084e10984c684831f642668168846b08d48d8844f235508d68e691a30e0e472a119c2b50fed087e04984211069085e7868f130df63c6a10ac28b046a1bec8c883792335042e222810b09d5084e07382e083d70d2c05f80e70d32063a04cc045110610ca031c063038e02620f3c251000506160f5806306ea079c0c2421187ee42441aa8322840f19bc3d2409f84a2027a08fc8ad10c2536c2864017a56a1fda007c00f002e0eb437f84050bf2117c23280e707ea0ba42a3811f1169078e320823e8347404c3fb41998cce084a098c2d9070a0af200bc01707e903c60358870802f005c007846501ce04c40784137842e3e8c15691308263005c35e80e7001e119422f813101ce003c232872f002e117c37f82e9023f047c06141318e461cbc0618137023f3c4c75482a71ba503c635e88b4802f03c40078465002e039c1fa8119a84e046431740f1801e03c42a784f105de117c06185ff0bfa0e040db82f512163d0a078c017001e14a422f8731051a03c414740c390023c7200bc00f08ca039c0b1887101ce05640b182e1001e0bbc29481e309e20b5c0a6845f08ca0fd43978fd70eea0c1400b83f701860d4c2ce8f1d29f206dc78d40c38eee1dd436e86ad068e3b143be854f0c16004200bc72f065a1d3ca6e82f903460a9c75440118b02162411185c8801f039c007801702b2058c1708131009e08cc06180e7001e005c0ac81630021005e07380170d7a08ca00bc017023e1524216856f04c1005e08f80e7002e012c21485490e46004200bc1310d7a0932008c71d05c1003e00780e70022066402584e5002d066609882d9031e056c2598e3e802f1bfc00b801101ce00340258045031e1954258842d113a0fd47828671040d004600880c187ea1c8c02440118022005c07380c1095e128c37f83f50ce2085404183471d2a0e32060c0c1008a003437f80e707ea19c40cc842d0c42081e14894268333047c2a480e7002e030402580c30a82004444e81990f52153c2fd938d0dca087a0ccc385109d030e170865503f2227421640c181ce005c42d83f70dfe039c041836507ea19c4024854702c203042a78f1d284d0306024854702c204c437f842f0866148c31084c9051e1052008c00f002e030c00880c08187003c07380c30096066477e872305c10666007801701ce1bfc1fa82c10ce218cc07983f7068e0d9419540c3802e003c060c2c10c461d449588432801f005c073800f003e04c40cc86ff040e03640c780c3056a03041fa86710422085607983f68423) (q (ReplayFast.packedGroup 6 0xbee379830485f30ddc1b0409186ee0242165c6f305950bc62c887f685df1fa43fb42838de60a0a05dc37701750ba6379863485bf1bcc1f642818de60a02169c4010fed0b26379836e802b00543fb42c188861fda15ec3250fed008e01187f6857724343fb42b98de6200a15bc6f329410ad637986aa85670ddc159412d825a1fda13cc37707e509de1c987f684eb0edc3fb427186ee30f2133c5770fed096e8c087f684af1bcca62424d9d861fda124d3410fed091e31e87f684831bcc363423d8de63c1211ac8ab0fed08b6379868c844b1bcc76e421f8de63b8210ece150fed085670c87f6841b18b43fb420b97621fda102d2ed0fed07ee97887f683d74b943fb41d58de648520cac6f31fad064e1bb86ee831b1d6c3fb4181841a1fda0bec7610fed05be38c86fe82d71b8437f413b84161fda08ec6f30dd504561bb82c081f30e5c3fb40f7872a1fda070d1f30fed036e37987a881870ddc27e40c1862a1fda05bc3d90fed02ce083802700a60dc40814067804e006c02981030dfe0ba406884b9036a038c25384b701ba003c1ae837100fe1ea4134846b0bfa02dc2bf8441124622440be818103e9014e01387a305561bfc33888b280671ca4024401b804e014c265801b0d760fd403f85210066019c13a810701a20b9433c8195041e0d72033c67905c1014e00d80270dfe014c24585470d760b8413a83f5020e19c404580d080a7006c28e84c90066006c35d802700a6188ca15819280a7003c15580670a3a00cc01392b50f6500ce00d86bb00660b84391801b0d7600cc02982e0806700cc00d8275020e009c05987a301a205bc1fb40b3804e151c013801b016609d408382770d7618a406082ab04a206541f987a9056a096a060c60f08d902ce00d8275020e03441fa86bb004e147429086ff05d219c404580270a42151a019c3f5006601a639180538a8e009a00dc01b0336009c2a3801b0181007e96985cf00d2045a00dc053001e006c00f80678ea61ea202ec3a504a1007e3cd8053004e0954128837107ee05ac068401b804e014c128801b003e01743c88717256a1fd202ec02704aa0944033800f0ea60172033c5c70f1208e202ec02704aa11b412881c70bfe003c02e85c111c6089c2c486af02fe10fc375405d81a2009c128825500ce08e200fc01b004e014c128801f0f161e241ee8227031a1fd2010c5470f56027200fc521004e095412881c7001e160411c85c711c602fc25a817e8037014c013825504a2071c02e801b09be138407c401b80a60174007801b0d721c5c07b401b80a60174013800f08da006c3b080230165006e029802704aa11b400d805d04a2071c00780db057202cc00f80c301c2198495c83288037006c01040db80a6009c12a846d04a2089402e81c70bfe003c06d80e101ef1f3c3c640e1817e05fc09d87a481b70b243fb800f0f0e198461e80b3003e0cac06184a500720df479140c38326009a059c027022e082403cc44108d501ce2a9855503e20dc40e7836b064e036a029c7a3004e0fd4307820480a31f6404e4027804e0144070800f0ea5014601385370a6a1ea401385290a6e1bfc1fa867101c201440dd800f00a603441d58073029e0584403910d21764044329833a80e70fd4028804880a7034402883f503760eac1fb83a10fee00cc3b08027001e038429485370dfe0fd433880510a46121416882c30166238c1cb839901a60d0c3e6924d0e16186488682792239014601385290a6e209402880270a6e0c12028c05100a61b54013852902b2057c0b1800f08ee1d4c03980d080a7009c29485370a6a05640b186ff032a1a74182821480a3009c29a85290a6e1bfc0b1815905c202fc3f0869d09e61bfc18280d10e1e237494d94310ec9009e0dd8051004e0bec37f80790fa6014c01382fb00f2038405f80d10dfe12141fa82ad058e19c48a79187207200d416980ab07560e8408a405380a2009c17d86ff00f2038424284c707ea19c40298769020e07ac19683770fa640e406988430765014e03c802705f6014407081bb0dfe0fd433882ad090a03443e991d32072453c34f80d3075600d42b9405188f2009c17d86ff05c601e407080c300a2109426285cb07ea38d43b2405188f2042c01382fb0dfe01e4028804501ce0fd43da867103e203cc0e7405180a2039c23c810b00a60fd4129811880a703840b385fb2632161c2bf83f512760462028c027029603dc028863f0cb2526423c834b01a2042c01382fb0dfe01e407083f504a606ec338841907561dbc0d4405181c203dc18487cb0fae009c0a5871308f20d2c0688079086601440c78053037503de013814b0e26526406184790696034408582fb0dfe0b8c03c869d0caa1a2407383f504a606ec33883db0756533411e83f708221992061c02705f603844a5861502961e5c3b64099a5121fda021c15d0c21009e070821f03f6010c10e85e30c22084c01386ed10061db4073814510e1009e021821d0bc618440139499028a039c3418870804f010c070821d0426195412385f900f2009c0b48b0f0866153c07382d7017a030a013c0e1023a034410f81fb043a092412380f70fee06dc021821305ea01e432a80450866153c25485e30bf21284073809905ae0ad41c680270d0e46e48a5832f07ed010e10f81fb03aa010c10f80e103f61bfc03c85e3048e) (ReplayFast.packedGroup 6 0x9c0f2848b000e46ac011949920d603440dd81b70066035a011c02703ca006c245801f007e208c01183f4807f001c00d802703ca122c00f91ab0f6603440dd81b700670e8400b401f804e0794013848b07ea007c011c01b0252009a00fc027003e0fd4081801b0022084c357802328a600cc334843d023900ce033805301ce01ca011c03f0046007c00d8027006614640f781e7038e0dac0fa8a4d03ca02ca019c03f0022006c019403f8022006c01380e7055a122c23740238022006c01180338aca05b419540238066009c28c801f000e036c05f803f0036009c2458022807f0044013804f086619540eb40238046079a019c01f03fa179c00d802725ea07ba00fc01f0f2e5142011c0110036131c23782dd058e006c12d837b025d007e00f801b0022252c3cb8302803f007c2f1801b002211e426280e7004e0794099401f8bc600444a5801f0f06006c23c84c5008a00cc273861101ce514c011878b06160f5c15c80b28047178c00d801108f2131402286110f06009c26d803f0466008c08785bf03d2018a01fc201022500ce35786bb28a6006c3898303025a1e2c15e401f8666006c00885e308f21314073805d10e1004600d8027007e007c01986030916004423780e7024221c40ca805d8f5e094a008c0330c06009c245803f0036004428c87e1234d004601986030bc6007c00d801101ce1b8c22582450b164b9c1644011803e00fc06e80e30036009c00887fb09ce119c435809e802300fc00f8089006620bc30185e30bf2006c361825728a204743c3866b0cd2162c05984ab0022018a019c0b7004e01c40bc806b01ba00fc034863b036a001c06880e30aea04d4104808f012a0fd40e28033055e17340f6805d02360f0204fc5fb033202d44654071807e01a431d8007003e05ac03580d1004e0fd42fd82e5020600cca8681c706d607cc2c484e7109901ae01f8069003e030c07384ab024221c4035816b00e101ae01f80c301ce01a431d801f024221c4048866b28d6022425584bd016e06d400d80dd01c6009c37881790f16107c15e824700d604ec04f40c3816e006c013803b106902de00d803f00d218ec00f802703ce031406180b701ce05cc23781270a5e08ac00140b7812221c405b8a4c8187006c01f80690c76007c062802703c2030c044813103e2213a061c0e7018a006c01381e700d218ec01f81e101ba038c0da8667003e1e2c06180b701c221343fd8061013a0c62070c01b004e07cc0f040c386d6030a062c01b004e079c034863b03c2031406e80e3007e06d4333801f01e20924070813b020e0afca2780b2820f006c07c82d901ce1272078c03f0036009c15980212329031606e80e3007e18ec0da86670036007c013816b0f0e03140c983f505ca04248ca40c5807e03740138249027603e41048117057e03c2034c0070036009c06280db00d2079c0f0848b038e00fc00d91951e1a48240848263003e19a4071801b020e0752084d17d04b5041e27386a880d3001c02880dd01c6006c01385190a360dfc21e86c30aca104405a8068818b001c00f80bf8f16036a00fc03f000e037400d802703fe18ec25f80510916085c2378107017e03143ec80db0f1212b400f9499045e044a00fc03f003607fc31d80270916085c0038051020e031405f80db0f1212b406880dd06fe079c0dd82270742007a083c01b007e07fc25f863b004e122c2378217000e01440718108818b006c01f81ff0c76001c05f80db02fe0dc413440bf803600fc0ff84bf0c76009c245846f09820efc3e894cf030e035c83540b383e621c2031c5e30036018c013403f807e0ccc301403f859e006c013833307ea02cc12a803f027a04640a0831d24f900fe01380b304aa02fc16280c5007d02fe1998027016609540b7801b00060fd416780bf293205e401f8bed02da0a3a01fc333004e02cc12a816f0036000c1fa82cf007e046205fc13d0a860462059c37103f900fe0d6803e80d3187419e40678036119a031c24b0c21014e0f4804880a317e42fe80da800f006c05f85eb000e1cb49434007803602fc10980dd0bd6041c35f8779000e1272010c2e507e9006e010881f004e006c1fa8021063601fc03482e5097203441ae8069066207cc0cd402187ea01a40298067066200840138051064a006c1fa806900a6036c25c81b501c603740198463012a018c2aa920880a3006c01383f500d20b9407185fb0a3a01fc3388fcf1e260142029c021020e1e3c0e8801b07ea014c28e8671004e01a41728331094e038c0598f130066027410a811104720d940614053820e0084013801b07ea01a425c81b50662038c06e832501660fd401987fb011e118c04a80630b9a15540d09209023500863ce801b01a2009c1fa806909720b94a86801b004e0fd4034805309720aac01085f90fb10cce0f280268663009c35e8027066220241fa805302050cc61fa802706360aac0f2810280cf1bcc03341d78de6075a00fc01f0fed0086379802083a7074c37f432b8de60dca0fcc6f303f106e60dc87f686531bcc2a443258de611b2191c6f30a810c863798544863b19cc37f417f8de605fa0dbc6f3036d0c6e26586fe8633168c37f43178d2a1bfa18ac6650fed0c4e36c87f686231bcc48c43098de60cca182c6f30fc50c0e379876c85631bcc158404786ee011a180c6f30af5)))) (q (q (ReplayFast.packedGroup 6 0x2dc01e8055058e1a3c36a82cd005e025c812913700ce191c02c833b20d20514874405986724692017c055059a1b5434782c7016e02cc279846f0caa0374033816900b240b489f8fd305aa001401740598daa0b1c13188710cd64dec1a982f680ab019c05b80b500b203fc7e8803d2342039c170804b017244f4279817304c600bc438805500ae05c495d889120de0244362878b06a6060407b40ff816e00f405a80592342039c17084f300ce054407f808903de030c364806a81ff016405b803d016a468407384f302e6019c080913c80b3019c16282c3032202d407f901b02723df4017805500b2094c80f413985860b1405a80ff203607f40c840ff858a0b0c0c880b50272029c0c3864705aa0c3419d829b06720cbc07f826b22f503fe0d780ff1fb1061e16180b5027245740c3815d2179061e16282c3032202d47d78455005a1f3441987c5294e03ac07f8187149a450c8a4834906f2541209cc2c50586064405a813920be051ca2780eb07e904e616282c3032202d409c833920fa051ca2781af07e904e632382c50586064405a8013000a00bc09c8f8502ba415a09cc0b5028e513c09c83f4832302cc05a84f3208a0744033864703220cec009907b000a051c017819c83230ce48f0403d807a104c279844f106a191405980b501a6064416282c3208a406c0fec26b203e0a6c1fa419180ce00f405a80b70c8a113c069902b057e44f42798173082620d4080c08d07ea094c2b4403d889e191405b80b3058e0b34069902d059a02dc36a82c70c8a113c0699017007a13cc0c8876903fa408c81783390afa4e6c15488051016028c06284810faa0ecc13883bd02023ff2069c067091a00dc20b924f01a5064620984f3089e049c2ca8190819f02ac03380ce83fb1e2c0f6843f087a488a04bc0970caa03720f9c6e9066e0ce485140f186d60f4a024c6550242043c409403b81e200ec02440f183fa07cc06880f104060d9414b41fda44a07ce3ce80488143034403fc0e1007d0126024825503e6012412882550eca028407880bf07ea071c2ff81fd00fe076e1fa88350796039c2bf844103b60dac9f941fd83ca3f3205fc20903fa003c21e846a80930fd40f28048803f02fc00f405180a2007a08fc86d003d001e00f8007023d048e003812283f3007c00381f88393001c0e4801e8197032c00f420f800e1d42104c0070652007a100c01f000e0c8a0fec01f000e0c820fac5f3003d07be003856c833b067400f41b7836e007a0f6c0070ded07960f2801e812f001c04b41e9800e138a0f3c01f000e0c420bac175003d075e1ef801e83ab007c003830483a70ac400f41d187fa007a0e2c01f000e0e7a0e1c01f000e0c020dac2fb003d0396072801e835b007c00382ca83430bfc00f419f907a007a0ccc5a9003d065600387e68327007c003828283230ba400f418785be007a0bfc1c3003d05e6140801e82e7064400f4171856e007a0b7c2b5003d05ae16d801e8283001c136413d87f6007a09ac00707c904c60038cd8825f001c36e412d800e0932094c01f000e0902093c01f000e08f2090c22d003d04760038225003d046e00f8007033d045e003821f003d044e6d5801e8223001ca05410f803e001c61c410ba8a2007a084c6cd003d041e37e801e81e30bac00f40ed85ce007a071c6cf003d0386350801e81bb001c942801e81b7001c66940d7800e22ea062c4f9003d030e285801e816f1c1c00f40b58e02007a059c6fb003d02b6287801e8147144c00f40a18a36007a04fc00708750276384801e8137001c2f640958ce2007a047c4ff003d022628a801e80e7001c456407181b6007a036c70f003d01ae0038cd480d3001c5df4067803e144c01f4033887e11aa00fc1bb0066001c033881f01a2007c2ba8847046e0992033c297103e03441b283c0804b103c012823100c717140854025881e0aba00fc01f004a066a029c0070135007e0dd801f04fa207c06883ab039d00fe0038846803f001c42380330aea00fc029801f006618040ec824f03f6043429e4053903e0344a4e88a1245e014a02ece5d052d00fe0198601103e0344a4e88a1245e21e400f81d9049e15d401f80a301de07ec029c2971cba099201fc0330c02207c068949d114221e400f81d9049e0094349803f00a60c5c1e5816d01ce110414a887080a701d41b18296807f18040fd82f101de16941e5403b8f2e0992019c6030ec900a6003835a804f02841fb4023826605a200fc81f0051006e18f829d05090046149828908d5001e008801b000e074c0b7801f000e18ec00d8603004e0fd40f381e1004601fc01d934f013a2414019403b8c76004400d84851f563de47f68feb01da00d433f832f015900ce0e380070c76004400d81d3055a063c3e58027041e07cc11840238036009c0038603003e079c31d81e1038e17fc00881d307ea0ab40c787cb104600cc1e5820f004608c2019c007003600440e982ad0c76131c2bf846102e20f6a011c01b03e60f2a00fc0070036180c013801f29321d94282853c803f001c00d8603004e007c01d8822803f001c31d80110036074c156818f017a180c0138179041e045c03683ca800f0044003801b004e007c24581e5042e084c35d86af004614640c388230f660c24068837f0bfe18541d085e3045216240d9843f025a045a011c01b003e) (ReplayFast.packedGroup 6 0x1d943cb80070a4a1652004c09501660024029804f106a05740bd404f8166013c029c01905ad013e0b081630231012e19680d1075609e42d08567254e082c09283511e290036002800d0096003c32a810f00a601640278655021e003c03383f5012a012414581750282178402140598672455a029c04b0caa043c006812707ee0d9414783f503ca379c0ae80648097003417180050d3a0344025803f0076028c08988dd253621bc029805907ee073c04b8091113607841fa85a10b1e1e5c03d8095000e16ec233405981a21a74002804b001a0b8c01f811311ba4a6c02980a300760b1c39c85a11c0a0164953405380a60fdc39c805e80a700fc0518085012d012e02981ba807b012c8a782fd0079014e0308053007e030c06285950a79018600683f5058e049c068816102c60f0408c828f06ae0e8404c405381a20f040068117058e00141968053021e472c8a99189207a193c0104053865a0fd408b82c70c7e00f404a8035106900f68c39039229e00860558012801b0014093869d01a2003416681e70c7e195402983f700420294004803d00d601848d3406b813a02bc044808f00d6027c0e7879701ae0fd4098807d01da02041e28068815f0fd4076902901a6467a04ec3f501da40a4246919e807b01cc01e85db207202748a78f4f238e3d4c009876b0153236424380a90b55029601f80a3012e0d941fa80950022115a048c03f01463814a8a81e0804303440938005001a0b340f3863f0caa014c1fb869d09e6024401f8097010a229c46c80210225021601f803b07ea021417280950f2e14940034097807e00ec04e88dd25360d9404287990f2e14343a3813c812313cc02982cd0d3a002404e88d311ba21e494d886f012e018404893a9039e1d9444d84050a560fd40b58860812f40a48d8913b02de0cec83640538d3a1ce402984f300be002404e88d311ba21e494d83ab012313cc03985a11c0a1d94a1893ff09e215ac933886080bf00ec2d08e050ace017c05f40538e720b340258009005e00ec2d08e050ace07840e581f10255012e1d5833900e640648a7848d22990036068800d07560b5c006804b01a2001439c832d023a01cc2d08765015a014c2b392a700b202444388279024a09d478a409182aa017e05781f104aa31b202cc005065a09e419c820b003e454a029c00f0caa043c027c33922a5012e06880050e721e5c91c85a103923814025800f00a60122006c2d70376013c006805900be11bc030c0ed07e9017e01d815100050176038825b00a9016601d8159033501561b88206801b0b5c0dd803b01b2037c0e1869d01a2104c007865500a6012406e868b07420184006404f85ae06ec01d80d901be034427980550caa09ec0298049021e05d4027819505190156279803b07ee01540618089011e01ac04f8e0501b6073c1b2879701ae07a4098807d00be01a202ac03b04c220d201ec0c30b2a06b200cc87102aa115a006c03f0a7a176c065400587ea00fc0da805d00e20174006805500320164002809105a200f412d824f21aa0a6c860403d807a0342048c0b105ae45fc12d827906fa0cfc8c94005800a04a4081401980ba00348d982d1058e024400c81ce81230344048825b007b00f41d09545017623d4056839a8123093c88e405d8f2e016404883f701a20d940dd82650bb61a743a5877311de48bc02e40918bf21a74068832d0756011c44d87970a1a1d2c0cb85a127f217840c0819280b304140e7401981e607c420c400d824e00642fc94c3001a3c7c1e6400d85a20a3c14883cd06ca00340df4019823a049c02c836b06e2073c14a800d00323c3c1938c6b037e451202cc12700b20b44147829106ca0d4c176883e80b33c8478f80b100e24514160836504f1015602a88a300b2021e01f808583321d9202cc5f90236045c09383f5036a3c7c8a091b3079a0a6c8b54055822e070c16680c711e221cc34e80d100aa00f406f80d9007e176c29c80590ee613cc06184130e9220d4030c08d0a7e224410682ef01f2030410840598bb6127a02ac03f0146038429c404f9c0a003c364403d8e9a0e8403980e1034d00d60ae8002806300ec0dd402384a6115a004c1b5000b0b3436a82c7005e001489c800f226e00247d2845309e204bc011887103a6511c12c803d227d008e00791371f4a114c2029141202e00dc7548eab20b6059401680570f9a49343e280312aa2529c0428557211e22d40ec8023006a172405894230362088c1b293f2806b1ddc04d40238eea04741da817d0f1214c489a83792265002616380050daa00bc89c815f216900161668005058e00bc81380091eee057c8064009858e0014166802f204e003c8128453054e301c02b8ffd029a4032002c2cd0daa1a3c163802f006a002402a846f1f9a016432a836d054e001406e880b101a1da424087c7010e008c10783b3009e07ca02ac009058e0164052805480b3191c16a801306723f5202ac009014e0fd436a868f058e0a9c04a88b51f0213c42a1814d288e04540d1403d802e06da004c647058e0024053833b061a0cb404a829b0a7e0dd419c832f22d60d4c8c94009805e0b1c3478097007a191c004906b02be4132004c035059a1b541638263029202f48d683390442004c402800500121ec403080c9213601044488183231a1cac099830e807b46740a49068805f)) (q (ReplayFast.packedGroup 6 0x86413282f5036e27f200cc01704fa0004002800f286e1d9412e83f500320dac14b40218f1e000200dc01b007d007e30381ba803b1f7c0dd401982fe06ea008c34d007d003675281ba801703b40dd4007815a00fa002c1bb0076007400c8005021a052c003801f038a000a002c01d007e00140ab815d07ea007c26780c3012a40e47f4907300ae00b405380fc800b00fc003800d0009001e00f8007047d001601f800502ce007c4848411004a002c0494005800a034400f801100421e74484402181be036400381cd0822224403183c8803f00fc10c83f5003a030c04a8005037603443ce878f03120fac07891c2803b0014068843d03d900661fa803f0376030c0768095234d005e002805a802b01347874013833200fa008c03f001b02b4001400b8186000a004c77b0566101a003c52b00f900163b48001800203440048005036a022a002c001000a003c00481ff01ce0b641fa80070bf20254072802f0366008a004c005001e000400480e707ea001c005800d012a00bc059818f0f2e054c2b2810b0515003600080050012028407383f5000e45548ef8f5f0ca20ce41fb800d1fe20a648ba83650bf23c72006c14702a606a2005c0d10002001c2fc800501ce01fc1fa915123b6474c7aa829b067245cc1fb83651e39002607381e50245001e002800101a2001c01f806701c2039c00781e122a2476c19c81ce800f001407380d1000200140288071000e0fd4007800902ea00a421e8565008a051c0a9808d0ac2063c2d885bd0b8a11fc131813f0b121b7c0c24009801e002404a83cf23ad0026007803502da0f6c1e5857f0799001e02883f501a20b8416c800f000e0eac07683f706ca022ca868f1d005e0062003c0730eca038405691a922a20a948e94005837603441e080090f2e0014068837106ca001c1a38307052e09942cc827c800f0004002800906ca001c2ab83710af20d04a11879707ea034401d83a10436002c121800d0022063c092815b0c2100461d082430cb609bc18a811902c201043da858a801b0b8416c807710e20444204400b8f2e0fd401d821b07a6078c23481eb01ea05840214009800e001406880010012062c1e0834106e20d943b283a107ea03b42eb855705e6002c07080ad1d9e228c453867b11b21574036876b001a13540bf848903ba007422c400d801602b407083f501da205438d81df093201d4153867507720aec075400b81ae20540f44009800e0004002865b01a201c41e0800101a20dc41d082770aae026c068807f0af203ec004824f081500260968609002d001e0038001000a196c06883ab07420fdc1a0825d0106153c70281a503564a9c2d985b5024a07ac3998235002a08cc448801f00dd001606880050016155c01d800101a20fd407680090116235c2888095016a0eac1d0876f039e075c20284f1013602c40968070801300ec1fa82cf058600ac03f83ab07420fdc041833f06ca002427d8605015600442ac90ad1e3a0032008d0a7237603a49dd400d8ab2033c84b90ab054205847c54009a08e477c8e8918b019e3a8478e816122f60a847fc4005800a001e2b3825c800b002c068400181a2049c00280010cae1b8c36a82d103aa1a2c0dd80070012002e1a283c08013039c2b38009067e0f02004c3c102f20dc41b2800b050e07041d08313054607dc09d83b9156e18e2003c03b01ce097c39c83f7068a09cc19f83f501da0f5404a83a10372023403c4001801a00240da8655001e001c00081f9234e01240ba8797036d0006004865501ba1a3c0068121001e001c0028127022e079400880010672004a000d1312032000482e814b2175004e0f283f50d9619440098021200213b42684021828e49f47bd82992039004e19d80130156067c0a3927d026d004600481e5022e195406e868f001e001c002914f230e40e4082865100410026004812701a20fd4008803700720b34038803d008e0fdc1b283a12a8a01cc056828f00a5011e1fa8011006e00e41668071008e00f61fa8007001a1b2c002812700ba05dc1fb828f0f42424a01cc03707ea0044003800d0d96001401c81b5227601c419c801700aa0fda01cc0d105f203443a6803707ea004400280070072002434e87710742551403985f1015a06d4788919f227640a403680a9002500de068803d01aa00da01ec2c7000a04740688739009500de08b82c707ea001400380390012003401b83f680731944327914c806f00dc8a690350042460a01bc039203244c405580371b5249540664039810615f440292471b5200e4810833b06ca3c748318147026d004606881bb0756003400481bb002213cc0e78797007a119c21e81b6807b13cc07680c3011e035c098809f01020f1403e80688023003400380091c0a06ec076869d00221014295803d039e1e5c0d0403d80da2374437803d02d609fa01ec58d023e123c04f40118012001c00280d1234e0b1c08b803c8013001c00680050d3a034401d806711da23cc1fa82e500da234c46e922f2536021c70287970b42143439b87350e72042407183f70c3e0d94420879919060a7a003c10507ee020c00680b3024e0dc41b283f5012a001c00781210caa04d402480dd079a06dc0dd86370d1e115c1ed87970076045c022814708c20624442861c800f0fd404a8107024e03440088009007e00ec44d879910fa) (q (ReplayFast.packedGroup 3 0x6400080050006003ca1b818d07ee06c4013801b004a1acc42d82d109a620c2013c00100320014001800f286e06c41fb85b510b60b4c1fa82c30161009600c800107ee003ca1b81b10af2063400d86b304ce216c23884d30065006e3bc8000802307ec29e80ef00210016279800502e90036005800c8033076400ac27d0032005c012823f006208ec0e3821d040a068c08681b7021605d401381c7006208ec2db853f0bfe0dc41fa8543036a00a4007814f02863f4c45a9169205a0054150801a805300c429f81db1fd9009e0ba810b036e080488a4025804e0cb40e7402389e2001200cc01700321d9401080131142) (ReplayFast.packedGroup 2 0x2e0fd4000802100161d9413280150b26007414b4001802a00c43b28001004607d41fa400180021d9400988a1245e00840db800904c9000600081fb0eca0084018810d036e0042000c00100060fd400a81bd0019000e48480150002001c00f823e800300641278365036a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33168 : (runProg 6 (evenMask 217) (s33168,get4 s33168 0) p33168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h64 h78 h84 h87 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s33168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z6896 u116 116),(R u1 Z3 1)⟩,⟨(R u45 Z631 45),Z4644,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u128 (R u92 Z1670 92) 128),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨Z2435,Z6050,Z2435,Z2435⟩⟩,⟨⟨Z161,Z3707,(R Z7174 u16 16),Z161⟩,⟨Z934,(R Z4915 u78 78),Z934,Z934⟩,⟨(R u109 Z1936 109),(R Z5499 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),(R Z6248 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3885,(R Z7371 u16 16),(R Z324 u23 23)⟩,⟨(R Z1251 u87 87),Z5020,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2056,Z5596,Z2056,Z2056⟩,⟨Z2852,(R Z6444 u122 122),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4260 u23 23) u84 84) u87 87),Z7612,(R u65 Z437 65)⟩,⟨(R u30 Z1475 30),(R Z5155 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2234 107),Z5752,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3235 u64 64),Z6736,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3522,(R Z6966 u116 116),(R u65 Z29 65)⟩,⟨(R Z749 u16 16),Z4720,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,(R Z5363 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z6094 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3758,Z7235,(R Z192 u84 84)⟩,⟨Z999,(R Z4941 u84 84),Z999,Z999⟩,⟨Z1969,(R (R Z5524 u23 23) u87 87),Z1969,Z1969⟩,⟨Z2748,(R (R Z6288 u16 16) u122 122),Z2748,Z2748⟩⟩,⟨⟨Z354,Z4056,(R (R Z7393 u16 16) u122 122),Z354⟩,⟨Z1299,(R (R Z5076 u78 78) u84 84),Z1299,Z1299⟩,⟨Z2078,Z5630,Z2078,Z2078⟩,⟨Z2882,(R Z6488 u122 122),Z2882,Z2882⟩⟩,⟨⟨Z488,(R (R Z4384 u23 23) u87 87),Z7669,Z488⟩,⟨(R u30 Z1523 30),(R (R (R Z5194 u23 23) u84 84) u87 87),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2307 45),Z5777,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3306 128),Z6779,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R Z7028 u116 116),(R u65 Z63 65)⟩,⟨Z811,(R (R Z4814 u23 23) u87 87),Z811,Z811⟩,⟨(R u107 Z1819 107),(R Z5404 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6148,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R (R Z7305 u16 16) u122 122),(R u65 Z237 65)⟩,⟨(R Z1094 u87 87),(R (R Z4966 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1989,(R (R Z5544 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2781,Z6350,Z2781,Z2781⟩⟩,⟨⟨Z382,(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7432 u122 122),Z382⟩,⟨(R u92 Z1336 92),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2096,Z5655,Z2096,Z2096⟩,⟨(R Z2972 u60 60),Z6618,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u43 Z522 43),Z4426,Z7799,(R u43 Z522 43)⟩,⟨Z1578,(R (R Z5228 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z5960,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,Z6803,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7101,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4866,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,(R Z5439 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6202,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,Z3845,(R Z7328 u16 16),Z289⟩,⟨(R Z1147 u94 94),Z4990,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2032,(R (R Z5571 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2821,(R Z6396 u122 122),Z2821,Z2821⟩⟩,⟨⟨Z398,Z4204,Z7504,Z398⟩,⟨(R u92 Z1440 92),(R Z5128 u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2202 u108 108) u122 122),Z5707,(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨(R u109 Z3147 109),(R Z6676 u116 116),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z589 u28 28),Z4558,(R Z7849 u122 122),(R Z589 u28 28)⟩,⟨(R Z1619 u87 87),Z5256,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2356 109),Z6007,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3412,(R Z6858 u116 116),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z6918 u16 16),(R u1 Z12 1)⟩,⟨(R u109 Z659 109),Z4680,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6060,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z165,Z3713,(R Z7184 u16 16),Z165⟩,⟨Z960,(R (R Z4923 u23 23) u87 87),Z960,Z960⟩,⟨Z1953,(R (R Z5510 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u113 Z2708 113),(R Z6262 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,(R Z3979 u78 78),(R (R Z7375 u16 16) u122 122),Z331⟩,⟨Z1275,Z5053,Z1275,Z1275⟩,⟨Z2060,Z5603,Z2060,Z2060⟩,⟨(R Z2861 u64 64),Z6464,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z455,(R Z4310 u84 84),Z7620,Z455⟩,⟨Z1506,(R Z5166 u78 78),Z1506,Z1506⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z5757,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨(R u128 Z3241 128),Z6758,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R Z6977 u116 116),(R u65 Z34 65)⟩,⟨Z755,(R (R (R Z4754 u23 23) u78 78) u87 87),Z755,Z755⟩,⟨Z1775,(R Z5374 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z6108 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3762,Z7275,(R u1 Z199 1)⟩,⟨Z1008,(R Z4950 u84 84),Z1008,Z1008⟩,⟨Z1975,(R (R Z5528 u23 23) u87 87),Z1975,Z1975⟩,⟨(R Z2760 u22 22),Z6302,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z360,Z4084,Z7405,Z360⟩,⟨Z1305,(R (R Z5082 u78 78) u84 84),Z1305,Z1305⟩,⟨Z2082,Z5638,Z2082,Z2082⟩,⟨(R u49 Z2898 49),(R Z6514 u116 116),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z501,(R (R Z4400 u23 23) u87 87),Z7674,Z501⟩,⟨(R u30 Z1531 30),(R Z5198 u84 84),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2311 45),Z5789,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3314 128),Z6785,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3603,(R Z7037 u16 16),(R u65 Z67 65)⟩,⟨Z821,(R (R Z4822 u23 23) u87 87),Z821,Z821⟩,⟨Z1833,(R (R (R Z5418 u22 22) u23 23) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6156,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z256,Z3816,(R Z7312 u16 16),Z256⟩,⟨Z1127,(R (R Z4973 u23 23) u87 87),Z1127,Z1127⟩,⟨Z1993,(R (R Z5549 u23 23) u87 87),Z1993,Z1993⟩,⟨Z2786,Z6370,Z2786,Z2786⟩⟩,⟨⟨Z386,(R Z4152 u78 78),Z7464,Z386⟩,⟨Z1360,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1360,Z1360⟩,⟨Z2101,Z5664,Z2101,Z2101⟩,⟨Z3105,(R Z6634 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z547 107),Z4480,Z7819,(R u107 Z547 107)⟩,⟨Z1585,(R (R Z5233 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u109 Z2328 109),Z5972,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,Z6821,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,Z7111,(R u65 Z125 65)⟩,⟨(R Z904 u22 22),Z4884,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1885 u108 108),(R Z5449 u22 22),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2613 113),(R Z6214 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z296,Z3861,(R Z7336 u16 16),Z296⟩,⟨Z1220,Z5000,Z1220,Z1220⟩,⟨Z2043,(R (R Z5576 u23 23) u87 87),Z2043,Z2043⟩,⟨(R Z2835 u87 87),Z6418,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z402,Z4214,Z7509,Z402⟩,⟨(R u124 (R u92 Z1446 92) 124),(R Z5138 u78 78),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R Z2206 u122 122),Z5716,(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z3158,(R (R Z6684 u116 116) u122 122),Z3158,Z3158⟩⟩,⟨⟨Z596,Z4570,Z596,Z596⟩,⟨(R Z1623 u87 87),Z5271,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2361 109),Z6014,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3432,(R Z6869 u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R (R Z6927 u16 16) u116 116),(R u65 Z21 65)⟩,⟨(R Z665 u78 78),Z4692,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2483 u108 108),Z6076,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z178,Z3719,Z7191,Z178⟩,⟨(R (R Z985 u84 84) u87 87),Z4927,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1961,(R (R Z5514 u23 23) u87 87),Z1961,Z1961⟩,⟨(R u113 Z2718 113),(R Z6270 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,Z4010,(R (R Z7383 u16 16) u116 116),Z344⟩,⟨Z1281,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1281,Z1281⟩,⟨Z2064,Z5609,Z2064,Z2064⟩,⟨(R u128 Z2868 128),(R Z6473 u116 116),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z471,(R (R Z4370 u23 23) u87 87),Z7640,Z471⟩,⟨(R Z1513 u94 94),(R Z5173 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2247 43),Z5766,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3292 128),(R Z6765 u16 16),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,(R Z6987 u116 116),(R u1 Z39 1)⟩,⟨Z772,(R Z4791 u84 84),Z772,Z772⟩,⟨Z1780,(R Z5380 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z6116,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3767,(R Z7293 u16 16),(R u1 Z211 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4954 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1981,(R (R Z5535 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2772,Z6318,Z2772,Z2772⟩⟩,⟨⟨Z369,Z4116,(R Z7418 u116 116),Z369⟩,⟨(R u30 Z1313 30),(R (R Z5087 u78 78) u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2087,Z5643,Z2087,Z2087⟩,⟨(R u113 Z2937 113),(R Z6526 u122 122),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4405 u23 23) u87 87),(R Z7679 u116 116),(R Z508 u78 78)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R (R (R Z5208 u22 22) u23 23) u87 87),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u109 Z2315 109),Z5819,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3322,Z6790,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3609,(R Z7061 u16 16),(R u65 Z71 65)⟩,⟨(R Z827 u78 78),Z4834,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1850,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R Z6172 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3825,(R Z7316 u16 16),(R Z270 u22 22)⟩,⟨Z1134,(R (R Z4978 u23 23) u87 87),Z1134,Z1134⟩,⟨Z2006,(R (R Z5559 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2795,Z6380,Z2795,Z2795⟩⟩,⟨⟨Z390,(R Z4168 u78 78),Z7475,Z390⟩,⟨(R u92 Z1387 92),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5678,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3119 45),(R Z6654 u116 116),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 Z556 107),Z4512,(R Z7828 u122 122),(R u107 Z556 107)⟩,⟨(R Z1594 u23 23),Z5239,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2332 45),Z5980,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3378,Z6825,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,Z7152,(R u65 Z130 65)⟩,⟨(R Z908 u22 22),(R Z4904 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1890,(R Z5458 u22 22),Z1890,Z1890⟩,⟨Z2647,(R Z6226 u122 122),Z2647,Z2647⟩⟩,⟨⟨Z304,Z3874,(R Z7340 u16 16),Z304⟩,⟨(R (R Z1224 u22 22) u23 23),Z5006,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2048,(R (R Z5582 u23 23) u87 87),Z2048,Z2048⟩,⟨(R Z2839 u87 87),Z6426,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z406,Z4232,(R Z7552 u116 116),Z406⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5144 u78 78),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u43 Z2216 43),Z5730,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u30 Z3177 30),(R Z6702 u122 122),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u92 Z605 92),Z4584,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1656 92),Z5299,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6022 u122 122),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3439,(R Z6874 u116 116),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z6941 u116 116),(R u65 Z25 65)⟩,⟨Z724,Z4713,Z724,Z724⟩,⟨Z1755,(R Z5348 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R Z6084 u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3737,Z7223,(R Z188 u84 84)⟩,⟨Z992,Z4936,Z992,Z992⟩,⟨Z1965,(R (R Z5519 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R Z6278 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4043,(R (R Z7388 u16 16) u116 116),(R Z350 u87 87)⟩,⟨Z1290,(R Z5067 u78 78),Z1290,Z1290⟩,⟨Z2068,Z5615,Z2068,Z2068⟩,⟨(R u128 Z2875 128),Z6480,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z478,(R (R Z4380 u23 23) u87 87),Z7663,Z478⟩,⟨(R Z1517 u94 94),(R Z5182 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2300 45),Z5772,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z6773 u16 16),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R Z7022 u116 116),(R u1 Z43 1)⟩,⟨Z776,(R Z4797 u84 84),Z776,Z776⟩,⟨(R u43 Z1789 43),(R Z5385 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z6138,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R Z7301 u16 16),(R u65 Z226 65)⟩,⟨Z1078,(R Z4960 u22 22),Z1078,Z1078⟩,⟨Z1985,(R (R Z5540 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2776,(R Z6330 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4128 u78 78) u84 84),Z7428,(R Z378 u16 16)⟩,⟨(R u30 Z1325 30),(R (R Z5096 u22 22) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2092,Z5649,Z2092,Z2092⟩,⟨Z2965,Z6608,Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R Z4415 u23 23) u87 87),Z7709,Z512⟩,⟨Z1572,(R (R Z5223 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z5856,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,Z6798,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z7066 u16 16) u122 122),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4849,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R (R (R Z5430 u22 22) u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6182,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3829,(R Z7321 u16 16),Z276⟩,⟨(R Z1143 u94 94),Z4983,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2020,(R (R Z5565 u23 23) u87 87),Z2020,Z2020⟩,⟨(R Z2811 u23 23),Z6388,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z394,(R Z4183 u78 78),(R (R Z7481 u116 116) u122 122),Z394⟩,⟨(R u92 Z1394 92),(R Z5119 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2175,Z5692,Z2175,Z2175⟩,⟨(R u109 Z3139 109),Z6662,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z565,Z4540,Z7837,Z565⟩,⟨Z1610,Z5245,Z1610,Z1610⟩,⟨(R u45 Z2336 45),Z6000,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3394,Z6835,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R Z7163 u116 116),Z152⟩,⟨(R Z930 u84 84),(R Z4909 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1918 109),(R Z5494 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2653 u60 60),(R Z6240 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z318,Z3881,(R (R Z7348 u16 16) u116 116),Z318⟩,⟨Z1242,Z5011,Z1242,Z1242⟩,⟨Z2052,Z5590,Z2052,Z2052⟩,⟨Z2844,Z6434,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z420 1),Z4246,(R (R Z7559 u116 116) u122 122),(R u1 Z420 1)⟩,⟨(R u30 Z1467 30),(R Z5150 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2223 43),Z5742,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3209 u94 94) u122 122),Z6725,(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R u45 Z622 45),Z4600,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 Z1660 128),(R (R Z5321 u22 22) u84 84),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3460,(R Z6879 u122 122),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,Z6898,(R u1 Z4 1)⟩,⟨(R u45 Z633 45),Z4648,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u128 Z1671 128),(R (R (R Z5331 u23 23) u84 84) u87 87),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R Z2456 u64 64),Z6054,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z162,Z3708,(R Z7176 u16 16),Z162⟩,⟨(R Z957 u23 23),(R Z4916 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1939,(R Z5502 u22 22),Z1939,Z1939⟩,⟨(R u49 Z2692 49),(R Z6250 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3886,(R (R Z7372 u16 16) u116 116),(R Z325 u23 23)⟩,⟨(R (R Z1252 u84 84) u87 87),Z5042,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2057,Z5597,Z2057,Z2057⟩,⟨Z2853,Z6450,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),(R Z4276 u84 84),(R Z7613 u116 116),(R u65 Z440 65)⟩,⟨Z1477,(R Z5156 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z5753,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3236 u64 64),Z6742,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,Z6974,(R u65 Z30 65)⟩,⟨Z751,Z4732,Z751,Z751⟩,⟨Z1771,(R Z5367 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R Z6096 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3759,(R Z7236 u122 122),(R Z193 u84 84)⟩,⟨Z1001,(R Z4944 u84 84),Z1001,Z1001⟩,⟨Z1970,(R (R Z5525 u23 23) u87 87),Z1970,Z1970⟩,⟨(R Z2756 u22 22),Z6294,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z356,(R (R Z4068 u23 23) u87 87),Z7398,Z356⟩,⟨Z1301,(R (R Z5077 u78 78) u84 84),Z1301,Z1301⟩,⟨Z2079,Z5631,Z2079,Z2079⟩,⟨(R u128 Z2886 128),Z6502,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z489,(R (R Z4388 u23 23) u87 87),Z7670,Z489⟩,⟨(R u30 Z1525 30),(R Z5195 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2308 45),Z5778,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6780,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R (R Z7029 u116 116) u122 122),(R u65 Z64 65)⟩,⟨Z812,(R (R Z4815 u23 23) u87 87),Z812,Z812⟩,⟨(R u107 Z1827 107),(R Z5406 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R Z6150 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3811,(R Z7307 u16 16),(R u65 Z239 65)⟩,⟨Z1122,(R (R Z4967 u23 23) u87 87),Z1122,Z1122⟩,⟨Z1990,(R (R Z5545 u23 23) u87 87),Z1990,Z1990⟩,⟨Z2782,Z6352,Z2782,Z2782⟩⟩,⟨⟨Z383,(R Z4142 u78 78),Z7440,Z383⟩,⟨Z1341,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨Z2097,Z5658,Z2097,Z2097⟩,⟨(R u43 Z3011 43),Z6620,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4454,(R Z7803 u116 116),(R u43 Z531 43)⟩,⟨Z1579,(R (R Z5229 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u109 Z2325 109),Z5962,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R Z7102 u116 116),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4876,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1870,(R Z5441 u22 22),Z1870,Z1870⟩,⟨(R u49 Z2587 49),Z6204,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3847,(R Z7329 u16 16),Z292⟩,⟨Z1201,Z4991,Z1201,Z1201⟩,⟨Z2035,(R (R Z5572 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2827,Z6402,Z2827,Z2827⟩⟩,⟨⟨Z399,Z4206,Z7506,Z399⟩,⟨(R u92 Z1442 92),(R Z5130 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R Z2203 u108 108),Z5711,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u109 Z3150 109),(R Z6678 u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4560,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1620 u87 87),Z5257,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2357 109),Z6008,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3415,Z6859,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R Z6919 u16 16),(R u1 Z18 1)⟩,⟨(R u109 Z660 109),Z4685,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6070,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z3715,(R Z7185 u16 16),Z172⟩,⟨(R Z962 u23 23),Z4924,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1955,(R (R Z5511 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R Z6264 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z333,(R Z3980 u78 78),(R Z7377 u16 16),Z333⟩,⟨Z1276,Z5056,Z1276,Z1276⟩,⟨Z2061,Z5604,Z2061,Z2061⟩,⟨(R Z2864 u64 64),Z6466,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z459,(R Z4312 u84 84),(R Z7628 u122 122),Z459⟩,⟨Z1507,(R Z5167 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z5759,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3246 128),Z6760,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z6978,Z35⟩,⟨Z758,(R Z4757 u78 78),Z758,Z758⟩,⟨Z1777,(R Z5376 u84 84),Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z6110,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,Z7279,(R u1 Z200 1)⟩,⟨Z1042,(R Z4951 u84 84),Z1042,Z1042⟩,⟨Z1976,(R (R Z5530 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2764,Z6304,Z2764,Z2764⟩⟩,⟨⟨Z363,Z4088,(R Z7406 u116 116),Z363⟩,⟨Z1306,(R (R Z5083 u78 78) u84 84),Z1306,Z1306⟩,⟨Z2084,Z5639,Z2084,Z2084⟩,⟨(R u49 Z2902 49),Z6518,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z505,(R (R Z4401 u23 23) u87 87),Z7675,Z505⟩,⟨(R u30 Z1532 30),(R Z5202 u84 84),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2312 45),Z5791,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,Z6787,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3604,(R Z7055 u16 16),(R u65 Z68 65)⟩,⟨(R Z824 u78 78),(R (R Z4824 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1837,(R (R (R Z5419 u22 22) u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6160,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3817,(R Z7313 u16 16),Z262⟩,⟨Z1128,(R (R Z4974 u23 23) u87 87),Z1128,Z1128⟩,⟨Z1994,(R (R Z5550 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2787,Z6372,Z2787,Z2787⟩⟩,⟨⟨Z387,(R Z4156 u78 78),Z7465,Z387⟩,⟨Z1371,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5666,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3108 45),Z6638,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z548 107),Z4484,Z7820,(R u107 Z548 107)⟩,⟨Z1588,(R (R Z5234 u23 23) u87 87),Z1588,Z1588⟩,⟨Z2329,Z5974,Z2329,Z2329⟩,⟨Z3373,Z6822,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7112,(R u65 Z126 65)⟩,⟨(R Z905 u22 22),Z4885,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1887 u108 108) u116 116),(R Z5450 u22 22),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R u113 Z2614 113),(R Z6216 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z7337 u16 16),(R Z298 u78 78)⟩,⟨Z1221,Z5001,Z1221,Z1221⟩,⟨Z2044,(R (R Z5577 u23 23) u87 87),Z2044,Z2044⟩,⟨(R Z2836 u87 87),Z6420,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z403,Z4216,(R Z7510 u122 122),Z403⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5140 u78 78),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u43 Z2212 43),Z5720,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u30 Z3165 30),Z6690,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨(R u92 Z599 92),Z4572,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1625,Z5272,Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z6016,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3433,Z6870,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z6928 u16 16),(R u65 Z22 65)⟩,⟨(R u30 Z679 30),Z4704,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1731,(R Z5343 u84 84),Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z6078,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z3722,(R Z7197 u116 116),Z180⟩,⟨(R Z986 u84 84),Z4929,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1962,(R (R Z5515 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z6272 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4012,(R Z7384 u16 16),(R Z347 u87 87)⟩,⟨Z1283,(R Z5061 u78 78),Z1283,Z1283⟩,⟨Z2065,Z5611,Z2065,Z2065⟩,⟨Z2869,(R Z6474 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z472,(R (R Z4372 u23 23) u87 87),(R Z7641 u122 122),Z472⟩,⟨(R Z1514 u94 94),(R Z5177 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),Z5767,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3294 128),(R Z6766 u16 16),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R Z7011 u116 116),(R u1 Z40 1)⟩,⟨Z773,(R Z4792 u84 84),Z773,Z773⟩,⟨Z1781,(R Z5381 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z6118,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R Z7294 u16 16),(R u1 Z213 1)⟩,⟨(R Z1067 u22 22),(R Z4955 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1982,(R (R Z5536 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2773,Z6320,Z2773,Z2773⟩⟩,⟨⟨Z372,Z4120,Z7423,Z372⟩,⟨(R u30 Z1314 30),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2088,Z5645,Z2088,Z2088⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z6528 u122 122),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z509,(R (R Z4407 u23 23) u87 87),(R (R Z7680 u116 116) u122 122),Z509⟩,⟨(R u30 (R Z1541 u22 22) 30),(R Z5209 u22 22),(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u109 Z2316 109),Z5828,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3324,(R Z6791 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z87,Z3613,(R Z7062 u16 16),Z87⟩,⟨Z828,Z4837,Z828,Z828⟩,⟨Z1853,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6174,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3826,(R Z7317 u16 16),(R Z271 u22 22)⟩,⟨Z1137,Z4979,Z1137,Z1137⟩,⟨Z2008,(R (R Z5560 u23 23) u87 87),Z2008,Z2008⟩,⟨Z2804,(R Z6382 u116 116),Z2804,Z2804⟩⟩,⟨⟨Z391,(R Z4170 u78 78),Z7476,Z391⟩,⟨(R u92 Z1388 92),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5679,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3121 45),(R Z6655 u116 116),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z557 107),Z4514,(R Z7833 u116 116),(R u107 Z557 107)⟩,⟨Z1599,Z5241,Z1599,Z1599⟩,⟨(R u45 Z2333 45),Z5982,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3380,Z6826,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R Z7158 u116 116),Z139⟩,⟨Z926,(R (R Z4905 u78 78) u84 84),Z926,Z926⟩,⟨(R u45 Z1892 45),(R Z5460 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2650 u60 60),(R Z6234 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z307,Z3875,(R (R Z7341 u16 16) u122 122),Z307⟩,⟨(R (R Z1225 u22 22) u23 23),Z5007,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2049,(R (R Z5583 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2840,Z6428,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),Z4236,Z7553,(R u1 Z408 1)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5146 u78 78),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u43 Z2217 43),Z5736,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3179 u64 64),Z6713,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u92 Z608 92),Z4588,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1657 92),Z5302,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6032,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3451,(R Z6875 u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,Z6942,(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4715,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,(R Z5351 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z6086,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z189,Z3738,Z7232,Z189⟩,⟨Z993,(R (R (R Z4938 u23 23) u84 84) u87 87),Z993,Z993⟩,⟨Z1966,(R (R Z5520 u23 23) u87 87),Z1966,Z1966⟩,⟨Z2731,(R Z6280 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z351 u87 87),Z4048,(R (R Z7389 u16 16) u116 116),(R Z351 u87 87)⟩,⟨Z1292,(R Z5068 u78 78),Z1292,Z1292⟩,⟨Z2069,Z5621,Z2069,Z2069⟩,⟨Z2876,Z6482,Z2876,Z2876⟩⟩,⟨⟨Z480,(R (R Z4381 u23 23) u87 87),Z7664,Z480⟩,⟨Z1518,(R Z5185 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2301 45),Z5773,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R Z6774 u16 16) u116 116),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7023,(R u1 Z44 1)⟩,⟨Z808,(R (R (R Z4799 u22 22) u23 23) u87 87),Z808,Z808⟩,⟨Z1807,(R Z5388 u84 84),Z1807,Z1807⟩,⟨(R u113 Z2519 113),Z6140,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R (R Z7302 u16 16) u116 116),(R u65 Z227 65)⟩,⟨(R Z1089 u87 87),(R Z4961 u22 22),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1986,(R (R Z5541 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2778,(R Z6332 u116 116),Z2778,Z2778⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4132 u22 22) u78 78),(R Z7429 u116 116),(R Z379 u16 16)⟩,⟨(R u30 Z1326 30),(R (R Z5098 u22 22) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2093,Z5652,Z2093,Z2093⟩,⟨(R Z2968 u60 60),(R Z6610 u116 116),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4416 u23 23) u87 87),Z7714,(R u43 Z516 43)⟩,⟨Z1573,(R (R Z5224 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u109 Z2321 109),Z5862,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,Z6800,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,Z7070,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4854,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z5431 u22 22),Z1862,Z1862⟩,⟨(R (R Z2574 u116 116) u122 122),Z6186,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z277,Z3830,(R Z7324 u16 16),Z277⟩,⟨Z1144,Z4984,Z1144,Z1144⟩,⟨Z2021,(R (R Z5566 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2815,Z6390,Z2815,Z2815⟩⟩,⟨⟨Z395,(R Z4184 u78 78),Z7483,Z395⟩,⟨Z1397,(R Z5121 u78 78),Z1397,Z1397⟩,⟨Z2177,Z5693,Z2177,Z2177⟩,⟨(R u109 Z3141 109),Z6664,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4548,(R Z7838 u122 122),(R (R Z586 u16 16) u28 28)⟩,⟨Z1611,Z5247,Z1611,Z1611⟩,⟨(R u45 Z2337 45),Z6002,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3397,(R Z6837 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3682,Z7167,Z158⟩,⟨(R Z931 u84 84),(R Z4911 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1924 109),(R Z5495 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2654 u60 60),(R Z6242 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z321 u23 23),Z3882,(R Z7349 u16 16),(R Z321 u23 23)⟩,⟨Z1243,Z5013,Z1243,Z1243⟩,⟨Z2053,Z5591,Z2053,Z2053⟩,⟨Z2846,Z6438,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z423 1),Z4247,(R Z7562 u122 122),(R u1 Z423 1)⟩,⟨(R u30 Z1468 30),(R Z5151 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2224 43),Z5743,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z6726 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z625 45),Z4616,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u128 Z1661 128),(R (R (R Z5327 u23 23) u84 84) u87 87),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6044,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3462,(R Z6885 u16 16),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z6912 u116 116),(R u1 Z8 1)⟩,⟨(R u45 Z634 45),Z4670,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,(R (R (R Z5332 u23 23) u84 84) u87 87),Z1678,Z1678⟩,⟨(R Z2457 u16 16),Z6056,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z163,Z3710,(R Z7182 u16 16),Z163⟩,⟨(R Z958 u23 23),(R Z4920 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1943,(R Z5504 u22 22),Z1943,Z1943⟩,⟨(R u49 Z2693 49),(R Z6252 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z328,(R (R Z3918 u23 23) u87 87),(R Z7373 u16 16),Z328⟩,⟨(R Z1253 u84 84),Z5047,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2058,Z5598,Z2058,Z2058⟩,⟨Z2856,Z6452,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z446 65),(R Z4292 u84 84),Z7614,(R u65 Z446 65)⟩,⟨Z1503,(R Z5163 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z5754,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3237,Z6744,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,Z6975,(R u65 Z31 65)⟩,⟨Z752,Z4740,Z752,Z752⟩,⟨Z1772,(R Z5371 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6102,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3760,(R Z7246 u122 122),Z194⟩,⟨Z1002,(R Z4946 u84 84),Z1002,Z1002⟩,⟨Z1972,(R (R Z5526 u23 23) u87 87),Z1972,Z1972⟩,⟨(R Z2757 u22 22),Z6296,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z357,Z4076,Z7399,Z357⟩,⟨Z1302,(R (R Z5078 u78 78) u84 84),Z1302,Z1302⟩,⟨Z2080,Z5634,Z2080,Z2080⟩,⟨(R Z2889 u116 116),Z6506,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z495,(R (R Z4392 u23 23) u87 87),(R Z7671 u122 122),Z495⟩,⟨(R u30 Z1526 30),(R Z5196 u84 84),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2309 45),Z5781,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z6781,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,Z7031,(R u65 Z65 65)⟩,⟨Z813,(R (R Z4816 u23 23) u87 87),Z813,Z813⟩,⟨(R u107 Z1828 107),(R Z5411 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z6152 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3813,(R Z7308 u16 16),Z244⟩,⟨Z1124,(R (R Z4968 u23 23) u87 87),Z1124,Z1124⟩,⟨Z1991,(R (R Z5546 u23 23) u87 87),Z1991,Z1991⟩,⟨Z2783,Z6356,Z2783,Z2783⟩⟩,⟨⟨Z384,(R Z4144 u78 78),(R Z7442 u122 122),Z384⟩,⟨(R u92 Z1347 92),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2099,Z5661,Z2099,Z2099⟩,⟨(R u43 Z3016 43),(R Z6624 u122 122),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4474,Z7805,(R u107 Z542 107)⟩,⟨Z1582,(R (R Z5230 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R Z5968 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,Z7104,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4878,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R Z5442 u22 22),Z1876,Z1876⟩,⟨(R u49 Z2588 49),Z6206,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3848,(R Z7332 u16 16),(R Z294 u78 78)⟩,⟨Z1218,Z4992,Z1218,Z1218⟩,⟨Z2038,(R (R Z5573 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2830,Z6404,Z2830,Z2830⟩⟩,⟨⟨Z400,Z4208,(R Z7507 u116 116),Z400⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5132 u78 78),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R (R Z2204 u108 108) u122 122),Z5712,(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨(R u109 Z3151 109),(R Z6680 u116 116),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4562,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1621,Z5258,Z1621,Z1621⟩,⟨(R u109 Z2358 109),(R Z6010 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3417,Z6863,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z6920 u16 16),(R u65 Z19 65)⟩,⟨(R u109 Z663 109),Z4687,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5336 u23 23) u84 84) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2475 128),Z6072,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z174,Z3716,(R (R Z7186 u16 16) u122 122),Z174⟩,⟨(R (R Z983 u84 84) u87 87),Z4925,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1956,(R (R Z5512 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R Z6266 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,Z3984,(R (R Z7378 u16 16) u116 116),Z335⟩,⟨Z1278,(R (R Z5057 u78 78) u84 84),Z1278,Z1278⟩,⟨Z2062,Z5606,Z2062,Z2062⟩,⟨(R Z2865 u64 64),Z6470,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z460,(R Z4321 u22 22),Z7637,Z460⟩,⟨Z1509,(R Z5170 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2244 43),Z5761,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3263 u123 123),Z6761,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z6979,(R u1 Z36 1)⟩,⟨Z762,(R Z4766 u78 78),Z762,Z762⟩,⟨Z1778,(R Z5377 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z6112,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R Z7283 u116 116),(R u1 Z201 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z4952 u22 22) u23 23) u87 87),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1979,(R (R Z5531 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2769,Z6306,Z2769,Z2769⟩⟩,⟨⟨Z365,Z4092,Z7407,Z365⟩,⟨Z1307,(R (R Z5084 u78 78) u84 84),Z1307,Z1307⟩,⟨Z2085,Z5641,Z2085,Z2085⟩,⟨(R u49 Z2908 49),Z6522,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4403 u23 23) u87 87),(R Z7676 u122 122),(R Z506 u78 78)⟩,⟨(R u30 Z1535 30),(R Z5206 u84 84),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u109 Z2313 109),Z5797,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R Z6788 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3606,(R Z7056 u16 16),(R u65 Z69 65)⟩,⟨(R Z825 u78 78),(R (R Z4825 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1841,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2529 49),(R Z6162 u122 122),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3818,(R Z7314 u16 16),(R Z268 u22 22)⟩,⟨Z1131,(R (R Z4975 u23 23) u87 87),Z1131,Z1131⟩,⟨Z1995,(R (R Z5553 u23 23) u87 87),Z1995,Z1995⟩,⟨Z2789,Z6374,Z2789,Z2789⟩⟩,⟨⟨Z388,(R Z4158 u78 78),(R Z7469 u116 116),Z388⟩,⟨(R Z1383 u28 28),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5670,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u45 Z3115 45),(R Z6646 u122 122),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z551 107),Z4492,(R Z7824 u116 116),(R u107 Z551 107)⟩,⟨Z1591,Z5235,Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z5976,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,Z6823,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z7113 u116 116),(R u65 Z127 65)⟩,⟨(R Z906 u22 22),Z4894,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1888 u108 108) u116 116),(R Z5452 u22 22),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R u113 Z2617 113),Z6218,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3868,(R (R Z7338 u16 16) u116 116),(R Z299 u78 78)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5002,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2046,(R (R Z5579 u23 23) u87 87),Z2046,Z2046⟩,⟨(R Z2837 u87 87),Z6422,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z404,Z4220,(R Z7541 u116 116),Z404⟩,⟨(R u92 Z1451 92),(R Z5142 u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2213 43),Z5723,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u30 Z3167 30),Z6692,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z602,Z4574,Z602,Z602⟩,⟨(R u30 Z1627 30),Z5276,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2381 u78 78),Z6018,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3434,Z6871,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,Z6932,(R u65 Z23 65)⟩,⟨(R u30 Z688 30),Z4706,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1742,(R Z5346 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z6080,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z182,Z3733,(R Z7200 u122 122),Z182⟩,⟨(R Z988 u87 87),Z4933,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1963,(R (R Z5516 u23 23) u87 87),Z1963,Z1963⟩,⟨(R u113 Z2720 113),(R (R Z6274 u16 16) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z348,Z4032,(R Z7385 u16 16),Z348⟩,⟨Z1286,(R Z5063 u78 78),Z1286,Z1286⟩,⟨Z2066,Z5612,Z2066,Z2066⟩,⟨Z2870,(R Z6476 u116 116),Z2870,Z2870⟩⟩,⟨⟨Z474,(R (R Z4376 u23 23) u87 87),Z7661,Z474⟩,⟨(R Z1515 u94 94),(R Z5179 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2251 43),Z5769,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z6767 u16 16),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R Z7017 u116 116),(R u1 Z41 1)⟩,⟨Z774,(R Z4794 u84 84),Z774,Z774⟩,⟨Z1782,(R Z5382 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z6124,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z7295 u16 16),(R u65 Z221 65)⟩,⟨Z1076,(R Z4957 u22 22),Z1076,Z1076⟩,⟨Z1983,(R (R Z5537 u23 23) u87 87),Z1983,Z1983⟩,⟨Z2774,Z6326,Z2774,Z2774⟩⟩,⟨⟨(R Z375 u16 16),(R Z4122 u78 78),Z7426,(R Z375 u16 16)⟩,⟨Z1317,(R (R Z5090 u22 22) u78 78),Z1317,Z1317⟩,⟨Z2090,Z5646,Z2090,Z2090⟩,⟨Z2952,Z6604,Z2952,Z2952⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4408 u23 23) u87 87),Z7682,(R Z510 u78 78)⟩,⟨(R u30 (R Z1544 u22 22) 30),(R Z5210 u22 22),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u109 Z2317 109),Z5843,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,Z6793,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R (R Z7063 u16 16) u116 116),Z88⟩,⟨(R Z829 u78 78),Z4838,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1856,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6178,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3827,(R (R Z7318 u16 16) u122 122),(R Z272 u22 22)⟩,⟨Z1140,Z4980,Z1140,Z1140⟩,⟨Z2017,(R (R Z5561 u23 23) u87 87),Z2017,Z2017⟩,⟨(R Z2809 u23 23),(R Z6384 u116 116),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z392,(R Z4172 u78 78),(R Z7479 u116 116),Z392⟩,⟨(R u92 Z1389 92),(R Z5116 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5685,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3134 109),Z6658,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4516,(R Z7834 u116 116),(R u107 Z558 107)⟩,⟨Z1601,Z5242,Z1601,Z1601⟩,⟨(R u45 Z2334 45),Z5984,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3382,(R Z6827 u122 122),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3674,Z7159,Z141⟩,⟨Z927,(R (R (R Z4907 u23 23) u78 78) u87 87),Z927,Z927⟩,⟨(R u45 Z1898 45),(R Z5475 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2651,(R Z6236 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z309,Z3878,(R Z7345 u16 16),Z309⟩,⟨(R Z1227 u22 22),Z5008,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2050,(R (R Z5586 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2841,(R Z6430 u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z411 1),Z4240,(R Z7557 u116 116),(R u1 Z411 1)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R Z5147 u78 78),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u43 Z2221 43),Z5738,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z3186 128),(R Z6715 u16 16),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z613 u108 108),Z4592,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5312,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6034,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3452,(R (R Z6876 u116 116) u122 122),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R Z6954 u116 116),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4716,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,(R Z5361 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2503 49),Z6090,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3741,(R Z7233 u116 116),(R Z190 u84 84)⟩,⟨Z995,(R Z4939 u84 84),Z995,Z995⟩,⟨Z1967,(R (R Z5521 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2734,(R Z6284 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u87 87),(R Z4050 u78 78),(R (R (R Z7390 u16 16) u116 116) u122 122),(R Z352 u87 87)⟩,⟨Z1293,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1293,Z1293⟩,⟨Z2076,Z5623,Z2076,Z2076⟩,⟨(R u128 Z2880 128),Z6484,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z484,(R (R Z4382 u23 23) u87 87),Z7667,Z484⟩,⟨(R u30 Z1520 30),(R Z5186 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2303 45),Z5774,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z6775 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7024,(R u1 Z45 1)⟩,⟨Z809,(R Z4801 u22 22),Z809,Z809⟩,⟨(R u107 Z1815 107),(R Z5392 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z6142,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7303 u16 16),(R u65 Z232 65)⟩,⟨(R Z1090 u87 87),(R Z4962 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1987,(R (R Z5542 u23 23) u87 87),Z1987,Z1987⟩,⟨Z2779,Z6334,Z2779,Z2779⟩⟩,⟨⟨Z380,(R (R (R Z4134 u23 23) u78 78) u87 87),Z7430,Z380⟩,⟨Z1327,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1327,Z1327⟩,⟨Z2094,Z5653,Z2094,Z2094⟩,⟨(R Z2970 u60 60),(R Z6612 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4418 u23 23) u87 87),Z7797,(R u43 Z519 43)⟩,⟨Z1575,(R (R Z5225 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z5871,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R Z6801 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R Z7077 u116 116),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4859,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z5432 u22 22),Z1863,Z1863⟩,⟨Z2575,Z6188,Z2575,Z2575⟩⟩,⟨⟨Z283,Z3831,(R Z7326 u16 16),Z283⟩,⟨(R Z1145 u94 94),Z4987,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2028,(R (R Z5567 u23 23) u87 87),Z2028,Z2028⟩,⟨Z2818,Z6392,Z2818,Z2818⟩⟩,⟨⟨Z396,(R Z4188 u78 78),(R Z7484 u122 122),Z396⟩,⟨Z1398,(R Z5125 u78 78),Z1398,Z1398⟩,⟨Z2178,Z5700,Z2178,Z2178⟩,⟨(R u109 Z3143 109),(R Z6666 u122 122),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4554,(R Z7843 u116 116),(R Z587 u16 16)⟩,⟨Z1614,Z5248,Z1614,Z1614⟩,⟨(R u45 Z2338 45),Z6005,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3399,Z6856,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3684,(R Z7168 u122 122),Z159⟩,⟨(R Z932 u84 84),(R Z4913 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1925 109),(R Z5497 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z6244 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z322,Z3883,(R Z7350 u16 16),Z322⟩,⟨(R (R Z1248 u84 84) u87 87),Z5015,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2054,Z5592,Z2054,Z2054⟩,⟨Z2847,Z6440,Z2847,Z2847⟩⟩,⟨⟨Z429,Z4248,Z7572,Z429⟩,⟨(R u30 Z1471 30),(R Z5152 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2225 43),Z5745,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3232 u64 64),Z6727,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4624,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u92 Z1668 92),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6046,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3463,Z6889,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z6913,(R u1 Z9 1)⟩,⟨(R u109 Z657 109),Z4676,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6058,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z164,Z3712,(R (R Z7183 u16 16) u116 116),Z164⟩,⟨(R Z959 u23 23),(R Z4921 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1950,(R (R Z5509 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R Z6261 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z330,Z3926,(R Z7374 u16 16),Z330⟩,⟨Z1254,Z5052,Z1254,Z1254⟩,⟨Z2059,Z5600,Z2059,Z2059⟩,⟨Z2859,Z6462,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),(R Z4300 u84 84),(R Z7618 u116 116),(R u65 Z449 65)⟩,⟨Z1505,(R Z5165 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2239 107),Z5755,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3239 128),(R Z6748 u16 16),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z6976,(R u65 Z32 65)⟩,⟨Z753,Z4749,Z753,Z753⟩,⟨Z1774,(R Z5372 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R Z6106 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,Z7274,(R u1 Z195 1)⟩,⟨Z1005,(R Z4947 u84 84),Z1005,Z1005⟩,⟨Z1973,(R (R Z5527 u23 23) u87 87),Z1973,Z1973⟩,⟨(R Z2759 u22 22),Z6298,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z359,Z4082,Z7403,Z359⟩,⟨Z1304,(R (R Z5080 u78 78) u84 84),Z1304,Z1304⟩,⟨Z2081,Z5636,Z2081,Z2081⟩,⟨Z2893,Z6510,Z2893,Z2893⟩⟩,⟨⟨Z500,(R (R Z4396 u23 23) u87 87),(R Z7673 u116 116),Z500⟩,⟨(R u30 Z1529 30),(R Z5197 u84 84),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u45 Z2310 45),Z5784,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6782,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,(R Z7032 u122 122),(R u65 Z66 65)⟩,⟨Z820,(R (R Z4820 u23 23) u87 87),Z820,Z820⟩,⟨(R u107 Z1830 107),(R Z5413 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z6154,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3814,(R Z7309 u16 16),Z247⟩,⟨Z1125,(R (R Z4969 u23 23) u87 87),Z1125,Z1125⟩,⟨Z1992,(R (R Z5547 u23 23) u87 87),Z1992,Z1992⟩,⟨Z2784,Z6358,Z2784,Z2784⟩⟩,⟨⟨Z385,(R Z4148 u78 78),(R Z7463 u116 116),Z385⟩,⟨(R (R Z1358 u94 94) u122 122),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R Z1358 u94 94) u122 122),(R (R Z1358 u94 94) u122 122)⟩,⟨Z2100,Z5662,Z2100,Z2100⟩,⟨(R u43 Z3018 43),Z6630,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4476,(R Z7818 u116 116),(R u107 Z545 107)⟩,⟨Z1584,(R (R Z5231 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z5970,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3357,(R Z6813 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,Z7110,(R u65 Z118 65)⟩,⟨Z883,Z4879,Z883,Z883⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z5443 u22 22),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R u49 Z2591 49),Z6210,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3854,(R Z7335 u16 16),(R Z295 u78 78)⟩,⟨Z1219,Z4997,Z1219,Z1219⟩,⟨Z2041,(R (R Z5575 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2834,Z6406,Z2834,Z2834⟩⟩,⟨⟨Z401,Z4212,Z7508,Z401⟩,⟨(R u92 Z1445 92),(R Z5137 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R (R Z2205 u108 108) u122 122),Z5715,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3153,(R (R Z6682 u116 116) u122 122),Z3153,Z3153⟩⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨(R Z1622 u87 87),Z5269,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2360 109),(R Z6012 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3418,(R Z6867 u122 122),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z6926 u16 16),(R u65 Z20 65)⟩,⟨(R u109 Z664 109),Z4688,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2481 128),Z6074,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z176,Z3718,Z7190,Z176⟩,⟨(R (R Z984 u84 84) u87 87),Z4926,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1959,(R (R Z5513 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R Z6268 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,(R (R Z3996 u23 23) u87 87),(R Z7379 u16 16),Z341⟩,⟨Z1279,(R (R Z5058 u22 22) u78 78),Z1279,Z1279⟩,⟨Z2063,Z5607,Z2063,Z2063⟩,⟨(R Z2866 u64 64),Z6472,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z463,(R Z4368 u22 22),(R Z7638 u116 116),Z463⟩,⟨Z1510,(R Z5172 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2246 43),Z5763,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6764 u16 16),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R Z6980 u122 122),(R u1 Z38 1)⟩,⟨Z764,(R (R (R Z4785 u23 23) u84 84) u87 87),Z764,Z764⟩,⟨Z1779,(R Z5378 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z6114,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R (R Z7285 u116 116) u122 122),(R u1 Z206 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4953 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1980,(R (R Z5532 u23 23) u87 87),Z1980,Z1980⟩,⟨Z2770,Z6308,Z2770,Z2770⟩⟩,⟨⟨Z366,Z4108,Z7408,Z366⟩,⟨(R u30 Z1312 30),(R (R Z5086 u78 78) u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2086,Z5642,Z2086,Z2086⟩,⟨(R u49 Z2911 49),Z6524,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4404 u23 23) u87 87),(R Z7678 u116 116),(R Z507 u78 78)⟩,⟨(R u30 Z1538 30),(R Z5207 u84 84),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2314 109),Z5818,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,Z6789,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3608,(R Z7057 u16 16),(R u65 Z70 65)⟩,⟨(R Z826 u78 78),Z4827,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1849,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R Z6170 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z269,Z3823,(R (R Z7315 u16 16) u116 116),Z269⟩,⟨Z1133,(R (R Z4977 u23 23) u87 87),Z1133,Z1133⟩,⟨Z1996,(R (R Z5557 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2792,Z6376,Z2792,Z2792⟩⟩,⟨⟨Z389,(R Z4166 u78 78),(R Z7474 u116 116),Z389⟩,⟨(R Z1385 u28 28),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5671,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3117 45),(R Z6653 u116 116),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u107 Z554 107),Z4508,(R (R Z7825 u116 116) u122 122),(R u107 Z554 107)⟩,⟨(R Z1593 u23 23),Z5236,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2331 45),Z5978,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3376,(R Z6824 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3658,Z7114,(R u65 Z128 65)⟩,⟨Z907,Z4899,Z907,Z907⟩,⟨(R (R Z1889 u108 108) u116 116),(R Z5453 u22 22),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R (R Z2626 u116 116) u123 123),Z6222,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z300,Z3873,(R Z7339 u16 16),Z300⟩,⟨(R (R Z1223 u22 22) u23 23),Z5004,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2047,(R (R Z5580 u23 23) u87 87),Z2047,Z2047⟩,⟨(R Z2838 u87 87),Z6424,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z405,Z4224,(R Z7547 u116 116),Z405⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z5143 u78 78),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u43 Z2214 43),Z5727,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u30 Z3176 30),(R Z6694 u122 122),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u92 Z603 92),Z4576,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5298,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2382,Z6020,Z2382,Z2382⟩,⟨Z3437,(R Z6872 u122 122),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z6934,(R u65 Z24 65)⟩,⟨(R Z693 u16 16),Z4708,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,(R Z5347 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z6082 u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z185,Z3735,Z7211,Z185⟩,⟨Z990,Z4935,Z990,Z990⟩,⟨Z1964,(R (R Z5517 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R (R Z6276 u16 16) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4041,(R (R Z7386 u16 16) u122 122),(R Z349 u87 87)⟩,⟨Z1287,(R Z5065 u78 78),Z1287,Z1287⟩,⟨Z2067,Z5613,Z2067,Z2067⟩,⟨(R u128 Z2874 128),Z6478,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z475,(R (R Z4378 u23 23) u87 87),(R Z7662 u116 116),Z475⟩,⟨(R Z1516 u94 94),(R Z5181 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2299 45),Z5770,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6768 u16 16),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,Z7018,(R u1 Z42 1)⟩,⟨Z775,(R Z4795 u84 84),Z775,Z775⟩,⟨Z1784,(R Z5383 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z6126,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R Z7296 u16 16),(R u65 Z225 65)⟩,⟨Z1077,(R Z4958 u22 22),Z1077,Z1077⟩,⟨Z1984,(R (R Z5538 u23 23) u87 87),Z1984,Z1984⟩,⟨Z2775,Z6328,Z2775,Z2775⟩⟩,⟨⟨(R Z377 u16 16),(R Z4124 u78 78),Z7427,(R Z377 u16 16)⟩,⟨(R u30 Z1324 30),(R (R Z5094 u22 22) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2091,Z5648,Z2091,Z2091⟩,⟨Z2963,Z6606,Z2963,Z2963⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4414 u23 23) u87 87),(R Z7683 u122 122),(R Z511 u78 78)⟩,⟨(R u30 (R Z1545 u22 22) 30),(R (R Z5222 u23 23) u87 87),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u109 Z2319 109),Z5855,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,Z6794,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7064 u16 16),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4847,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R (R (R Z5429 u22 22) u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6180,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3828,(R Z7320 u16 16),(R Z273 u22 22)⟩,⟨(R Z1142 u94 94),Z4981,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2018,(R (R Z5564 u23 23) u87 87),Z2018,Z2018⟩,⟨(R Z2810 u23 23),Z6386,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z393,(R Z4176 u78 78),(R Z7480 u116 116),Z393⟩,⟨(R u92 Z1391 92),(R Z5117 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2155,Z5691,Z2155,Z2155⟩,⟨(R u109 Z3137 109),Z6660,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z559,Z4524,(R (R Z7835 u116 116) u122 122),Z559⟩,⟨Z1604,Z5243,Z1604,Z1604⟩,⟨(R u45 Z2335 45),Z5986,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3388,Z6833,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z146,Z3675,Z7160,Z146⟩,⟨Z928,(R Z4908 u78 78),Z928,Z928⟩,⟨(R u45 Z1904 45),(R Z5484 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2652 u60 60),(R Z6238 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z315,Z3880,(R Z7347 u16 16),Z315⟩,⟨Z1241,Z5010,Z1241,Z1241⟩,⟨Z2051,Z5587,Z2051,Z2051⟩,⟨Z2843,(R Z6432 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z414 1),Z4245,(R Z7558 u116 116),(R u1 Z414 1)⟩,⟨Z1466,(R Z5149 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2222 43),Z5741,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z3198 128),Z6719,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1659,(R (R (R (R Z5313 u22 22) u23 23) u84 84) u87 87),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3454,Z6878,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,Z6955,(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4718,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,(R Z5362 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6092,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3756,Z7234,(R Z191 u84 84)⟩,⟨Z996,(R Z4940 u84 84),Z996,Z996⟩,⟨Z1968,(R (R Z5522 u23 23) u87 87),Z1968,Z1968⟩,⟨Z2745,(R (R Z6286 u16 16) u122 122),Z2745,Z2745⟩⟩,⟨⟨Z353,(R Z4052 u78 78),(R Z7392 u16 16),Z353⟩,⟨Z1296,(R (R Z5075 u78 78) u84 84),Z1296,Z1296⟩,⟨Z2077,Z5628,Z2077,Z2077⟩,⟨(R u128 Z2881 128),(R Z6486 u122 122),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z485,(R (R Z4383 u23 23) u87 87),(R Z7668 u116 116),Z485⟩,⟨(R u30 Z1522 30),(R Z5188 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2306 45),Z5775,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z6777 u16 16) u122 122),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7027 u116 116),(R u65 Z62 65)⟩,⟨Z810,(R (R Z4813 u23 23) u87 87),Z810,Z810⟩,⟨(R u107 Z1818 107),(R Z5398 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z6144,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R Z7304 u16 16),(R u65 Z233 65)⟩,⟨(R Z1091 u87 87),(R Z4965 u22 22),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1988,(R (R Z5543 u23 23) u87 87),Z1988,Z1988⟩,⟨Z2780,(R Z6344 u122 122),Z2780,Z2780⟩⟩,⟨⟨Z381,(R (R (R Z4135 u23 23) u78 78) u87 87),Z7431,Z381⟩,⟨(R u92 Z1335 92),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2095,Z5654,Z2095,Z2095⟩,⟨Z2971,Z6616,Z2971,Z2971⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4420 u23 23) u87 87),(R Z7798 u116 116),(R u43 Z521 43)⟩,⟨Z1576,(R (R Z5227 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z5958,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,Z6802,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7078,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4861,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,(R Z5438 u22 22),Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6190,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3842,(R (R Z7327 u16 16) u116 116),Z285⟩,⟨(R Z1146 u94 94),Z4989,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2029,(R (R Z5570 u23 23) u87 87),Z2029,Z2029⟩,⟨Z2819,(R Z6394 u122 122),Z2819,Z2819⟩⟩,⟨⟨Z397,(R (R Z4200 u23 23) u87 87),(R Z7496 u116 116),Z397⟩,⟨(R Z1412 u123 123),(R Z5127 u78 78),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2199,Z5701,Z2199,Z2199⟩,⟨(R u109 Z3145 109),(R Z6674 u116 116),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4556,(R (R Z7844 u116 116) u122 122),(R (R Z588 u16 16) u28 28)⟩,⟨Z1617,Z5252,Z1617,Z1617⟩,⟨(R u45 Z2339 45),Z6006,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3403,Z6857,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z160,Z3688,(R Z7173 u16 16),Z160⟩,⟨(R Z933 u84 84),(R Z4914 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1931 109),(R Z5498 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z6246 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3884,(R (R Z7351 u16 16) u122 122),(R Z323 u23 23)⟩,⟨(R (R Z1249 u84 84) u87 87),Z5019,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2055,Z5593,Z2055,Z2055⟩,⟨Z2850,(R Z6442 u122 122),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R Z7576 u122 122),(R u65 Z434 65)⟩,⟨(R u30 Z1474 30),(R Z5153 u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2232 107),Z5748,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3234 u64 64),(R Z6732 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4636,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u128 (R u92 Z1669 92) 128),(R (R (R Z5329 u23 23) u84 84) u87 87),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6048,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3464,Z6895,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33168 ok33168)

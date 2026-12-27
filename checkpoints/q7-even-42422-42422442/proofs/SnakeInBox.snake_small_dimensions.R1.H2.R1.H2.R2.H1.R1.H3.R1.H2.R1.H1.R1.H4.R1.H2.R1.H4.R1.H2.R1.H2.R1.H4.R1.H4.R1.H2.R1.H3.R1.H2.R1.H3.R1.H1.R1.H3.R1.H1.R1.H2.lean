import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s19809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952334995496) (lf 57349) (lf 57349)) (node (lf 15772115115) (lf 9150593969139103825978) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412365) (lf 7674638259462424887334) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946257)) (node (node (lf 2885787659) (lf 9150269686876188377104) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 6051171642093026263048) (lf 33538661834789) (lf 33538661834789)) (lf 974871) (lf 136905775456441)) (node (node (lf 936845489248239752) (lf 9372026936926361485336) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 173726931304500) (lf 9395732492) (lf 173726931304500) (lf 173726931304500)) (lf 1810637) (lf 3227943)) (node (node (lf 120956615032972) (lf 13825065000) (lf 120956615032972) (lf 120956615032972)) (node (lf 99135164195684672269221896) (lf 101166076067876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15503777959) (lf 3342701))) (node (node (node (lf 1089541) (lf 109964249595956) (lf 1089541) (lf 1089541)) (node (lf 129754184581260) (lf 136353133035596) (lf 129754184581260) (lf 129754184581260)) (node (lf 62127843385361) (lf 828755793951522858) (lf 62127843385361) (lf 62127843385361)) (lf 132507192074449)) (node (node (lf 9731940485) (lf 1008885487811067920) (lf 9731940485) (lf 9731940485)) (node (lf 1499191) (lf 9127297032) (lf 1499191) (lf 1499191)) (lf 5973385289) (lf 1144052310303654074)) (node (node (lf 1237015) (lf 100066161770526) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 9529950222) (lf 17114325179) (lf 17114325179)) (lf 843877) (lf 3473719)) (node (node (lf 303139) (lf 12214255662) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 114361021104176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835899593) (lf 3539327))) (node (node (node (lf 11074183301) (lf 1144021519950659638) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810447) (lf 1004392885984198664) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556881) (lf 1098975073886765104) (lf 123709085556881) (lf 123709085556881)) (lf 9224480056519836713138)) (node (node (lf 113810124955787) (lf 116557896908816) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651925142) (lf 8560036922513145774088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14564270233) (lf 211114286514272)) (node (node (lf 10330573011789929414664) (lf 136350046027806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 581699) (lf 1044913185855340558) (lf 581699) (lf 581699)) (lf 1925283) (lf 3391821)) (node (node (lf 126455045701766) (lf 12214255668) (lf 126455045701766) (lf 126455045701766)) (node (lf 51132458639373) (lf 15838576700) (lf 51132458639373) (lf 51132458639373)) (lf 16040943787) (lf 107212584583192))) (node (node (node (lf 1122313) (lf 13691805772) (lf 1122313) (lf 1122313)) (node (lf 1369155862660448272) (lf 116009617293350) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728659) (lf 1044939574134423612) (lf 1728659) (lf 1728659)) (lf 16712130803)) (node (node (lf 44531361882121) (lf 10200973336) (lf 44531361882121) (lf 44531361882121)) (node (lf 136901614297241) (lf 8707691939896383438856) (lf 136901614297241) (lf 136901614297241)) (lf 1728715) (lf 3408153)) (node (node (lf 972878684850651272) (lf 426024) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670170696942895236) (lf 738671706776043540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443613413) (lf 3539291)) (node (node (lf 31338833158153) (lf 8264979114614571089974) (lf 31338833158153) (lf 31338833158153)) (node (lf 100948774286038799349235726) (lf 801730897652367396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826438094895) (lf 918841536971112478)))) (node (node (node (node (lf 1204357) (lf 1597480) (lf 1204357) (lf 1204357)) (node (lf 15906250923) (lf 139650460008506) (lf 15906250923) (lf 15906250923)) (node (lf 62127843434569) (lf 8781451911086266007590) (lf 62127843434569) (lf 62127843434569)) (lf 7584211025)) (node (node (lf 13624254603) (lf 86871082516496) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 6567680476157833232392) (lf 64324987412517) (lf 64324987412517)) (lf 2023641) (lf 136904835801273)) (node (node (lf 12013707411) (lf 819741997224230942) (lf 12013707411) (lf 12013707411)) (node (lf 34638576148527) (lf 828739301277106188) (lf 34638576148527) (lf 34638576148527)) (lf 778271) (lf 3162411)) (node (node (lf 10551960982613777399830) (lf 15033172008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614601) (lf 96768163708966) (lf 114912455614601) (lf 114912455614601)) (lf 66528037642281) (lf 3391859))) (node (node (node (lf 2483134469) (lf 131954482479156) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060971) (lf 9150593983432754987092) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085573325) (lf 1044928579018129450) (lf 123709085573325) (lf 123709085573325)) (lf 132507057856689)) (node (node (lf 1155205) (lf 8264979093723850162192) (lf 1155205) (lf 1155205)) (node (lf 93696104730989123407855654) (lf 127552476479496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8120967257) (lf 140204578824383)) (node (node (lf 10268893331) (lf 7527172388865490616350) (lf 10268893331) (lf 10268893331)) (node (lf 105015911309471) (lf 738668408241160206) (lf 105015911309471) (lf 105015911309471)) (lf 106994141370981130044981282) (lf 3178813)) (node (node (lf 1368227) (lf 1080976068271767598) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 101167015591986) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080992019110461640) (lf 878288798419763216))) (node (node (node (lf 2617319431) (lf 1008913531397734458) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585039) (lf 882780299325898760) (lf 61027123585039) (lf 61027123585039)) (node (lf 132505178546321) (lf 9002839868166017318962) (lf 132505178546321) (lf 132505178546321)) (lf 13724918087123332661300)) (node (node (lf 927820697673220230) (lf 131951059927056) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339772813353) (lf 7010528434717234380808) (lf 31339772813353) (lf 31339772813353)) (lf 679963) (lf 3252619)) (node (node (lf 10330573028832560971784) (lf 109955994992680) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1613893) (lf 7674701296663068655630) (lf 1613893) (lf 1613893)) (lf 8929278100447367282850) (lf 3457359)) (node (node (lf 31338833174565) (lf 1008916274136809524) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 127556100358206) (lf 130306155323589) (lf 130306155323589)) (lf 13429734148749317144652) (lf 878304192119652376))) (node (node (node (lf 40134926016521) (lf 1080987068958376032) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686353) (lf 1044957720908464176) (lf 16174686353) (lf 16174686353)) (node (lf 102762089264516544363790356) (lf 1044942872669356092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783987)) (node (node (lf 79724190736521) (lf 9150485864056349065240) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638710399027) (lf 936823494652952584) (lf 34638710399027) (lf 34638710399027)) (lf 1663131) (lf 3359007)) (node (node (lf 1302683) (lf 12214255656) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 765693304540315668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443547813) (lf 3440993)) (node (node (lf 57728186064937) (lf 112162400469046) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967755) (lf 8707691955289546227748) (lf 131405666967755) (lf 131405666967755)) (lf 140203907735787) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 112163272884270) (lf 1335431) (lf 1335431)) (node (lf 11879620749) (lf 123158724870216) (lf 11879620749) (lf 11879620749)) (node (lf 53331750395977) (lf 882796790993616934) (lf 53331750395977) (lf 53331750395977)) (lf 7584194641)) (node (node (lf 13624500363) (lf 927820693310341136) (lf 13624500363) (lf 13624500363)) (node (lf 64325524332597) (lf 7231763262812585050120) (lf 64325524332597) (lf 64325524332597)) (lf 2023647) (lf 1121531562716496056)) (node (node (lf 10182981059645083369476) (lf 1116979577059868702) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823216705583) (lf 1062926485121630220) (lf 69823216705583) (lf 69823216705583)) (lf 1826975) (lf 3506479)) (node (node (lf 87421577519247) (lf 1144046255204073512) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912455598217) (lf 127554489745446) (lf 114912455598217) (lf 114912455598217)) (lf 108807456308923179341512744) (lf 3408249))) (node (node (node (lf 4630814725) (lf 878304194132918326) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994319) (lf 139652204838996) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595529) (lf 828759092486406192) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919390896)) (node (node (lf 43432789811215) (lf 8855337954478412857360) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957927) (lf 738665109706276872) (lf 101717107957927) (lf 101717107957927)) (lf 15101272277) (lf 1148555359906676926)) (node (node (lf 10671546515) (lf 112160789856286) (lf 10671546515) (lf 10671546515)) (node (lf 1144019321196298398) (lf 765690006005432334) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1876163) (lf 3547567)) (node (node (lf 55528894308389) (lf 14227767342) (lf 55528894308389) (lf 55528894308389)) (node (lf 15772278987) (lf 134152364916786) (lf 15772278987) (lf 15772278987)) (lf 1925227) (lf 107212047810576))) (node (node (node (lf 11208302727) (lf 918844288233209928) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 14966439950) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609906966672) (lf 936849882932019256) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 136355885498580)) (node (node (lf 1187857) (lf 7379409281792660979736) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 7010555456314998652936) (lf 66524279136297) (lf 66524279136297)) (lf 1827037) (lf 3293449)) (node (node (lf 101715094446217) (lf 123151745138728) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115941660810297348) (lf 8781695092272004923406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693637) (lf 3473749)) (node (node (lf 26940786663433) (lf 1080987063388209204) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 747687702123823140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175177933) (lf 1008913529116033048))) (node (node (node (lf 110511187435657) (lf 15033983072) (lf 110511187435657) (lf 110511187435657)) (node (lf 1089973376620322978) (lf 127558314950716) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8117540287063797563540) (lf 1044949469739221052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577781943)) (node (node (lf 114910844559503) (lf 112160387203096) (lf 114910844559503) (lf 114910844559503)) (node (lf 94905178124557991190806554) (lf 7674701293364533772296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6510321749) (lf 3490079)) (node (node (lf 10671579283) (lf 12482723880) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 828743699323617300) (lf 15503843527) (lf 15503843527)) (lf 7449944167) (lf 3228003)) (node (node (lf 89464347826477860678582280) (lf 123157516910646) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131405532684431) (lf 936838887815741476) (lf 131405532684431) (lf 131405532684431)) (lf 1144046262788374758) (lf 100066497314856)))) (node (node (node (node (lf 1597579) (lf 1597486) (lf 1597579) (lf 1597579)) (node (lf 96768433094796) (lf 8855365009061525962828) (lf 96768433094796) (lf 96768433094796)) (node (lf 53331750395921) (lf 1071947978161750054) (lf 53331750395921) (lf 53331750395921)) (lf 7583965233)) (node (node (lf 1207006482650996740) (lf 1008885487811018768) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538661720085) (lf 7674512142180183867400) (lf 33538661720085) (lf 33538661720085)) (lf 2023575) (lf 17114816747)) (node (node (lf 10268876933) (lf 10603577374) (lf 10268876933) (lf 10268876933)) (node (lf 69823216672799) (lf 91268994875406) (lf 69823216672799) (lf 69823216672799)) (lf 1013431976714764496) (lf 3326257)) (node (node (lf 999903581552459926) (lf 112155286732846) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119311039013001) (lf 104465013653546) (lf 119311039013001) (lf 119311039013001)) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 139653010145376) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595473) (lf 936845484885508144) (lf 132505178595473) (lf 132505178595473)) (lf 111830139851395719213236274)) (node (node (lf 87420906365067) (lf 8855355968876922372112) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015642841255) (lf 6789149491433807593480) (lf 105015642841255) (lf 105015642841255)) (lf 15101272265) (lf 8523751521)) (node (node (lf 12282159239) (lf 123155906297886) (lf 12282159239) (lf 12282159239)) (node (lf 1556656) (lf 7010591488410552565774) (lf 1556656) (lf 1556656)) (lf 1892547) (lf 3162439)) (node (node (lf 88859811120685952419553314) (lf 16107044910) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336231399437) (lf 12751192124) (lf 42336231399437) (lf 42336231399437)) (lf 16846266603) (lf 1008913528579162128))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (node (lf 62125695639569) (lf 1004399484933111844) (lf 62125695639569) (lf 62125695639569)) (node (lf 942163) (lf 1098979471933276216) (lf 942163) (lf 942163)) (lf 2023543)) (node (node (lf 26939175854089) (lf 1080947480969150488) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279119897) (lf 7674647250169005228040) (lf 66524279119897) (lf 66524279119897)) (lf 1810587) (lf 3375377)) (node (node (lf 972861642219094152) (lf 139646432821288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 9932603412) (lf 117111747289221) (lf 117111747289221)) (lf 15906709733) (lf 3473751)) (node (node (lf 57727112241161) (lf 16107044916) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 792723698397610020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826572574799) (lf 819744752982736926))) (node (node (node (lf 900803497552822404) (lf 17047249022) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538930286643) (lf 630578718649188360) (lf 33538930286643) (lf 33538930286643)) (node (lf 729159) (lf 1062977062656868412) (lf 729159) (lf 729159)) (lf 8121131065)) (node (node (lf 114910844559497) (lf 9150593950447406153752) (lf 114910844559497) (lf 114910844559497)) (node (lf 855786745484361882) (lf 8781587002582412951560) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101305037) (lf 3309861)) (node (node (lf 10335977612) (lf 13422362664) (lf 10335977612) (lf 10335977612)) (node (lf 44535120437257) (lf 1062930883168141332) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375) (lf 3342697)) (node (node (lf 10994736881380318601250) (lf 109963645616186) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092566125265038) (lf 1098968476816998436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144045712696983758) (lf 109964249595944))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131954482479144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 123157785346106) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 8560081975002093977638) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946225)) (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834773) (lf 6124958618387998687240) (lf 33538661834773) (lf 33538661834773)) (lf 103367511432038938879508502) (lf 136905641238745)) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 21206900794) (lf 738667308729532428) (lf 21206900794) (lf 21206900794)) (lf 794719) (lf 3326247)) (node (node (lf 14765162636) (lf 14227767336) (lf 14765162636) (lf 14765162636)) (node (lf 99135754527527676485877768) (lf 11006345252) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9076870068535266164902) (lf 3162479))) (node (node (node (lf 872488965) (lf 116561319460916) (lf 872488965) (lf 872488965)) (node (lf 26941189349415) (lf 139651667968076) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 855777391849996330) (lf 62128917192721) (lf 62128917192721)) (lf 132507192074417)) (node (node (lf 1187981) (lf 9664102416) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 104462731952136) (lf 31339772796967) (lf 31339772796967)) (lf 8120901717) (lf 2089087)) (node (node (lf 2080579607) (lf 8264979101420431556638) (lf 2080579607) (lf 2080579607)) (node (lf 12819292319) (lf 104463134605326) (lf 12819292319) (lf 12819292319)) (lf 876645) (lf 3506487)) (node (node (lf 319523) (lf 1008908577555300398) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 127555160834096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905372803273) (lf 3211649))) (node (node (node (lf 13221666949) (lf 900827140340645946) (lf 13221666949) (lf 13221666949)) (node (lf 34637770711055) (lf 1004399483054063624) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579089) (lf 8781695110963702595632) (lf 132505178579089) (lf 132505178579089)) (lf 2007157)) (node (node (lf 113810124955783) (lf 8855446040869469945872) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076626847213796245654) (lf 6494019600652427411464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16711884953) (lf 3187075)) (node (node (lf 10330573028832560988180) (lf 139648580960286) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1614019) (lf 1062927584633257998) (lf 1614019) (lf 1614019)) (lf 1990851) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 918836583665713204) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 15972810812) (lf 59928551661581) (lf 59928551661581)) (lf 16846250155) (lf 107212584632344))) (node (node (node (lf 22541666164743) (lf 1144026468625399884) (lf 22541666164743) (lf 22541666164743)) (node (lf 1450129) (lf 122606687060006) (lf 1450129) (lf 1450129)) (node (lf 1744981) (lf 1062953972912341052) (lf 1744981) (lf 1744981)) (lf 17114800375)) (node (node (lf 44533509398541) (lf 8264961083723387158552) (lf 44533509398541) (lf 44533509398541)) (node (lf 16711622809) (lf 8781478916191355863048) (lf 16711622809) (lf 16711622809)) (lf 2056403) (lf 3424537)) (node (node (lf 2080595987) (lf 139646432870440) (lf 2080595987) (lf 2080595987)) (node (lf 8412670172895966150788) (lf 9002749779680795328532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676933) (lf 3318163)) (node (node (lf 57728185999397) (lf 102266795671606) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 9002812838871671652388) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110620845065368920025317422) (lf 1008913529518686238)))) (node (node (node (node (lf 1597573) (lf 107214597963822) (lf 1597573) (lf 1597573)) (node (lf 11476967565) (lf 7600977402648716738632) (lf 11476967565) (lf 11476967565)) (node (lf 44535523123217) (lf 828753594928267302) (lf 44535523123217) (lf 44535523123217)) (lf 7584210993)) (node (node (lf 11476787339) (lf 79167924535312) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 6789041405042750504968) (lf 64324987412501) (lf 64324987412501)) (lf 1777815) (lf 1121531563521933528)) (node (node (lf 7748434236364146507923) (lf 900806791724859422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148511) (lf 882782497342455820) (lf 34638576148511) (lf 34638576148511)) (lf 1843423) (lf 3195179)) (node (node (lf 10551960982613777399822) (lf 1144037459110920232) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 97867675353126) (lf 128106595147913) (lf 128106595147913)) (lf 62129453998121) (lf 3228021))) (node (node (node (lf 4630618117) (lf 136350381572148) (lf 4630618117) (lf 4630618117)) (node (lf 34637904994343) (lf 123159530176596) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595533) (lf 1062942977796046890) (lf 132505178595533) (lf 132505178595533)) (lf 132507057660081)) (node (node (lf 1679501) (lf 102264245534736) (lf 1679501) (lf 1679501)) (node (lf 93696104730989123407855638) (lf 134149546344456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288921) (lf 140204310388927)) (node (node (lf 10671562903) (lf 8855337962174994251806) (lf 10671562903) (lf 10671562903)) (node (lf 140200551866551) (lf 6494001589552452780046) (lf 140200551866551) (lf 140200551866551)) (lf 1892581) (lf 3195197)) (node (node (lf 1400995) (lf 1117004865827602478) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 11945869362) (lf 5302231115) (lf 5302231115)) (lf 1117020816129425608) (lf 107212047712272))) (node (node (node (lf 2617368583) (lf 1080971125435793466) (lf 2617368583) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 936823494854443016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132506252353681) (lf 1098976173398392882) (lf 132506252353681) (lf 132506252353681)) (lf 136905641205973)) (node (node (lf 927828394321764490) (lf 136349106503696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339772813337) (lf 7674611221371986198536) (lf 31339772813337) (lf 31339772813337)) (lf 614427) (lf 3350935)) (node (node (lf 84122774184073) (lf 112155286683688) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 7674728318260832927758) (lf 46734412161093) (lf 46734412161093)) (lf 7315726437) (lf 3490127)) (node (node (lf 22542605918217) (lf 13690830900) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 130854635290686) (lf 114912724033677) (lf 114912724033677)) (lf 1639370194860933196) (lf 900827138058944536))) (node (node (node (lf 40134926082057) (lf 15033172003) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 116010825252920) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 1062957271447273532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880247)) (node (node (lf 114908697059469) (lf 109961363914776) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638710399019) (lf 1044909887320457224) (lf 34638710399019) (lf 34638710399019)) (lf 2056347) (lf 3408159)) (node (node (lf 1269907) (lf 1144014369366392872) (lf 1269907) (lf 1269907)) (node (lf 13893181639) (lf 792714902304587796) (lf 13893181639) (lf 13893181639)) (lf 15369543845) (lf 3473761)) (node (node (lf 57727649128457) (lf 113261912113206) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967751) (lf 9002839860469435924516) (lf 131405666967751) (lf 131405666967751)) (lf 140203907735783) (lf 1144021518340046878)))) (node (node (node (node (lf 1597575) (lf 123158389325870) (lf 1597575) (lf 1597575)) (node (lf 15906250917) (lf 131954818023496) (lf 15906250917) (lf 15906250917)) (node (lf 62127843418185) (lf 936839987327369254) (lf 62127843418185) (lf 62127843418185)) (lf 7584194609)) (node (node (lf 1155085) (lf 1080943082922639376) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 7674485120582419595272) (lf 31339638464533) (lf 31339638464533)) (lf 1826967) (lf 1121530463204868280)) (node (node (lf 10182981059645284720644) (lf 10603528222) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 69823216705567) (lf 1071933684510588940) (lf 69823216705567) (lf 69823216705567)) (lf 1843297) (lf 3178801)) (node (node (lf 105014032031887) (lf 16643981352) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906181) (lf 130853024677926) (lf 128107668906181) (lf 128107668906181)) (lf 108807751488355205487591464) (lf 3449251))) (node (node (node (lf 9463472261) (lf 900827140072210486) (lf 9463472261) (lf 9463472261)) (node (lf 61027123601455) (lf 131956428636256) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858284177) (lf 7674674293757002055728) (lf 114912858284177) (lf 114912858284177)) (lf 1085498367650955440)) (node (node (lf 43433863553039) (lf 9150485859658302554128) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015777091751) (lf 8560027915313891016712) (lf 105015777091751) (lf 105015777091751)) (lf 14564368585) (lf 1148553160883421374)) (node (node (lf 12282159251) (lf 113260301500446) (lf 12282159251) (lf 12282159251)) (node (lf 12819308721) (lf 792711603769704462) (lf 12819308721) (lf 12819308721)) (lf 1876131) (lf 3227973)) (node (node (lf 10773348921001831055364) (lf 1080987063388209198) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197963) (lf 12348522552) (lf 13893197963) (lf 13893197963)) (lf 7449976939) (lf 878301992559493136))) (node (node (node (lf 13355786375) (lf 927851487487967304) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 950356287928270862) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 1044936275599523896) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1117027414004498644)) (node (node (lf 9346855575561) (lf 8264852997332330070040) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136281) (lf 7231916385199915925512) (lf 66524279136281) (lf 66524279136281)) (lf 1810643) (lf 3178765)) (node (node (lf 119309428007061) (lf 131948911902760) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115943859833552900) (lf 90169885884436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693605) (lf 3539285)) (node (node (lf 57727649128487) (lf 1117015860944044084) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 7674593222366639472676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906676941) (lf 10939990040))) (node (node (node (lf 684626317392527492) (lf 16107724912) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1089971177395601554) (lf 129756532932668) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406036) (lf 1062963868517138492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9372063017957968363702)) (node (node (lf 97316510998665) (lf 113259898847256) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015911276715) (lf 7674728314962298044424) (lf 105015911276715) (lf 105015911276715)) (lf 6510321741) (lf 3178789)) (node (node (lf 10671579275) (lf 1144016568389681192) (lf 10671579275) (lf 10671579275)) (node (lf 13893165191) (lf 9002839851673342902292) (lf 13893165191) (lf 13893165191)) (lf 7047274535) (lf 3178857)) (node (node (lf 89464347826477860678565896) (lf 131953610063926) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8781650092566125297862) (lf 1044925280483246116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1080995317913796814) (lf 107214597963816)))) (node (node (node (node (lf 1335443) (lf 139651063988270) (lf 1335443) (lf 1335443)) (node (lf 129754184630436) (lf 123158993305676) (lf 129754184630436) (lf 129754184630436)) (node (lf 62127843418129) (lf 1098969576328626214) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107241)) (node (node (lf 9731940491) (lf 1080943082922688528) (lf 9731940491) (lf 9731940491)) (node (lf 64325524299813) (lf 90169080578056) (lf 64325524299813) (lf 64325524299813)) (lf 9076798002143725928598) (lf 17114816699)) (node (node (lf 14295441557) (lf 1008893184392462366) (lf 14295441557) (lf 14295441557)) (node (lf 69823216607263) (lf 96766553096206) (lf 69823216607263) (lf 69823216607263)) (lf 123709958095064) (lf 3359031)) (node (node (lf 999903581552459918) (lf 123151745187886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128107132035209) (lf 130853293113386) (lf 128107132035209) (lf 128107132035209)) (lf 136904835915977) (lf 3383707))) (node (node (node (lf 10000375941) (lf 12215148598) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 136355548954736) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178579145) (lf 1044931877553012784) (lf 132505178579145) (lf 132505178579145)) (lf 16443662515)) (node (node (lf 113809185431691) (lf 112159850332176) (lf 113809185431691) (lf 113809185431691)) (node (lf 135801968418983) (lf 747672308961034248) (lf 135801968418983) (lf 135801968418983)) (lf 16711950553) (lf 8121098337)) (node (node (lf 6715326495144419672198) (lf 9371954882630858309662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12752191664) (lf 855761998687207438) (lf 12752191664) (lf 12752191664)) (lf 1892515) (lf 3375433)) (node (node (lf 88859811084653856798556166) (lf 16643981358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 13153894460) (lf 59928820162629) (lf 59928820162629)) (lf 15906726059) (lf 1080971122617221136))) (node (node (node (lf 11208417415) (lf 1144024269602144328) (lf 11208417415) (lf 11208417415)) (node (lf 1369155862660497448) (lf 116009483075620) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1745107) (lf 8707908139066776682552) (lf 1745107) (lf 1745107)) (lf 8523817079)) (node (node (lf 44531361898505) (lf 10200875032) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279021593) (lf 828737102253850632) (lf 66524279021593) (lf 66524279021593)) (lf 1827019) (lf 3457297)) (node (node (lf 972878684850667668) (lf 123151745187880) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8412670172896167502018) (lf 134150351650836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443580645) (lf 3490135)) (node (node (lf 31339370061861) (lf 16643981364) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 7674638258362913259556) (lf 1695823) (lf 1695823)) (lf 69826572574767) (lf 878301993499017246))) (node (node (node (lf 900803498022609030) (lf 7526956208386795044880) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31339638579237) (lf 7674476113383164837896) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 1071984262045827132) (lf 974937) (lf 974937)) (lf 8121032761)) (node (node (lf 792713258540826760) (lf 123155503644696) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1126004372998078634) (lf 9002947931467330224136) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1843421) (lf 3326245)) (node (node (lf 120956615032972) (lf 1080976068271767592) (lf 120956615032972) (lf 120956615032972)) (node (lf 57729259970569) (lf 1098959680723976212) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831) (lf 3178861)) (node (node (lf 10994736874783047434250) (lf 112162668904506) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 765703200144965670) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385) (lf 112163272884264))))) (node (node (node (node (node (lf 1106053) (lf 136350381572136) (lf 1106053) (lf 1106053)) (node (lf 11879669925) (lf 131953878499386) (lf 11879669925) (lf 11879669925)) (node (lf 44535523155985) (lf 9002803832771928522790) (lf 44535523155985) (lf 44535523155985)) (lf 7584211049)) (node (node (lf 10403029131) (lf 7526983229984559317008) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299827) (lf 6272532570977943535624) (lf 64325524299827) (lf 64325524299827)) (lf 1777875) (lf 136905641238713)) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (node (lf 21206900788) (lf 747674507984289804) (lf 21206900788) (lf 21206900788)) (lf 778319) (lf 3424553)) (node (node (lf 1302559) (lf 1080987063388209192) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 127554355527716) (lf 128106595147973) (lf 128106595147973)) (lf 1908841) (lf 3342703))) (node (node (node (lf 2483101701) (lf 123156241842228) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994347) (lf 136353267253326) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901283135817486237712) (lf 882798990016872490) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507191877809)) (node (node (lf 13758505101) (lf 8264961079325340647440) (lf 13758505101) (lf 13758505101)) (node (lf 34638441930775) (lf 107761266884616) (lf 34638441930775) (lf 34638441930775)) (lf 5973385241) (lf 8523735103)) (node (node (lf 3691192343) (lf 102265185058846) (lf 3691192343) (lf 3691192343)) (node (lf 17114325175) (lf 130851414065166) (lf 17114325175) (lf 17114325175)) (lf 827427) (lf 3522871)) (node (node (lf 352291) (lf 12482723886) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 129754184122416) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150666052579048063176) (lf 3244417))) (node (node (node (lf 13221798021) (lf 918841538850160698) (lf 13221798021) (lf 13221798021)) (node (lf 61027123585063) (lf 116007604027400) (lf 61027123585063) (lf 61027123585063)) (node (lf 132506252353737) (lf 8781713125362212110384) (lf 132506252353737) (lf 132506252353737)) (lf 66528305913909)) (node (node (lf 711647915559436422) (lf 9150593946049359642640) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651826838) (lf 6789167505832317108232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761931) (lf 3219847)) (node (node (lf 84628054252196339615170568) (lf 100059182383144) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 1071934784022216718) (lf 1630403) (lf 1630403)) (lf 1990819) (lf 3408207)) (node (node (lf 1035927981061849222) (lf 1008908577555300404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 16375513148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15772246187) (lf 107212584681496))) (node (node (node (lf 22541666230281) (lf 13826023502) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974449) (lf 116010288382000) (lf 1974449) (lf 1974449)) (node (lf 64327135043605) (lf 1071961172301299772) (lf 64327135043605) (lf 64327135043605)) (lf 16712130791)) (node (node (lf 44533509398537) (lf 100065759117336) (lf 44533509398537) (lf 44533509398537)) (node (lf 136351858475160) (lf 855758700152324104) (lf 136351858475160) (lf 136351858475160)) (lf 1728667) (lf 3490073)) (node (node (lf 2080595979) (lf 837769590141796392) (lf 2080595979) (lf 2080595979)) (node (lf 1630279) (lf 6494001592850987663380) (lf 1630279) (lf 1630279)) (lf 15906676901) (lf 3375457)) (node (node (lf 57727112224777) (lf 9150485880549023481910) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 828752495416639524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 110621361578709332567638062) (lf 1080971123556745246)))) (node (node (node (node (lf 1138823) (lf 107214866432046) (lf 1138823) (lf 1138823)) (node (lf 15906201765) (lf 8855355999663247949896) (lf 15906201765) (lf 15906201765)) (node (lf 53331750412305) (lf 7674674288259443916838) (lf 53331750412305) (lf 53331750412305)) (lf 7584194665)) (node (node (lf 13624270987) (lf 900799095143464976) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 639585917903945736) (lf 33538930286629) (lf 33538930286629)) (lf 2023635) (lf 1121531563521933496)) (node (node (lf 1220629) (lf 1008893184392364062) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 936825693676208140) (lf 69823216705591) (lf 69823216705591)) (lf 1827023) (lf 3408175)) (node (node (lf 10551960982613777367054) (lf 1117024657037197352) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 119311039013061) (lf 101166210285606) (lf 119311039013061) (lf 119311039013061)) (lf 66527500509225) (lf 3252619))) (node (node (node (lf 2483200005) (lf 1335348) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 131955623329876) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 1071950177185005610) (lf 114912858316945) (lf 114912858316945)) (lf 132506789224625)) (node (node (lf 1171471) (lf 7527172381168909221904) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 6125057697579801018376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5973286937) (lf 1148555360443678942)) (node (node (lf 10268893319) (lf 9150485867354883948574) (lf 10268893319) (lf 10268893319)) (node (lf 140200551866527) (lf 747675607495917582) (lf 140200551866527) (lf 140200551866527)) (lf 1925349) (lf 3244349)) (node (node (lf 1466531) (lf 13690830894) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 104465550524466) (lf 13893214411) (lf 13893214411)) (lf 1117024664621465800) (lf 107212047761424))) (node (node (node (lf 9597689991) (lf 13087752250) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169894) (lf 936823495659749384) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8265082710607389065360) (lf 8781587025672157134898) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1117027414004498644)) (node (node (lf 927828394321764486) (lf 139647641436176) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524279136309) (lf 6567833598545164107784) (lf 66524279136309) (lf 66524279136309)) (lf 1007643) (lf 3514795)) (node (node (lf 101715094462613) (lf 113254932529192) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412128261) (lf 8781532962685419290638) (lf 46734412128261) (lf 46734412128261)) (lf 7047258149) (lf 3244369)) (node (node (lf 57727112241189) (lf 1008919572671742004) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960662733) (lf 134155988795496) (lf 130306960662733) (lf 130306960662733)) (lf 16175177963) (lf 918841536568459288))) (node (node (node (lf 79791760605864921497911300) (lf 15033720928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133603213631667) (lf 122608700391484) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 1071964470836232252) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 97316511015049) (lf 8265060162915189489688) (lf 97316511015049) (lf 97316511015049)) (node (lf 33539064487979) (lf 1062924286098374664) (lf 33539064487979) (lf 33539064487979)) (lf 9224371956932425629850) (lf 3440927)) (node (node (lf 1269899) (lf 1008908577555300392) (lf 1269899) (lf 1269899)) (node (lf 15503794375) (lf 801722101559345172) (lf 15503794375) (lf 15503794375)) (lf 9003074085041038983332) (lf 3490145)) (node (node (lf 57728185999369) (lf 116560447045686) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 855774093315112996) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735759) (lf 13086605352)))) (node (node (node (node (lf 1204363) (lf 131954482479150) (lf 1204363) (lf 1204363)) (node (lf 15906250893) (lf 136352864600136) (lf 15906250893) (lf 15906250893)) (node (lf 44535388905489) (lf 1044926379994873894) (lf 44535388905489) (lf 44535388905489)) (lf 7584161873)) (node (node (lf 9887797105876965343236) (lf 9664004112) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864357) (lf 8781289765007005958152) (lf 64325255864357) (lf 64325255864357)) (lf 2023623) (lf 8523833403)) (node (node (lf 10268876947) (lf 1144001175226744862) (lf 10268876947) (lf 10268876947)) (node (lf 34638307647519) (lf 1098955282677465100) (lf 34638307647519) (lf 34638307647519)) (lf 12986944728738600517712) (lf 3211569)) (node (node (lf 105014031999119) (lf 1144050653250650152) (lf 105014031999119) (lf 105014031999119)) (node (lf 128106595131529) (lf 97867943788586) (lf 128106595131529) (lf 128106595131529)) (lf 108807751488355205353373736) (lf 3187075))) (node (node (node (lf 10000343173) (lf 918841538581725238) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 9372026976508780085344) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353743) (lf 855780690384879664) (lf 132506252353743) (lf 132506252353743)) (lf 1085497268139327664)) (node (node (lf 25840603750407) (lf 109960827043856) (lf 25840603750407) (lf 25840603750407)) (node (lf 101717107859607) (lf 6272640657369000624136) (lf 101717107859607) (lf 101717107859607)) (lf 16711885013) (lf 8523817073)) (node (node (lf 10671546503) (lf 116558836432926) (lf 10671546503) (lf 10671546503)) (node (lf 12752191664) (lf 9002803819577788989454) (lf 12752191664) (lf 12752191664)) (lf 1925351) (lf 3293509)) (node (node (lf 125355399856260) (lf 15033172014) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 127555697705016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742763) (lf 878304191582781456))) (node (node (node (lf 10134610055) (lf 1008916280780783688) (lf 10134610055) (lf 10134610055)) (node (lf 26941189333009) (lf 116008006680590) (lf 26941189333009) (lf 26941189333009)) (node (lf 8855446076609772716176) (lf 1062950674377441336) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 134706416615636)) (node (node (lf 26939175854093) (lf 86871619387416) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638497305) (lf 7674638242969750470664) (lf 31339638497305) (lf 31339638497305)) (lf 1810635) (lf 3244301)) (node (node (lf 119309428007049) (lf 136347495284776) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747322053) (lf 97866467393556) (lf 117111747322053) (lf 117111747322053)) (lf 7852564549) (lf 3359063)) (node (node (lf 31338833174537) (lf 15033172020) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 8560036937906308562980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1080994218402152652) (lf 13087473688))) (node (node (node (lf 7379382255801213173892) (lf 1144046259834699888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089973376418857106) (lf 129757338239036) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 1071971067906097212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929)) (node (node (lf 114908697043081) (lf 116558433779736) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911211163) (lf 8560226073697495678984) (lf 105015911211163) (lf 105015911211163)) (lf 6241820749) (lf 3195173)) (node (node (lf 12550660251) (lf 1008916274136809512) (lf 12550660251) (lf 12550660251)) (node (lf 1646665) (lf 882786895388966932) (lf 1646665) (lf 1646665)) (lf 7449927719) (lf 3211625)) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 1062939679261163556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144046262788374734) (lf 102265520603176)))) (node (node (node (node (lf 1597587) (lf 100066497314868) (lf 1597587) (lf 1597587)) (node (lf 129754184630412) (lf 131955086458956) (lf 129754184630412) (lf 129754184630412)) (node (lf 62128917192777) (lf 8781505954281794551846) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107217)) (node (node (lf 1155211) (lf 9664053264) (lf 1155211) (lf 1155211)) (node (lf 64325524299797) (lf 96766150443016) (lf 64325524299797) (lf 64325524299797)) (lf 1777753) (lf 16846315707)) (node (node (lf 14295408773) (lf 10603626526) (lf 14295408773) (lf 14295408773)) (node (lf 12819325111) (lf 97866064740366) (lf 12819325111) (lf 12819325111)) (lf 123709958095056) (lf 3408183)) (node (node (lf 999903581552427150) (lf 426030) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128107668906121) (lf 97868346441776) (lf 128107668906121) (lf 128107668906121)) (lf 136905372803301) (lf 3441023))) (node (node (node (lf 11074117765) (lf 12214362166) (lf 11074117765) (lf 11074117765)) (node (lf 34637770743823) (lf 139654083887216) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724066449) (lf 1062946276330930224) (lf 114912724066449) (lf 114912724066449)) (lf 16577880243)) (node (node (lf 87420906365063) (lf 8855364976076177129488) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010591510958326464662) (lf 7010510420318724866056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101272217) (lf 211114689233008)) (node (node (lf 1253401) (lf 9150666011339979096094) (lf 1253401) (lf 1253401)) (node (lf 1507504) (lf 882783596854083598) (lf 1507504) (lf 1507504)) (lf 1990891) (lf 3424585)) (node (node (lf 100066766635142) (lf 17046683694) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 13959299132) (lf 44535388872717) (lf 44535388872717)) (lf 16846282987) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 927853686511222860) (lf 13356032135) (lf 13356032135)) (node (lf 11216124826914795094032) (lf 122606552842276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728707) (lf 9003056044246666379320) (lf 1728707) (lf 1728707)) (lf 8121147447)) (node (node (lf 44533509398543) (lf 1008889885857529880) (lf 44533509398543) (lf 44533509398543)) (node (lf 12416639129) (lf 7674674271766769500168) (lf 12416639129) (lf 12416639129)) (lf 2056415) (lf 3227925)) (node (node (lf 7969822186296669536392) (lf 131948911951912) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7822338331541218279556) (lf 6567779561946705330196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241477) (lf 3539287)) (node (node (lf 26940786647049) (lf 1144050653250650164) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 8560081973902582349860) (lf 61028331806735) (lf 61028331806735)) (lf 69826438324271) (lf 878304192522305566))) (node (node (node (lf 900803498022609028) (lf 8264825971336519286800) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339638579221) (lf 5460875831733246869512) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 1071986461069115452) (lf 729111) (lf 729111)) (lf 113643491687329514818043960)) (node (node (lf 7674638247921714299016) (lf 9371954879332323426328) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126004372998078618) (lf 9003056017858387312648) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 14832804045) (lf 3162407)) (node (node (lf 14765211796) (lf 13690830888) (lf 14765211796) (lf 14765211796)) (node (lf 57729796874249) (lf 91270471270436) (lf 57729796874249) (lf 57729796874249)) (lf 16040911015) (lf 3195245)) (node (node (lf 10994736881380117200906) (lf 113262180548666) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 6567833615037838524454) (lf 1712209) (lf 1712209)) (lf 62129856946281) (lf 123156241842216))))) (node (node (node (node (node (lf 1138821) (lf 1335336) (lf 1138821) (lf 1138821)) (node (lf 11879669901) (lf 136351925076026) (lf 11879669901) (lf 11879669901)) (node (lf 53331750412361) (lf 6789203551122010554406) (lf 53331750412361) (lf 53331750412361)) (lf 62129856913457)) (node (node (lf 11476770955) (lf 8264852992934283558928) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 6493893499862860808200) (lf 29140480991253) (lf 29140480991253)) (lf 1777863) (lf 136905641107641)) (node (node (lf 10134659219) (lf 86864505929758) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 792710504258076684) (lf 1564735) (lf 1564735)) (lf 1040479) (lf 3457321)) (node (node (lf 10551960965571011592206) (lf 1117015860944044072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035271) (lf 134151425392676) (lf 128107132035271) (lf 128107132035271)) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 4630585349) (lf 123158389325876) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349391) (lf 139651802185806) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858317001) (lf 936842186350624810) (lf 114912858317001) (lf 114912858317001)) (lf 132507057856721)) (node (node (lf 13758505101) (lf 100065222246416) (lf 13758505101) (lf 13758505101)) (node (lf 93694038668630720082395158) (lf 114358336749576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510288969) (lf 115457101795695841518534718)) (node (node (lf 3691241495) (lf 9371783745845017919518) (lf 3691241495) (lf 3691241495)) (node (lf 17114325151) (lf 134149948997646) (lf 17114325151) (lf 17114325151)) (lf 876647) (lf 3391803)) (node (node (lf 1351843) (lf 13422362670) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 130853695766576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1117024664621465828) (lf 878285499884830736))) (node (node (node (lf 1006706695) (lf 954870335869190202) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 122604673794056) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085524113) (lf 828760191998033970) (lf 123709085524113) (lf 123709085524113)) (lf 13724904574675183108148)) (node (node (lf 7600770206283894702214) (lf 123154966773776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515577) (lf 765686707470549000) (lf 1515577) (lf 1515577)) (lf 761883) (lf 3227907)) (node (node (lf 10330573028832560988168) (lf 102258474074152) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1663171) (lf 1098956382189092878) (lf 1663171) (lf 1663171)) (lf 1597603) (lf 3440975)) (node (node (lf 26940786663461) (lf 12482723892) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 107764890763326) (lf 130306155323595) (lf 130306155323595)) (lf 1639371844329750628) (lf 878301993096364056))) (node (node (node (lf 40133852274697) (lf 14228676692) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 122607358148656) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632900) (lf 936856480001851452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 10035389090457605750792) (lf 102264782405656) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1531963) (lf 882780298319200264) (lf 1531963) (lf 1531963)) (lf 2056395) (lf 3522841)) (node (node (lf 3959676955) (lf 1008906378532012072) (lf 3959676955) (lf 3959676955)) (node (lf 5302198343) (lf 747678906030800916) (lf 5302198343) (lf 5302198343)) (lf 16443547845) (lf 3408225)) (node (node (lf 31339370061833) (lf 109963377180726) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644899552838074382) (lf 7674674287159932289060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 110621361578709332299202606) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 109964249595950) (lf 1204359) (lf 1204359)) (node (lf 15906201741) (lf 8855365006862502707272) (lf 15906201741) (lf 15906201741)) (node (lf 62127843434513) (lf 855775192826740774) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695729)) (node (node (lf 11476885643) (lf 918813493921382416) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 7010402333927667777544) (lf 33538930286613) (lf 33538930286613)) (lf 1728663) (lf 1121531563521802424)) (node (node (lf 46732801155093) (lf 1080950779504033822) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576082975) (lf 1044912086343712780) (lf 34638576082975) (lf 34638576082975)) (lf 2089183) (lf 3457327)) (node (node (lf 86441664369572064459407374) (lf 16107044904) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107132035269) (lf 11140562982) (lf 128107132035269) (lf 128107132035269)) (lf 108807751488355205487820840) (lf 3375481))) (node (node (node (lf 4630683653) (lf 1597492) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 136353669906516) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085573321) (lf 1098971775351881770) (lf 123709085573321) (lf 123709085573321)) (lf 1085498367919587504)) (node (node (lf 25840603766799) (lf 7600959357463881646096) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015777091763) (lf 6493992579054663139336) (lf 105015777091763) (lf 105015777091763)) (lf 8120901657) (lf 1148555360443547838)) (node (node (lf 12282175639) (lf 109961766567966) (lf 12282175639) (lf 12282175639)) (node (lf 140200551833759) (lf 7010510423617259749390) (lf 140200551833759) (lf 140200551833759)) (lf 1990885) (lf 3350935)) (node (node (lf 1351717) (lf 13825065006) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 127555295051826) (lf 15772262603) (lf 15772262603)) (lf 1117024664621449416) (lf 89619861766160))) (node (node (node (lf 10134560903) (lf 1144021520219095098) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 1044957718224109576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8855378520966094717072) (lf 882806686598266936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 136355885498596)) (node (node (lf 927828394254614662) (lf 711652306692849688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772715033) (lf 792708305234821128) (lf 31339772715033) (lf 31339772715033)) (lf 104576584825608356753915930) (lf 3547567)) (node (node (lf 101715094462601) (lf 116553870065704) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 8560226076996030562318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852630117) (lf 3391829)) (node (node (lf 31339370061863) (lf 13825065012) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323533) (lf 6494001601647080685604) (lf 130306155323533) (lf 130306155323533)) (lf 16175177957) (lf 954870333587488792))) (node (node (node (lf 110511187370119) (lf 15033172035) (lf 110511187370119) (lf 110511187370119)) (node (lf 837769598262853778) (lf 127557509644348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406084) (lf 1098986069003108412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783927)) (node (node (lf 114908697059465) (lf 8855355973274968883224) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576115755) (lf 1071931485487333384) (lf 34638576115755) (lf 34638576115755)) (lf 1810525) (lf 3473695)) (node (node (lf 1532059) (lf 1080966172666970152) (lf 1532059) (lf 1532059)) (node (lf 13490512007) (lf 9002812830075578630164) (lf 13490512007) (lf 13490512007)) (lf 1892455) (lf 3514795)) (node (node (lf 89462576903014139050622984) (lf 9150593966940080570422) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 131405532717199) (lf 882795691481989156) (lf 131405532717199) (lf 131405532717199)) (lf 140203773452495) (lf 13086654504)))) (node (node (node (node (lf 1335435) (lf 1335342) (lf 1335435) (lf 1335435)) (node (lf 15906152589) (lf 139651399532616) (lf 15906152589) (lf 15906152589)) (node (lf 62128917192781) (lf 1062940778772791334) (lf 62128917192781) (lf 62128917192781)) (lf 7584161841)) (node (node (lf 1207006482449645572) (lf 918813493921431568) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64325255864341) (lf 9002650693891923230728) (lf 64325255864341) (lf 64325255864341)) (lf 1630359) (lf 17114816755)) (node (node (lf 14295408787) (lf 1008893184392413214) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672815) (lf 666610814203101198) (lf 69823216672815) (lf 69823216672815)) (lf 1013431976714764496) (lf 3244337)) (node (node (lf 999886538786652302) (lf 17046683688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107668971721) (lf 11408998442) (lf 128107668971721) (lf 128107668971721)) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 11074084997) (lf 1008913531129298998) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743847) (lf 136354475212896) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573265) (lf 882802288551755824) (lf 123709085573265) (lf 123709085573265)) (lf 8255348851)) (node (node (lf 43433863667727) (lf 7600977371862391160848) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 6494001586253917896712) (lf 135802102669479) (lf 135802102669479)) (lf 14564368537) (lf 8523817057)) (node (node (lf 12282224791) (lf 9150593953745941037086) (lf 12282224791) (lf 12282224791)) (node (lf 1556664) (lf 828740400788733966) (lf 1556664) (lf 1556664)) (lf 1990887) (lf 3342661)) (node (node (lf 30239724216359) (lf 1117024657037197358) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 134152767569976) (lf 1679437) (lf 1679437)) (lf 16040960235) (lf 900827137522073616))) (node (node (node (lf 11208351879) (lf 1080973874818842696) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688721) (lf 14161362986) (lf 62125695688721) (lf 62125695688721)) (node (lf 696403) (lf 1071957873766400056) (lf 696403) (lf 696403)) (lf 136355885383892)) (node (node (lf 44531361898509) (lf 1008889885857480728) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279119913) (lf 8560081958509419560968) (lf 66524279119913) (lf 66524279119913)) (lf 2056413) (lf 3326221)) (node (node (lf 828746454143238280) (lf 376872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111478853765) (lf 101165002326036) (lf 117111478853765) (lf 117111478853765)) (lf 6778560549) (lf 3408215)) (node (node (lf 57728185999399) (lf 1144037459110920244) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 765702100633337892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999) (lf 107212987285534))) (node (node (node (lf 900799099506311300) (lf 16644595832) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 130856849883196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729171) (lf 1098992666072973372) (lf 729171) (lf 729171)) (lf 8121131113)) (node (node (lf 114910844559501) (lf 8855446045267516456984) (lf 114910844559501) (lf 114910844559501)) (node (lf 138001528610987) (lf 8707800026287440527368) (lf 138001528610987) (lf 138001528610987)) (lf 15101305045) (lf 3227941)) (node (node (lf 14832279693) (lf 1080973869248479272) (lf 14832279693) (lf 14832279693)) (node (lf 57729796874309) (lf 936830091722719252) (lf 57729796874309) (lf 57729796874309)) (lf 16040927463) (lf 3309929)) (node (node (lf 10994520702000933650442) (lf 139650191573046) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092566125297806) (lf 1071946878650122276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144046262788341966) (lf 107214866432040)))) (node (node (node (node (lf 7158066364012550996100) (lf 109962102112308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753781928076) (lf 9372026965513663807564) (lf 129753781928076) (lf 129753781928076)) (node (lf 53331750363153) (lf 792726996932493354) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107185)) (node (node (lf 13758472331) (lf 900799095143563280) (lf 13758472331) (lf 13758472331)) (node (lf 64324987297813) (lf 101164197019656) (lf 64324987297813) (lf 64324987297813)) (lf 6510288981) (lf 16846250171)) (node (node (lf 954846693886673028) (lf 8264961087021922041886) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325087) (lf 101164599672846) (lf 12819325087) (lf 12819325087)) (lf 123709958062288) (lf 3424567)) (node (node (lf 8191210140077751713934) (lf 1008906378532012078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769540) (lf 11811651632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789388489) (lf 3473791))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585067) (lf 139654620758136) (lf 61027123585067) (lf 61027123585067)) (node (lf 132506252353741) (lf 1071953475719888944) (lf 132506252353741) (lf 132506252353741)) (lf 16846315699)) (node (node (lf 113810124972175) (lf 113259361976336) (lf 113810124972175) (lf 113810124972175)) (node (lf 9076653869361651925158) (lf 7674593206973476683784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16711885001) (lf 211114689167456)) (node (node (lf 10330428896601853558792) (lf 131951999451166) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 565315) (lf 936826793187835918) (lf 565315) (lf 565315)) (lf 1925315) (lf 3457353)) (node (node (lf 126456052375714) (lf 1008906378532012084) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928820162573) (lf 15570108476) (lf 59928820162573) (lf 59928820162573)) (lf 16040943819) (lf 1144021517400522768))) (node (node (node (lf 7305658333200028598407) (lf 1080976073842098252) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155862660497424) (lf 1044957720103157796) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1990867) (lf 936853181466918972) (lf 1990867) (lf 1990867)) (lf 8523800631)) (node (node (lf 26939175837705) (lf 10200924184) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622839) (lf 8560117987306438590472) (lf 16711622839) (lf 16711622839)) (lf 1826971) (lf 3375385)) (node (node (lf 972878684850667656) (lf 136347495333928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8412634141899923931268) (lf 6789140490831622602772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241445) (lf 3391835)) (node (node (lf 57727649128485) (lf 17046683700) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 6789203550022498926628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826438291503) (lf 900827138461597726))) (node (node (node (lf 1006739467) (lf 8855121781696298680336) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 78074452492296) (lf 64325255864371) (lf 64325255864371)) (node (lf 581655) (lf 1099008059235991612) (lf 581655) (lf 581655)) (lf 136905775554745)) (node (node (lf 936845489248256140) (lf 131951596797976) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1126004372998013082) (lf 639588116927201292) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1810645) (lf 3211559)) (node (node (lf 14765211788) (lf 1008919572671741992) (lf 14765211788) (lf 14765211788)) (node (lf 99135754527527676485877828) (lf 97867541135396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577781927) (lf 3244397)) (node (node (lf 12550758539) (lf 116560715481146) (lf 12550758539) (lf 12550758539)) (node (lf 44535523156041) (lf 792724797909237798) (lf 44535523156041) (lf 44535523156041)) (lf 7584211053) (lf 123158389325864))))))
set_option maxRecDepth 524288 in
private def p19809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153e2bc85488a7b17f41a9453586de007a292c1ad001e09ca291c1ad0a6a14f40e2800f04ed0f0637a840904b50ee60068015038a14dc13b43538b66171a0fec4b30935070e30d85a8837301740e141a58086326a0cac68d09121a4a089c61704b504463cd878e820b0c942f841038a7a17c204bc195018902062e184ec80432ba40d28afb0102025c010803d14f601145798041153206e45268a4b060a11942aa833f0e5a1b2436e87330f160444089835106a6191c0818105095a0f041dc8637099e1d840a381fb8d9e1b9a0fbc1a70aca06d204bc097034e06d42af856515ea18d457b809715aa183c0dc89d881031b1453d81fd0a9e148c292820d159607dc04081fb0e121b0c3948ae903720c122a7c1fd0aca069c2a781b486c70d0c1b1454f95d2069457d81b9008a01045798a9908ca0c1439686c90f1619e432441fd8ee22ba40d28afb15ee07f43628a7b0372069c579854f153201040da46fd8aee16a2365c5770b4d153e1e1802b067e153c232830506a6282c39646c5834e00f410b81b503fb2bdc0dc809715aa157c57a860f03d218d44ae41a583fa0694106820b14f62bdc0dc877115e60f4c1e1899888131e5c38a41fd834a025c56a81a703fa0b9c3628abf0812070400680570bee2a4c11a8af88d8b025c56a81a7045e08b457c8a93011617da204c09715aa069c29a857d04062be4045823515250c060de81bf001a14d410141fd834a082c2b4820d034e06d453d8af7037201140208af307a60f0c4e1816f02f106962b48097034e069410e803d036906965658569034e2ba40d282e705da2b6450c8009036907de565809715aa244411381f700ae2a4a0d2c21714f62ba456581a50ad206e40d381b5000a0c040fbcacb012e2b540d38911045207042be8af88373069c0fe81b905ce07dc0da80090d8a2bec2048a19041a2b6456582ed15d11b160d381f7036a010454c829d15d107de0fe81b9034e15942b481f715f62b2c57482ed05222b6456e82e705d62bc4157827104de18ec0848afb053a2a622dac109143116c63658780844b1e5437e41fd834a2b2c10681f7881216c457d41b98ee22bcc04b8ad5034e07f42b281b5042e0834004800b004201045748a7b15962a64040829d051e0a0c57d8add15b218ec13982a1044a0ac40fb8abf0e121c2c36186c50dfe06e432781d30d0a2bd20fec77115e6069c57b840915f616d42d88acb129606d4010803d14f602041e181fc9297102457d85b115962bdc2a7809715aa069c297855f15ea183c5748285053a2b6454c8c8d19061dec11286c30e1207da3b8c1a7008a2b222dac40915f62bdc2da8acb0b632bdc04b8ad5034e082c5748a7b05220a1414e8add15b22a6402081b50a5e157c2b58c8315ea2bcc1e982b1055e0f0c55f894b15e1102657b809715aa069c2b481b50012002c010803d008a010453d8af307a62a641e18771081216c42d985b515f22b2c574828f05062b7456c863b143209cc2a482f3056215dc5788abf15ea252e0e9822b12951dc63b88af688132bdc2a883c3067e15a404b81a70b921dfc364873306a6118c0878ae9051e0a0c56e8ad90c761024139868505c218d447747718c262b52380c6c90e0108965658ad51222089415c8af087b3096c0fcc6fd0f2a1c4a0fbc1f703f229ec2da821715ed07de04081f6837306e42b785750ee2152457c83c30b6e2bda180c081060207dc1ec87288b970d0c022856b06bd0f663ca870887a70f6426a83d2812f069c1098211040a2bdc5748a7b1596025c2e58af3159315ac0da4ac38e96060255ec4b30da713fc23941fd83fa1b4c3844a0b8f1a1cca2e5c21114f600ac1098af70786154419f8ae9040a2b2c04b80810b6a06940d381b50a5e15a457d85cb0ef61dfc36186c90e121ccc0fe835305ce0bb42328ad914162a62369c6c30ee1025e04085b5034a069c0048021008a01045798a99067e15441e180970da61b5436186c90e121ccc0fe835305ce0bb42328ad915f6286631d8274941f1dfc37bc78d0ded283602b81c09417042413a47718da6025a294c6c90ee214a228cc4f709621462457c5350ba922b636c80cd8f361ba2065c0cb001a0332204c63b0ca5100e20188ad0812104c1ff88bc8807282c20488b1080622ba505ca0b141a10145074a0b8836103c50548ad884210542058a18881322dc45c840911592ad655e8ab5158608ac5644abd95a22af41128ab695a308dc1118ad0925b022c2dd82029257099c05180fe8b5f16bc485892d0b1224aa49ec47f02891cfe3c3873e92232afc56a8223159502f605e8c9c8b5f16bc4888587121d16be2c5858d127916b62d7852b0b592ace0e981c7156532862858c9f8976146a64ec169032d32562868c94870b0e4c1c2849a8d3f17042f943a98d3e1a742a443a38752121c1d14c9b868611b42b38362993316fc2de84ec8e9705ac0b6801e8b2b13040af45938f321d3a290c5950a42164a1e2c3ab07891b36366874a992f14341b583ad084e0fd264ac36b07f1324e34d86b099231a6c31f82748bef170410145f58bee14d42fa4c8f828e0bee374879b0dbd0586261815e82af0584245815685f30bec27582f8991b16d42e34c8b82ea0662644c26b0555321e092810f028932160b481988113049c0c44085810a02242764c83821209ca640c1a10365) (ReplayFast.packedGroup 6 0x4ca65dc0a10305323627d851a990f04c400f46578ace0d7a328c6570a5e1942579c4bb0a3d2ace27d851c8f33320420482608f2f132c1f0410b8262042a3cac66f0d5d1e4e2ae835e87bf0eac1ef478d80860d7a2ecc5d907bd13de27b851a8f130b3c680478780a6126a3c2c5610ac61a2c24a839e826704cc00f47838a0a34123bec65f19bd1de62558af28edf12946434763853a33ca3a1c4310e851d7e2818cba8367155c0d9453d8a223232180c1ab06010d3e2a5853c83770744559418b8a12062a0d1c1a303750cfe19f834e86a30cfc1a843e18a0a0f82235c45708d5119e22b8466831f14240c741878a12061a0c6c50903191a9e28386a687cf14141f343e58a0a0f921efc50507bd0f8e28283e28e731dbc39c40038f1a000a395c7970e551bd63cb86f48ebb1e5c3be46db8f0e1b6a383c7870e0d1c163c987048c731e6431c44cf8f32133a3a0c7990e811cbe39787848eb71cbc3bc47378e5e1cda368c7630da10da63ca83688eb31e543c146398f1218e2267c75f099d120e3ac84828eaf1d7424147398eb6120a363c75709050da639c836880071b1c0014d15824e062628481889a2712ac28ac5030a2934460b48d0f825606624ccc50f1331339e2618ce684df06b4137478188b61e0236ec1a90db928360d48a0c817b144405e4c9d8a223272496c1ab125928660d68a1899a715f434f4c938a1e324a648c1ad192117de0d585f6836b069c0da435b86860d6a1b0c34306c1190622f86408217118408541c58352071228ec50b0a39146e285851a8a2f142c28b41c1835207020dfc1a9037d06f60d481bc88eb116c23a447188b611c21dac34707690d761a1835c86bf0d0c1af43f58a1a0fd228fc50b0a3d080e0d5820287ef14341fb43f38a1a0fca1fcc50d07f10fee28683fa8d5b143c35646b18a1e1ac213ac1ad04e909de0d6827684e706b41394271835a09c2641c1ad19050676288819c832f14440cb41998a2206620cdc51103351abe28786ae8d67143c35943298652334a651c66919451b0e0d486c29a1b007c564812902b1112e27d850b0895342e01c83d09a1302940bf419f8a22067a642c5111909341e28080a502f534160c384cb07c1340e007811e9a0304943c5c4ab0a06051c658878a994f048c6534cff8b461a2a67ec03300e533ee29b85a6933319b44cc4cf989fe028408e817a99ef13fc0be817f023a045c04d801e99eb14341b5849a99e70a5c14f8be499e306dc5c741738a2205ca677c38b093533b62af85a88f231e4433e4ceb8a12048c0c44ce9871201ea39ec7930e79339e33382e10d21339612a81b71711338e0a4873a88d3115c234470f8f0e1c3c1274ce18cc61a3a156c6ed0e3e0ab2656c5590a91050e09181428f3701940a3432b8a1e0caa044c509062a02223a1c36b195905263cd8742827f052423e813e99bf0c5c66b4ab580d62ad21aac45b06a9337633285970d15336e28786630d5d336638d876499af06dc1564cd58f0e1c3a669c511026e05d40cf42bf8712126a15ec2bd09320afa398c1230e61334608d812f096e056a667c4d709b20bf2399c5110e65331e2858cc6999b0fb40654add89b2134456e4ccb80e216523c8c5930f213326134833c957b116c55e47278f321c9a38dc79b0e35331e25e851a959713fc565411182221c6a3aac79b0eaa120a662c6690cda1522369c45b0da5330e28584450972145a660c281170132fe3cf87498f0e1d22644c067028d0b3632e82cd1911112e225851c99730c9c288869b19721aba578c16915e10216042801e997b199c3474c8b8a22322a65dc4a7083e145265cc4910932322e18f8c8a996f2ecc5e28295170532d637682ab0e3f1e4c38f4cb3828632c63b486e38f261b8a657c6650cc21522656c5ed07e532ae28783270d5e13ac0cc4ca9824a0c2c6534af38a06059c28a87650f36048c1878af295eb143c1938c848dd32bd43744ca78956140c0b38c9b0311329634c86970a91328e22f86970c81327e1208c3e88e7116c239446f88b611ba3b6c76f0ed909be084826e99370bec0a14c8d826a01f61b7849a80f701ec002807c929716744a541c38aee15640e14afb8bd217ac2a44af98986056a57bc2cb05552bd63cd876495e71ba40c44af18a220c8c56ec137033102f609a80bc82e705cc05c819694f713ec0be4731894a115c53d47258e621c9256cc66715ab12fc2d1869095a305d42888c8b05fa04c409b82729597046c0be4141828e0a3c0a04733865204dc645432b86561cca564c119022a007a55fc50b09f6327a54cc36b074d270e26182e3138529ee23581430e9f1d3c3cc86e0949b1a6c3318a4b8a1e0c8435749c38256056a4ccc5770d59252e331850f0b2e152434c85e90d59244605880e68de31dbc378478f825e19bc16045198a1614623c5c4ab0a2906ce01881b28f0312cc27f847086ab13f41aa84708ec316042bf849a8e6b17042f847338d3619bc35741b9835216040dc46e58ede1b92385c5590b4d1c262ad85a68813102437a46dd8af61b72047c08f09d90ee60d683b88dcf12fc24d46dd80ae07122dac1ad0b691b3e2db821e8d931ad44ac46c5835a09ba361c57b14191a4e062805509351a362bb85f08cf3047c27f817e8c9306b431d82728c8f06b431f82728c6f1d8c39a460f8ab217522aac2250de5)) (q (ReplayFast.packedGroup 6 0x2134331882f00160074009883f027609ac165832702d22ea4359819b0d0a21fc0da8b8b1011393e1718af89c9b0b7c3474d7d9afa062258ec0b11639392e438854887671aec43840bb81760ecc1fa45b99a1a17542dc86ac9c9313ec6634e47948e299a722c39507a1205e40b88190a91245648a89969adf19042a441f9809607e2521c0f31add29065208a429c87374c2c74e418566297e2bd81be949f059c6754a47948e077452e4a419482293c0ee8a5e9483077c5204e3f873601da534cda3140d296643c86b710e1290e52c8a4303ca29a2528c0b114a136266c488ca948307ac5204e3d8afa06fa71dc6b7137538e602b81bc8b9316cc2e44e3794ba299c0e38a629c6b00d403b4e338af638a2718c051038138be02881bc9c5b0144715c57b038124564c986b7131124264848915062a25aa484c31b062e2422714c1c100261522713c0491c3d3896028857d0381388e2868511009a033a303c6070ae21642710c04b048e387a236c46d19f1387e2ba81a29c3b1adc5194e1b811617da70cc7651ad7127c6b54e178eb61c0a70ac57d1419384e261869085530a3c1498bf8854f0aa424082a69c2312fc26180788297052c6d04e0f804a3202706c0291901382e025857303f308b412e81f90345382605181789c0f0d9c20383e0897b12f40ad4d0d8b6e1752683c04f02962eba67cc3950aba00e41b046e98ab21584345447388f211fc28a86e90311026e08d84ff096e11c4239856719f205ec683809b06be01c468681589c0b080c04382209c0700e42ae839506bd2ade13285f0955f046c23848018d762002556c269067123be47781df03a607ac55648ef91de07940e68ab691df23bc5574e018bda113431a4dff95522e440e58b84975f00d403c4b8b96fe2e2c0e68bae9bfb0fd42f94dfb839a074c5ec4df98c361c2a6fbc41d0822217a3b3c49f0ecd37d66978d7d893e35f26a0c263067123be0ec8bce90ff15f46a045798af219ca43dc87b0832108c477487b90fe105c43d43e387c6131626285149be71ac4359866d1949030e06180c1003d37c62268def8c6a0fb43174ded808201142384deb8a7214fc2f94de98a5a17ca6f3c4ff08dd379627f817c9bc713fc6d64de182de05fa31fc2710c7e18f43574ddf8c9e159c2384ddd89ae136417f435589660d525cdc227046a2e6a5c9c22d1725376e1938338997713fc08e8cba9bb305a40bf4d2585fe349417c4cf78e9633da0c1ccc50d6505e60bc84d90305375e04180c88c6710c42f686329bab14bc1384a4b8d36292a6e9c75b0df5374618f8338817302e42fb417582ea066a6e7c449125d37364738c8711a9372e35b89049b9302a400f417188920402085c1710215371e1858127059a059c39186f1031d04c60988c8a9b8b04c46424dc382d205f26e0c8e504d6239a3bbc59100da1b443bb4dbf87da11426dec8fb0d7623fa6ddc0090c91321e16685d99b6234ba27cc135190d104e20983ab06ce1762220c4f9088136e6690851b1b6f12242458caa9b6b36d44664d2189b2135c1938d211b6536d635a88c89b670c9c357443f89f210fa28fc4b9088e147a3c8c73f090511ae251879108d51106220851c859b049c1664db18de21c8a6b9cd73031d36be0b5817c9b5b05bc0be4dab81460882166c30b0599326e0938c9b1a2936a6067843701891b5637b86d49b4f135c3574da58916146a6d1ca090d6e280a6d0c1070275340e0028d02924f0c541848317124d367e0038015023d1cc627887309b3b02ac1104d9b8246326c6754d939b2636526ccc04306c5365e21886329b2b13d42354387872e0e1c24d4d8789e211aa6c2c9d713a21ad44e94d819b0e36041428d849b271c943a94d91824a0b326c3cbc51b0e2ec26c7c34b08d1363632288a29b1718ec6414d89919a1adc4634d8785022e1a6c2c29b16fd36066c08baa9b0710d428e4d8185122e0a6bfc2010a9100ee01d811e887f10fc28e47818c8a23d21abc357023a1e0256cc2df15b135f63748d6a827f019409f4d7b897e168c1cf4d79800e01d265ec2df197935de1fa869e9aeb095c0734d739a320f923cdc2db0f3535c638d86de9adf014467e477989e610643bc4d6d868e13b26b0c31b1ac135ae27885149ad317b41f94d678696319a6b2c2df0d5e1acc67086910d321a5c2bb855b0a91358e18a8d61815e06326afcca50d59357603281f09ab70c3c0c54d598cde17bc6a9409f800e027a561c69b05f9027e280809f1585355e05881869aab14042764d53864a32943574d2b82ce34aa6a8c0650f11353e39b86fa9a9b158c1af4d319a62061a6a5c12d00ed3526097815e9a8f0dac1f94d45807e0d726a1c0b103150f7e1b383de9a83015c0e24d3f8dd2145205ec12b02e602f45644d3d8cc61ab269dc26d0c8134e620c85149a6f12640af4d358e921daa699c12b02bd1d9e23585930ece1452698c47f07c134be18581671a2934360968d0c9a5b0dac22844f7896213da197c32f033134ae1898cea9a53049416581449a4f00fc1af4d258c7e320a3a3c6e30e8d348e0618c9c9a4312640cc4d1f8972146a68ec04d00e90cb61968d1b8d361aba68cc7490ddd330e27d8cc29a2f05d40cf4d05806a01d23a3c6ed0e8e1e0a680ccc50d590fbe64c83ef076933ce1b583f499bf0494165814682730d9c1f041338272) (q (ReplayFast.packedGroup 6 0x1ae451f4373875a0dca76fc0651dbd3b862118d508f1301ac3c44edf859e051a3cbc01300320d1406283f48b3f052406680b10b3306340c5847f0f2d02ee21980ba87ab167c1ea42d989520b621eac5990a910ebe2e883d507a60ebc0488771043d35b622e8d6c9dbb0f5c1e983ad08a53b6e29885430ca511c64f68645138110ae1d6842b07a90d661ac84709db302bc6ba45d38a0202ac2e982210ad60f5a6adc1671ab5351e1d684271a8d0b6616c8142898b1bbc06687490eca13141f04ed7815a0c1c0c64d31881a13cc28a8765019a05246984d3989e634e276ac4c70a293b4e33783250d6534c61d580b11a613b464f48c8713953b3637780cd0e921d941f14d5b815e356a398c10f0e6134de4b4858913e50216247812d01090dc61b8849a9947328c57d466d891234da049c0931d99158e33686ae86c7158c1b147038e5e1c0a767c0fb020210cc0674ecd81f6040405683fd07c1389e0e88e269d9706b40d582f88a3310f428c4ec98ba2099c1104cd786ce0ffc1c042ad824e0c5466b4089824e0c5404481b705593b1e0b78d089a1714042748d0b0e953b16274817e9d871dc41eb4ec18246323c0c34ebf809a007a75ec123024e239275dc8c1116a0d2c45d4eb980ae03121efc3ff07bd14660538100888f111c28c4eb78a023ad6055817e9d6702dc5914eb1955e195c08d803902ad3a0e557865709fe046c7414eaf9d5a275204dc4c102360d5c72c8aaf0686026a0b8c26702e1026e3a5809a9d5b19145154eab98ce0f0c5864ea9891a1ab2753c4fb1cd13a6e74d89d88a6b0d1429a4ea58db2039a751c5590b4932d626b8ea29937048c64d8d15050632d20b6c5f7012205b4276464f8a6615143274ea389d60602750c03d15793a7e62c829917d53a7629885430c9d3a6e3228a2c9d331d840e24e978a6214e42d348af8a5622ba339c5390a8619cc72f4ad78a8614fc1a38ad69d2b14c429c85a4958314e41a2853f068e2b02749c331066d3a460578dc69d1f14cc29d85a69b3314ac6cc4e8d85a226fa745c0831d130134062417180e205c2021c35d1a8a010c0bc4e87808206d2742c39b0b593a0e01f81809d03042413a4e539ca61b7a73fc1bd037e016c3b0436f8382016c16040918122080a0fec36f03f939f60d381ab0431395e1908e570a351e4e1c787929cf716ec2ea4e7984ca0cf262dc04d00e51e56192879497d30ccc3574ae198b62fa40f28ae09aaf048c6ab4e778cde1aca73ac257133539ce1908aac867709a419d4abd8ad206d223acabd08e906ce2f681b286e70dcc1fd4ddf89fe13b2680c50d06d607f2369c325067118ce6ef86d287630c8419c41b3836618cc27383b10b3e3402649c321192539c626a84e902f939be1878a4e93cf279c03388a69cdb04cc67a47818f0223826cac10f0c8a36522e6c5cd0a913806700862e9cd70c8419b4c85864a0cda083c169190a066c04181069a5b0e9469683a29caf122468d40bb86d602ea1fbc3f707f60dac22a49779126019c4bb44758b9611d225bc4b71cad39a60b780a302fd399e2c38589111939960028007018934661d580b1030e34641f04e63822e047400f403b82fa00ec0bf4e6182da02740bf4e5f868a117424d4657955e12dc32b8e56988309d41614b6b986e31042328b6a9cbb0e9c1d0855d06c51f6e026803300ed1f663ec87db003d396e3f387e9003d3966096806f02b1395e08d86d29b4b066c0ce84d91b493936337866904e5145e25c842f0a2d38ce21b8517090e122c1fa84e9032d363e27a8d8e820f04d4083801e9ac706a4719479b83a6382a3c2c4af0f350fbe26a83ee8c7315643c242a9852e0aa222cc1271ac50da622c863886830d041b4476f85961dba6fcc50f1c991d0e2bb8df88297013c0a5432f826e0cba0d9c50f0e8506860d081b29ca7033467546b18256322a336c66d0cd2329457d86b083fb116c0fe43ef811a0fba6bac0671ae92f561a185430a6213fc5ea4e078756381a726c45d068a130c331849a989f098c7264b0998aa2c241e18c4e9c9b028c10e4e4b86160c3c4054df58a7e150c2a385390a620ecc35b88749a1314046844c7f84c636aa1e8c82f0c8a219a052c343068e1404052844307a131be29f80190406002c2988263014606d410c4b1598de31fc1e18b149af712d46f34ac382de0c845614aaf89fe2aba659c2e30cc6384a5eac64f08dd2b5e35084ec958317c41fd48ef889232ca0ddc8ef15ae06ec5ea81dd158135ae1a1834509820e926b4c2630679359e032878a9a870bd4276485d9c0a086a429c3131a85214642884010822214a428c85d080e2142557c4b7155d32ce1a1834500e213041d04c0388722e2a5eec3ff1acd2e2e1a383451ad12b5e4778ad717ba072c601476786860d146bd441d884637d21d9ce4b0d7215241d98b8b10f210746908dc2883b143c1a1801d10ee198c5268275083a12d427f8470883b1fa441788670caa127c2788e4d098612fc3ea8859021e048c20e87671ad62d5413f8cb29c9b39347294e55896a11c2729c45d003a0d14009849b0d1e0b8c09d4b8b8d722e2a728c4c308ba0d14333812f09352e2e2a4800b003a21dc43c8b8b0caa047c714c2e3098633825c5c549003a293413a850f0cc60d0c22e8345096a13fc08d849b08de2e2c16f83251c520af25c5c7d5149a) (ReplayFast.packedGroup 6 0x4ac2888ccb00e202f46b585431cbe2bc4171857882e703044e7415f86ea34441938f0513b6130c4ee812b193a0b8c0af804d1c6a05cc78c49dd9c9204ac57a8e4f13ba04ac7248f151e0107be0db81ee818339240958c9d1a4603047888f17104e20945648f019e02393c4e94f17825632740608d231e2e3c66416882f15913c5e7888f158d6e04ac72789da9e2713fc08d8dc293bb3c1c4ee4f1193be356e1938d10865b198c1964d3f9ab6106469f410f821e366a1dac5bf076925b625f8690927b12fc67a4753891632323a8c50112d919b6171866d0d1d1cfe18885e10d2a1a9a0fdc34b082217143a887530e7e07ec49e8380874f12fc1d34f0b87da17d275ac5011d693b162808ec507ad385e2b48e869b4f126c1c5815e9b0f39345254b518cc6369c65042bd835a06a415e4b4f8d7226225a6cc29182a08e45a04b4b8346385c2c74a9588162a543128b4b169d2a565a88b4d06f62a525a5ca9306f62d2a170c66705c2130c6c3424f84aa093a691c12d1a453b3e008801701910cbe0b4832e9d6b05bc75a4e9f87a221da74dc58b11651e1e09687869b1b232c6c688c09b973a6c51d4085825202125b6c3df094e13cc5b64dc78b52169c33386e68b2b188c2ca4c8f80ca12946478a4e9ae707840ea8bd096bf304c0e48bf08ec72d7c3b18e9e97bf0a6c5ef4c47850a2faa5f0cc4704fe0a545f04c4797ca0a24623478f8212320c18e82748b430c9433785a10f1d352e28783250cde126c27186ae9a6b0d9c20580b11ae5312e72c855b1c512fe60a8803501da316a5f1c5531c192e6611785e297270c7c19b4b8985920ab25b7c1b7181d022632e808896db34d428a494b80ba07022cac94b0d2e34f2037c12d00de16525adc55903290a7633186b2852f0a745ac8bc5052e2eca14ec29d16ae0a445ad429d851e0a745db4b1987760de419f44258c020f7421242ef8c5a0e1c2d642b589160ad458c42e985da2ee417482ef172d0bb617482ed17312d762e883d2963306e40e2805b0935257e4af8ba717262c924afc95f046a091c5c4495f963608bc58c429f801a001c03b428b9e16257a143cb9f038e2e3a140c28b050e0a7c14d828116dd0a2e5ae8b6d17f20a2c5f04b6d85060a745f14b5d96ba2d841428b62853f0a1c5b6828916f50a1e14f8299050e312a5bacdcb1205180e006800700e5172630185c8805f00bc016803116e900be5b0802f17dd05560aa839d00f534b634483970b59322605b81270319313e2568c88954b13cc20c8d1292db02ac6ec43b7876e118c1a58043154910de54e861715510f9e21b83e682af056c6a5815692c7046c6f147fd8c5216b2157c2af0d8914660b88d2d08a9111e1b683a482e312fc25d845482b3003c00a80c8813701c426082630a32026c22387fd0d62028c0b880fb0a663b3c0028059025a05644008363074914ce00385328ffb028c3fe495d92be257435a89628ffb38243fe8447029a098c03880fb023205644968ef0900b371c4b64801915e1c2a3fec0710b2a35a40a68e088a6b264c35d898e8a67022c778415980e213040ac8263014631fc627811501f626440458534888f098c0d381ab0377028c10c409b8136028c0b8409b80e2098c04d84471002069c0d4853b0a661ff42d381ba9003026c0d381a90a7614cc03882630b4e06ec40088049e1f046c0ab4a419cfe06fc2bd8a40932b176c60e49918ee206d42af83a4931b1aec49f498b931626344c386b91329262e4c8898b0d6a26124c8c6b70d76264267bc019002e003467b4f0d83ee0872785c9630d6e256a783cf071a213c260db895a9e0f0c9c4ea8f058d6e277a387c79f04aa06dc3874f038c7609c262cc167024e0c2c0c74c49989208844968218989301040fb81b5043a14b423ec08b04050e0e23e847f07052fae5f58be318960a346244beb97d62fe413d8c5897d709e41408bea9adb14440b48d6c980f0b240db826b180d028608c80a102f1334616e8cd09acb0c9433784b51ac9093e0db824e9e031adc4ea468f89861a3a77fc0371dfb157c0da4efb83be383276ac04b045a068a766c169033535d622d8d749c6733d46808d7588be195265fc4211ae9120620c8d3f08b1047632e82d10559041e0b4831f026236b401d8dd9023a041a1f3c0bf1c66135426c83f5092e065a0c5c18d031611fc24084cb099a0f9c65f86a69b1f1d946c74c1d862e06dc60e4b738d361ab25b2c29905360a045b28c051b162ff25b8c2f30bed2d7e5b88b7305362d7a72cc2e31c25324671682c28b433244357436f857a14dc335836e8b3716842cd8ca49b1f06340c5847d1da9361e673868f0ab63bea23cc6ef1d9a1d2423c83e487df13a41f74639897e18e269dc49f1b0d1f6e3358d3a8b8b12846c7452381d21f6a1dcc4c11cb102462e2809085730ae417983b90a46080a67bccbb19ed354e3378d5295a33b2c5684df58a2637d2429c2d51acd11ce189816701621034429847309893bd6253841f01623bd277dc63b0ca93be62be87349c3310342cf8e189def1a6c69e4ef586ce13122cfc40d0b3d3bce1d988748f07107c0338aa68ebf103405884a70ebe0d9c3b284c502921e0a778c21d03ee0862777c01d0016047a776c59b0d213bae1a3834307ad3ba6340849a9dcf277c35c89d89dcb0b3c3be4ee391fe1ae448243ad9476)))) (q (q (ReplayFast.packedGroup 6 0x9d655f8871003a0b9c2a1827510ca05740bd887901a20d0c29f801900261a8441787d509560c8c27784c709e235b443380c70eaa395418980b1163a04346cd827916410c8e255840d0016007400c80131a2611cc3b28e5b0e362bc441f865f061a2bda160c1671aad065e29f8539067617ca0bdc19702ba2afc16087a70f721efc255850f0cc605ec16382df0f661ec416287a91996059c18584b5021e2302162c01900260b120bdc19705821efc55f815d0f4e219400c801302f61ea4162c32705870324766417b8f7214fc2a185470a7214c40bd866309562b543d687b71cde02dc1b3840709890b061738c6e83ab1d9439d419790321a8c0ae88650a7e14e42f085f90f7a065c0ea82c105be0b12160c5e105ce150c00e8539002609dc3e381c505860b0460442c3836e1f02160c26b0f89075629c853f0bf2006400980cf03a9065e35185390a7e17e400c88650026065c06785e103ab14fc173801904062c945cd8263174d065e2f0831103aa065c092883e83ab0c8c5e54197907e0c4432f873f0f3a1c7c57b8ee50fdd05ee1d987ba82c314fc2a185470a7214c41d987e4825704ac0b0415d82f60b8c0ae82a11b1e130c173800b0026065c71481d50b463a4c03b8d3283ab2afc0ae817b032e0b8c173801d0a860a8413b853f0a8e14e429881d51dfe0b041d98828858309ac0ce41d5832e19b20cecbeb033a2f7c5f0419d97d60a445f0419786862abc2a185310ca905ee1a18aaf05c6150c29886550329058600c80130bc905761718d8f05ce150c00e815d02f60b0429c80130fe607140b0417b8032004c09580c9033905863d98abf106e2194005801d0032004c06387d91c9602c42068b39165e167c0ea81cf1d4905763c882e31b1e2afc432800b003a0064009830702ba20dc3d9840d02c212640958ad50fb22f9c41941619b1e1e440ae87b3157e20dc18382e309862194005801d0032004c6fc88410d2a058403b8767087620d40bd87d902d2065a0bdc4f3075610342828167016205ec6988477099d0586171816082bb0b8c261800b0a72004c097866715b232f403b81c1058605723c8cabf05ce1e42160c12f0cce0b023c8c53f0a86151c29c85310f220ecc4f9479185c6150c00e8539002604bc33381c118811d56005801d0032004c72d41978032004c0958d33032e03bc064474f876621a23a0c12b1bf11cee20087928d8f11243b345e780d62bf22f2c0c919390b1629c80130cce04dc19181c1058917363338511026e397a26ec4e309ba126a293c5b30aa6171c5078e0e8a0f179429385e689eb173c2e644838a0205fa0acc15913720c9c4de86b9136a0c9c4de815913721ad455f89ba87cf12843a785c482b30f9c0ac84fb1b0505660b483e702b21d4c0cb44679dfa0dfe55e868a82b30dfc0ac83e71c9213dc27d803a87c30d9c1a583ab19ae338c1f0444186ce1e4466b43e787ce0c9c209cd5113690f9e19389b507ce26f420982e31cf1104e46f837f113a0c8c4d0865f082620944ab4413860e1b7c38d8af713390f9e18f89a486ff0c9c4de8cbf06fe26d2049c3ff06ce115c27a834b0d8e1d5424187410e761d24049437f8a0e35ac19183e709ee147c22089a1135e26c44d389ad024a197c22b84a509ea0d9c1a583ff0d8e1d5424185930e761d24233837f082619dc4db4d6b9ad6237a65fc2631b6232fc35c89b89b630c7c70480a3189224ac64e80fb0892341a6c7c2e31ad135ae095831f193a35a419980a3189238226a8ce3b1379353e6ea81b49a932ac40e88bd0997f0c9c4de49b7957e112c4db4af7824a09ac57b4c3385ba35223a3c12b1939024e66b80610125102e058840b06ce048c3a38c4e981b12e46464c01824602bc65f818e9723122435642c3825e0b0c18e85b496fb2e440f18b7c97cf02c477a859f1b1d2f6e33285970d212f4e5e98c33181a071c5f34bd398022f6c0e78bd2980307240ed8c009a4704947724cc1975233045d942c184ea0b0265fc8ad197d120627984809a0b0c9c19b4cf9864a39dc2f58d529997004c00e813b1cbd2b8e19282c4958b12d434849dd95c62b141208a8a93af35cc55d49cf97fe2ccc11c8c1e939b36c4153489f88c2116c272803a90570acc71e482782d600d408f4825895620860928ede903f04947728db11ac11ebe1568db108b102260b380888bb31c8c3788c588557049c2ec82aa833706740cd849909d636ca3cfce4905c91dae20c8d508e9f1d3c0a246d980ca0f8e0b38ec081cf12ac0328255081a02cc07386d90db605243b583e28f2713cc28a474589e6344a1e5c3cb0f251c3e2ae8d268dd7126c15b8e98829f3ae45788e38809f013c0a780728caf33e41ca84b700f516661c8835100e915e6724845487cb15cc5a543c58d16199c330827286bb3a1c0bc43518cae0d720bdc7450dd616620b9c55706a2353c0d040c19a0a01d4019817a817b13e424d409386ce0eac04983c480e334440958c9d060e02b472480c113ba01c44138825139a02f44cd88a115e21ac457a89bf138a275c32f86950bc21a9c3cf8cd5049e256a0afc36708160f92038cf111a221ac4578807102e604ac64e80ad060e271c4ce89c10d2a178432f89610e1e1a9a038c15f1c9204ac03887af103e332c1718f07105501c60af89dd00e2208405e889e80e31a8c45184c113ba) (ReplayFast.packedGroup 6 0xf44161412b85861ef205cce49001619d40ae82a509f605bc14440938fd2024c05c812b109213ec0b4851108ba0a8a095c0b910e21d4c64587e881731fa4049884d00161adc65c8878801721dc55f800a814b09d43d5400b90e221dc432853f0a7202940c5812b026e058400580b9065a17e439985390026071419684f308021b1c42d84a7103614543b281491c0e02b4133895e8173002c19685130a7e150c2a385390a623bca005c0930016004c42787410f920c9c14e8197033602e416f887f0fee20346f586c704d2210c03c8ab482c3024c426812b10ca05840c38733107d061e150853f0a721a8c00985f9038a206418f8c1d101104de0498845026e0cb4431413781262114432853f0a721a8c2fc88110bc20c7c3998bcb10220c5c41a412b814a144c29f85430a8e14e429881d502560ecc42f412b90ee0754289853f0a86151c29c8531076604ac0498a4d109504ae432812b026e21d42008187102907560c580a510ee024c43286c710a20ca40ea83230fba3bdc3f585e10fad0c8e432809310ee02940c586c710a20ca43638323149a0a747698843101a0c1c4188367094e02dc2628c8886471b1c1ef8323109e061c4064323894e09a443084f30e761d940a48e07016e0c8c19e82e30f850c8e556831d0fda1e2440541d58d8e0754191847916da218223cc6c71dee0f7e42d8187101d0c8e363832286531b1c04988650bae0ca40ea43238fc22db43ef41d5908a210c25383df029207520c5c877012621943de818b06462134194ca4d0a7e14e42fc4323881a14fc2a185390a621fa44268ef710f2061c40b418b90ee029443082a50d621f5443287bd081a13cc68987650292062c41f876b10110b1625f839e854b024c426418b8a2221943de840d0a26002c00985cd0652394425f80ad089a01d455383230f9a381c3e54187816e178418d8479031505862f08818814b21dc75a80a48257144c0b040a58a26024c29f85430a8e14e429884b1014a024c3da800b08ba004c25c88430a0204ac3e4807500ce061c2888169058a2b5a0c3c0930f6a219400c8013018e061c3ee412b90ca024c3da840d0686006400982e302562abc06387dd108e29440588be709e2394458f875f054a20c225cc43b0ecd029676380930a86151c29885130a7e14e405284b18766212a203c4fd1ca90eae34d850f068e11740b78d548513007401d41378a7e150c2a385390a62144c1d94093812604dc43b4187816229fa09dc3271a1d024e09b88650512024c1d5840709f6061c0ae843f089614741fe82651cf20ce41638809060e04ea239c4eb02fd04ee239813b0f961edc23bc123191d04ee1b387d510c204ec3de447391821f3c058817a880f21c42038289107e321c417440785120614432853f0a86006429c853100261adc43c8325019e205c1878eb28757057c04981370a8614c427d815d1a3e3a541d5864d179a101c2c3858d1005101e42b85890ff10eae27d8d1f0016004c33b807915521f5442c806b1011024e724809302bd0b0e0588b2681270a24432801d0756101c04982dd1ad211143df409385861ef42548343155e02944778269107e141432e812710c2219c0498858888b0b742d0440780260a240c2801901a2031c09b886501620d0c5578edb1d3e2c9a1d5c6b70587392443842898fd20a2400c801305860eac13480c91d9a0c9c52c43ab9bb6296219dc6b710f10b0e0b4851105ce117427d82a39b722b5a144c2e708ba0a2428584fb0fd236e40b48ad685130a243f186bb0fc90a261448af509320c9c6f586b2851314fc2a185470a7214c41d98df510d1061e28f818684ef12cc6f341878686002c1a28013097211140c3427586461f020cfc443014e2d720c3c073074105ee25782db0db105762588bd48277059c0918d18826f21940bd8137081a03440ae8abf05ce0d0c005853f003214e4009818700ea04ec3e587c100d2080c06481c10f8602cc12a8a93150a2a0c5438453047618b454a413b85ce05740bd8275026e061c09d86630a1e397c25a80d10016004c03a88650686150c00e80190a620c8c064819f05be1a1c13b8819036a047c0598a8114fa2a445448a9705121194411419f8a72004c0e0853f0032080c2a1801d15c609dc40c80b3150a2a2c5418a89054608ec07387f2827705ec068815d0016004c0c3807504ea219409b840d0cc614e4298848b033e04ec34882c30b521884553832380ce01943fc42c390ca10343e580d10016004c03a85390a6216a43e086230c4201a40e0802117a504ee0bd815d002609d400e82df02760c9c068801300320b0a0cfc01d00263b4c35983270275061e13a86630a1e12fc72f817b01a2061c55f815f8a7e150c2a385390a620ecc439413784ea198c0bd80d102ba2afc432853f0a86151c1a285390a62057c6d98137097e13743a78187897e0d0c005834515aa168c02783a4826f2afc0bd80d104ea198c432815d02be0c9c6d984eb026e20dc3e8800b0032004c03a885500ce032440980b306122a3a09bc019002604dc064819e82bf1f44331850f0fc6059c0588123030e1bb4371815f0bae3b4c41b8ccb093a3b7c3ff415f8fc61f4409181670162061c37787490a7e150c2a385390a620c8c0af885515b21d3a191c7d10fc6048c0b3883719960c2c25f8d3510a90bb65dc82ed1759)) (q (ReplayFast.packedGroup 6 0x7da217c03d1df906b60d681a7050110a66108239166d0f1671c8e2f01f50c4602485730eed0bae616823516610a3e1a3828e852f0d141a383f300150a4e31885770c690a3e1a2828f00150a461168bfa851f10e41fa428d8b6e186c34640a59c360292142c66312d90a0e1418b7d17190a0e1418bb503922e12141c1cd03ae2e0213fcdff039a076454d427d972239fa0a4c067121500761038ddc803709fc00e827d06420c7400d8265029209e613c8283062236ec14b428384f21e3c6c5852f1d0e0baa13fc01d04fa0c8400d826509ee39240b78abf09f636b401d810904f2257213ec01b0332258213dc4f71c92047a0ccc27903320bac2da82928333066413cc28304f22eac147828d05222dfc70b8bb084f309ec13f827904fa2f145c18e1716b10a0e5d98ba919820a0c1428b571c2e2eda147cba917560a3c5aa435b8d7227ca197caf719b22a92188c297157a0a4a081c53702050bb617c864705fd0a4e1768bb317060a4c5ac42ed85da2e0414c8b5685db0a341478b5285d732dc175829b05222e02175cbb7051a2e1a174c4e909b2084476142a5854a224c20b888e854b108c20c897a8333066414b8a1900122af20ccc0411d0214bc0da40a585da0ba431182eb1729007619b801b84c60994199835b014a006c16f8b51194213f415284d9033204d46d28dc509ae12ec5798ddd199e2b440648649078a14bc29b842f0b51006e052835b04ca3924172801b003a265c188831b12261ccc4b8401d92a61b244aa401b89ee098c13287950ca2135c2758d1f0a3a00ec0bf8eb70b5a010c227801b003a084410a856d013d0296132868f01490a961528945128e0c344ac40a586b609940528957065e10a44898315061e2592214c26508510cbe19784fd08530b7c28a432f8656064652682e4814b255c1ad8265014a32e43998191062e265a0c8c9f312ce1ae44b540a586b602940c882df054b0a94188830912d50a964b2831712e506461328514814b029419782e4814b36dc6908173066637141ad82c704c6099416f8663053a1b1465589610242125c09a81911d6e00ec0be8e611b7e17f45fc8e871b021a141d380a51cc61fd418487f0814b02943e087ff0ff61fe41528df70f150d6e132869905be145434c82df05ba0ccc13182650d421b1c27d84f71a3e147403d85ad15462f2434e85af07de17d4785842916460d6c5e3837b129202bc44646c789ee1a6416f832b0f2a194426b84eb0d2e05f40bf8e81042236044b046a195ba36e46d28d1f0a3a16b4785869d80f62f2c5518bc90c0a25dc46c469984ca263c132869d157e2d3c4cb826506661a7452686630d5e18fc26b8699175a398410182e912e11a761728e490a291a3e17185158a6a262227ec9090a2a2512237c4fd096a11ba31ec95b12ce2014486427184e23c0c31e868e8d0f12fc3318cfe8cdb01341f680ef01910cfe2a8802b067d032604580c88cd715340f28c808a83143c28685f4832715041518461032632621b0c55d070a126c2d284b506c119360d58b711add025e25a849a80ab015404b464b8abe169a312c309122d0e861d085ac8c470ba45d541838d2e1a6457d818283ab0d1400581d5055217b41fd45fd8bfa192c345458785be161c65e45fd8aba156c23745e58952127c51745cd931a25022d0c9d90d76276a2cfc04b0ae608b45a545878ab61a422a7c239048230622a3cbff048e30fa29fc47b15ed14ce56781d9187514564ac8319120d117e11a825c88bb06ac22f845d0a2914c652d81df14dd14562dd8cac898f074c2634505838200342fb44f1856638e2271c4e31d51137601b81b481331cdc36b8098899f00dc786418189ca134c70b8180898f15cc76a436380720d8a262c54d039a15cc2c844b9997a297a259c6211b7d12c62ac86270b51129e1178e26874315741d044798c3e16dc2f944618066117423080831d7d0d6606d83bb06b110962ba8e210e06178a200c5cb1c2e11ba1f7c52b0a5a17c21d9c45b1bbd0aa6009801901890a563b183b305522d8414a8b7a833b06745f08bea87bf003c00a80c4833b311c0ce43d18be21cd436743b38ec60aa4146829116c50eae2ac8d0c86f3068404a8c6a86cf0bdc6a1435985b20de4505874d08490cee335854e818f031c621860d18890cb60ac8d10865318946df42b589320ad2191c0830a65066e279876a82e70c9c0cd4031806205ca16cc55116310b0e3318c4a802f006400b42a589e621c2151c0e91d15061e1a3818685432b04005428989c20fba13ac0371579099e5c5800a83ab300c00541978596326a0b6c5c102d9027e6ac8ed2802f005c04f418b814e3b220c3c7970015050e2558142830b19942bd8e1282c31a743ed40958aa63202014c0290daa2f8a014c029077e035c04a415f9dce36120aec4fd06b10526773895a826f21ec43e88f7083623b2095c5531c1d031e5d285fd174502e657882e4812714bc67d400b854a002c05c809310e20eac19d4093826e0a94049800b0cea05740638de317aa0434259885110c21f5441784f31a2632c416c40c78016057405c82a50292150c00586750a621934049818510ca006400980c702560f44005415d817221c209bc0b910e20a9400580b9026e052635b815f1ce621e209bc2a50126061400588650032004c06387bd0a8619d429889630c9a) (q (ReplayFast.packedGroup 6 0x1dec3bf82250dee068404a8c11000208bc70f402f8e920094110802f18fa2fdc5778553006603d40238b45018e18bc63d80751832131c37f86f5069d01d6028859918da068437d86f50eb61c54089823118ca01d41ba85910a4215bc33d81c50566315a063c03f0dd631b460c81a1045a0f02023c221004a00bc57780f5043600cc5fb8749008e3064063833f06ea0e6c1c88c7b18da0d4c26240c7804a00bc0638aee805f0094110802f01ea2a82017c02f170502063978718805f1d240128221005e0204317812b06f20f041a74379845e08d4596434f83422a845dd83911a8a13dc22a43438ae215d460a412b843608845e080870356154c09581a1012a00b44a98235151a2cf458b805107220d0c7318d44825716cc075c6fb0b62171a040c03f01d604ac040425b9c4215540d0412b845e00fc1e081a1177502066088081165903ae01f86eb15ce2a34040c1a1046a0f02017c0250442086c0d5812b005e2bb40758081182e08bc02682210152021c0d58e891032007c0ac8dc4810329d410d8221010e3ae43758c790a9a020427d817708aa2de41ba8391005a181c6e9837881d7009457680c7809a088422f862e805f0094063821b0e92088402385530152096c27d817708aa0dd401780eb182a0d3c30383539ba60682017c03f073600bc55d837906a308bc1e0425b84361d2411080470152096c075834f98222aec1c883511a39096e10d81ab044204ac04381a10dea1c5412d8a6315760204744433f809a01d62bc8074808f011c110408182d23744040412b88c22912063c749004a088431780c7067e00fc0bb802f06f21bd438a825b02550cfe110803f0152086c04381ab067e2b9c6088e89073601341178d1d10322b246e1433f83421bd438a833f04b708bc12d433f844204ae55d839b0a45031e361862e804b3674012406d8aa61722012c025018e1d24036812b18fa31d43798bf682571d240958bf517e62fc42a5837d0c0e1d6c38c833e82571d240958c7318f20df42a684931ba6181a095c12b0dea1c5419fc26105b303945de406d804a031c317806d17861d24075c22f12a5031e5ec8c3d187e031c293406d804a01b45e1874901d62fd45a18c79067e102424940eb8e9203ac5f98b29067e1c543ae834e81d71d2409586f50e2a0cfc3a9406d971e012611080eb0436011e043814e804b08841a980470442009461c8bd9187a30fc3008526804b01243a484a718fa31d45fb80e5004a04ac37c86370da20b640368c6d06ea1c3a253c4a7045e1bfc11286f50e2609740728bf1025631ca023c22106a61b745ec8c3d17fe009461c812b0df218dc36882d9186e1c3c1ba86c31666011c06d806c8dbb1d2411083530c621b743a780a311251d3e07280d9167d1b76110835304361d2405186dd17a2305c60986f3804a154c07287988dbb021c02b86dd15e203121a9cb9f06a600fc37943298b660ca2379c74f0c261bca3a7cc7d17ea129c012855506f11bce3798bf7094e08bc1ec46f3804a0de43798225094e2f0a1a9c3530e9e30f461f85ff131d1d3e3a48353131d1d26309860b18f90d4e3aa835317b22fdc59480d9046a028c44543538bf600fc3a4855703421bec2d887530e9e30f41a98c3e8eab1b0c5c7474f81b21d3a3a9cb450a4e2d0a3a4c02518d630dc59e85530e911d3e2ab874d804a1e623a4c0d90f3103ce01980f3009d0f4e1ca83d28e6f05541cd845f1d0a01ec34087868e0705445d746eb80a2117a0d1c54d0ae613143b98775044a1bd40d18001190118b6316839b0e6d0e26027807707120e64375445f806603d471f438581d637c422a4329894e1c0c194433f81b2117a04cc681070900ae01583c301320cfa3a0c57719d91cde07c84548e6700cc62d471b864e170e132833888fb170c23e41498292234403488ce829301940a440b7912e02dc45b408f8b76024404782028dd3398410146d98986158a27ec66302e213f236bc92f069624d236ac6d51445020610d885d0122020236ac9fb062624c2170c25704aa2612097c2e3025e199c61982e11922339a367c58b155113661d484d88d93098c6e8467184fe006a147cbc304762e5a05fc00b017e0a3c150466b959e034c59946239a9a08820f8c58d00d207c22c3c1b7054d136e66a872089b335fc17f435989e634fa194c5751731041e3588106804f009c1ac407f8cce161a014c07f005103c60788328891f134c44f42b5891e0ad2249c0250cd50cfe1e1833e85b3009c16c43cb8a9a3bea00bc00d002d00fe01f83ca8513136c14444258982369a1dbc375076d07ee24f81fa821f1294087408589260212210c4211db10dc61ee824708490d1e286867106e10d161a2834709b112860328a9e87ff178431143e189420ffc1f044f58cca198427a46c798e22fc40e68c128d4311241cf469d89361d844a54699809a0322347cb59177611945e2468d845a2e3a324c5771bd21b2a323cb33193e307a2a3c5471665188e059824e84ff09fc5c741d5868e07522fecca51a7916e660a860d182d16d678489be86230df418845af838e2fc22cac36d0bf1158e33184fd8dd216e209fc2d5027d0fde1fb8450833f0b8c65985950679060e0c185628317067c3b8818a89b30fec005447585c63322200cded08022af423a4107820e0c7c76544bb842e133c07e41f7806e) (ReplayFast.packedGroup 6 0xf40d380d90a1613ec6468435090a121c245833d0672002c415805f0e9605f464c82331d0d03661058d89082607ec06c8b2083730fb46668af11ba2386c19e821d007a375c02680590f3e2bc4226899109820b92072c5770c4206e46068d89082603940b58e31044e082c1188aff01c62cfa113c2271662088c59640e58c4210bc10e80df1c36022c6e88e8901c908ce29585f8846303541168b04844f089c14841fb951a089c56340e595d2038c53c40df81ca037c58641b98aee157c2d540ef8002086c11085c1010e06e407783b110b906e62e0850b09f632342428d8306720ed41b3885c81df086c11080a3067a06e431a82311ba2104c6668339105603ba0dcc21b0442028c6c4833d03f608c40dc84ff0ca108c604385f68373156c31085770b82028c0d58dd102de08c40c38549075218ec0dc82fc83f7086c11080a31b12021c0fd817706722dc4209828104aa0a2a0fdc21b0442021c2fb8621043608842e080a31b120cf40d58dd1046207ec0c383d502c20b92118c62105b236b40a88aa083f7362403d81e985b22a820dcc31d05c905ae3a78ae901ba2a32040c081164104ae2e0857d0bf103be3468b20800300045cf4049943e24040cd8a348043157c743842f02f1000601080010ee202ac76240418ee23b12019c6b712850086000803303d2008401b80411c9203bc28f84f7009201e2077c1db008300dc317874902560d7419e852b0ad615a402081791af60b7c1718d031c2201e40e2868b092a0e7c07781f9137104ae01b862f0e920cf413a804105c61dc40398d7b0093340c0bc404182163b4c0bc815105c900860f4803300020084317821d0e920d7419e852b0a5a0b1c07d810102f20ce4506808b021a080c6f083211ba23a9c27f810b05c6340c0678433131e044c50e8a1311fe28b40fd8a32804307a431780330002008472484fb02f213dc0bf8041009100863a4812b04620b7c3b88519074600840b581b91c720fe2118c06d131d04ae08588c91da6025471c812b045f14d44c2416b80420f6c0b542298b06357a015c1a50d1500862e58403089e31c46338b0d18e600841bd802a844b12d427f840083f30de460c822d168907a6000855f1d0e00cc0bc41e78d86297c0e0831d00ba02441fd41cf83ce2b6c0e78aba83cf079c0f441eb983630442328b6683d3302c58481d1111d068e53c8aed07862b9a0b5c5cb08aa05ac45c88b1118610445868c730786319a0b5c16b034329e4071802082d7037c5898b1106522c1204ac09514f20354546402b81be00aa04ac0d901be2bfa024c16b023d00ce0518095006600043178749007a082c0ed81a300920b8c62d81a083b73924606807a834700f4085833d009e2bd415181a1804e26e204ac0331dfe0002025c07700f6130c3c34033814600cc000804b012a04ae0898aeb03a62aea089c1eb03a23052085ca3b1c3a28f207ac68f1305015e03389788067015c000820b0e9200cc01380950c5e0264040889a81332a340f58b40812b10bc000408181b22a82019c03d00663bf4036c06d15d6079c629406d83d607a456d40578002012e3a4842f0c5e263a024cea10329011e19e803389e20ce2016c907111625444a68e19129d009e1758229044e2d12000cb9f044202ac0138b830e92000410d822103be076c0e3802d00662cb460a8c0b182e380c60880470c62304c06e83bb014622e2023c0f508be0e6c029807b1c9205442268e7107f500ce10d822100021d2401681db03be00cc0288e2d0c5e31ec5a0853114e2314c01f8c7107ba03740518077192a22f201fc051006603d41c4402d83b6077c019808701d2013403982870d8638e475c8c5305663442013c001004e2fdc0ee8aee804f0004012802f0af61b0c5238749044200b4318803f14b62fd45f88ab11652079c0138be517de0ad42ae870f0132169a01fc6c303ba076c5468ae915b608d406e83dd1c822b9435285070102097a017c02f156207ac5f9402f83be0774575402d80021d24110802d005e2fd45588b290b6607ac06c823517e600fc5f7855104be1c543ae85c6805f00040ee8aa0805b000402480259a9207740e38aba80032e7c11080ab17062f0c01780250442028c02b8749022600046398c17168615d406e81f880030de42d9802d008e380c1a183c1012a0004095825d0e2e1c4c38087591c3e178c1ee8b2c808f16cc023806d18220dc459e402d8aa60de46098b3f00960f040d0809518ce00b4701810a8227015c11086310e92086c0898c731686037444941138356021c14b80330226224c095c0dd1641044e0288b3f046a0f0404a802d16ee03ae564807280af2f0c02682210066086c0d582970e9603a4318874900ae03ac701812b022631e460b81a306ea34747418d44825708bc5c741138aa6380c07483c1012a0004016810b018f031c4d4410b98e2304c5bb83e5034a19dc63b40eb9782011c0368c1118ce08bc063cab300e901b60d083bb06a2304a02bc22101d218c414b87490d862acc4a9823300ae03ac2ab81a1018e1bec6398c790eb60ddc30340578442086c04380e91d722acc01981ab009a007c19e805700da317a075c06d18cd031e2a985b301d60682012c0251541015e02b81ab05720acc08581c51cc6366203ac89b083226ca036c2a511260b844a9402f844202ac017404780da))))) (q (q (q (ReplayFast.packedGroup 6 0x77e304861118f906e60ef81b918a607245f9424597e2072c609423f98fa305c1228c62825704ac609423d847e31ec5a0824918c107660d08c6b03420762105c23d041508962148c0a804709fc014802318e22fc41128c1280532bfc5968b41046a2ca2011c27f051e0a2c0148b0317a22ac406b8023062100a61128c1700522c12112c2350ae6089453c423b84762e3a147cc7917e600a4587428b8a9615345fa41cd97062e3c0e68bbe84eb295c52a823914c1097e2b98224847b08f45968237166108f6121823d17f5082e59d8c0f0472308a0f1cbd717a208e459441b98372077a0ebc1d717e62ac40f68be483af075c0f081e315d5075e62981e515b506e60eb81cd17c9068e0dc8b048063082c0d18031182d097626b8472839f068463981cf162107661de8b108347082c0d181d918f20f0c58742478422000211fc23f03ca2bbc546824915c908fe5fb8b2904922fb2075c04d006a03aa11dcb01170608d62b9854d0b1e374c70642338ca215b2118c265000108962a681e51c86124a10dcac715de0904546409788b6025a105cc6915ce076460841fb851e2e3a0eec1fb03ba306411b8c2c83f7308c632823b181d07a6271850f1cee1acc2448e7e83bf30545e881e318150776122823f17f5073e1de8c6a83732c4c1238afe83433aac1df83bb1615061e0c38c1917f60904596419f98ea309c120823b167e1b0c6094187830e153c11d8b44830f30b41238b30825731d41238b3e81df0b8c19e40db83962b3a06cc66b160d00060008b9e8177036c5994087958e088c55d40458b821a7c05d820280832f045dd83bb177900f6006800700f100c61e18b04802f037c0d04015802a071c0e98bf2802b2f440ef8c148003000400a803d015608742e08221006203bc52682030122005c2e98e86806300c405581fb043900c602080ab044208740958031010e15dc2af869f084e1692020c0ab01b100f60208abf0082011401e8dab149a028c1ae821d0a5a15ac2b482c302f2080c6bd8d9e807b000400a80450082067c10e821b007a021c0dc833d05be38f40c3403d807a198c0b88466837300f46df833d05c6316c0f488c8833f000400a8045008217043318a4d10ba386c1018091067a001c1718abd0c063bf43b881b50d16146429584871aed061e11389b882db089c6df8c270446304a020c045002a00040208221043a00fc01881fb025708bc09588c9067a05e419c832506420b9470d815101f5017e1908e1a8083028c0b6803f0062010427d803d034e143c1058c0d191a076c19c8ab3090a121c24586a9064a38f422783ed07d213b4113805f10321d2a020c0a3008105b610d85c102da13ec72b885c82db028c287833d0082184c30c803114e62fd4639873715da077428a4041808208ba095c255137103d66a582e4808b0054000804501df0884072c3ef06b9036610e8221007e00c40fd810a808b00540228000810f184c30c8c72808b01141f781b8808b086c39a80a30aee00c44c7804193720954464403f8abe1b2a018c6130c2e31e200ac015015600b602082208043385c0bc4015804200040168221043a069c01885ed0bd6002c55f8a4d033e17dc70d800d000e070401f8079012a03ec00a8e00807f2af434340158bda18842d180150b9608940e788c1111a22445ee888e802b17b400581a70b3a060c2f58ca50d0a0364651801503fe0aba018c001005a08742e082210042021c31a80e5006210c42fc84bf01de011401f40e58b8210e4119835c806318d455f85fb089a37bc19e82df05c638f403d80950062225204cc36702d9021e0168221004216741ae403f897e111c01b80ee8063044c04c8abb0f362baa016c021000200b42f48abf149a21740518031085e3802018cea10d0d00b60108001005a00f41188001004200b4051803d0c4200c425f8ea1032a1a2c2468491092a264401f82e30ee201cc13b8d0301e900c655f8621070a00b4105833d067220ac11380e512ad00b601686350b3a0a4c10d85c10146021c0d58e051ba2061c65783a9067a0ce4342864c805b086c11a84310256021c1da84bf06ea18842e080a30cea17ec70285f904ba14ac29b8bdb19ba195423184ff067236b401681a514ba38dc0188a6c846b18840518abf070a0cf4171807b005e020444a42319dfa18d207ac0e501e902f628880bc81df2af466e40b789f23272016c82b06ce14c452d8a7314de295453085530b3d00860008021005a02ac10e85e90a020ce419086e8805b0084000802d0a0210ac10e812b0b8210fc2fc84130526110c12e82311b1100b6055802180020084016833d1ce6028c10e81791c3617dc07d8cf702a2367a016c001004203bc016821d03f608d42af856b0ad218d4700827704ba0cf42f686d30e3605e41728151012a363458a8b47016e221212ecccd1ba2386a11ac5ed001617a40d38cc5149617dc00381b4805b03bc0008021037215a42af820b0bda0cf419c86d30e360c1c41582e50196089c72484b701ca00b20dcc03d036903662f6800b0bd617a4662864d03050086077800101b2008431a8439014608741ae85c10465036607780d9000103965df81d3171d036607286350372036410e81fb1b12104c19e8339105608c61188b2083f7142c27d8c8d090a37840bf84eb02d9036610580d903b6104c712822681b3) (ReplayFast.packedGroup 6 0x385c07883330257097435740f199c2065425f874081d7008c118804900820392024c0010462008c10281fb137100c600082630082008c000802b04620104011810b029e00fc1178a1d137205e400082050ee201041188001039e00c422a845101e20e6413a817304161aac19282d880570ba424140238082008c10f815f0091008e00082630082087c0248001046204ac33a85c10056293433180911c3617dc07582af19661abc301802281d715dc2f981a101d60a7a0d0c663033f006c730829309ae2fa2015c5c102062adc4c786650aee06e413f82af1cb20b7c30181791906080c6678de0804732d4011817100561462095c041043e0124095815f8a023ad473085f6825700041188041043e0124085822f025626e450e815f02f2067c5fc8b8f1772090c590419f8462072c117415f83720a4c3168e0303b20a3a095c333055e0c8404582930b5a19240488e1b01d718b41c583f4809301040a7804904ba34f2024c00104c601040a782311372263c024875101160ae407582df1d6a27cc4938b6e81d706e4149807b07360f4a045c26306660abc14981791d8a11b432b40498462010410f814f131e000413188c9137206ac095808b01d60ae419b82df02f227cc5fc81b700920a2c3528c0e81d7098c19982af052605e4316829701d504ae1188041029e263c0008263119226e40d1812b047e057c16f82ea82bf263c0dc82930c5a380c0d08a1c82570ccc15782930c5a04ac06b8b20829f08c4085822f13723b4c175407580ea16e207bc0f7075a28da07bc6b50d7628e2020c0ab0081031e06380f6826729d42ff8a7681ef31e42ff8c7a810b077c742829080eb2d343068c2b04722d0a020c24704620104042857d000201d407b84510a1a11541b58e3d038202a402d80f302e2199c03f8e33197903ce2be81c100b6004c71e82311c4a06a40cf857d0382016c0078e3d02060fbc4c585a703ae0b7415882b703fa194c0af811f0501031e302860d18f90216079800100ea03dc11884510a1a115402081a9013a02a40a783f7068a135427084e703c2021406381711cfe04cc333869c818f031c17e40858352290c7178e31073202141a341e19da609f2063c98b018e15ec7158a5f072e1c2402d869d056e0aec0ce815e81e708c402080f30afa0004712807501ee1144286845506d638f40e0805b03c605c416f866719ea263c52d8a4503c229aa0f1c05b002606a4118810b033f19bc6a98d4b03fa0e341cb823281e7000403a80f7046211442868455008206a404e80a9029e0fdc1a284e101e605c473f86671cd901d611880410326028c03a419383be0924361815b067d01d6118804100ea38940c98e151c7a056c19f82df03ae263a0c9c231008201d4085815b8afa385471e81c1064a19bc02e86af09ce16f46fe407582b60004020809d0152081c0a78075148601447178e11025f33440974075800208c403a813682ef075c00d41379372031c4c740759c56297c02e89b9131e232410d8075033e019425f8e5d19a204da0adc297008203ce0d48001013a02a40798a4300a238bc03b84c115920b74099815a81e708c4000807d821608bc76981e914be01f2063c23d00fb0ccc0eb407587f2100c6138c7504822cfa020c23100020ad405180a9040e0c44020807502e21154228839b07220abc19b823100020b7c17180f3091e33f462d8cf5001e082c33186610cfe09cc6bd8d0305023b9c4cd40758002028c11881df0492150403a8073003501d6340868905c603cc2478cfd00fa01ea039c28f0c222fd460b81c918a901061888001040e02a405182b50462006c020845507360abc0dc82e318b6082c4dc40418622000410380a9013a028c15a8231018e05dc0208073041501064d480750d8e380c02041778a82081c054809d01460ccc157828f0aee01d40f18c5b1d12015457c832702ee064c2f841e3844a078c0e48b8e80eb01d44d440c78002081c051823105c20ccc14781fb018d0a3e5af8c50848b0914308828e867f15dc2fa85f107de16fc67986fc862300040e5801a85c307744dc42b985c60cda15ac23100020ae417082fd01ee0ad43168207062203c4151820a86230a4400d42e181460ae40ef823104921b2c1f78e971d1e0004103809d01520b84188823103961452122c24515d1072e5c78aa103962e0a194c8cb0d76231a17ec32913750b860008231049216b40ef86cb0c920fbc17e82e100350bf6124823103be1b2c2ae82fd06531aec4da42fd808226aa151c33305450ae6118800105fa26e407b810b045e0ad404e82070c5a0ae414984b30666082a17ec231000226e405182fd056b081c15a42fd846200044dc810b045e3a3c74b85ad013a02a410382b90aee1b2c32487090aba0dac13b82e105fa0c460268c5b1d121d2c09d42fd8b5a0a4c1d08333091213046db86af07be135c275803a85d733c44f942e186d609d40b9820b07ea0ccc19286ab09aa13a4149817d073a0b660a58cf4857307740c38333064e3a2414942b5813a02a41578515041609fc039c04d00e6344474442af866606e400d42a38526006a05ec0bd0d250a4e14989d718150a4e14981cb1ae62f92149cab103922b6a148c28b0bfe0a3e5fa8c1703962bb2145cc1917ee072c5774249849231cc3068c708493184430a8c7883bf077c63a85ff18e5)) (q (ReplayFast.packedGroup 6 0x33143568ca50d2e1744106820f00ee0054095836d06be02140fc895680ef0d1431383d501fe01dc01280e5812a225206ec5bb035633145b9892c81af2ccc06b8c3881ab035403a404b960e0374586400b81d60004025800b041a038e0e6803080970004075820d0095025e0068d78810b2ffc5ec8c3f1666096c61b4075802a2ffc5ec82351875002600486c480a703945cf404b8016038400a85fb01d6000448a8675041e08ec5df400f806a1c0c6838d03001e014c04b84df0cf100e67058afe803300643018caf1cb1002e075800b041a0002005c00101d6057c07980e1041e064c015803900160f2419e82e30d0a11bc70488270905002e01c800101d6057c07980e1041e064c0d585590016061201cc00101d6057c07980e1041e064c0188181005600e41cd80f0807300c4015810b00ea23240718085009605543428035007205745b58a2c8327000407580f30ab239ea005c5390016351c2d440f581c6035459f40f381d606ac00085bb0c4e0a5c2ac862901e603d42cb8549195e0cf4342820f067203fc49682f705e61902079c15f000218a407980f4810b2ffc0428bd881eb03d448a418781fe05e40268bae830b03fc684804d1a1506065838b05038e2c0a0afc15f01c20094018415f81c2009400080eb0c4e083c06f810111290386000820901d5037e0af80e11872037c57440e181c2038c567415f960e037c53c415b82b6057a0b8c08b0061044e46686b9118d022e045811317fd05ae063807282bf30fc3028c3a82b7182c30b8c7a8227022c089413786522322089c113157503ae07581338002159410b835c802f005c5678b0701c230e2095ccc50451047e25f82be8217042c3048619187d042e61c860b18e903de4dc89bd0d7226d2075c0eb01ed03e62b08b5a81ef07ec4ab40eb81ea098c0e680f701d600fc19982e303ba072c03d839b13722ef43048bc281ef073407b80eb0002156474787fd0e163a5c01588011be6266415184d709ce3a1472240f7842a0002075c0eb01eb0a1c5c140f38b4603c6077807a81d7000431481cc809700540128e3714ca2ffc5ec804b010901d661c85af1825005600a8bff1bf630ea012c075004a2ffa02ec05d14bd008e0118c931da60c02013c0270c8d01b60368c3b186207b4567402f805e2f6456781e5187502ee0b580bb159d01f60698aa080bb15ec715805d00f9036667381850389025604a80d881cb035459040bb817630e2040c081173d034e58080d31641036e11683d9098d031e11389ce809f07e42a3404b8d021a240278cef0095022e29981d303a22baa042c1c9038e30c203ac02501b62f62039c2fd1371012630185f6808300dc3318cb301e60dfa01fcb83171e07245d940318092263a015c0f70215008625f83a715321652000c073005600840208231000200fc10f80750afa38f40c981c10a820b7c333805d00b6021425f8263006102160ad8181093501f602d8dc6807f01cc0208231007e3be403ac001046201cc01081930056010406381330d8638ac52f805b0cce098c03a838f070e134c27083d707ed01d6229837308a901ce039802b008208c4000807501e20104039823101ca01d601080c7008201cc2af835c806300c422a40738082087c0158021046200040398075149a198c2fb826300fa32cc301819e80fb293413185f71c36024433185770d3e01f40cf839b053d01f61fa836b053e091400d407580e6010410f802b004208c400085f50e6a012433285771cb206e413f824906660b7c07c866d02f23b340a5848f127a01ea039c001003600840ef80c70056010400082910c5a0e6c07c808b057201ea024cb4f132d00ae0108041046200ac024807d01ee031c71e83250cde04aa024c02b0082087c118802101ee00fe01181368057000413182310042000407b802b05fa0814024803f049201d46df87511999012610280c703ba061c2af83271cca06d2015c231004203dc0208001043e14540158049037209fc124817902be00d40a88455009e33a41cc80f4809300ac10f85ad0d9619241b5855d009205e40398ec5039618b45fc83f480e713546f08090809301cc74282928057021406340218042098c00040238afa38f407581c0804300040208049005608c402080490046047c3b88a1d039e11440b8850d00420b7c171848f1cfd0086010815b8972065208fc0410092008c0d482310216047c2808eeb026e15f471e81c11aa6003c2b5856902f23b7413b84451a05047e11880410216008c09b857d1c7a056c0e0866f08a21154002800f00b605e464282dd1a02047a09bc50f09c609740f0407d8af6192a024c0230082087c024807d149a0c04769857d0a0901f60118001046201244c7813705be199c03e81a303ae339c0d041a38462199c020857b1c56001402e805b09063b1427284df06c101f602482310002008c09b82df131e01f450e41379c5e38f452f8e39026d01f603e81d71c6215fc0c281a18d2203ce25f807a80fb010410f82310af60f440bc83371c56003452f857b046201040f3831d08a2080c0e7852d034a1e341c98cbc8093000411880230082087c024850f029e01f4669857d02b607041f5800502be03cc22a414f9c4a3b4c71740eb801a0cac2fb40498462042a018c5010ee23b72011c031004601041188001009203ac078c66302f2) (q (ReplayFast.packedGroup 6 0x361a281a9112a227401385bb041a391c017857b0ab238ac52f8d6308ba0cec006805b0d3a080c3418160806f005c1a2800b000e000401b80231a7a009c00a895702b6008444d403781ee009401440178016001c0d480010afa38f40e08013002e00dc30f8039826e085403e40378e8600dc01c861d01762254017856519f100e609b80210a29005e003857d0382004c71e80010b6e06a401c861f002e11e201cc0071c7a002c00080390c36187405d82df00da225201cc0070afa07040098e3d000216dc0d485f3002f17c400b809e806f16dc2f88d890c3a02ea012c095041e009a010c095042e00ba00cc2df03ae00c2005c0a30015005e16f80f8802b06a42bd85590b3616a2005c00b04d2001c00a83c505660ce200accc90017098c0058007002a3b4c1e24015867a001c01582df0789002e00380010afa002c30f861d1c6203f2005c263000e00042db83390afa041471e40078002005c2e78021000e005c2f6800b0002187400c80cb1d9e099c2f585b7194a33146d9400b800e000400b861b0c3e009400a80210016083c00c85ed0c3a17ec063888b12a225342068c39167e31c406d8c12804b000410b800b8032008400380170bda000430f8039004a086434c8001000e005c30f80250c36005430e800b006d009600c801700420004003861d04ce17b40d38565030600940008007002e006430f861d00160834063889c8073005c00080070c3a186c30f80df011600de00c8894804b0c9c0654019800e005c000861b0c3e00640128217041e03a400a804a804b006400b80210002001c30e861f03ee010200cc0a30002001c00b861f0c3a040200bc017000e000410980190a2a1d0c0e640198002005c00c8021000e16dc01b803d004a0ccc01c40258002084c012403d8426175436c860f0c7201ec33840378002005c00c82130042001c27e8037055e00e633186af09d63ada01bc5770386109c23c4025807e006a00cc263002f00f40558001000e006400b8039008a008410c833d006e009201cc74300ee00541174037949a0b8c0244025804a037c44a4017808a00f400c8021000e00042b28217041a005c3a1807700ae08ba00bce870cc606d43b88037080e005c460889d018e00e473286550d2e36ca022c03d003200840038133014e010610c833900be03fa01ec0190002001c2db803d0e8601dc2ea822f0aca005201ec0190042001c0008663149a010401e83ab196601dc00a8953130a23644b7897b11260a9425583591872304c487816d045608b41938db308fa2d22020c02100320004003803d008201dc00a898e808329342bb81c3008a06ea01ccb6b03d6088c6128b6908ca30ba00cc0210002001c00c8055009e0ce41e383cd079e00e41938ccd00ea005410c804100f204dc117825714c901e628786a9013101d6106816a80ab000400380190072015400a851480ab001c00085b7009e10b42f9852b0105013e00080070b6e01e40008007004200642f7804f0002001c00c803907da159410680c700ae01064aa89530d76254201ec5b70aca175201cc5b70aee3a8c2f983ed192e183a00cc0210002001c2db8a4d00aa32cc01e807507920f3c01c85f308a614ac29d84bf088e010400c85f7043100e61e783ed192e01ec01c407589fa000201ec02100aa32cc5268001000e16dc03a842d079e10f42f9852b010a086470d85f7007a03ea042c00101070f3c1ae40758002001c2db807500f322bc2f940758042015465986630002001c2db83ed0866175407c80a31c12003c07d40558002001c2db85590aee17cc1f68055096100a608988c88043000403a856509ba0004003802100520a340b84075805200840038001051a01d203bc0770c32185461d40779872185c6384075802a00c202acc970ba900a601080010052084c071402980020a34003400b801603d406b402180021744003861d0c36187c014802100aa01d423a810100ee0c8c08083391c46013414480011c361b2417a82f7019e0fc408083b3030e0d8c16240758002001c30f80210052173c30e861b0646015c44a80df00ea01de267821880eb013470d8dd10189015e00a84dd0115015600080070c3e008430d8915002a0834267808a804300a400080070c36187c2fd8217041e005448a867500420344074895700aa021c03a822317a2015c60a407597ae30a402bc54d0e9901565ff8bd91876097c56740218002001c30d861f042e005440385d112fa24540148083041e18742db889512ae0cf417188db00aa1ccc0108057010d015630e861f14ce29945ff8c39183e08dc2028419082a30d43ff897f12ea015427a83f10dcd00a600085cf000e187430d861f0052085c10681b5006e12ec01cc08b01c900a600080070c3a186c30f85fb002a245433a8077005201e401c807504c2255c38b822d0dee2f441e58c1480f3005401480d5001501de00380010c36187c00a820f0097031c4ab4039960e2c1401c8b0e8017012c57f4007800203ac0058c93125a001a027c5150e160052003c0e1009e03ac0008077041a001c0ad801512a5001e070804f068a01dc07580010b76002c649820d035601cc69e859b0406255c0068007004a03bc03c407781d6000400580e1041a173c03b80dd052e189c00a880880ef000407585bb0016324c0d580e10b9e0d141018007001a) (ReplayFast.packedGroup 6 0x9ea00ac05900062afc3cf4003802a0c7c0988af1000605bc017804f149a0bb46e882650036081c6ec84d715a2040c4da89f114722654519404f80c6005600a8263009e016618e8338809f005473484ff09de134c2688e0902de3424001804f149a0b8c4c489391a063684086850911f6048c4da89f113aa286c51c8a2b0cbe348c22b84a50e3a1c8c2c986e50e721714234876f06ca28441a48061097e3ba41d2404f8006005402789151cd213fc27784d309a238240868263014639f416382e50142026c08a814d02a2054c77880fb0ce607fc00f8059093619644ea8a3714562844756858d08d5013e704816f1a12028c1318ac31ce6320c172852f014206d4041401580060054190831d009e0b8c04c88fa809f0054199831d0642025427f80031272104c48a865113e2231c4ea8a37036e09540578ead180a38e459a4015812a000c1638ddd03ea005452682df05c6013c04cc989015a24e2027c8e311ae21f446e88d311fa197c0db8315055a095405784db0495005602780150672026417240958006029c190831d06663ad46d680bf05c6262416388fb091e04340628917110e24ec48f891b00ca0954092877d036e000439187210dca1c1c69481ef093a06bc04a8b64818b02b447d40c196ca2f3a05fc915127228e4209810d058e0b944b189f113aa286c51b8a2b024e1df475684a31b25029e053832b05be005205ac1bf037a14dc29240ad936a27c4463881f1471029e0b78dad1bc234941038338813f023435c80750052066c50e408d93ee288c0cd88cc800705bc1638003063e1d445788c8b026205d40908497026a32e404f80a705da041c26a84d709de37443648ad104ca006c04680c8814f02fc3de8861008e202204fc31f02ea02b4645812102622bc4358816f058e239448288df11b606dc18b877d0e420bb466a81f50496094c6e8408d82060fcc1fe8d670051018e57886b105c9000e00182df063a013e19580158b8600aa001c2e7058e013c2558015124226844b4883d1072048c75a89e909e602344fb831b008e229c7048e69021a13fc0a18d9b13da1b7c370800102ca058c066859306060634234872d016a0d34001404789e6027a00ac04f09560b1c09280a7002a246448989431a461c8c37288250d72222449f826301463824086814500c201ac6e78100802b049417382c71d6a005413180a31c1239a408684ef02861b7c37180cd0ed2344c1fe80ff1dae0ce200ac4ab00020c0c394801512ae2254240897c802b005444e819b1359005609284ab0a060c5404b88cd008e22ec451865f002a1c8c38f8725032e1db4372879d0992133439d8cdf0eae1a9c03185df0681029e027808d827a0642027c04f11ca0b8c012832106720c8404c404f818202340538e6909fe13bc704810d02de342428182c7024e013c17188df11b6241447888f50cbe1df422b849f0e3a1c8c39c859306ca171423486b911d60d2447f84bf0b461a82027c1271cd2134c2688263014639f470482c7122a2dd4209802b0142026c0a6815102a6045418a81b71de2040407d867303ea07fc1fe8439015a007c02780590936196415687230e421bc43668cd5031e094426585e10272285a046c0c1011a029e01982e311a9023606082c7014e0b8c46f88db120a023444140a781822454209802b1b12099405340c195860c8468d86691906007419c40bb8cba1eba053c0af19ca095471c8b1a813f10646b3401d82f200746d6409982de1a6c5618d8705fe04541038178812f12ac22c82fb104102567178a40811b197c3d74039807227c2028c4ff06422b0c68d8e4d022e0142045c4ff1916041c2458bd4810f0aa4150408584da0dba041c219044208042ea407d914e0d644d040798b42321c01c40778fd21f9c02f8d650b99013e0278a2680eb0d6c4fb406d85a209540db81f080bf250c35c893e806700cc4a0405b9a6e27d202bc023140d00e601c89f280ab399c74d4053989203ea028c4890cd218ca012c02513ed013e35b8a24809b3c144ed404b8b96188a024c5131b11011e44e88951a46229a022c19b13f501062f080e6807f0c5c1ff403d84260ba201cc6bb13e900de1688586805f38e40de81351a2d009e50286b91411009635b89f480471aec502401980d20f8200ac2cf00d6348c6b881468027240c48286b511fd004616088ad002900160b4800500260302002c1690182025c0028011009a02da00ac40f1221003603583e6801712bc6ca4007800e019403488e8800f22cc03588808003001c0068019001638c42c08e2f0002389407680150c562bc40658eb9011a0fca00ac0070016003400c80ed002a053c0154019801a0994099800700161b0c70a8e391da600640154017886201ea006c007008e002e0068007002e002c0a78015004309940154017800e0034718857d1c5e002c0008ed3002a104c48a8d89004e09541078053160d0056718857f00a238ac71782df01b20682006c0010016003400a82650071005600b8001002a0084000800b002e0034011802f000d008e20980251b1100560068017000e01cc0158023004d00360068265001a005c1a2800b000e000410a8209042600dc0f48d3d066600540bb403781ee00a4069821a801b005c01b80070002002c006402f8046009c44e400d801a008604a80bb041e189c013802112ad)))) (q (q (ReplayFast.packedGroup 6 0x12c381867f1af6340a026c2dd091e09940518e09000613fc65d8cf702fe3bc426f84eb00aa023c63f403b85ca00de13280a31c12000c0564019858e000c002801905be0b8c55f803704ca00ec46a89391242066c008893080773af401d816700c601340328ceb0dda1b8c38f814708f612ac4ea8af713e1013601d806311ca237c4708d2f036e37044e6403b91ce280c05089e2806f222445588a3114e09ac1858d2f0dda1c7c2c3889c805b168c6cb401980060b1c0168019147e250450388cb062600dc4818065024634ac23b86ed145e1b8c27b8147095628da01bc313058e0b744ed809513e9006601680050032222401989391986392421f81db09ee24bc0a48931076e24d200cc02d000a099400182c7006e0ce4183806d02ce00ec0268b7511f613ec6c18cc3087e13dc47988eb11e223d40588018809b0b74724804d13aa321c4f8404d809a321c012406d9b4613ec6c18cc31c9227f44fc840b11cd011e0468904806f14240168005119a196c6c484fb1b06330c724843f0a36076c27b88bf116a220c45d849d1d76010c035812314921102016c00504ca17ec00182c70d461b4c19c8307006e250450388cb13ea26ec35e802d036e02bc3d18c590e561bb4182871f008d00de002826506720c1c36980030102249417288891232095449081b70fce0754287891d04d600dc390870700da24bc26081b31266032c0598a531cfe2caa040c00504ca1b4c35185fb00060b1c044802d013e020435f87a30e560c141728e49136a3a444f84081800a099436984a900223b4403e83590101027e4f180bb1349022616388a71156022444e4081990e267201dc1230f0a0bec0c4402d800213ec6c181db01960202013c11d015e1762011c11b06ae02fa008c0ab0ba200b2002c011157e0014011801b1bb600c2011c00500222afc0018027004600c2013cabf05c60b7c16389611312236c44a896912e2244c0928167061632a4697810f021a1bb406689830dc61d946278aa512f20d544be400580222afc17182df0006009c3a88077013e21c450188fb146621b44ea89f1118e286c032841b000a28e432f8695061a2bdc38f879d0d4e176c4da40058ea22afc1938173053a348401d8dbf000a2a9a04fc011004e01dc3a88abf05c60b7c0018045016e027c19381730c7e029414e40b78fa61f54771832715ea34846e281351bb239846e440839146066c4e5404593c6239c02288aa80ef0b8c0018263014638246ec8e7d09fe3bbc6cf8077006a312405b40779c12028c131800300a500ee25f848f02d2198c1938d210a7a3714730817d1cc600ea013c011157e0b8c16f8003058e01dc13180a31c120ce4011810d060e014c01a8ef103ea009c49c8a0311f6275451c816713e21a54135865f01062bda013cee300be329c013407780222afc17182df00060b1c03b88a713e223944f1892100ca12ac1f180af134101de0088abf05c6000c05c88c9127e28cc502807711fd02e60088abf05c602e4063893911f6275446381670616345437686e30e3e14fc41040c7802202e416f8003058e031c0648889123a09640cd8ee104d624c42778eb7014e13ac5ce833319b6017a064c30b1952293c08686ed019a05e437187650156209445d84170e89031e17182df11aa2384441812702ce0c2c6e08259084635f447a84ff014e2e741998bac81732afc171800311ce24944558a030143025c4d2407782ce0c2c7298824808f09ac15340239c12028c13182e3091e0b7c001850f0cc6014c624814b001e047c07f4011804600440b48af105ca04ec01540238022392405c40118006028416e8023008e13ec4a08a071476240c4c980771196019412c8011144a145c50a807b0b5a1b3a03bc4fb1cc2098c0518e0909ee147c681870301f636a408040478046028416e82c7128228dc481899300561e5419284eb008e350446540478246011c75b8a2080470284011826300ee1b4c015409993fe249450189c70c8a1cc203bc0231c12098c05180a105ba000c27b851f1a061c0c02940559d0e14b410140238142008c27d807709ee146c28e8c0d03b634b402a801b112a263c4bc8067086d0156328805500ca026455540558ca2363446488b500aa179a03bc4fb05ba236c47f858909ee146c28e86510f0234b45e640238006008c06381370a2a01dc501893902f602bc4da4077814200ac28a879509d60b1c03b86bb0246011c75b8a1c818f028416e8dbc8047028416e8003058e008c6de80c7145624e44ea8167021e0c3c4da40c78b9a1aec2d08dcb0e6228b2011c0231405028605082e4818b231447c8a29130e280449b830b08ed028605084b7155e2b2c08d864f1d3a159c0bc80ab0152349c05fc3b90e95028605080bf018339244ea40bf8b42028672480a0814f09bc6d786c48143000c05380a104c6028c70480ad82a2014a053c003140628dc1638eaf007219744c48a33127228ac2c482cd0946044433e40a1814201e44fa88cb0b9a28ec20e8a2e80f301e42e640a18006015a004c0c117fa00246a7409b8136247c187899e81370c2c31240998cee2aa204ac65f04d60aaa041c71d0e4e0bc2031c30f06162682030c34b15a500be3228c04802b06dc6024003800600bc00a404f981a331c6c1897911b6102c4c0402f89f605bc0bf80a902fa0ccc10382f90212) (ReplayFast.packedGroup 6 0x16006800b09f639840018e79157e27d441f883b11ca00140078ac902362704328847100de25a402d85ad05ae3172007cabf097a04b453d874b0c9e06b440e400d8006002c73c84fb157e142c0078db91bb2003409e8017156632346068b93067a005419b81db090a122424582ef04220854167806502b22b8456f80110c1a284a006cdb9157e0032007c003001639e455f8e49181a00540ed800f059e12844658db5116a22747358010801f004c46a88831206237c735802711cd003672480128017000c73c800b001a01d44f8400b801a000c0078a390cbe007c73c89b514660c5c2ed800b11f6007450186950d4e1e843928d230029002e007801f136a003451c8003001639e451985db118e1d4450d841b10e221b400286b10e8e270c501826f022a275413580c30031007e00789d5001e000c73c8a33001a28e449c83190cbe231c4da85db131202bc5c484db049d00760018b92803317d42288c4c801f00340018e79001d0046167806b036e01ec55c83011c7a38e44ee400d802227c4005801f001629340018d05001a004447d80190cc6246c450899b08b21bb4371801d15aa2724256882112b500764cd84590dda1c1452689c502ce27440178c0113920a144ad85b50b0a0b3c6ae401180162934008801b13810046001800b1a0a0074008801f123a267404b8014803f293400d40118006341452688a31112227401688ab00220b2c13586ed0e3e0a9c0db8894803b00340058a4d11c2006e0018198802322240168a4f11550036001800b1a0a198c526850f000a130c6598e29058609c473c8337067a35d41838253003606d402e80110caa14dc2a285430b5217f403784250bae1d2c0948eb7003e158c04e821f03ea007400689b513e206dc12687110de224e450180af18b10076002800b0586000c19e81b5098639e47148cb3002219542a285430a6e16a4037874b1d6e158c2878d750cc61094094801f013a087c0fa8179021a17f42eb801b0c863414526801d13da127c011401d867a094c19b8307149a00740cc899c803b06dc126870d0e22164c3788d3b1182116449a4011955e046c787839502ad002e010800b00a2000c00e801109fe240c4ed89f5140e0b2c13580a7175100460058011004213fc6ec80a901163984288845b00060c9c57a8ecd066a122c24b849904222f5405e864f006620b2008c021005627c40158939006a0494015800b00a2231c4da8019015e004437686e30f0a18f201ac02b003a23ea015c00b003a00ac01b8038805700ac35d84ff007600d449f888912322494184812505a612a448e8d910e461db43728d39189e24c449780ab08760eba01ac003006e0cf409b803500e500ee6e688e0806f000c73c4035812e006a015c0031cd5004652780110319002e005802180420022005c01d00060024132801b066e0c841938035118e002c501802b018a27ba01ac003066e002413282790b41008e49089e300fa27a200ec01d0006008c19b8331033201c2011c0090036099400e8d5b0046231c5018a37005726d401c80271271008e6ad80030056008c0048265003a00d42f28a211282232c5038359137500d603c805680570024132801d000602ac75b8179007a046c32880330b420302011c4b71d622b2c3278e9d0045007600482650056006c132800302de2b0c34d8321016a0bfc00e82051906024c141400b8016274c16489ee806706741378294805f39d44e8402d91560c3c44e400d9152003445240258cca12fc77640198136248c04d89a3062a278200bcdb51195005600d80088023268c45480af1245003e7738279066d003644c8c071141002e16b8e8c8013000c19e4005815204640bc4003800a002c578800300ee00ea001c00504ca002c6ed81690ea22bc400182c700120b8c55f8339060e0564006889512e2265c4b4897d11b626244b0865f065d003633a85fb001a275450189f11472231c47d886b10de09ac32f869500ca095469186c100021c74390871f0f4a1c1c3ce81ef0d4e0a6c0d885dd0bbe0da4294400d808e003445388e513d2019412a8041083227ac54e80171741003602286950cbe003404184ab1a461c8c38f86e50f3a2094353873f0bae22fc01688b500d61dbc69488c1021a3792006c65f036e220c4708dc104aa0a9c390871f19aa1e7401f86a711e6175c016807b11d6003403484ff014e2b32006c8f511e2220c03d804311d601a40304009800a09940058af100060b940b48af11e263924196874700e204ec3288e3914d200240068989118e27c47578255002900264fa8993119609ac0db825500120002006c9150ca200940db86b7009228c412a802e80170014008800f001a0014008844b00162452008c019157e0b8c0058005000600444be88db112a25c448989890ef2255a008c265002100660058005001a0b1c4c988951226265c35b898909f6013a006c0050016099400189711226264c4b08c870da625a2005c00504ca0064225800f006a1b4c01982c7000a00642258e09021a003c01b803504ca1b4c026818b00a6000c02580a30246002c5158a1b001a284462484491255002e0a18ca70dc20c4c36a8593147e277c0058a3080a72dd447d404b940e02644734035800a006401b800f05c900ce0198938801f3824051826500060b8c0c58c4900a624ac01a8449001e)) (q (ReplayFast.packedGroup 3 0x231c00c88fb0246000c4da8a3304ae199c00089d5001e28e46b086ed0dde1c1437186db0842284425f86910062161403282d5027e0a640f94011800a003c773801b000a2bc4005800f010e00a4010813d02de3ad4008801d08aa1ae4509807b0f0500860058005001e0064771401f84ca016428080ab0ba2087411080911d850076001831d010a0af425f802500fe136200cc4c3025d002e00580048023048c75a8a2313be13cc20c8853132d003e0018c84801b001433a800b8006321401040078832107c49440058006002c73c800d13e62afc002813d181a00540ed85ad001e279400386ce801f0b6c2c489e715bd) (q (ReplayFast.packedGroup 2 0x98c0044001800600140008abf1cf2321400b8e49181a00540ed80130b5a128403282db155228ec2c58a1480030014578800d0016250449c888900022bc400c88d50956199c001891d001e017c56c801f125e24c40038067154a1da439e86e3028211fc1c183810b0a2b1436b400b800639e4002800b0022) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19809 : (runProg 6 (evenMask 217) (s19809,get4 s19809 0) p19809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h86 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u22 := (R u86 Z1095 86)
  have u94 := (R u96 (R u86 (R u78 Z1559 78) 86) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4298 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1077 86),Z5744,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2051,Z7506,Z2051,Z2051⟩,Z2843⟩,⟨⟨(R u1 Z200 1),Z4748,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1312,Z6733,Z1312,Z1312⟩,(R u43 Z2224 43),Z3087⟩,⟨⟨(R Z405 u80 80),Z5053,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u32 32),(R (R (R Z6923 u16 16) u80 80) u94 94),(R (R (R Z1540 u14 14) u22 22) u32 32),(R (R (R Z1540 u14 14) u22 22) u32 32)⟩,(R u109 (R u78 Z2364 78) 109),Z3501⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R (R Z5401 u62 62) u84 84) u126 126),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1859,(R (R Z7297 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2617 113),Z3817⟩⟩,⟨⟨⟨Z35,(R Z4436 u90 90),Z35,Z35⟩,⟨(R (R u86 Z1147 86) u94 94),(R (R Z5835 u62 62) u126 126),(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨Z2068,(R Z7588 u94 94),Z2068,Z2068⟩,Z2872⟩,⟨⟨(R u78 Z284 78),(R Z4833 u90 90),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1360,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1360,Z1360⟩,(R u43 Z2244 43),(R Z3153 u126 126)⟩,⟨⟨Z512,(R (R Z5256 u62 62) u126 126),Z512,Z512⟩,⟨(R u96 Z1602 96),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2490 49),Z3577⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,(R (R Z7337 u16 16) u80 80),Z1885,Z1885⟩,Z2668,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4512,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1164,Z5972,Z1164,Z1164⟩,⟨Z2090,(R Z7658 u94 94),Z2090,Z2090⟩,Z2942⟩,⟨⟨Z341,(R (R Z4892 u62 62) u126 126),Z341,Z341⟩,⟨Z1409,Z6801,Z1409,Z1409⟩,(R u107 Z2277 107),(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5310 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7140 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2517 113),Z3672⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5596 u62 62) u90 90) u126 126),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1961,(R (R (R Z7366 u16 16) u80 80) u94 94),Z1961,Z1961⟩,(R u113 Z2720 113),(R Z4060 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4644 u62 62) u126 126),Z141,Z141⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z6366 u94 94),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7771 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z366,(R (R (R Z4989 u62 62) u90 90) u126 126),Z366,Z366⟩,⟨Z1449,Z6844,Z1449,Z1449⟩,(R u109 Z2322 109),Z3433⟩,⟨⟨(R Z617 u80 80),(R (R (R (R Z5350 u62 62) u84 84) u90 90) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1781,(R Z7193 u94 94),Z1781,Z1781⟩,(R u113 Z2553 113),Z3741⟩,⟨⟨Z1003,Z5658,Z1003,Z1003⟩,⟨Z2018,(R Z7435 u94 94),Z2018,Z2018⟩,Z2807,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1125 86),(R (R Z5752 u62 62) u126 126),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2055,Z7519,Z2055,Z2055⟩,(R u64 Z2848 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z4782 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z6737,Z1316,Z1316⟩,(R u107 Z2229 107),Z3098⟩,⟨⟨(R u65 Z440 65),(R Z5196 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1583,(R Z6992 u94 94),Z1583,Z1583⟩,(R u45 (R u43 Z2395 43) 45),Z3517⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5410 u62 62) u84 84) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1870,(R (R Z7308 u16 16) u80 80),Z1870,Z1870⟩,Z2646,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4456 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1152,Z5854,Z1152,Z1152⟩,⟨Z2077,(R Z7600 u94 94),Z2077,Z2077⟩,Z2879⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4854,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1382,(R (R Z6774 u16 16) u80 80),Z1382,Z1382⟩,(R u43 Z2248 43),Z3252⟩,⟨⟨(R u107 Z542 107),Z5277,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1610,(R Z7073 u94 94),Z1610,Z1610⟩,(R u49 Z2505 49),Z3598⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5562 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,(R (R Z7343 u16 16) u80 80),Z1889,Z1889⟩,(R Z2677 u84 84),Z3984⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,Z6001,Z1168,Z1168⟩,⟨Z2094,Z7695,Z2094,Z2094⟩,(R Z2972 u62 62)⟩,⟨⟨(R Z349 u87 87),(R (R Z4899 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1415,Z6810,Z1415,Z1415⟩,(R u45 Z2308 45),Z3322⟩,⟨⟨(R Z591 u16 16),(R (R Z5331 u84 84) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1731,Z7146,Z1731,Z1731⟩,(R u113 Z2521 113),Z3684⟩,⟨⟨Z991,(R Z5620 u90 90),Z991,Z991⟩,⟨Z1981,(R (R Z7372 u16 16) u80 80),Z1981,Z1981⟩,(R Z2757 u22 22),Z4080⟩⟩,⟨⟨⟨Z160,Z4696,Z160,Z160⟩,⟨(R u96 Z1247 96),Z6476,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2177,(R Z7777 u94 94),Z2177,Z2177⟩,(R u107 Z3037 107)⟩,⟨⟨Z380,Z5026,Z380,Z380⟩,⟨Z1467,(R Z6850 u94 94),Z1467,Z1467⟩,(R u109 Z2326 109),Z3460⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1807,(R Z7218 u94 94),Z1807,Z1807⟩,(R u113 Z2557 113),Z3760⟩,⟨⟨Z1007,(R (R Z5685 u62 62) u126 126),Z1007,Z1007⟩,⟨Z2025,Z7449,Z2025,Z2025⟩,Z2815,(R (R Z4248 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4392 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1133 86),(R (R Z5809 u62 62) u126 126),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2060,(R Z7532 u94 94),Z2060,Z2060⟩,(R u64 Z2854 64)⟩,⟨⟨(R u65 Z239 65),(R Z4792 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1320,Z6741,Z1320,Z1320⟩,(R u107 Z2236 107),(R Z3103 u128 128)⟩,⟨⟨(R Z484 u14 14),(R Z5205 u84 84),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1587,(R Z7005 u94 94),Z1587,Z1587⟩,(R u109 (R u107 Z2421 107) 109),Z3542⟩,⟨⟨Z761,(R Z5414 u84 84),Z761,Z761⟩,⟨Z1876,(R (R Z7315 u16 16) u80 80),Z1876,Z1876⟩,Z2651,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4472,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1156,(R (R Z5862 u62 62) u126 126),Z1156,Z1156⟩,⟨Z2081,(R Z7643 u94 94),Z2081,Z2081⟩,(R Z2890 u128 128)⟩,⟨⟨Z309,Z4872,Z309,Z309⟩,⟨Z1388,(R Z6784 u94 94),Z1388,Z1388⟩,(R u107 Z2269 107),(R Z3261 u128 128)⟩,⟨⟨(R u107 Z551 107),(R (R Z5290 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1624 u87 87),(R Z7098 u94 94),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u113 Z2509 113),Z3620⟩,⟨⟨Z898,(R (R (R Z5575 u62 62) u87 87) u126 126),Z898,Z898⟩,⟨(R u109 Z1930 109),(R (R Z7351 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2681,(R Z4000 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4592,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R (R Z6108 u16 16) u80 80),Z1174,Z1174⟩,⟨Z2099,(R Z7735 u94 94),Z2099,Z2099⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨Z353,Z4928,Z353,Z353⟩,⟨Z1422,Z6821,Z1422,Z1422⟩,(R u109 Z2313 109),Z3357⟩,⟨⟨Z605,(R (R Z5335 u84 84) u87 87),Z605,Z605⟩,⟨Z1755,Z7164,Z1755,Z1755⟩,(R u49 Z2528 49),Z3712⟩,⟨⟨Z995,(R Z5643 u90 90),Z995,Z995⟩,⟨Z1991,(R Z7402 u94 94),Z1991,Z1991⟩,(R u86 Z2776 86),Z4104⟩⟩,⟨⟨⟨Z185,(R (R Z4704 u62 62) u126 126),Z185,Z185⟩,⟨(R Z1302 u90 90),(R Z6584 u94 94),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2203,(R Z7782 u94 94),Z2203,Z2203⟩,(R u107 Z3045 107)⟩,⟨⟨Z389,(R (R Z5034 u62 62) u126 126),Z389,Z389⟩,⟨Z1492,Z6857,Z1492,Z1492⟩,(R u45 Z2330 45),Z3465⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1827 107),(R Z7248 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2576 49),Z3769⟩,⟨⟨Z1014,(R (R Z5700 u62 62) u126 126),Z1014,Z1014⟩,⟨Z2041,(R Z7455 u94 94),Z2041,Z2041⟩,(R Z2835 u87 87),(R Z4266 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u86 Z1142 86) u94 94),Z5819,(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z2064,(R Z7536 u94 94),Z2064,Z2064⟩,(R u64 Z2860 64)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z4821 u87 87),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1324,Z6758,Z1324,Z1324⟩,(R u107 Z2240 107),(R u109 Z3145 109)⟩,⟨⟨(R u78 Z496 78),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1591,(R (R Z7054 u16 16) u80 80),Z1591,Z1591⟩,(R Z2483 u80 80),Z3551⟩,⟨⟨(R Z773 u80 80),(R (R Z5513 u87 87) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1881,(R (R Z7324 u16 16) u80 80),Z1881,Z1881⟩,Z2660,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4505 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R (R Z5868 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2085,(R Z7654 u94 94),Z2085,Z2085⟩,Z2916⟩,⟨⟨Z328,Z4879,Z328,Z328⟩,⟨Z1397,Z6796,Z1397,Z1397⟩,(R u107 Z2273 107),(R u64 Z3272 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5305 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128),Z7129,(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128)⟩,(R u113 Z2513 113),Z3642⟩,⟨⟨Z958,(R (R (R Z5582 u62 62) u87 87) u126 126),Z958,Z958⟩,⟨Z1950,(R (R (R Z7362 u16 16) u80 80) u94 94),Z1950,Z1950⟩,(R u113 Z2712 113),Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4616 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1220,Z6304,Z1220,Z1220⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7739 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2999⟩,⟨⟨Z359,(R Z4948 u84 84),Z359,Z359⟩,⟨Z1429,Z6833,Z1429,Z1429⟩,(R u109 Z2317 109),Z3392⟩,⟨⟨(R Z613 u80 80),(R (R Z5339 u84 84) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1775,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1775,Z1775⟩,(R u113 Z2549 113),Z3721⟩,⟨⟨Z999,(R (R (R Z5648 u62 62) u90 90) u126 126),Z999,Z999⟩,⟨Z1995,(R Z7425 u94 94),Z1995,Z1995⟩,Z2795,Z4206⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4732 u62 62) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1308,(R Z6722 u94 94),Z1308,Z1308⟩,⟨(R u43 Z2212 43),(R Z7787 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3065 64)⟩,⟨⟨Z398,Z5048,Z398,Z398⟩,⟨(R Z1513 u94 94),Z6871,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2357 109),Z3495⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R Z5388 u62 62) u84 84) u126 126),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1850,(R Z7261 u94 94),Z1850,Z1850⟩,(R u113 Z2603 113),Z3800⟩,⟨⟨(R Z1064 u22 22),(R (R Z5723 u62 62) u126 126),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2047,(R Z7459 u94 94),Z2047,Z2047⟩,(R Z2839 u87 87),(R Z4280 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4300 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1094 u87 87),(R (R Z5745 u62 62) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2052,Z7507,Z2052,Z2052⟩,Z2844⟩,⟨⟨(R u65 Z221 65),(R (R Z4749 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1313,Z6734,Z1313,Z1313⟩,(R u43 Z2225 43),Z3092⟩,⟨⟨(R u1 Z408 1),(R (R Z5054 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R (R Z1543 u14 14) u22 22) u32 32) u62 62),(R Z6937 u94 94),(R (R (R (R Z1543 u14 14) u22 22) u32 32) u62 62),(R (R (R (R Z1543 u14 14) u22 22) u32 32) u62 62)⟩,(R u45 (R u43 Z2383 43) 45),Z3506⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R Z5406 u62 62) u84 84) u126 126),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1862,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1862,Z1862⟩,Z2626,Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4448 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1149,(R (R Z5837 u62 62) u126 126),Z1149,Z1149⟩,⟨Z2069,(R Z7597 u94 94),Z2069,Z2069⟩,Z2873⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R (R (R Z4836 u62 62) u90 90) u126 126),(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1362,(R (R Z6771 u16 16) u80 80),Z1362,Z1362⟩,(R u43 Z2245 43),Z3211⟩,⟨⟨(R u43 Z519 43),Z5263,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u96 Z1604 96),(R (R Z7060 u16 16) u80 80),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u49 Z2491 49),Z3578⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5537 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,(R (R Z7338 u16 16) u80 80),Z1886,Z1886⟩,Z2671,Z3888⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4520,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1165,Z5984,Z1165,Z1165⟩,⟨Z2091,Z7679,Z2091,Z2091⟩,Z2946⟩,⟨⟨Z344,Z4894,Z344,Z344⟩,⟨Z1410,Z6806,Z1410,Z1410⟩,(R u107 Z2278 107),Z3318⟩,⟨⟨(R Z588 u16 16),(R (R Z5312 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7141 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2518 113),Z3680⟩,⟨⟨(R Z986 u84 84),(R Z5600 u90 90),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1962,(R (R (R Z7367 u16 16) u80 80) u94 94),Z1962,Z1962⟩,(R u113 Z2725 113),(R Z4068 u87 87)⟩⟩,⟨⟨⟨Z149,Z4648,Z149,Z149⟩,⟨(R u96 (R u86 Z1241 86) 96),(R Z6368 u94 94),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z2155,(R Z7772 u94 94),Z2155,Z2155⟩,(R u107 Z3031 107)⟩,⟨⟨Z369,Z4997,Z369,Z369⟩,⟨(R u96 Z1458 96),Z6845,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u109 Z2323 109),Z3434⟩,⟨⟨(R u45 Z631 45),(R (R Z5351 u84 84) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1782,Z7200,Z1782,Z1782⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨Z1004,(R (R Z5661 u62 62) u126 126),Z1004,Z1004⟩,⟨Z2020,Z7442,Z2020,Z2020⟩,Z2810,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4376 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1127 86),Z5789,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2056,(R Z7522 u94 94),Z2056,Z2056⟩,(R u64 Z2849 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z4785 u84 84) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,Z6738,Z1317,Z1317⟩,(R u107 Z2230 107),(R Z3099 u128 128)⟩,⟨⟨Z455,(R Z5199 u84 84),Z455,Z455⟩,⟨Z1584,(R Z7002 u94 94),Z1584,Z1584⟩,(R u109 (R u107 Z2409 107) 109),Z3519⟩,⟨⟨(R Z748 u16 16),(R Z5411 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1873,(R (R Z7309 u16 16) u80 80),Z1873,Z1873⟩,Z2647,Z3845⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4458 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1153,(R (R Z5855 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2078,(R Z7601 u94 94),Z2078,Z2078⟩,Z2882⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R (R Z4857 u62 62) u126 126),(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨Z1383,(R (R Z6777 u16 16) u80 80),Z1383,Z1383⟩,(R u43 Z2249 43),Z3255⟩,⟨⟨(R u107 Z545 107),Z5281,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1611,Z7083,Z1611,Z1611⟩,(R u113 Z2506 113),Z3599⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5563 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2678 u84 84),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4540,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1169,Z6005,Z1169,Z1169⟩,⟨Z2095,(R Z7703 u94 94),Z2095,Z2095⟩,Z2986⟩,⟨⟨(R Z350 u87 87),(R (R Z4901 u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1416,Z6812,Z1416,Z1416⟩,(R u45 Z2310 45),Z3328⟩,⟨⟨Z593,(R (R Z5332 u84 84) u87 87),Z593,Z593⟩,⟨Z1742,Z7152,Z1742,Z1742⟩,(R u49 Z2523 49),Z3686⟩,⟨⟨Z992,(R (R (R Z5630 u62 62) u90 90) u126 126),Z992,Z992⟩,⟨Z1982,(R (R Z7374 u16 16) u80 80),Z1982,Z1982⟩,(R (R Z2759 u22 22) u62 62),Z4088⟩⟩,⟨⟨⟨Z161,(R (R Z4701 u62 62) u126 126),Z161,Z161⟩,⟨Z1255,(R Z6534 u94 94),Z1255,Z1255⟩,⟨Z2178,(R Z7778 u94 94),Z2178,Z2178⟩,(R u107 Z3041 107)⟩,⟨⟨Z383,(R (R Z5027 u62 62) u126 126),Z383,Z383⟩,⟨Z1468,(R Z6851 u94 94),Z1468,Z1468⟩,(R u109 Z2327 109),Z3462⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5362 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1815 107),(R Z7229 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2558 113),Z3761⟩,⟨⟨Z1008,(R (R Z5691 u62 62) u126 126),Z1008,Z1008⟩,⟨Z2028,Z7451,Z2028,Z2028⟩,Z2818,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4404 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1134 86),(R (R Z5812 u62 62) u126 126),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2061,(R Z7533 u94 94),Z2061,Z2061⟩,(R u64 Z2855 64)⟩,⟨⟨Z247,(R Z4795 u84 84),Z247,Z247⟩,⟨Z1321,Z6742,Z1321,Z1321⟩,(R u107 Z2237 107),(R Z3104 u128 128)⟩,⟨⟨(R Z485 u14 14),(R (R (R Z5206 u62 62) u84 84) u126 126),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1588,(R Z7006 u94 94),Z1588,Z1588⟩,Z2435,Z3545⟩,⟨⟨Z764,(R (R (R Z5415 u62 62) u84 84) u126 126),Z764,Z764⟩,⟨Z1877,(R (R Z7317 u16 16) u80 80),Z1877,Z1877⟩,Z2653,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4480,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1157,(R (R Z5864 u62 62) u126 126),Z1157,Z1157⟩,⟨Z2082,Z7646,Z2082,Z2082⟩,(R Z2891 u128 128)⟩,⟨⟨Z310,Z4873,Z310,Z310⟩,⟨Z1391,Z6788,Z1391,Z1391⟩,(R u107 Z2270 107),(R Z3262 u128 128)⟩,⟨⟨(R u107 Z554 107),(R (R Z5296 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1656 96),(R Z7109 u94 94),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2510 113),Z3635⟩,⟨⟨(R Z906 u22 22),(R Z5577 u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u109 Z1931 109),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2682 49),Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,Z6122,Z1201,Z1201⟩,⟨Z2100,(R Z7736 u94 94),Z2100,Z2100⟩,(R Z2996 u90 90)⟩,⟨⟨Z354,Z4932,Z354,Z354⟩,⟨Z1423,Z6822,Z1423,Z1423⟩,(R u109 Z2314 109),Z3372⟩,⟨⟨Z607,(R (R Z5336 u84 84) u87 87),Z607,Z607⟩,⟨Z1756,(R (R Z7173 u16 16) u80 80),Z1756,Z1756⟩,(R u49 Z2529 49),Z3715⟩,⟨⟨Z996,(R Z5644 u90 90),Z996,Z996⟩,⟨Z1992,Z7405,Z1992,Z1992⟩,(R u86 Z2779 86),(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4716 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1304 u90 90),(R Z6586 u94 94),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2204,(R Z7783 u94 94),Z2204,Z2204⟩,Z3047⟩,⟨⟨Z391,(R (R Z5040 u62 62) u126 126),Z391,Z391⟩,⟨Z1503,Z6863,Z1503,Z1503⟩,(R u45 Z2331 45),Z3488⟩,⟨⟨(R u109 Z659 109),(R Z5372 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1828 107),Z7255,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2579 49),Z3793⟩,⟨⟨Z1015,(R (R Z5703 u62 62) u126 126),Z1015,Z1015⟩,⟨Z2043,(R Z7456 u94 94),Z2043,Z2043⟩,(R Z2836 u87 87),(R Z4268 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4420 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u86 Z1143 86) u94 94),(R (R Z5830 u62 62) u126 126),(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z2065,(R Z7537 u94 94),Z2065,Z2065⟩,Z2867⟩,⟨⟨(R u78 Z275 78),(R Z4822 u87 87),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1325,(R (R Z6764 u16 16) u80 80),Z1325,Z1325⟩,(R u107 Z2241 107),(R u109 Z3147 109)⟩,⟨⟨(R u78 Z498 78),(R Z5242 u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1592,(R (R Z7056 u16 16) u80 80),Z1592,Z1592⟩,(R (R Z2484 u80 80) u128 128),Z3572⟩,⟨⟨(R Z774 u80 80),(R (R Z5516 u87 87) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1882,(R (R Z7329 u16 16) u80 80),Z1882,Z1882⟩,Z2662,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4506 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,(R (R Z5869 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2087,(R Z7655 u94 94),Z2087,Z2087⟩,(R u113 Z2928 113)⟩,⟨⟨Z330,(R (R Z4881 u62 62) u126 126),Z330,Z330⟩,⟨Z1401,(R Z6797 u94 94),Z1401,Z1401⟩,(R u107 Z2274 107),(R u64 Z3281 64)⟩,⟨⟨Z559,Z5306,Z559,Z559⟩,⟨(R (R u96 (R Z1676 u80 80) 96) u128 128),(R Z7137 u94 94),(R (R u96 (R Z1676 u80 80) 96) u128 128),(R (R u96 (R Z1676 u80 80) 96) u128 128)⟩,(R u113 Z2514 113),Z3652⟩,⟨⟨Z959,(R (R (R Z5584 u62 62) u87 87) u126 126),Z959,Z959⟩,⟨Z1955,(R (R (R Z7363 u16 16) u80 80) u94 94),Z1955,Z1955⟩,(R u113 Z2714 113),Z4036⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1223 u22 22) u32 32),(R Z6314 u94 94),(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7759,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z360,(R (R (R Z4950 u62 62) u84 84) u126 126),Z360,Z360⟩,⟨Z1433,(R Z6839 u94 94),Z1433,Z1433⟩,(R u109 Z2319 109),Z3395⟩,⟨⟨(R Z614 u80 80),(R (R Z5347 u84 84) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1778,(R (R Z7186 u16 16) u80 80),Z1778,Z1778⟩,(R u113 Z2550 113),Z3722⟩,⟨⟨Z1000,(R (R (R Z5650 u62 62) u90 90) u126 126),Z1000,Z1000⟩,⟨Z1996,Z7428,Z1996,Z1996⟩,Z2796,Z4208⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4743,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1309,Z6725,Z1309,Z1309⟩,⟨(R u43 Z2213 43),(R Z7788 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z400 u80 80),(R (R Z5049 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1514 u94 94),Z6872,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 (R u78 Z2359 78) 109),Z3496⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z5393 u84 84),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1853,(R Z7263 u94 94),Z1853,Z1853⟩,(R u113 Z2605 113),Z3810⟩,⟨⟨(R Z1065 u22 22),(R (R Z5730 u62 62) u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2048,(R Z7492 u94 94),Z2048,Z2048⟩,Z2840,(R Z4284 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4302 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1122 86),(R (R Z5748 u62 62) u126 126),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2053,Z7510,Z2053,Z2053⟩,(R u64 Z2845 64)⟩,⟨⟨(R u65 Z225 65),Z4776,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1314,Z6735,Z1314,Z1314⟩,(R u107 Z2226 107),Z3093⟩,⟨⟨(R u1 Z411 1),(R (R Z5056 u62 62) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R (R Z1545 u14 14) u22 22) u32 32) u62 62),(R Z6950 u94 94),(R (R (R (R Z1545 u14 14) u22 22) u32 32) u62 62),(R (R (R (R Z1545 u14 14) u22 22) u32 32) u62 62)⟩,(R u45 (R u43 Z2393 43) 45),Z3510⟩,⟨⟨Z724,(R Z5408 u84 84),Z724,Z724⟩,⟨Z1866,(R (R Z7302 u16 16) u80 80),Z1866,Z1866⟩,Z2628,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4450 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1150,(R (R Z5850 u62 62) u126 126),Z1150,Z1150⟩,⟨Z2072,(R Z7598 u94 94),Z2072,Z2072⟩,Z2876⟩,⟨⟨(R u78 Z288 78),Z4844,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1366,(R (R Z6772 u16 16) u80 80),Z1366,Z1366⟩,(R u43 Z2246 43),(R u64 Z3220 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5266 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 Z1605 96),(R (R Z7065 u16 16) u80 80),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u49 Z2494 49),Z3579⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,(R (R Z7339 u16 16) u80 80),Z1887,Z1887⟩,Z2675,Z3889⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4524,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1166,(R Z5994 u94 94),Z1166,Z1166⟩,⟨Z2092,Z7682,Z2092,Z2092⟩,Z2962⟩,⟨⟨(R Z347 u87 87),Z4895,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1411,Z6808,Z1411,Z1411⟩,(R u45 Z2299 45),Z3320⟩,⟨⟨Z589,(R (R Z5328 u84 84) u87 87),Z589,Z589⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7142 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2519 113),Z3682⟩,⟨⟨(R Z988 u87 87),(R Z5603 u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1965,(R (R (R Z7368 u16 16) u80 80) u94 94),Z1965,Z1965⟩,(R u113 Z2726 113),(R Z4072 u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z4668 u62 62) u126 126),Z158,Z158⟩,⟨(R u96 (R u86 Z1242 86) 96),(R Z6458 u94 94),(R u96 (R u86 Z1242 86) 96),(R u96 (R u86 Z1242 86) 96)⟩,⟨Z2175,(R Z7773 u94 94),Z2175,Z2175⟩,(R u107 Z3033 107)⟩,⟨⟨Z372,(R (R Z5000 u62 62) u126 126),Z372,Z372⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z6848 u94 94),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,(R u109 Z2324 109),Z3437⟩,⟨⟨(R u45 Z633 45),(R Z5352 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1784,Z7203,Z1784,Z1784⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨Z1005,Z5677,Z1005,Z1005⟩,⟨Z2021,(R Z7444 u94 94),Z2021,Z2021⟩,Z2811,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4380 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1128 86),Z5792,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2058,Z7525,Z2058,Z2058⟩,(R u64 Z2851 64)⟩,⟨⟨(R u65 Z233 65),(R Z4790 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1318,(R Z6739 u94 94),Z1318,Z1318⟩,(R u107 Z2233 107),(R Z3100 u128 128)⟩,⟨⟨Z459,(R Z5203 u84 84),Z459,Z459⟩,⟨Z1585,(R Z7003 u94 94),Z1585,Z1585⟩,(R u109 (R u107 Z2419 107) 109),Z3538⟩,⟨⟨(R Z749 u16 16),(R Z5412 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1874,(R (R Z7310 u16 16) u80 80),Z1874,Z1874⟩,Z2648,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4462 u62 62) u90 90) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R (R Z5858 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2079,(R Z7602 u94 94),Z2079,Z2079⟩,Z2885⟩,⟨⟨Z300,Z4868,Z300,Z300⟩,⟨Z1385,Z6779,Z1385,Z1385⟩,(R u43 Z2251 43),(R Z3258 u128 128)⟩,⟨⟨(R u107 Z547 107),Z5282,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1614,(R Z7086 u94 94),Z1614,Z1614⟩,(R u113 Z2507 113),Z3601⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z7345 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2679 u84 84),(R Z3996 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4548 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1170,Z6007,Z1170,Z1170⟩,⟨Z2097,Z7720,Z2097,Z2097⟩,(R Z2993 u126 126)⟩,⟨⟨(R Z351 u87 87),(R (R Z4903 u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1417,Z6818,Z1417,Z1417⟩,(R u45 Z2311 45),Z3337⟩,⟨⟨Z594,(R (R Z5333 u84 84) u87 87),Z594,Z594⟩,⟨Z1749,Z7155,Z1749,Z1749⟩,(R u49 Z2526 49),Z3691⟩,⟨⟨Z993,(R Z5633 u90 90),Z993,Z993⟩,⟨Z1983,(R (R Z7390 u16 16) u80 80),Z1983,Z1983⟩,(R u86 Z2764 86),Z4092⟩⟩,⟨⟨⟨Z164,(R (R Z4702 u62 62) u126 126),Z164,Z164⟩,⟨Z1293,(R Z6576 u94 94),Z1293,Z1293⟩,⟨Z2201,(R Z7779 u94 94),Z2201,Z2201⟩,(R u107 Z3042 107)⟩,⟨⟨Z385,Z5031,Z385,Z385⟩,⟨Z1471,(R Z6852 u94 94),Z1471,Z1471⟩,(R u109 Z2328 109),Z3463⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5368 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1818 107),(R Z7239 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2574,Z3762⟩,⟨⟨Z1009,(R (R Z5696 u62 62) u126 126),Z1009,Z1009⟩,⟨Z2032,(R Z7453 u94 94),Z2032,Z2032⟩,Z2821,(R (R Z4260 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4408 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1137 86),(R (R Z5814 u62 62) u126 126),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2062,(R Z7534 u94 94),Z2062,Z2062⟩,(R u64 Z2857 64)⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4797 u62 62) u84 84) u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1322,Z6745,Z1322,Z1322⟩,(R u107 Z2238 107),(R u45 Z3121 45)⟩,⟨⟨(R u78 Z486 78),(R Z5207 u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1589,(R Z7007 u94 94),Z1589,Z1589⟩,(R Z2457 u16 16),Z3546⟩,⟨⟨Z767,(R Z5416 u84 84),Z767,Z767⟩,⟨Z1879,(R (R Z7321 u16 16) u80 80),Z1879,Z1879⟩,Z2654,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4484,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,Z5865,Z1158,Z1158⟩,⟨Z2083,(R Z7652 u94 94),Z2083,Z2083⟩,(R Z2892 u128 128)⟩,⟨⟨Z317,(R (R Z4874 u62 62) u126 126),Z317,Z317⟩,⟨Z1394,Z6793,Z1394,Z1394⟩,(R u107 Z2271 107),(R u64 Z3269 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5301 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 (R (R Z1672 u80 80) u94 94) 96),Z7116,(R u96 (R (R Z1672 u80 80) u94 94) 96),(R u96 (R (R Z1672 u80 80) u94 94) 96)⟩,(R u113 Z2511 113),Z3639⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R (R Z5579 u62 62) u87 87) u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1939,(R (R Z7357 u16 16) u80 80),Z1939,Z1939⟩,(R u49 Z2688 49),Z4008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4604,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1207,(R Z6134 u94 94),Z1207,Z1207⟩,⟨Z2101,(R Z7737 u94 94),Z2101,Z2101⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z356,(R (R Z4935 u62 62) u126 126),Z356,Z356⟩,⟨Z1427,Z6823,Z1427,Z1427⟩,(R u109 Z2315 109),Z3375⟩,⟨⟨Z611,(R (R Z5337 u84 84) u87 87),Z611,Z611⟩,⟨Z1768,(R (R Z7177 u16 16) u80 80),Z1768,Z1768⟩,(R u49 Z2530 49),Z3716⟩,⟨⟨Z997,(R (R (R Z5645 u62 62) u90 90) u126 126),Z997,Z997⟩,⟨Z1993,Z7406,Z1993,Z1993⟩,(R Z2781 u126 126),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨Z189,Z4720,Z189,Z189⟩,⟨(R Z1305 u90 90),(R Z6588 u94 94),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2206,(R Z7784 u94 94),Z2206,Z2206⟩,Z3052⟩,⟨⟨Z392,(R (R Z5045 u62 62) u126 126),Z392,Z392⟩,⟨Z1506,Z6869,Z1506,Z1506⟩,(R u45 Z2334 45),Z3489⟩,⟨⟨(R u109 Z660 109),(R Z5385 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1837,(R Z7258 u94 94),Z1837,Z1837⟩,(R u49 Z2588 49),Z3794⟩,⟨⟨Z1042,(R (R Z5705 u62 62) u126 126),Z1042,Z1042⟩,⟨Z2044,(R Z7457 u94 94),Z2044,Z2044⟩,(R Z2837 u87 87),(R Z4270 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4422 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u86 Z1145 86) u94 94),(R (R Z5833 u62 62) u126 126),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z2066,Z7543,Z2066,Z2066⟩,Z2869⟩,⟨⟨(R u86 (R u78 Z281 78) 86),(R (R (R Z4824 u62 62) u87 87) u126 126),(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1326,(R (R Z6767 u16 16) u80 80),Z1326,Z1326⟩,Z2242,(R u109 Z3150 109)⟩,⟨⟨(R u78 Z503 78),(R (R (R Z5245 u62 62) u90 90) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 Z1599 96),(R (R Z7057 u16 16) u80 80),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2485 u80 80) u128 128),Z3574⟩,⟨⟨(R Z775 u80 80),(R (R (R (R Z5519 u62 62) u87 87) u90 90) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1883,(R (R Z7332 u16 16) u80 80),Z1883,Z1883⟩,Z2665,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4507 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1162,(R (R Z5871 u62 62) u126 126),Z1162,Z1162⟩,⟨Z2088,(R Z7656 u94 94),Z2088,Z2088⟩,(R u113 Z2934 113)⟩,⟨⟨Z331,Z4885,Z331,Z331⟩,⟨Z1407,Z6798,Z1407,Z1407⟩,(R u107 Z2275 107),(R u64 (R (R Z3286 u32 32) u62 62) 64)⟩,⟨⟨Z565,Z5307,Z565,Z565⟩,⟨(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128),(R Z7138 u94 94),(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1677 u80 80) u94 94) 96) u128 128)⟩,(R u113 Z2515 113),Z3654⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5586 u62 62) u87 87) u126 126),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1956,(R (R (R Z7364 u16 16) u80 80) u94 94),Z1956,Z1956⟩,(R u113 Z2718 113),(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4624,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1224 u22 22),(R Z6316 u94 94),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7761,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z363,(R Z4974 u87 87),Z363,Z363⟩,⟨(R u96 Z1445 96),Z6842,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u109 Z2320 109),Z3415⟩,⟨⟨Z615,(R (R Z5348 u84 84) u90 90),Z615,Z615⟩,⟨Z1779,Z7191,Z1779,Z1779⟩,(R u113 Z2551 113),Z3724⟩,⟨⟨Z1001,(R Z5651 u90 90),Z1001,Z1001⟩,⟨Z2006,Z7429,Z2006,Z2006⟩,Z2802,Z4212⟩⟩,⟨⟨⟨(R Z193 u84 84),Z4746,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1310,Z6731,Z1310,Z1310⟩,⟨(R u43 Z2214 43),(R Z7791 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3076⟩,⟨⟨Z402,Z5050,Z402,Z402⟩,⟨(R Z1515 u94 94),Z6876,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2360 109),Z3498⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z5395 u62 62) u84 84) u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1856,(R (R Z7293 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2614 113),Z3811⟩,⟨⟨(R Z1067 u22 22),(R (R Z5736 u62 62) u126 126),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2049,Z7501,Z2049,Z2049⟩,Z2841,(R Z4294 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1124 86),(R (R Z5750 u62 62) u126 126),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2054,Z7512,Z2054,Z2054⟩,Z2847⟩,⟨⟨(R u65 Z226 65),Z4779,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,Z6736,Z1315,Z1315⟩,(R u107 Z2228 107),Z3094⟩,⟨⟨(R u65 Z434 65),(R (R Z5194 u84 84) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1572,(R Z6973 u94 94),Z1572,Z1572⟩,(R u45 (R u43 Z2394 43) 45),Z3512⟩,⟨⟨(R Z746 u16 16),(R Z5409 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1869,(R (R Z7305 u16 16) u80 80),Z1869,Z1869⟩,Z2645,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4452 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1151,(R (R Z5852 u62 62) u126 126),Z1151,Z1151⟩,⟨Z2076,(R Z7599 u94 94),Z2076,Z2076⟩,Z2878⟩,⟨⟨(R u86 Z289 86),(R (R Z4847 u62 62) u126 126),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1381,(R (R Z6773 u16 16) u80 80),Z1381,Z1381⟩,(R u43 Z2247 43),Z3237⟩,⟨⟨(R u43 Z531 43),Z5267,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1608 96),(R (R Z7066 u16 16) u80 80),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u49 Z2495 49),Z3591⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,(R (R Z7340 u16 16) u80 80),Z1888,Z1888⟩,(R Z2676 u84 84),Z3976⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4532,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R Z5996 u94 94),Z1167,Z1167⟩,⟨Z2093,(R Z7688 u94 94),Z2093,Z2093⟩,(R Z2971 u62 62)⟩,⟨⟨Z348,(R (R Z4896 u62 62) u126 126),Z348,Z348⟩,⟨Z1413,(R Z6809 u94 94),Z1413,Z1413⟩,(R u45 Z2301 45),Z3321⟩,⟨⟨(R Z590 u16 16),(R (R Z5329 u84 84) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7143 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2520 113),Z3683⟩,⟨⟨Z990,(R (R (R Z5606 u62 62) u90 90) u126 126),Z990,Z990⟩,⟨Z1972,(R (R Z7370 u16 16) u80 80),Z1972,Z1972⟩,(R (R Z2756 u22 22) u62 62),Z4076⟩⟩,⟨⟨⟨Z159,(R (R Z4688 u62 62) u126 126),Z159,Z159⟩,⟨(R u86 Z1243 86),(R Z6460 u94 94),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2176,(R Z7776 u94 94),Z2176,Z2176⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z378 u16 16),(R (R Z5010 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1466,(R Z6849 u94 94),Z1466,Z1466⟩,(R u109 Z2325 109),Z3439⟩,⟨⟨(R u45 Z634 45),(R Z5358 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u43 Z1789 43),(R Z7206 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨Z1006,(R (R Z5678 u62 62) u126 126),Z1006,Z1006⟩,⟨Z2022,Z7447,Z2022,Z2022⟩,Z2812,(R (R Z4246 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4388 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1131 86),Z5798,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2059,(R Z7531 u94 94),Z2059,Z2059⟩,Z2853⟩,⟨⟨(R u65 Z237 65),(R Z4791 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1319,Z6740,Z1319,Z1319⟩,(R u107 Z2234 107),(R Z3101 u128 128)⟩,⟨⟨Z475,(R Z5204 u84 84),Z475,Z475⟩,⟨Z1586,(R Z7004 u94 94),Z1586,Z1586⟩,(R u109 (R u107 Z2420 107) 109),Z3540⟩,⟨⟨Z750,(R (R (R Z5413 u62 62) u84 84) u126 126),Z750,Z750⟩,⟨Z1875,(R (R (R Z7311 u16 16) u80 80) u94 94),Z1875,Z1875⟩,Z2650,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4464 u62 62) u90 90) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R (R Z5860 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2080,(R Z7603 u94 94),Z2080,Z2080⟩,(R Z2888 u128 128)⟩,⟨⟨Z308,Z4869,Z308,Z308⟩,⟨Z1387,Z6781,Z1387,Z1387⟩,(R u43 Z2252 43),(R Z3260 u128 128)⟩,⟨⟨(R u107 Z548 107),(R (R Z5283 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1617,Z7087,Z1617,Z1617⟩,(R u113 Z2508 113),Z3613⟩,⟨⟨Z883,(R (R (R Z5570 u62 62) u87 87) u126 126),Z883,Z883⟩,⟨(R u109 Z1924 109),(R (R Z7348 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2680 u84 84),(R Z3998 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4552,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,Z6012,Z1173,Z1173⟩,⟨Z2098,(R Z7734 u94 94),Z2098,Z2098⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R Z352 u87 87),(R Z4921 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1421,(R Z6820 u94 94),Z1421,Z1421⟩,(R u45 Z2312 45),Z3339⟩,⟨⟨Z599,(R (R Z5334 u84 84) u87 87),Z599,Z599⟩,⟨Z1754,Z7158,Z1754,Z1754⟩,(R u49 Z2527 49),Z3708⟩,⟨⟨Z994,(R (R (R Z5636 u62 62) u90 90) u126 126),Z994,Z994⟩,⟨Z1985,Z7399,Z1985,Z1985⟩,(R u86 Z2773 86),Z4100⟩⟩,⟨⟨⟨Z176,(R (R Z4703 u62 62) u126 126),Z176,Z176⟩,⟨(R Z1301 u90 90),(R Z6582 u94 94),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2202,(R Z7780 u94 94),Z2202,Z2202⟩,(R u107 Z3044 107)⟩,⟨⟨Z386,Z5032,Z386,Z386⟩,⟨Z1477,(R Z6853 u94 94),Z1477,Z1477⟩,Z2329,Z3464⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5369 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u107 Z1819 107),Z7246,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2575,Z3763⟩,⟨⟨Z1010,Z5699,Z1010,Z1010⟩,⟨Z2038,(R Z7454 u94 94),Z2038,Z2038⟩,Z2830,(R (R Z4264 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4414 u62 62) u87 87) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1140 86),(R (R Z5816 u62 62) u126 126),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2063,(R Z7535 u94 94),Z2063,Z2063⟩,(R u64 Z2858 64)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4818 u87 87),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1323,Z6746,Z1323,Z1323⟩,(R u107 Z2239 107),(R u109 Z3143 109)⟩,⟨⟨(R u78 Z492 78),(R Z5230 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1590,(R Z7044 u94 94),Z1590,Z1590⟩,(R Z2482 u128 128),Z3547⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5417 u62 62) u84 84) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1880,(R (R (R Z7323 u16 16) u80 80) u94 94),Z1880,Z1880⟩,Z2659,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1159,(R (R Z5866 u62 62) u126 126),Z1159,Z1159⟩,⟨Z2084,(R Z7653 u94 94),Z2084,Z2084⟩,(R u49 Z2898 49)⟩,⟨⟨Z320,Z4876,Z320,Z320⟩,⟨Z1395,Z6794,Z1395,Z1395⟩,(R u107 Z2272 107),(R u64 Z3270 64)⟩,⟨⟨(R u107 Z557 107),Z5304,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128),(R Z7128 u94 94),(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1674 u80 80) u94 94) 96) u128 128)⟩,(R u113 Z2512 113),Z3641⟩,⟨⟨Z941,(R Z5581 u87 87),Z941,Z941⟩,⟨Z1943,(R (R Z7360 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2708 113),Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4608,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1211,(R (R Z6242 u16 16) u80 80),Z1211,Z1211⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7738 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨Z357,(R Z4947 u84 84),Z357,Z357⟩,⟨Z1428,Z6824,Z1428,Z1428⟩,(R u109 Z2316 109),Z3380⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1772,(R (R Z7178 u16 16) u80 80),Z1772,Z1772⟩,(R u49 Z2532 49),Z3718⟩,⟨⟨Z998,(R Z5646 u90 90),Z998,Z998⟩,⟨Z1994,(R Z7414 u94 94),Z1994,Z1994⟩,Z2787,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4724 u62 62) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1306,(R Z6592 u94 94),Z1306,Z1306⟩,⟨(R u43 Z2210 43),(R Z7785 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u64 Z3063 64)⟩,⟨⟨Z395,Z5047,Z395,Z395⟩,⟨Z1507,Z6870,Z1507,Z1507⟩,(R u109 Z2356 109),Z3491⟩,⟨⟨(R u78 Z715 78),(R Z5386 u84 84),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1849,(R Z7259 u94 94),Z1849,Z1849⟩,(R u113 Z2602 113),Z3799⟩,⟨⟨(R Z1063 u22 22),(R (R Z5707 u62 62) u126 126),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2046,(R Z7458 u94 94),Z2046,Z2046⟩,(R Z2838 u87 87),(R Z4272 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4434 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u86 Z1146 86) u94 94),Z5834,(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨Z2067,(R Z7569 u94 94),Z2067,Z2067⟩,Z2870⟩,⟨⟨(R u78 Z282 78),(R Z4829 u90 90),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1327,(R (R Z6769 u16 16) u80 80),Z1327,Z1327⟩,(R u43 Z2243 43),(R u109 Z3151 109)⟩,⟨⟨(R Z509 u90 90),Z5253,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 Z1601 96),(R (R Z7058 u16 16) u80 80),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2486 u80 80) u128 128),Z3575⟩,⟨⟨Z776,(R Z5527 u87 87),Z776,Z776⟩,⟨Z1884,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1884,Z1884⟩,Z2666,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4508 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1163,(R (R Z5872 u62 62) u126 126),Z1163,Z1163⟩,⟨Z2089,(R Z7657 u94 94),Z2089,Z2089⟩,(R u113 Z2937 113)⟩,⟨⟨Z335,(R (R Z4887 u62 62) u126 126),Z335,Z335⟩,⟨Z1408,Z6800,Z1408,Z1408⟩,(R u107 Z2276 107),(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z5308 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7139 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2516 113),Z3656⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5593 u90 90),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1959,(R (R (R Z7365 u16 16) u80 80) u94 94),Z1959,Z1959⟩,(R u113 Z2719 113),Z4048⟩⟩,⟨⟨⟨Z139,Z4636,Z139,Z139⟩,⟨(R (R Z1225 u22 22) u32 32),Z6332,(R (R Z1225 u22 22) u32 32),(R (R Z1225 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7770 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z365,(R (R (R Z4977 u62 62) u87 87) u126 126),Z365,Z365⟩,⟨(R u96 Z1446 96),Z6843,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u109 Z2321 109),Z3432⟩,⟨⟨(R Z616 u80 80),(R (R Z5349 u84 84) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1780,Z7192,Z1780,Z1780⟩,(R u113 Z2552 113),Z3735⟩,⟨⟨Z1002,(R (R (R Z5652 u62 62) u90 90) u126 126),Z1002,Z1002⟩,⟨Z2017,Z7434,Z2017,Z2017⟩,Z2805,Z4220⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4747,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R (R Z6732 u16 16) u80 80),Z1311,Z1311⟩,⟨(R u43 Z2223 43),(R Z7792 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3082⟩,⟨⟨(R Z403 u80 80),(R (R Z5052 u62 62) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1516 u94 94),(R Z6892 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u78 Z2362 78) 109),Z3500⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z5398 u84 84),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1858,(R (R Z7296 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2616 113),Z3813⟩,⟨⟨(R u86 Z1076 86),(R (R Z5741 u62 62) u126 126),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2050,(R Z7503 u94 94),Z2050,Z2050⟩,(R u64 Z2842 64),(R Z4296 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19809 ok19809)

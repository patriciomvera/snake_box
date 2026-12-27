import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1108019664322756792) (lf 8781532962685419290638) (lf 57349)) (node (lf 11342766215) (lf 107212585435160) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 1144046256412147824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272273) (lf 8855365009061525962828) (lf 15101272273) (lf 15101272273))) (node (node (lf 9740205152083657170950) (lf 141304358904033) (lf 936839987327270950) (lf 9740205152083657170950)) (node (lf 130304812884133) (lf 102266125443130) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 102265185058846) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 1004407183125233724) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 3326247) (lf 1044939574134423600) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 1135014320964337722) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085524113) (lf 12483657786) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104396091565) (lf 855758700152225800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671579275) (lf 3391835) (lf 8781695117560772362300) (lf 10671579275)) (node (lf 69823350956063) (lf 1134999474738790440) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777877) (lf 123159530176596) (lf 1777877) (lf 1777877)) (node (lf 9445818464107210014928) (lf 107756703318028) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1597575) (lf 16846315707) (lf 1153024868632461332) (lf 1597575)) (node (lf 26940786663433) (lf 123158389719136) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 927836091439497240) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 122604673695752) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 8707718977986822127654) (lf 7379454317793297612932)) (node (lf 16040583311) (lf 12885426211) (lf 16040583311) (lf 16040583311)) (node (lf 1062970472097464516) (lf 7600896314765679738910) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15638257833) (lf 140751649882174) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295408787) (lf 3326259) (lf 1071986461069115440) (lf 14295408787)) (node (lf 12953526425) (lf 1144024269602144328) (lf 12953526425) (lf 12953526425)) (node (lf 64327135043605) (lf 1008919577772163150) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438324303) (lf 7674692286165279014920) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10551960982613777367054) (lf 3342691) (lf 8781587035567761784900) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 16107307120) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825608356753915930) (lf 9371810780636921724982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9224480056519836713138) (lf 1044938474622779404) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630683653) (lf 141304224719069) (lf 828752495148138532) (lf 4630683653)) (node (lf 92919941079177) (lf 1135014318682636312) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 7379535382582227583000) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 122608297689100) (lf 7047258149) (lf 7047258149))) (node (node (lf 147335430619140) (lf 3326221) (lf 1153022671085568042) (lf 147335430619140)) (node (lf 102816619585683) (lf 15033983072) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191291231262545068174) (lf 9298086841542593069086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255266859) (lf 6124958618387998687240) (lf 8255266859) (lf 8255266859))) (node (node (lf 10671546503) (lf 3440961) (lf 8560136028093227171896) (lf 10671546503)) (node (lf 105015911211163) (lf 711652313672171544) (lf 105015911211163) (lf 105015911211163)) (node (lf 680007) (lf 113262180548666) (lf 680007) (lf 680007)) (node (lf 17114718443) (lf 8781587002582412951560) (lf 17114718443) (lf 17114718443))) (node (node (lf 15100747921) (lf 3408241) (lf 1153055658985029712) (lf 15100747921)) (node (lf 12953559225) (lf 1008908580776837178) (lf 12953559225) (lf 12953559225)) (node (lf 1810525) (lf 9371810782835944980538) (lf 1810525) (lf 1810525)) (node (lf 8523800691) (lf 140753326931980) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11208302727) (lf 141304358985919) (lf 8707709969688055742500) (lf 11208302727)) (node (lf 1342104577679573002) (lf 1008913529518686238) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 99740291179273090748661770) (lf 8855446045267516456984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 122606955397162) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 3408159) (lf 936846584397054000) (lf 113809185431687)) (node (lf 93696104730989123407757334) (lf 954870335600754742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573325) (lf 8264961092519480180776) (lf 123709085573325) (lf 123709085573325)) (node (lf 110016824881924623630630988) (lf 1153011673687425032) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268876937) (lf 3375437) (lf 1153055657374416952) (lf 10268876937)) (node (lf 12953559227) (lf 864777999537930270) (lf 12953559227) (lf 12953559227)) (node (lf 1827015) (lf 116561655005256) (lf 1827015) (lf 1827015)) (node (lf 62129722499121) (lf 81367081844748) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1315106069256880132) (lf 3416479) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 55531042054213) (lf 1135017066924834888) (lf 55531042054213) (lf 55531042054213)) (node (lf 2072797) (lf 9298077853035035983936) (lf 2072797) (lf 2072797)) (node (lf 17249001705) (lf 882783596853985294) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 548871) (lf 8523849851) (lf 9002947934765865107470) (lf 548871)) (node (lf 127004935774343) (lf 107212988088350) (lf 127004935774343) (lf 127004935774343)) (node (lf 6912811079) (lf 7084261376612771282968) (lf 6912811079) (lf 6912811079)) (node (lf 843877) (lf 9298167932724164952142) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 141304224686273) (lf 7010591501604692099110) (lf 110511187370119)) (node (lf 129754989961386) (lf 113262785298510) (lf 129754989961386) (lf 129754989961386)) (node (lf 100344827939109294114947084) (lf 113260301500446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227529) (lf 1044951124644003900) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013707411) (lf 3309867) (lf 1044942872669356080) (lf 12013707411)) (node (lf 35737953558569) (lf 918841539252813888) (lf 35737953558569) (lf 35737953558569)) (node (lf 8855378520966094717072) (lf 13825835086) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 130307497500845) (lf 1062924286098276360) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269909) (lf 3318163) (lf 1153051259596275772) (lf 1269909)) (node (lf 69823216672799) (lf 112161729937484) (lf 69823216672799) (lf 69823216672799)) (node (lf 1777865) (lf 131956428636256) (lf 1777865) (lf 1777865)) (node (lf 1153054011731804368) (lf 130849266073612) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 1335443) (lf 68727732084797) (lf 1153052356423565332) (lf 1335443)) (node (lf 57727112241161) (lf 107213927677976) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 105563317338136) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 1004407179635572744) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3514795) (lf 1153051258119880742) (lf 1006739467)) (node (lf 130854635782286) (lf 13422362659) (lf 130854635782286) (lf 130854635782286)) (node (lf 61028197556239) (lf 9371783745845017919518) (lf 61028197556239) (lf 61028197556239)) (node (lf 15638241481) (lf 140753462091886) (lf 15638241481) (lf 15638241481))) (node (node (lf 954846693886673028) (lf 3178809) (lf 6936804531906789441586) (lf 954846693886673028)) (node (lf 34638710399027) (lf 1080976073842098252) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311307415701) (lf 105565330604086) (lf 119311307415701) (lf 119311307415701)) (node (lf 13503584177088541573198) (lf 9002857859474782650376) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 8191210140077751713934) (lf 3309929) (lf 9003056050843736145988) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 864791193677463606) (lf 17114325151) (lf 17114325151)) (node (lf 2056413) (lf 9298059833138968330294) (lf 2056413) (lf 2056413)) (node (lf 1675403390463279188) (lf 140750105313292) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 13221568645) (lf 9445872513900345131196) (lf 936838887815643172) (lf 13221568645)) (node (lf 101716168319113) (lf 10603487262) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 8855274908481676066840) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 936826793389326350) (lf 7852564549) (lf 7852564549))) (node (node (lf 1207006482449645572) (lf 3293455) (lf 8707709972986590625834) (lf 1207006482449645572)) (node (lf 837769598262853778) (lf 16107724912) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1712209) (lf 9372026940224896368670) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 8781289765007005958152) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 3178821) (lf 7674728341350577111096) (lf 1253401)) (node (lf 9224227824150620029098) (lf 837753103238774808) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974919) (lf 138550948364346) (lf 974919) (lf 974919)) (node (lf 16040911055) (lf 1153049057083326472) (lf 16040911055) (lf 16040911055))) (node (node (lf 319523) (lf 3506545) (lf 1153055660595642472) (lf 319523)) (node (lf 1153027620231151800) (lf 900825488254632000) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820749) (lf 9371864826031473524794) (lf 6241820749) (lf 6241820749)) (node (lf 7986798647) (lf 7674512145478718750734) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13355835527) (lf 140204310388927) (lf 1153025969217847332) (lf 13355835527)) (node (lf 12550774955) (lf 1144021518340046878) (lf 12550774955) (lf 12550774955)) (node (lf 15772278987) (lf 6862945487022662680606) (lf 15772278987) (lf 15772278987)) (node (lf 7449927751) (lf 122608297689136) (lf 7449927751) (lf 7449927751))) (node (node (lf 13892706443) (lf 3522847) (lf 936849882931986480) (lf 13892706443)) (node (lf 101717107957911) (lf 878307492936286266) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595529) (lf 8265006128515753967656) (lf 132505178595529) (lf 132505178595529)) (node (lf 13429788191944845590604) (lf 7010510420318724866056) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14563877001) (lf 3457359) (lf 8707718990081450033212) (lf 14563877001)) (node (lf 16980091067) (lf 1080950781652107294) (lf 16980091067) (lf 16980091067)) (node (lf 1630359) (lf 139651399532616) (lf 1630359) (lf 1630359)) (node (lf 13577312605488242360368) (lf 90163174998028) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1026915284316102818) (lf 3383707) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115941660810297348) (lf 1080976070419546188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 8265096213702441074752) (lf 778271) (lf 778271)) (node (lf 17248985305) (lf 1098956382188994574) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1106053) (lf 8523833403) (lf 1153051256509267982) (lf 1106053)) (node (lf 127005875298439) (lf 1179715) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 9371657641756916432920) (lf 15503794375) (lf 15503794375)) (node (lf 843843) (lf 9372081013107238862932) (lf 843843) (lf 843843))) (node (node (lf 110512261111941) (lf 9482770506746634698944) (lf 1153022670817132582) (lf 110512261111941)) (node (lf 11476983951) (lf 12214255651) (lf 11476983951) (lf 11476983951)) (node (lf 130305886871749) (lf 138549069316126) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807456308923179341512744) (lf 1071972722408276028) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1220629) (lf 3244337) (lf 1044949469739221040) (lf 1220629)) (node (lf 1405158271937331240) (lf 1144021520621748288) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 696403) (lf 16912842876) (lf 696403) (lf 696403)) (node (lf 8855504637150434525356) (lf 7674647250169005228040) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1810581) (lf 3473761) (lf 8560172060188781084734) (lf 1810581)) (node (lf 12953575607) (lf 12214992950) (lf 12953575607) (lf 12953575607)) (node (lf 1007709) (lf 139654083887216) (lf 1007709) (lf 1007709)) (node (lf 8255348851) (lf 882806686598234124) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 872488965) (lf 14020088513050675216444) (lf 6936723459416915230756) (lf 872488965)) (node (lf 31338833158153) (lf 878301993096364056) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485861384) (lf 116558433779736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990851) (lf 1004417075240370184) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3227913) (lf 936842186350526506) (lf 2885804043)) (node (lf 1369155863667154984) (lf 13691543628) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 100949364644900102929465358) (lf 8855301933377975222302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 738665108095467528) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691192343) (lf 3178813) (lf 8707718984583891894322) (lf 3691192343)) (node (lf 34638576050203) (lf 1080980471888609364) (lf 34638576050203) (lf 34638576050203)) (node (lf 8117540287063797563540) (lf 116560447045686) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194347) (lf 8560145008904202862600) (lf 16175194347) (lf 16175194347))) (node (node (lf 1843359) (lf 3244397) (lf 1153055658179723332) (lf 1843359)) (node (lf 35738356260913) (lf 1008906381753581622) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826971) (lf 8265096208204882935862) (lf 1826971) (lf 1826971)) (node (lf 16443662549) (lf 140750239547404) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 882795696851320965) (lf 9445872510601273245884) (lf 140748494602276) (lf 882795696851320965)) (node (lf 828755251310133384) (lf 819744752982736926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262138234951729288) (lf 9298023787849274884120) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 122606552743972) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794823) (lf 3293461) (lf 1153025969620500522) (lf 43432789794823)) (node (lf 8929061901273685835922) (lf 17046986878) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 102265856147496) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560988180) (lf 3293509) (lf 8560226100085774745656) (lf 10330573028832560988180)) (node (lf 9224227823600260169882) (lf 927825095786348568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777875) (lf 113262583201856) (lf 1777875) (lf 1777875)) (node (lf 62129856946281) (lf 738668406630367244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1368227) (lf 3309941) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 1080969473349779520) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 9371900854828492554298) (lf 15101305037) (lf 15101305037)) (node (lf 2023607) (lf 7674584203072756809742) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1122313) (lf 9445881518900173848766) (lf 8781587017975575740452) (lf 1122313)) (node (lf 129205167038635) (lf 900827139132686376) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 7822176178857304195102) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 17181597744) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 3260709) (lf 882808885621522480) (lf 7600770206283894702214)) (node (lf 135802505339063) (lf 918841538850160698) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595473) (lf 7600977385056530694184) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057873069) (lf 1153012773199069192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080595987) (lf 3424597) (lf 8707746011679214305340) (lf 2080595987)) (node (lf 16980091053) (lf 819747500822282280) (lf 16980091053) (lf 16980091053)) (node (lf 6510288981) (lf 131955086458956) (lf 6510288981) (lf 6510288981)) (node (lf 132507192107217) (lf 1071946878649925644) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 1080977169931173966) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 9371954901322555981888) (lf 1826975) (lf 1826975)) (node (lf 16443449529) (lf 7231970431693979353102) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1597573) (lf 16980598971) (lf 936830091722620948) (lf 1597573)) (node (lf 31338833174565) (lf 102265521307706) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 8264898033328603856920) (lf 15503777927) (lf 15503777927)) (node (lf 1892581) (lf 9372081028500401651824) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 3219847) (lf 8707709970787567370278) (lf 110512261243017)) (node (lf 16040419471) (lf 12482723875) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132676) (lf 9297978755151535980574) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 140750105600060) (lf 16175145191) (lf 16175145191))) (node (node (lf 1243039678052057092) (lf 3195187) (lf 140751447654448) (lf 1243039678052057092)) (node (lf 101717107875993) (lf 954873085252239432) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728707) (lf 1008916279237279816) (lf 1728707) (lf 1728707)) (node (lf 69826572574827) (lf 8781478916191355863048) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 34636696870927) (lf 3162467) (lf 1153035866567475262) (lf 34636696870927)) (node (lf 105015911309471) (lf 13691387980) (lf 105015911309471) (lf 105015911309471)) (node (lf 679963) (lf 7822257256844736544822) (lf 679963) (lf 679963)) (node (lf 16443662515) (lf 140749836845068) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 141304224768237) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 57728186064937) (lf 918841536568459288) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147913) (lf 139648178307096) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 140752454746120) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3195149) (lf 8707664936990316838954) (lf 11476787339)) (node (lf 11289668611578869858322) (lf 14228676692) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967751) (lf 7822320294045380313118) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976939) (lf 936823494652559368) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3309885) (lf 1153055656971763762) (lf 10671562903)) (node (lf 105016045559987) (lf 1135030264486920288) (lf 105016045559987) (lf 105016045559987)) (node (lf 729171) (lf 139650191573046) (lf 729171) (lf 729171)) (node (lf 140203907735759) (lf 7674728314962298044424) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1843353) (lf 3211631) (lf 1153049061915164752) (lf 1843353)) (node (lf 1441187619047702576) (lf 864793392700719162) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056395) (lf 7822284280641524072506) (lf 2056395) (lf 2056395)) (node (lf 16443547861) (lf 1044949469739221004) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617368583) (lf 14093884496544365527102) (lf 8560118002699601379364) (lf 2617368583)) (node (lf 1044936279962468488) (lf 878307491057238046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302231115) (lf 7600977376260437671960) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 122606686961702) (lf 15906676933) (lf 15906676933))) (node (node (lf 1216014782356905990) (lf 3473689) (lf 1153035865225297962) (lf 1216014782356905990)) (node (lf 34638307680295) (lf 878307492667850806) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418185) (lf 123156577386536) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930667) (lf 7231862342004387381256) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84122774184073) (lf 3457353) (lf 8781695115361749106744) (lf 84122774184073)) (node (lf 1423205656265465914) (lf 756691608480841758) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1777815) (lf 138551351017536) (lf 1777815) (lf 1777815)) (node (lf 62129856913457) (lf 936826793187459084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1315073083908046852) (lf 3187075) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1613893) (lf 927851484065415240) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 9298239979323086733370) (lf 16980353237) (lf 16980353237)) (node (lf 17114783927) (lf 7231871352502177021966) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 40134926082057) (lf 141304359002337) (lf 828753594659766310) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 1409059) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 9371702681051725103134) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 1004407182856798264) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026940553) (lf 3211559) (lf 1071960072789655600) (lf 14026940553)) (node (lf 105015642841239) (lf 954865381221621818) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353741) (lf 9298167911833444024360) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091621) (lf 7674611221371986198536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 3359063) (lf 8707800054874742849596) (lf 1269907)) (node (lf 35738356244511) (lf 918826692624613416) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288921) (lf 123159127523406) (lf 6510288921) (lf 6510288921)) (node (lf 141303419347177) (lf 140748628738060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10847144904496058220550) (lf 107213658325027) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747289221) (lf 1080987065535823968) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 8855355999663247949896) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 15638143161) (lf 8560145012202737745934) (lf 15638143161) (lf 15638143161)))))) (node (node (node (node (node (lf 90117) (lf 1153056760108089528) (lf 1153029266276384782) (lf 90117)) (node (lf 15503532199) (lf 86871082557470) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 1144052853481914492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821465) (lf 8855446073854818779212) (lf 17248821465) (lf 17248821465))) (node (node (lf 9740205152083657170948) (lf 17249050865) (lf 1044926379994775590) (lf 9740205152083657170948)) (node (lf 103365704237220) (lf 109964250415176) (lf 103365704237220) (lf 103365704237220)) (node (lf 100344827939109294114947140) (lf 105563719991326) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 950367286131720252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 3162411) (lf 1098982770468175920) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 1144016568389754938) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178546321) (lf 12886310976) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057627309) (lf 882780298319101960) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12550660251) (lf 3440987) (lf 1153049060572987452) (lf 12550660251)) (node (lf 34638576148511) (lf 1144006673993547816) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368537) (lf 131955623329876) (lf 14564368537) (lf 14564368537)) (node (lf 1153054011731837160) (lf 114354578391052) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1204363) (lf 16846250171) (lf 8781587009179482718228) (lf 1204363)) (node (lf 57727649128487) (lf 131954482741360) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 1080958478770372632) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 1004403881100640264) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3293443) (lf 7674728331454972461094) (lf 7379454317793767399558)) (node (lf 104465014505614) (lf 12886237248) (lf 104465014505614) (lf 104465014505614)) (node (lf 1062970472298815684) (lf 7822257243650597011486) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 128108608430249) (lf 140752455336016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268876933) (lf 3359031) (lf 140753326932016) (lf 10268876933)) (node (lf 12416524441) (lf 927853686511222860) (lf 12416524441) (lf 12416524441)) (node (lf 102762974726248130400632900) (lf 1080987067414872160) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438291535) (lf 8560136001704948105224) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12819095707) (lf 3178857) (lf 1153035866970128452) (lf 12819095707)) (node (lf 12819292319) (lf 16912613500) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 7527172402059630149686) (lf 1827037) (lf 1827037)) (node (lf 2007157) (lf 1062952873400696844) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 141304224653501) (lf 846766893926055972) (lf 4630814725)) (node (lf 128104447402149) (lf 1144021517937393688) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 7527109335172172431384) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852630117) (lf 17181696012) (lf 7852630117) (lf 7852630117))) (node (node (lf 1207006482449645572) (lf 3162383) (lf 7231970447087142141994) (lf 1207006482449645572)) (node (lf 133603213631667) (lf 16107044899) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297806) (lf 8265096195010743402526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7181262891) (lf 639585917098639368) (lf 7181262891) (lf 7181262891))) (node (node (lf 12282224791) (lf 3506497) (lf 8707709980683172020280) (lf 12282224791)) (node (lf 138001528610987) (lf 756688309945958424) (lf 138001528610987) (lf 138001528610987)) (node (lf 974931) (lf 116560715481146) (lf 974931) (lf 974931)) (node (lf 16040943823) (lf 9002947931467330224136) (lf 16040943823) (lf 16040943823))) (node (node (lf 15101075609) (lf 3441009) (lf 8781713156148537688168) (lf 15101075609)) (node (lf 141300197728441) (lf 1080966174814896186) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510321749) (lf 8265042167208377647162) (lf 6510321749) (lf 6510321749)) (node (lf 7986896951) (lf 140753461166092) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13355786375) (lf 141304358953199) (lf 1153024869706203172) (lf 13355786375)) (node (lf 1342130966965346338) (lf 1080971123556745246) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13893214411) (lf 9298167903037351002136) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 122607894986800) (lf 1892455) (lf 1892455))) (node (node (lf 10671497359) (lf 3440927) (lf 846777889042399280) (lf 10671497359)) (node (lf 93696104730988573316399126) (lf 1008913531129298998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132505178595533) (lf 7084387486198430908456) (lf 132505178595533) (lf 132505178595533)) (node (lf 13429788193594314408036) (lf 747672308155727880) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12416393365) (lf 3391821) (lf 7231979464182001549372) (lf 12416393365)) (node (lf 139101174472891) (lf 900806796556959774) (lf 139101174472891) (lf 139101174472891)) (node (lf 2023647) (lf 123158724870216) (lf 2023647) (lf 2023647)) (node (lf 62129454063665) (lf 846758097832804364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95119098552453) (lf 3506557) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 1144024266179592264) (lf 55531042086981) (lf 55531042086981)) (node (lf 794719) (lf 9371864829330008408128) (lf 794719) (lf 794719)) (node (lf 17249001657) (lf 936826793187737614) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 155659) (lf 8389615731) (lf 1153035863346249742) (lf 155659)) (node (lf 12282290311) (lf 107213659177000) (lf 12282290311) (lf 12282290311)) (node (lf 4899528711) (lf 7379409281792660979736) (lf 4899528711) (lf 4899528711)) (node (lf 876645) (lf 9372081009808703979598) (lf 876645) (lf 876645))) (node (node (lf 110512261111943) (lf 17248952545) (lf 7674674288259443916838) (lf 110512261111943)) (node (lf 1062952877763674276) (lf 131954482970736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114897932) (lf 116558836432926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 1044957721713770556) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 3326251) (lf 1062957271447273520) (lf 12013723795)) (node (lf 35737953558553) (lf 954870336271843392) (lf 35737953558553) (lf 35737953558553)) (node (lf 8855446076609906966672) (lf 14228488276) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 139104127393965) (lf 1071931485487235080) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1548443) (lf 3375457) (lf 1153052359107919932) (lf 1548443)) (node (lf 106115691405495) (lf 113261241565262) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564270233) (lf 138553498501216) (lf 14564270233) (lf 14564270233)) (node (lf 1153054011597586640) (lf 134148203610124) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 1597587) (lf 68727329366077) (lf 1153055654958497812) (lf 1597587)) (node (lf 31339370061861) (lf 10200834072) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877828) (lf 109961363914776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 936823494854443016) (lf 1990891) (lf 1990891))) (node (node (lf 1812045835) (lf 3547567) (lf 1153052357631524902) (lf 1812045835)) (node (lf 130854635749518) (lf 13423108168) (lf 130854635749518) (lf 130854635749518)) (node (lf 61028197523471) (lf 7600923336363444011038) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638241449) (lf 140753864646772) (lf 15638241449) (lf 15638241449))) (node (node (lf 1237015) (lf 3359035) (lf 8560136024794692288562) (lf 1237015)) (node (lf 34638710399019) (lf 1135019269370642508) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704738771093) (lf 109963377180726) (lf 134704738771093) (lf 134704738771093)) (node (lf 13503584177088541540430) (lf 1153024867827154952) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1302681) (lf 3342697) (lf 1153049061109858372) (lf 1302681)) (node (lf 9371810785588751548574) (lf 918834389206007862) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810587) (lf 8265060179407863906358) (lf 1810587) (lf 1810587)) (node (lf 13724936101522781798484) (lf 936853181466918924) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 11074183301) (lf 9445872513900345000124) (lf 1044925280483147812) (lf 11074183301)) (node (lf 128105521160357) (lf 10940039198) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 9371783742546483036184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 936826794194632718) (lf 7852564517) (lf 7852564517))) (node (node (lf 147339658502148) (lf 3178773) (lf 1153024870108856362) (lf 147339658502148)) (node (lf 1089973376620322978) (lf 16912769148) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523156041) (lf 9372080983420424912926) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726059) (lf 9002650693891923230728) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759285257) (lf 3195205) (lf 8707746009480191049784) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 864774701003046936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 581655) (lf 139650460008506) (lf 581655) (lf 581655)) (node (lf 17114718415) (lf 1153051256106614792) (lf 17114718415) (lf 17114718415))) (node (node (lf 352291) (lf 3178869) (lf 1153052362329145452) (lf 352291)) (node (lf 1597507) (lf 918839886764146752) (lf 1597507) (lf 1597507)) (node (lf 8389369941) (lf 8855364999165921312826) (lf 8389369941) (lf 8389369941)) (node (lf 2023667) (lf 6125057700878335901710) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11208417415) (lf 9445881521099734106334) (lf 7674728330355460833316) (lf 11208417415)) (node (lf 11611234443) (lf 11275624488) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 7084306415907579953182) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 116012436029488) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 3178789) (lf 1044936275599491120) (lf 10671480967)) (node (lf 135802102669491) (lf 900827140340645946) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858284177) (lf 9298023796645367906344) (lf 114912858284177) (lf 114912858284177)) (node (lf 13429788193594314358860) (lf 7674593206973476683784) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14564139161) (lf 3490127) (lf 1153025970828460092) (lf 14564139161)) (node (lf 12953559213) (lf 1134993977180651550) (lf 12953559213) (lf 12953559213)) (node (lf 2023575) (lf 113263388508236) (lf 2023575) (lf 2023575)) (node (lf 13577312604388730732592) (lf 882795691481792524) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 8412490009117514285188) (lf 3408255) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 1144026465202847820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 9298113881832055013440) (lf 1843423) (lf 1843423)) (node (lf 17248985273) (lf 140747018207246) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1138821) (lf 17114833147) (lf 738671705970737172) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1597584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512007) (lf 92369177608216) (lf 13490512007) (lf 13490512007)) (node (lf 942187) (lf 9298240000213807661152) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3162371) (lf 7231970444888118886438) (lf 92919001391241)) (node (lf 16040419495) (lf 12215148598) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323589) (lf 139648580960286) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282128667113555558440) (lf 1071979319478042684) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46730922074131) (lf 3309873) (lf 1062963868517138480) (lf 46730922074131)) (node (lf 1405154423445192728) (lf 918844286085726280) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 942163) (lf 17047060606) (lf 942163) (lf 942163)) (node (lf 9298240007368015970476) (lf 6936804508817045258248) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1810621) (lf 3490145) (lf 1153029269497610302) (lf 1810621)) (node (lf 12953575583) (lf 12483428410) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 139654889193596) (lf 761883) (lf 761883)) (node (lf 7852679219) (lf 936849882931986444) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409359877) (lf 14020088513050138345532) (lf 7010510435711887654948) (lf 1409359877)) (node (lf 57728185999397) (lf 878304192119652376) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 123155503644696) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 1044951121154342920) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3293449) (lf 1044928579018031146) (lf 5033287691)) (node (lf 167133284016168) (lf 13825761358) (lf 167133284016168) (lf 167133284016168)) (node (lf 100949364644900102929432590) (lf 9298023791147809767454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638012073) (lf 74770012012552) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080563219) (lf 3195197) (lf 1153025970157371442) (lf 2080563219)) (node (lf 94905178124558541550665754) (lf 1135023667417153620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002018649834406036) (lf 123157516910646) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735783) (lf 8707718961494147710984) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15100797081) (lf 3309933) (lf 8707908152260916215888) (lf 15100797081)) (node (lf 35738356228145) (lf 1080963975791640630) (lf 35738356228145) (lf 35738356228145)) (node (lf 1728715) (lf 9298167919530025418806) (lf 1728715) (lf 1728715)) (node (lf 139104664576213) (lf 936856480001851404) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1105927) (lf 2089087) (lf 6936804524210208047140) (lf 1105927)) (node (lf 1044936279962468516) (lf 878301993499017246) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769480) (lf 9371810764144247308312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 1004403882979688484) (lf 15638241477) (lf 15638241477))) (node (node (lf 1215988393071165446) (lf 3375385) (lf 7674728333653995716650) (lf 1215988393071165446)) (node (lf 1499191) (lf 17046683715) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 105564391079976) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846250155) (lf 738665108900970504) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573028832560988168) (lf 3342661) (lf 8707800052675719594040) (lf 10330573028832560988168)) (node (lf 1548349) (lf 1008889889079164952) (lf 1548349) (lf 1548349)) (node (lf 1827033) (lf 116561118134336) (lf 1827033) (lf 1827033)) (node (lf 62129856946257) (lf 747675606019325964) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1400995) (lf 3342709) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1135012668878323776) (lf 1614019) (lf 1614019)) (node (lf 16980386013) (lf 8855446063959214129210) (lf 16980386013) (lf 16980386013)) (node (lf 17114783987) (lf 8781388847497343172622) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 40133852209159) (lf 9408965512754617893054) (lf 1153035864822644772) (lf 40133852209159)) (node (lf 129204227498123) (lf 918841537642201128) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535388921925) (lf 8264898036627138740254) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 17181696048) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956873) (lf 3309861) (lf 936852081955274800) (lf 9731956873)) (node (lf 101717107859607) (lf 927843783054745658) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 8265069178910537269288) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639757) (lf 765686706665242632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080595979) (lf 3473749) (lf 8781532987974186729532) (lf 2080595979)) (node (lf 1135012671898730668) (lf 837761899331797032) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 5973385289) (lf 138552156323916) (lf 5973385289) (lf 5973385289)) (node (lf 141303419363561) (lf 91262686642188) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 56628540137479) (lf 3539327) (lf 56628540137479) (lf 56628540137479)) (node (lf 125908377215173) (lf 1135020365459718222) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 9372026958916594040896) (lf 1843297) (lf 1843297)) (node (lf 17248887001) (lf 8560136005003482988558) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1138823) (lf 17114816755) (lf 140747420860436) (lf 1138823)) (node (lf 22542605918217) (lf 107215269789760) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 9297915701458217795608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 950349690455752712) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3227907) (lf 1153024869840420902) (lf 6198790635083801870468)) (node (lf 12819161231) (lf 12483584058) (lf 12819161231) (lf 12819161231)) (node (lf 990906280989769924) (lf 9371765731446508404766) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789404873) (lf 140752455172156) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243039678253408260) (lf 3227955) (lf 1062977062656868400) (lf 1243039678253408260)) (node (lf 12416639145) (lf 1008916280780783688) (lf 12416639145) (lf 12416639145)) (node (lf 1990867) (lf 927853684967718988) (lf 1990867) (lf 1990867)) (node (lf 62129856929871) (lf 1153022668803866632) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10551960965571011592206) (lf 3195235) (lf 1153049060707205182) (lf 10551960965571011592206)) (node (lf 140200551866551) (lf 13825605710) (lf 140200551866551) (lf 140200551866551)) (node (lf 1007691) (lf 9371783759039157452854) (lf 1007691) (lf 1007691)) (node (lf 16846348531) (lf 855787287454646284) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 2483134469) (lf 139105067245805) (lf 8781397866791225835556) (lf 2483134469)) (node (lf 57727649128457) (lf 954870333587488792) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013061) (lf 8264961083723387158552) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315726437) (lf 14160363532) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3244301) (lf 1153019372550635562) (lf 13624270987)) (node (lf 11289920815357227327522) (lf 15033172003) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405666967695) (lf 9298059819944828796958) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742795) (lf 1071931485486940168) (lf 7315742795) (lf 7315742795))) (node (node (lf 12282175639) (lf 3350935) (lf 7010609525898806263864) (lf 12282175639)) (node (lf 105016045559979) (lf 1144037463741677664) (lf 105016045559979) (lf 105016045559979)) (node (lf 729159) (lf 105565599039546) (lf 729159) (lf 729159)) (node (lf 17114734831) (lf 1153029265873731592) (lf 17114734831) (lf 17114734831))) (node (node (lf 1581201) (lf 3285391) (lf 8781713142954398154832) (lf 1581201)) (node (lf 1441187619047669808) (lf 900822189719748666) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1663131) (lf 8265006138411358617658) (lf 1663131) (lf 1663131)) (node (lf 139104664461525) (lf 1071971067906097164) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4765048839) (lf 14093884494345342271550) (lf 8781478931584518651940) (lf 4765048839)) (node (lf 1044936279962452104) (lf 900827138461597726) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5167996939) (lf 8265060162915189489688) (lf 5167996939) (lf 5167996939)) (node (lf 15906676901) (lf 1004403883113906214) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956875) (lf 3490073) (lf 1153049059365027882) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 900819991971561526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192781) (lf 131952670539816) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792478797) (lf 7674584199774221926408) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10268893321) (lf 3490121) (lf 1153049060304551992) (lf 10268893321)) (node (lf 173731159187514) (lf 10604380190) (lf 173731159187514) (lf 173731159187514)) (node (lf 1728711) (lf 139650862661696) (lf 1728711) (lf 1728711)) (node (lf 62129856716849) (lf 1071934784021839884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1315106069458231330) (lf 3219847) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 46734412161093) (lf 954873081829687368) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810645) (lf 9372026955618059157562) (lf 1810645) (lf 1810645)) (node (lf 16577781943) (lf 7674593210272011567118) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740061028098481635332) (lf 17249067249) (lf 846767993437683750) (lf 9740061028098481635332)) (node (lf 103915460059301) (lf 1409187) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 11544018974) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1044957721445335096) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358941237384) (lf 3227943) (lf 140750105313328) (lf 114358941237384)) (node (lf 7010591510958326464662) (lf 954870335869190202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556881) (lf 9371954888128416448552) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057823949) (lf 8560054936911655288840) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 3424599) (lf 8781587031169715273788) (lf 1269899)) (node (lf 69823350956091) (lf 927833891879370792) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973286937) (lf 131955220676686) (lf 5973286937) (lf 5973286937)) (node (lf 132507057856721) (lf 93461709930508) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88859811120682653817520134) (lf 107214597963811) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 1135030261064368224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 9371864833728054919240) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1153056760913527000) (lf 8707718964792682594318) (lf 1153056760913527000) (lf 1153056760913527000)))))) (node (node (node (node (node (lf 90119) (lf 1153055660596461752) (lf 8560226076996030562318) (lf 90119)) (node (lf 100616656707719) (lf 89620802043934) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 6198817661073102192664) (lf 1630279) (lf 1630279)) (node (lf 17248821457) (lf 9371954907919625748556) (lf 17248821457) (lf 17248821457))) (node (node (lf 92918464454791) (lf 17249050849) (lf 140748628820006) (lf 92918464454791)) (node (lf 1062952877763674276) (lf 112161730093132) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 109961766567966) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 1004410481660166204) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3195179) (lf 140750239547440) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1144021520219095098) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609906966728) (lf 13423181896) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139104127590605) (lf 936823494652854280) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12550627475) (lf 3490139) (lf 8781713131959281877052) (lf 12550627475)) (node (lf 69823216705591) (lf 1409168) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272265) (lf 138552693194836) (lf 15101272265) (lf 15101272265)) (node (lf 1085498367919587536) (lf 127550328537100) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335435) (lf 9372081034555501134010) (lf 1153049057888632852) (lf 1335435)) (node (lf 31338833174537) (lf 139651064135806) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745221) (lf 100065759117336) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 950362884595482632) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 8560226090190170095654) (lf 7379454317793767399556)) (node (lf 130854635782310) (lf 12885450816) (lf 130854635782310) (lf 130854635782310)) (node (lf 1695823) (lf 8855274911780210950174) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 140753059438696) (lf 16175145189) (lf 16175145189))) (node (node (lf 14295441557) (lf 3424567) (lf 140753461166128) (lf 14295441557)) (node (lf 864792845495894168) (lf 954875284275494988) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 102762089264516544363790356) (lf 1144037462198173792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503584177088541573222) (lf 8707709954294892953608) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671546511) (lf 3211625) (lf 8707908145663846449220) (lf 10671546511)) (node (lf 17114325175) (lf 17046831230) (lf 17114325175) (lf 17114325175)) (node (lf 1810643) (lf 7822320307239519846454) (lf 1810643) (lf 1810643)) (node (lf 68727329415253) (lf 1071960072789655564) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 10000343173) (lf 139104127525053) (lf 855774093315014692) (lf 10000343173)) (node (lf 128105521160359) (lf 878294296917508126) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 7822257240352062128152) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 122605076348942) (lf 7315693637) (lf 7315693637))) (node (node (lf 1207006482449645572) (lf 3211535) (lf 7674692304856976687146) (lf 1207006482449645572)) (node (lf 133602945163411) (lf 16107462768) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125265038) (lf 8855446048566051340318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960235) (lf 7231763262812585050120) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159239) (lf 3522881) (lf 1153024871048380472) (lf 12282159239)) (node (lf 138001260109995) (lf 10201727000) (lf 138001260109995) (lf 138001260109995)) (node (lf 679959) (lf 123157785346106) (lf 679959) (lf 679959)) (node (lf 140203773452495) (lf 1153035862943596552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1008911880251703440) (lf 3457393) (lf 1153051262549065832) (lf 1008911880251703440)) (node (lf 17248559293) (lf 1135009370343440442) (lf 17248559293) (lf 17248559293)) (node (lf 6510321741) (lf 9371846811632964010042) (lf 6510321741) (lf 6510321741)) (node (lf 8523800679) (lf 140753863868428) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10134610055) (lf 141304358887615) (lf 7674701308757696561188) (lf 10134610055)) (node (lf 1342130965958639626) (lf 1134996726899245086) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772262603) (lf 9372026936926361485336) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 116011093688368) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892722831) (lf 3473695) (lf 855785088431358000) (lf 13892722831)) (node (lf 105015777091763) (lf 1135014320695902262) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858316945) (lf 9371783751342576058408) (lf 114912858316945) (lf 114912858316945)) (node (lf 13429734148749317144652) (lf 6789149491433807593480) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 101715094446217) (lf 3457357) (lf 7674701321951836094524) (lf 101715094446217)) (node (lf 12685107373) (lf 918821195066474526) (lf 12685107373) (lf 12685107373)) (node (lf 1826967) (lf 131954818023496) (lf 1826967) (lf 1826967)) (node (lf 13577312605488510992464) (lf 882786895388639244) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 125905692598437) (lf 3539325) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412128261) (lf 927853683088670796) (lf 46734412128261) (lf 46734412128261)) (node (lf 778319) (lf 8265069192104676802624) (lf 778319) (lf 778319)) (node (lf 16577798329) (lf 1044913185855242254) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 548875) (lf 8389615675) (lf 8781695092272004923406) (lf 548875)) (node (lf 15503646887) (lf 1179683) (lf 15503646887) (lf 15503646887)) (node (lf 6912860231) (lf 8264852997332330070040) (lf 6912860231) (lf 6912860231)) (node (lf 942181) (lf 9298167936022699835476) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 17248952513) (lf 8560118003799113007142) (lf 92918464454789)) (node (lf 129754989961380) (lf 138551552737404) (lf 129754989961380) (lf 129754989961380)) (node (lf 114912724082885) (lf 123155906297886) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960349040712) (lf 1062965523153518652) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013756563) (lf 3178801) (lf 1071964470836232240) (lf 12013756563)) (node (lf 31339772715033) (lf 1008913531800387648) (lf 31339772715033) (lf 31339772715033)) (node (lf 8855446076609906933904) (lf 15033794656) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9298240007368016167116) (lf 140746615554056) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12684845205) (lf 3408225) (lf 1153055657642852412) (lf 12684845205)) (node (lf 12953575611) (lf 123156846215264) (lf 12953575611) (lf 12953575611)) (node (lf 1777817) (lf 139653010145376) (lf 1777817) (lf 1777817)) (node (lf 1990771) (lf 17180262412) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 14020088513050675347548) (lf 747687701318516772) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 10939990040) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 112160387203096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 950373879711924232) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3178761) (lf 828755793683021866) (lf 2885787659)) (node (lf 62126769446953) (lf 13423370312) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465414) (lf 7822284265248361283614) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175145161) (lf 140753864745076) (lf 16175145161) (lf 16175145161))) (node (node (lf 2080579607) (lf 3391803) (lf 8707709977384637136946) (lf 2080579607)) (node (lf 33539064487979) (lf 1144026468625399884) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 112162400469046) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735787) (lf 7231979435594699227144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302673) (lf 3178861) (lf 1153051260133146692) (lf 1302673)) (node (lf 1581121) (lf 927841588460765238) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 9371864823832450269238) (lf 1827019) (lf 1827019)) (node (lf 1675407238955302996) (lf 1044939574134423564) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 13221666949) (lf 9445872513899808129212) (lf 1071946878650023972) (lf 13221666949)) (node (lf 128104447385737) (lf 10603749406) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 7822284261949826400280) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 1004393987374891044) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3227925) (lf 8560145027595900534826) (lf 1171471)) (node (lf 1089971177395601554) (lf 16913031292) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412365) (lf 11544100904) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846282987) (lf 1152999579059339272) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330428896601853558792) (lf 3227973) (lf 8781532985775163473976) (lf 10330428896601853558792)) (node (lf 9224227824150619963546) (lf 900803498022076440) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 974871) (lf 109964048269376) (lf 974871) (lf 974871)) (node (lf 9372026984762366017742) (lf 1153052355618258952) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 417827) (lf 3228021) (lf 1153055660864077932) (lf 417827)) (node (lf 565315) (lf 954868683783176256) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 8265096210403906191418) (lf 8389369933) (lf 8389369933)) (node (lf 2089207) (lf 738668407435853838) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13356032135) (lf 9445881521099733975230) (lf 8781532974780047196196) (lf 13356032135)) (node (lf 15772000427) (lf 878304193193394216) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 7527028273677414498334) (lf 15772246155) (lf 15772246155)) (node (lf 7986798631) (lf 122609505796144) (lf 7986798631) (lf 7986798631))) (node (node (lf 13892706439) (lf 3195173) (lf 1071957873766367280) (lf 13892706439)) (node (lf 105015777091751) (lf 918836583665713187) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353743) (lf 9371810772940340330536) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091627) (lf 8560036922513145774088) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7674728343549600366652) (lf 7969822186296669536392)) (node (lf 139101174472877) (lf 1144001176435408926) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076798002143725928598) (lf 116561923440716) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507192107241) (lf 936838887815544844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1026913085091496068) (lf 3441023) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747322053) (lf 954876380364570702) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 8855446067257749012544) (lf 1827023) (lf 1827023)) (node (lf 16443580633) (lf 7674647253467540111374) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1204357) (lf 16980599027) (lf 7231862348601457147924) (lf 1204357)) (node (lf 1384489) (lf 107214598701110) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 7084306412609045069848) (lf 15503843527) (lf 15503843527)) (node (lf 876611) (lf 9372026976508780085344) (lf 876611) (lf 876611))) (node (node (lf 110511187435657) (lf 3187075) (lf 7674692302657953431590) (lf 110511187435657)) (node (lf 12819193999) (lf 12214362166) (lf 12819193999) (lf 12819193999)) (node (lf 130306960662733) (lf 6863008537417445982238) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282160193960348811304) (lf 140750105501756) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 46730922074117) (lf 3326257) (lf 1071971067906097200) (lf 46730922074117)) (node (lf 106115288719529) (lf 918844288233209928) (lf 106115288719529) (lf 106115288719529)) (node (lf 679955) (lf 918844286689706056) (lf 679955) (lf 679955)) (node (lf 9298240007367613317292) (lf 7674674271766769500168) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120958896783508) (lf 3514795) (lf 8560226103384309628990) (lf 120958896783508)) (node (lf 17114341567) (lf 12886081600) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 7084387493895012302902) (lf 680011) (lf 680011)) (node (lf 16577896691) (lf 1062950674377408524) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 114852565098911132447113276) (lf 7231871364596804927524) (lf 2483101701)) (node (lf 57727112224777) (lf 878307490654584856) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 131951596797976) (lf 128106595147973) (lf 128106595147973)) (node (lf 1597603) (lf 1044957718224109576) (lf 1597603) (lf 1597603))) (node (node (lf 5033517067) (lf 3326217) (lf 140748897255466) (lf 5033517067)) (node (lf 167133284139057) (lf 13826023502) (lf 167133284139057) (lf 167133284139057)) (node (lf 114912858300615) (lf 9371810767442782191646) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855486620552901755048) (lf 846751500762972168) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3691241495) (lf 3244349) (lf 1153035865762168882) (lf 3691241495)) (node (lf 94905178124558541550600218) (lf 1144030866671910996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9002984002601856041108) (lf 131953610063926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192058063) (lf 8781505937789120135176) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253521) (lf 3342701) (lf 8781695128555888640080) (lf 1253521)) (node (lf 35738222010417) (lf 1135007171320184886) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056403) (lf 9371954895824997842998) (lf 2056403) (lf 2056403)) (node (lf 16980549861) (lf 1071964470836232204) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1006706695) (lf 14093884496544902529118) (lf 7010591500505180471332) (lf 1006706695)) (node (lf 1044928033423917192) (lf 878304192522305566) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443753096) (lf 7527172385566955733016) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 1044951123033391140) (lf 15638241445) (lf 15638241445))) (node (node (lf 1216014781350232070) (lf 3408153) (lf 8560172049193664806954) (lf 1216014781350232070)) (node (lf 31339772796967) (lf 17047249022) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192783) (lf 113260972589096) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 6789140484234552836104) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028832560971784) (lf 3408201) (lf 8781587028970692018232) (lf 10330573028832560971784)) (node (lf 68723839311931) (lf 1134990678645768216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777863) (lf 123158187999296) (lf 1777863) (lf 1777863)) (node (lf 62129856946225) (lf 78068546912268) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1466531) (lf 3252619) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1144019868133081152) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 9298167921729048674362) (lf 1843421) (lf 1843421)) (node (lf 16577880247) (lf 747675606690611214) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 22541666164741) (lf 17249067261) (lf 1153049058962374692) (lf 22541666164741)) (node (lf 12550758539) (lf 954870334661230632) (lf 12550758539) (lf 12550758539)) (node (lf 59928551710789) (lf 8855193846986918133790) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 140751649783858) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3326245) (lf 1044938474622779440) (lf 114908697059465)) (node (lf 135802102669479) (lf 954865381221548067) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579145) (lf 9298086847040151207976) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127639725) (lf 6936741458422261956616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3959676955) (lf 3490133) (lf 1153029269363392572) (lf 3959676955)) (node (lf 1564735) (lf 864783497096069160) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 139651667968076) (lf 5973385241) (lf 5973385241)) (node (lf 132507192074449) (lf 846767993437601804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10846928731713944436742) (lf 107212584542232) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111478853765) (lf 1144027564714475598) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332555800657) (lf 9372081002112122585152) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248886969) (lf 8707709957593427836942) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1204359) (lf 17114816747) (lf 1153022669609173012) (lf 1204359)) (node (lf 57727112241189) (lf 109962102702152) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 9371702677753190219800) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 1004392885984198664) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7674701309857208188966) (lf 7379382255801213173892)) (node (lf 16040583335) (lf 12482797626) (lf 16040583335) (lf 16040583335)) (node (lf 1062963875027697860) (lf 7084387480700872769566) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789404841) (lf 1044951124778221630) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268876947) (lf 3277107) (lf 1071984262045827120) (lf 10268876947)) (node (lf 12416639129) (lf 1080973874818842696) (lf 12416639129) (lf 12416639129)) (node (lf 1728659) (lf 1008918478260535372) (lf 1728659) (lf 1728659)) (node (lf 62129856897103) (lf 7010609499510527197192) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10551960982613777399830) (lf 3228003) (lf 1153051259730493502) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 14228258900) (lf 12819325087) (lf 12819325087)) (node (lf 614427) (lf 7822284278442500816950) (lf 614427) (lf 614427)) (node (lf 16577880243) (lf 882808885621522444) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630618117) (lf 139105067180221) (lf 1153012775078117412) (lf 4630618117)) (node (lf 57728185999369) (lf 1008913529116033048) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 9297978751853001097240) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852597349) (lf 14965669900) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3260685) (lf 6936804527508742930474) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 15033720928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532684431) (lf 8265060166213724373022) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742763) (lf 140746615259144) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546515) (lf 3375425) (lf 7231970454783723536440) (lf 10671546515)) (node (lf 103916399648939) (lf 1135039060579942512) (lf 103916399648939) (lf 103916399648939)) (node (lf 974937) (lf 109963645616186) (lf 974937) (lf 974937)) (node (lf 16175194319) (lf 8560226073697495678984) (lf 16175194319) (lf 16175194319))) (node (node (lf 1843345) (lf 3342703) (lf 1153051260938453072) (lf 1843345)) (node (lf 1441187618913452080) (lf 918836588229263418) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2056347) (lf 8855301948771138011194) (lf 2056347) (lf 2056347)) (node (lf 1135041812513980628) (lf 140751447654412) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 9597689991) (lf 141304358985975) (lf 1153022670682914852) (lf 9597689991)) (node (lf 1400875) (lf 918841536971112478) (lf 1400875) (lf 1400875)) (node (lf 7181295691) (lf 8855355973274968883224) (lf 7181295691) (lf 7181295691)) (node (lf 16443547845) (lf 1004407181648838694) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 3522841) (lf 1153052357899960362) (lf 113809185431691)) (node (lf 93696104730989123407855654) (lf 900827140072210486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192777) (lf 138549740404776) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930637) (lf 8560027915313891016712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12416393367) (lf 3539273) (lf 1153051259327840312) (lf 12416393367)) (node (lf 173731159212093) (lf 819742003264143390) (lf 173731159212093) (lf 173731159212093)) (node (lf 2023635) (lf 112163608428616) (lf 2023635) (lf 2023635)) (node (lf 62129722695761) (lf 140747017928716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10773348921001831055364) (lf 3375485) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55530505183301) (lf 1008916277358231624) (lf 55530505183301) (lf 55530505183301)) (node (lf 16980353229) (lf 7527172407557188288576) (lf 16980353229) (lf 16980353229)) (node (lf 17249001717) (lf 765690005200125966) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 9740205143286557491204) (lf 17249067233) (lf 855775192826642470) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 1409091) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1008900885134966814) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 140751649833016) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3260711) (lf 882809985133166640) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1008908582051905594) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579089) (lf 9372080988917983051816) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057823917) (lf 828737101985349640) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1532059) (lf 3490135) (lf 1153035866433257532) (lf 1532059)) (node (lf 35738356211743) (lf 1008898685172187176) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 138552290541646) (lf 15101272277) (lf 15101272277)) (node (lf 141303419347153) (lf 103358119936012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10847144912192639614982) (lf 107214866432035) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7822338331541218279556) (lf 1144037460319125600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348688) (lf 8855365006862502707272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153056760913526968) (lf 1153025967741452302) (lf 1153056760913526968) (lf 1153056760913526968)))))) (node (node (node (node (node (lf 155655) (lf 2056315) (lf 8781587005880947834894) (lf 155655)) (node (lf 127005875314855) (lf 86871082819614) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302198343) (lf 86871619387416) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397716005191888) (lf 9372026965513663807564) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110510650499207) (lf 17249050817) (lf 6936804525309719674918) (lf 110510650499207)) (node (lf 129753983303844) (lf 112163273670732) (lf 129753983303844) (lf 129753983303844)) (node (lf 100344827885064449117683724) (lf 112160789856286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454243913) (lf 950373883201585212) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403094675) (lf 3244331) (lf 936856480001851440) (lf 10403094675)) (node (lf 1515577) (lf 900827140743299136) (lf 1515577) (lf 1515577)) (node (lf 8265082710607389065360) (lf 13691617356) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104127590573) (lf 1044909887320358920) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12550627467) (lf 3539291) (lf 9003074060844199149628) (lf 12550627467)) (node (lf 69823216705567) (lf 109962706681928) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843417) (lf 139652204838996) (lf 1843417) (lf 1843417)) (node (lf 1153054011731837136) (lf 129749620228108) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 1597579) (lf 2072701) (lf 1153051256911921172) (lf 1597579)) (node (lf 57728185999399) (lf 878288798956634136) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 102264782405656) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 1004406080123928584) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3350935) (lf 1153035864956862502) (lf 1138699)) (node (lf 130853293572238) (lf 13087801408) (lf 130853293572238) (lf 130853293572238)) (node (lf 61028331806735) (lf 9297996769550045495326) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789388489) (lf 140753327775852) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295408773) (lf 3506487) (lf 140753863868464) (lf 14295408773)) (node (lf 1531963) (lf 1008918479804039244) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 102266795671606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143666995278) (lf 8781496930589865377800) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12819095695) (lf 3228009) (lf 8781695121958818873412) (lf 12819095695)) (node (lf 140200551833759) (lf 837769595913191478) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810635) (lf 8265042165009354391606) (lf 1810635) (lf 1810635)) (node (lf 68727329300565) (lf 1098981670956531724) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11074084997) (lf 9445872513900345131228) (lf 882795691481890852) (lf 11074084997)) (node (lf 128104447402121) (lf 107213927727134) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013001) (lf 8264979098121896673304) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 1004406080526581774) (lf 7315693605) (lf 7315693605))) (node (node (lf 147339658502154) (lf 3244303) (lf 8560136020396645777450) (lf 147339658502154)) (node (lf 133603213598867) (lf 16107044931) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 9298167906335885885470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846266603) (lf 7674485120582419595272) (lf 16846266603) (lf 16846266603))) (node (node (lf 6715326495144419672198) (lf 3547567) (lf 1153025970560024632) (lf 6715326495144419672198)) (node (lf 7010609527555859234970) (lf 819738704729260056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778263) (lf 131953878499386) (lf 778263) (lf 778263)) (node (lf 17114718439) (lf 8707908112678497615880) (lf 17114718439) (lf 17114718439))) (node (node (lf 303139) (lf 3482023) (lf 1153052362060709992) (lf 303139)) (node (lf 17248559289) (lf 1144016569598197818) (lf 17248559289) (lf 17248559289)) (node (lf 8389402717) (lf 8265060181606887161914) (lf 8389402717) (lf 8389402717)) (node (lf 8523800631) (lf 666610813397794830) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208351879) (lf 140204578824383) (lf 8560145024297365651492) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 1135014319085289502) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 92369580261406) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 122608163455024) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 3490079) (lf 882806686598234160) (lf 10671480971)) (node (lf 101717107957927) (lf 1144021519950659638) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 7822284270745919422504) (lf 123709085573321) (lf 123709085573321)) (node (lf 13429788193594314408012) (lf 6936723444023752441864) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 12416393353) (lf 3359055) (lf 8560145037491505184828) (lf 12416393353)) (node (lf 139100906021037) (lf 1008893187614048286) (lf 139100906021037) (lf 139100906021037)) (node (lf 2023623) (lf 138551887888456) (lf 2023623) (lf 2023623)) (node (lf 13577312605488510795824) (lf 747687700647411724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774711505958748292) (lf 3359103) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 1008918476381487180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 8855365002464456196160) (lf 1040479) (lf 1040479)) (node (lf 17248985321) (lf 1062927584633159694) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833459) (lf 1153049057485979662) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 1335440) (lf 15503515783) (lf 15503515783)) (node (lf 13893181639) (lf 9297870665461944008728) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 9371954912317672259668) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 17248821441) (lf 8781478932684030279718) (lf 110510650499205)) (node (lf 12819194023) (lf 139651064365182) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323595) (lf 131951999451166) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282160193960349040680) (lf 1062972120223285308) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7748434236364146507923) (lf 3211569) (lf 140750642249776) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 1080971125838446656) (lf 35737953443865) (lf 35737953443865)) (node (lf 8855446076609772716176) (lf 16107536496) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9298240007368016167084) (lf 6936777487219280986120) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1548437) (lf 3440993) (lf 7674728344649111994430) (lf 1548437)) (node (lf 140200686117051) (lf 131952939237488) (lf 140200686117051) (lf 140200686117051)) (node (lf 761931) (lf 138554572243056) (lf 761931) (lf 761931)) (node (lf 7986913395) (lf 846777889042399244) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 14020088513050675347516) (lf 6789149506826970382372) (lf 1089541)) (node (lf 57727649128485) (lf 13087473688) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877768) (lf 113259898847256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 936823495659749384) (lf 1925283) (lf 1925283))) (node (node (lf 5033271307) (lf 3211529) (lf 882798990016774186) (lf 5033271307)) (node (lf 167130062790696) (lf 13690830883) (lf 167130062790696) (lf 167130062790696)) (node (lf 100948774286038799349235726) (lf 8265006123018195828766) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145129) (lf 639585914816921608) (lf 16175145129) (lf 16175145129))) (node (node (lf 1677910023) (lf 3506491) (lf 1153024870645727282) (lf 1677910023)) (node (lf 34638576115755) (lf 1008922877850550356) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 113261912113206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192090831) (lf 7674701293364533772296) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1581215) (lf 3195245) (lf 1153052359644790852) (lf 1581215)) (node (lf 35738356260921) (lf 954863186225037366) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056415) (lf 9298086854736732602422) (lf 2056415) (lf 2056415)) (node (lf 16980549875) (lf 1062953972912341004) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221798021) (lf 9335178535360133824700) (lf 1098968476816900132) (lf 13221798021)) (node (lf 128105521160329) (lf 13087522846) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 8265006119719660945432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 116009482977316) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794827) (lf 3277077) (lf 8707718980185845383210) (lf 43432789794827)) (node (lf 1089973376418857106) (lf 17046683683) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434573) (lf 100066832859176) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943819) (lf 7674512142180183867400) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573011789929414664) (lf 3260741) (lf 1153029269094957112) (lf 10330573011789929414664)) (node (lf 9224218816401005428890) (lf 918817896531591192) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103367511432038938879508502) (lf 112163071557696) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1974385) (lf 1153055654153191432) (lf 1974385) (lf 1974385))) (node (node (lf 1351843) (lf 3277173) (lf 1153055660998295662) (lf 1351843)) (node (lf 581699) (lf 1008911879311720512) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 9298113878533520130106) (lf 15101305045) (lf 15101305045)) (node (lf 2023655) (lf 7231862345302922264590) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7305658333200028598407) (lf 9445881521099197104318) (lf 8560226089090658467876) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 878307491728326696) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 7600815249972386922526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 6912794663) (lf 127558314950704) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892837519) (lf 3227941) (lf 140749836845104) (lf 13892837519)) (node (lf 105015777091735) (lf 918836583665786938) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573265) (lf 7527172394363048755240) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057873101) (lf 8781397851398063046664) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269787) (lf 3391829) (lf 8560172059089269456956) (lf 1269787)) (node (lf 16980123837) (lf 11275468840) (lf 16980123837) (lf 16980123837)) (node (lf 1777753) (lf 123158993305676) (lf 1777753) (lf 1777753)) (node (lf 141303419363565) (lf 1044925280483049484) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1026915284114751620) (lf 3473791) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 1008919575893114958) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 9298167925027583557696) (lf 2089183) (lf 2089183)) (node (lf 16443580601) (lf 6936804512115580141582) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1335429) (lf 16980599019) (lf 765693303735009300) (lf 1335429)) (node (lf 26940786663461) (lf 102264245534755) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 7527028270378879615000) (lf 13893165191) (lf 13893165191)) (node (lf 106994141370981130044981282) (lf 9372081019704308629600) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3195139) (lf 8560136018197622521894) (lf 110512261177481)) (node (lf 16040583339) (lf 13087719478) (lf 16040583339) (lf 16040583339)) (node (lf 130306960629957) (lf 7084369466302363254814) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960214593576) (lf 140751649865788) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1243006692703223812) (lf 3162419) (lf 1098992666072973360) (lf 1243006692703223812)) (node (lf 12953526455) (lf 927851487487967304) (lf 12953526455) (lf 12953526455)) (node (lf 1745107) (lf 927851485944463432) (lf 1745107) (lf 1745107)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 3539297) (lf 8707800055974254477374) (lf 1302559)) (node (lf 12819325111) (lf 13422952520) (lf 12819325111) (lf 12819325111)) (node (lf 1007699) (lf 7379535399074901999670) (lf 1007699) (lf 1007699)) (node (lf 16846332147) (lf 1071957873766367244) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630585349) (lf 14020088509751603462204) (lf 7674593222366639472676) (lf 4630585349)) (node (lf 31339370061833) (lf 900827138058944536) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 138548666662936) (lf 110514274869385) (lf 110514274869385)) (node (lf 8929278100447367282850) (lf 140751649439752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3178765) (lf 8560090984400371990570) (lf 10403045515)) (node (lf 1466419) (lf 14228414548) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 7527172388865490616350) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925227) (lf 882780298318807048) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3277117) (lf 1153049059901898802) (lf 10268893331)) (node (lf 94905178124557991190806554) (lf 1135030259721961507) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003002017000365523092) (lf 138550679928886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194343) (lf 1153025967338799112) (lf 16175194343) (lf 16175194343))) (node (node (lf 1581209) (lf 3162479) (lf 9003056057440805912656) (lf 1581209)) (node (lf 1441187619047702584) (lf 1144014370574942262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728667) (lf 7527136375461634375738) (lf 1728667) (lf 1728667)) (node (lf 16980549845) (lf 140750642249740) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2617319431) (lf 14093884496544902398014) (lf 7674674287159932289060) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 864780749256523806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 9298059816646293913624) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1044957720103157796) (lf 16443613413) (lf 16443613413))) (node (node (lf 1216014782356905994) (lf 3424537) (lf 8560226092389193351210) (lf 1216014782356905994)) (node (lf 34638441930791) (lf 878304194132918326) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 116559507521576) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941613) (lf 6936714436824497684488) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3424585) (lf 1153035866164822072) (lf 10268893333)) (node (lf 173727132655674) (lf 1143997877900525592) (lf 173727132655674) (lf 173727132655674)) (node (lf 2023641) (lf 131954281152576) (lf 2023641) (lf 2023641)) (node (lf 62129856913489) (lf 882783596853706764) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 918844284810657864) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 9371954898024021098554) (lf 14832804045) (lf 14832804045)) (node (lf 17114783975) (lf 7010510423617259749390) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 40133852209157) (lf 141304359002353) (lf 1153014974235623462) (lf 40133852209157)) (node (lf 15772115115) (lf 1144021519011135528) (lf 15772115115) (lf 15772115115)) (node (lf 42336231399437) (lf 9297915704756752678942) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 1004406083345154104) (lf 15638257831) (lf 15638257831))) (node (node (lf 14026940559) (lf 3162407) (lf 1062952873400696880) (lf 14026940559)) (node (lf 105015642841255) (lf 954865386523361338) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912724066449) (lf 9298113868637915480104) (lf 114912724066449) (lf 114912724066449)) (node (lf 130307900154029) (lf 7231889363602151653384) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302683) (lf 3539285) (lf 8560226102284798001212) (lf 1302683)) (node (lf 35738356244535) (lf 900812294115098664) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288969) (lf 116562057658446) (lf 6510288969) (lf 6510288969)) (node (lf 141303419363537) (lf 855775192826560524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10847144912192706764834) (lf 107212987195422) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377247941) (lf 1080980468466057300) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 7600977402648716738632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248755897) (lf 1153024868229808142) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 1335431) (lf 17114816699) (lf 8707709960891962720276) (lf 1335431)) (node (lf 31339370061863) (lf 112163273441356) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259987013) (lf 11543969816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 1004393985495842824) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 3260675) (lf 8560145025396877279270) (lf 7379454313395251101828)) (node (lf 16040386703) (lf 13087752250) (lf 16040386703) (lf 16040386703)) (node (lf 1062970472298815690) (lf 7527109338470707314718) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15638257865) (lf 1044957721847988286) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 3309875) (lf 140753058463792) (lf 117108257235091)) (node (lf 12953526441) (lf 1135017070347386952) (lf 12953526441) (lf 12953526441)) (node (lf 1744981) (lf 1080976072298594380) (lf 1744981) (lf 1744981)) (node (lf 69826572574799) (lf 7231970428395444469768) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551960982613777399822) (lf 3309923) (lf 8560226106682844512324) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 15033565280) (lf 17114325179) (lf 17114325179)) (node (lf 1007643) (lf 8265006136212335362102) (lf 1007643) (lf 1007643)) (node (lf 16846315699) (lf 936852081955274764) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483200005) (lf 141304224719085) (lf 801730896981262372) (lf 2483200005)) (node (lf 101716168335525) (lf 1080971123154092056) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 7084387477402337886232) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258181) (lf 116011227922444) (lf 7047258181) (lf 7047258181))) (node (node (lf 909820593553129611) (lf 3293453) (lf 8560118005998136262698) (lf 909820593553129611)) (node (lf 11289920815357025861650) (lf 15033172035) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297862) (lf 8855364983772758523934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960491) (lf 6051171642093026263048) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 3408193) (lf 7674692312553558081592) (lf 12282159251)) (node (lf 105015911276715) (lf 1144052856904466556) (lf 105015911276715) (lf 105015911276715)) (node (lf 729111) (lf 112162668904506) (lf 729111) (lf 729111)) (node (lf 140203773485263) (lf 8707800026287440527368) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1843393) (lf 3375473) (lf 1153052360450097232) (lf 1843393)) (node (lf 17248559295) (lf 927843787484020794) (lf 17248559295) (lf 17248559295)) (node (lf 9224371956932425629850) (lf 9298023806540972556346) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023543) (lf 140753058463756) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 141304358985967) (lf 8560136017098110894116) (lf 10134560903)) (node (lf 58827831861259) (lf 954870333990141982) (lf 58827831861259) (lf 58827831861259)) (node (lf 5302214667) (lf 8855364980474223640600) (lf 5302214667) (lf 5302214667)) (node (lf 16443547813) (lf 1044957720237375526) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956871) (lf 3359007) (lf 1153055656434892842) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 918841538581725238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 139649252048936) (lf 114912858317001) (lf 114912858317001)) (node (lf 68726792429645) (lf 8781388844198808289288) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 101715094462601) (lf 3244363) (lf 1153052358839484472) (lf 101715094462601)) (node (lf 106115557187757) (lf 837756401773658142) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728663) (lf 113263120072776) (lf 1728663) (lf 1728663)) (node (lf 62129722695729) (lf 738671705165299724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10773348921001831055364) (lf 3391869) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336097181701) (lf 1080973871396290632) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810637) (lf 8265060184905422045248) (lf 1810637) (lf 1810637)) (node (lf 16577896633) (lf 828740400520232974) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 9740205152082650513412) (lf 17249067201) (lf 882796790993518630) (lf 9740205152082650513412)) (node (lf 130304812884139) (lf 1597612) (lf 130304812884139) (lf 130304812884139)) (node (lf 51132458639373) (lf 100066161770526) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781927) (lf 140752455139384) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3309863) (lf 936853181466918960) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1008913531397734458) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353737) (lf 12215222326) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091597) (lf 846751500763267080) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671579283) (lf 3359067) (lf 8707908141265799938108) (lf 10671579283)) (node (lf 69823350956087) (lf 1080956279210246184) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 139651802185806) (lf 14564368585) (lf 14564368585)) (node (lf 141303419314385) (lf 104457765781516) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282306727) (lf 139651063988259) (lf 12282306727) (lf 12282306727)) (node (lf 8412634141899923931268) (lf 1135039057157390448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 9371954905720602493000) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153056760913395896) (lf 7674728318260832927758) (lf 1153056760913395896) (lf 1153056760913395896)))))))
set_option maxRecDepth 524288 in
private def p37484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3207fc5210c920f3449a889d119a25344e6811902360fa41f587ab01fe04042bd847f08ee1e442d0898710a3054c371c8ab11b907b692d8f4312923c849518f3f1056190c4288ecf1e0a073c946861324e207b479c86550a423cf43af86e3136222744e687aca51b496c7a189491e424a8c79f882b0c86214476792711e721484020929509023ae2945c2971e81490e2dc849e914b1eac08c88a513a1246e48d89d5120d253e3d584712539228635c8665114122260e7888891431b8c30b89ad13b22662444c65503d921464a48f2124b63d0c78281cf03da195432d8f3d1e7e20ac428878b0f0a220c66e82231dd622346ac83b12519214692d8f4312923c8479f882b1e0a1d7c6c78cdb04463bac4448887109321242d4885091130bdc78a89491e423c146ab83b11e5e0bb40b1832485ef496c7a182f70c9249c479c42f79112496c7a18f051c5a3d14952804f00963ce47678521254e3cf43bc8e2d1e0a496c7a192a500963b3c0278f390a424a9c79e89491e420f3401780191e8a222432d83b5039e38c4921821f1dd64a7c33b86b5083a0fa44a6894f251622744508f11126a273c17b83570f523cbc3c6832b0c6e1b2c77c52438096013c92152a78096013c11c9243a486335a952c8892547196c950c1cf03d94a7e33b821300d601b43f987e10ad94a7628f852108063ce294dc0ad039624c449b88951142240c45e826501921adc35f84711e821dbc386529987a6100a947c06d0ad922269388f0512923c841da925b1e863cfc41588891d72073c79c928f1d9e012c0f652978ce21ad294ac3cd07d61eac949c94f252326ec4e7528f890200f41e6882b0c8614841ae83eb246224d2946c29d1e5d26be37182b1250e26ba444cf3f1e0a195479e875f0472336c6698cdd11121e2a945c79324ff253c45089cf0f51252692d8f431e0a49c479c86491292195432d8f3d1e7e1d7c75c849d0902341c13d8ef924f71af40e5927e9293496c7a192711e7219241e681cf03d207b413d8281005e012c77c8eb91e7e3b3c0e580ad0d7a1204290826507d6240c4ec8948a4b7073c32f925b24f63c8413d81e8a4f7496c93d827d251609a475c8f3f24e23ce424e84811a7d4a2e92d927b1d7209f479f865f039e0c9c93881ed1e72127400a8481245e3c441948f2f052a03ec5cc528991724a1e4ed890ea4f7197c937c1cf03d1496e32f81cf03d23be492d8f3f0d7a49bc0e592711d723ce405684810c8a49ea92dcef90cbe073c1408f2124b60c9c1968f11245e00540f6525b9d720a047908ef903963c1492783b524b63c52942ceb9005e02b40e592592507240c44a9281916e030293fc0ad090249ea911c1cf244549f6084922ea4f71b944d688951206099293ccf4124ef0a8476352759df2085411f824b1dd63cf433381f724aa09924dac8a7136949ce4ec88f6a4e3073c027866103d949be79f8f050ebe3cf43f38f44950b26b437248fb913a23ea38ac1cf03de198479c865b1e7e3c1475c849d09022a1438a526da4d21af448589a18c2e229c4d0526b8dca11c424092071e7112f61ea8069097a19ec20d52698d7a098a933c70d24cb1b1c931c6c90b7d498647b89d91219084631b802d042218dc01687db24bf0514181525d839e197c3cc81ef002a0b3292dc7eb1e89496675c9257815a098292ac8f924a7276c482525182060ae248ec8a11239493e056835704c24904498524d839e07ba925c91713b224a2924d241116d48960e79224a48f0f4c027866107fd49161e9804f0cc21002468c1c903ed229645288d0a487176c29b524193b2240a91fc8f913b62462251c5590605127625185a7093948f61e98403005a177c233849ea47748040ca5239936622fe4c488bea46f15fc91ac5db0a6548ce45d923193aa2532917c799059d079e0e781e6a45b26c4915c9d511dd2a163428a8503de196c79f82990ebe1e1468f499d913a267430b5229852a1c52913c6e5120627644d652258672488e16482cb002a18740f752218cca1a3a38ac0fb17111c4e389861b0e29487e0e5805903f148764f488dea433487490c84d909962fc290ed21917be133c5ec521b83aa05e40be82cea4332f945f484d317ad485e02b866703f148560bd9213817a16fa908c0bb0b7d180e2f586030c0221ac2dc84be92b3271c4ac520f8bd6145c2be856ca41b088c10b8edca3ef17ac2708463098139062f691f68883110421a856c9c7f38fc720856ca4171b3c3a65209869e115641188210c6d113e22a8555089d481e1e9852d0cba100a902c1cf0cc207ba367c6cf0d9a16fa901c58b02d948060bc817b005947fe4c6869793c225ba34ac6970c121a520c0c181017d47f64f0898c92d717bc2b6885d0b7d22a6454896a8a8f15342a38856a3f717b4207846309be13028fcc81904d20d9c1a651f7881e13128fac81f10dd47ce2f584f30ba2181a8f8c819109d47be2f787d9103e21cc14c834ca3db207c3cf82cea3d73b8c77e82271e0d47a646f89e911a5479e42b834991ce26544f84347869216f41a347058cca1afc39346f38de61c1431b51e58dea1c1c31b51e38ace155c04c8450a3c30df48ee51df8bc615c42e185faa3bb04d40ce51db9e823cfc3aa8f04a3b315e42fb51d7809607ba8eac1090599474e0e381dca3a3474401d80351d6d47467b580311db1) (ReplayFast.packedGroup 6 0x46c7678103057a184c12f41f384f63be44e6889283df03fc10a8f151dd607bc79782d71e0a0ecc13d8ef9039600240fb831111ed07be0f981ef077f0a844a643398672340a0f7c1f301fe096432a8f1503de0efc681489d839623dc48181f9000a099219cc391071a488a0f7c27b1df23c140e783ad076a3c847a2833903de0dcc02788431d723ce479f91db0c8a49ea0f9c0091e2a09ec7758ef9039603fc10a8f0503e63d0435f889d03ee07e490f82d3000a3b1c1328903120a225444c890d137238bc1d683b51e420a0419c81a723b60eac4298724913b09ec77c8f410d7e072c47c8899120a097e4e6826483e703fc0048f1504f63bac77c81cb042a3c140f982d303ee23e444c890505423b1c05882650d7a3cfc1408f2101f60ed41c88b9483e709ec77c81cb03e6496444e825f129122760e780ff04f63be40e581f324b20c9c16481091d9e3c5410a8f0504ca1af479f82811e423ae401c83b5055e4a24060460d93b622e20f9c0ff001209ec7758ef9042a241444c88f9243e49da004cf1504f63bac77c81cb1e0a183c308866b1e82261c30682d305aa07cc16b8f111e5e25244818905120e225444c889d121a23e444d8e2f076a3c840048eb901fa042405691d7801e00e4767494984f63be40e589489c5f03fc10a8e2b855e3c12306c27b1df218344e6c0ad1d7126be1508f2e8c1b03fc775866b1e82183c13d8ef9039608541328905113223e40fa80591d8e0a84797827b1df2072c07f82150c1e0994481889512523c543068f04930f3bac3358f410c1e03fc78a827b1df2072c10a8f051d72253405682a104ca3cbc48183b305ae0c4644a89290621252613280b124ed224e13d8ef903964964132832d0d7a3c841408f3e8f5703fc13d8ef90396085478281cf11ee23e444a8899121a241492c832706560b2479782e51e2a0ed415747918dae0a22306c3b3062100261408f3f01fe09ec7758ef9042a3c140e782c9059a0c9c1af83390f1a1e647978f430c8600243338f3d04963c541d982d71a5100260e581f9001249b21e2c3c51e890aee449800e84f709ec15d8f1501fe085478281cf0f56090c32a8eeb03de253414c82951e5e0ecc3c889491a0623dc3a791db112a1b2c498870f0c1a209c193836306b23c824a6c0fb1709252607f87ab04863bac15d8f15042a3c141d989488f5709ec15d8f1501fe3c1479e8259051e0a4c7978f4107661d646818d0f111a1e221dfc3bf1e8909ee78282bb1e2a09ec79083b504fa03fc10a87ab05320a4414a91db1dd63cbc4a4c2b124c21e423d5cf0505763c5413d8f21076a03fc13e82151d8e03ec50682af121a225447b83151dd6090c14991db0f0a2e8218ac79100b23cbc3d581f8857703fc10a8f05047e092c7758f3d0392199c18a82bb04f63c8414b82991e5e3b1c1d8805903f2237647b871593b2243415742bb862a1b4415d832701fe092c79e81cf04f2004c38a48ab912e003a18ac0ff04963cf47828f410eb20aec19381cf062a343c3c2865b0d9607bc306c01304f10c5607f824b1e7a3c147a08759057609ec13e8f211e7e1e1418a8f1106523cbc14a83c781f62e8218ac0ff04963cf47828759158e1ae431d8327047e3bac0e481cf062a0d541d888a11e5e1e3417282ca862b03fc1258f3d0c76085478281cf1aae26bc18a882b05961e647a142bb81fe08fc15d8f11115618341258f3d1e0a3d043ac82951e5e0f1c13e82690f0a351a1e3c0ff04963cf478288ab1e821d6415d8f111a02343c19e87891e420ec41e38d028c1b1834155833f1a0122ae15d8f1101fe092c79e823f1dd6199c0e482151e0a1b4414c8ec700b207e447b8895121a24c414b8f2f0c1a340419e8f2107620ac41ac874f0ebe209c79f865b0e1d183613480fb17250aee07f8215047e3bac1258f3d0cce0aec44a88f711490cee4ea8934857703fc11f8eeb05760b64797824b1196183479e87151a0200bc027804b06760d0479c844f1d9e3414081811907b606542ef92288c1b268c07f823f1dd6092c79e8667042a3c1413e8f3f0ebe18ec34742bb915603fc1258f3d047e3bac33381c9042a3c140e782bb24a20ae430686130f263b3c0038f43009607ec32f81ef11ee09f444a8f3f1d7226b43af926a915703fc10a823f1dd6092c79e86671232226447c88a5839207dc0fc82d900b23cbc14a8ec68f5719ac945479183920b5c0fb81f50cd601647a082991d8d125e33282f78eb21a3a0f6c8270e1e3d143a7876f0ef23d049108f3c83d327344ea89b08237073c8eb4101892e12442df40ffa4b63d0c4a48f2105ee07b400a802f009e012c75c8f391d9e03fc4158f3f0cb62524790925b1e860bdc0f68015005e3ae40278f3900963b3c07f8f4510563cfc4138f151e0a073c08d878d0f2604047888f2f059e0ec40f4832704fa0d5c94d8ef882372524790925b1e860bdc0f68015005e3ae40278f3900963b3c07f8f4510563cfc41385211e0a073c0f4827d1df2072c94d87911e5e046c7888103065a046415f88cb13b2245a3c8c3b106560d5a08dd25b1e86252479082f703da00540178eb9009e3ce40258ecf01fe20ac79f827d1df23c540e782e505920c9c94240ff8a42192478a8f05039e38bc71580ff06ba0d6c1d883271e5e040445281031e220b941644101839e1e343c98f1105ca)) (q (ReplayFast.packedGroup 6 0x7540e391d511263b3c7a0803f053e077476388eb0162276448182608f57002476d86250cfa19dc7a08f3d0c82224a30ac32700ce210c76387990c2a3d0a19ecf0503be0d5c17381d51c5a38c4149828f067a3d047978f210f561d6479e8f45048a4a7a449c1d500123b6c0e386bf04c6241c4ea88ef03ba00fc8ea8ece90870b9c402c1d5003a0b323fec0b10edd18560048edb0c96071c0588261120e275447781da86af077c17381d50ffa18541ab47fd83be0b9c0ea862505950d5e78281df05ce07540048edb038e38c410982451e7a19041ab8ef905960b243c6810d02160424767803f03b223ac47689d913b6240c4cc890f001a3d0414e829f1e5e06a476380b10ede0abc1e3c37906ee31fa006c6bf0cca00321abcf3d1e0a077c1ab82e705260a441478f411e5e1d641e387ab1e410f1e79e8f051e821d640ea82cb0c5609e413f8785078d1eae37483b111da4a1c158435785ce075401182c883bf002476d81c703be2764475871506ae077238ac0091db6192c7a180091db619043f78f3c8dd3002476d81c703b2002476d835780763ae20efceeb1e0a0d5c0ef44039e820f0633586bf11390d6605480c086af240c47b80091db6071c169871503ea183c335800500b23d04763826505323be20efceeb1e0a07540ef82c9059a187431587991e86002476d864b064e240c0e383c11df20cfc19e8f2f1e420ec40ed88ed11de276c4ea890f126a0ac41ab83590e9e3cfc41382690e1d0f0648188f704c60984307800503f10d5e19380091db6071c9348ef9067e0cf47978f21076220ac1ac41df92063bac78281d500123b6c0e38023002a00ac07e810d02160424767803f07820d5c165861d0c561e343cf879d0f323d0c32581df11de23c44ea89bb1362233c4e787ab04f21ba4790827f1e7e04640048edb0c9638b4718851f0a423ce42008403088211c479e875f0dc91ba60048edb0c961ff479f882b129e1ba23fec0091db600fc7168e310232147c2908f390202100a3d5cef9113a199c309c6131e790d5e19380091db63b3c01f81c704c63be419f833d1e5e3c841d8835703b10f060048edb02123b3c01f890311ee3bac78281c70c16183c0fb81f9000a016476383c1064e1dbc77c833f067a3cbc79083b103be0d5e47789d5126a0d5a3b7c1c704c10f0630586b700123b6c0848ecf007e008c78281d5038e0b2c30e879f0f3a077c47688ef13b6275448788bb126a1dbc79f87fd04aa33443d58ef90d7e3d041508f2f06560ddc79083c119a51ff60048edb007e071c30581df11de275449a88bb11da276c48786b71c621eac77c86bf1e8209841508f2f06560ddc1c28f210782356c3fa886c8f57002476d803f052a09e4797827f1d723c841d8835d01920ac441384710e9e1c323b7c6bd0d723be414c8f408e2b002476d81c705a60b9c775821703ed185600e82c88c271fd47a243c58afe15b21e1c6510d690efe22086b484f71db435a41f3838e19040f0411b80da084a07fc04d240d002678280ff042a09ec77c81cb001208fc78a811b1e420ed40f98f2f0656496419cc7151205097e14f8ec683e73ae478280ff001208fc78a811b1e420ed41218f3d04f63be410a80ad04be240c44a890d05621d640f9425f801209ec77c81cb04be099208dc0ff023600241218f3d04f63be40e582151e0a0a0479f8eb90d7a1d7c056826512062254188c90d0565046e004827b1df2046c35f8f41053e253216ac8a713a5097e35f81f3853a3d020f7c7fd0aae201208dc0ff001208fc78a8f0503de3cbc1d9811b1e420f1468141ef80120a6c4a6400d84ca003430b41ed93aa269a0c2c187030a00b208dcf0501fe002411f8f15076a0d4c13d8ef91a06046c788832d1a020e341a3411b9e0a03fc004823f1e2a0ed41218f3d04f63be40e5821506723cbc195826303fe240c92e88951e86243449889a30c7a0ac41ac87590ebe3d0479f865b0d8a07b2004cf0501fe085413d8ef91dd600241258f3d0cce07bc44e8895121a07cc77580ff0012092c79e8667042a09ec77c81cb03de3ae40568265120a226447c921f1d8e3c1408d8f2104be0ec44d7425f81fe085413d8ef91dd600241258f3d0cce07bc44e8895121a38aa08dc00904be046c1888d0284bf03fc10a827b1df23bac004824b1e7a199c0f7889d112a26b44d18f0505023cfc75c875f0c7649ec34886e51e72107423892468237046c004825f05ca489212fc00904f607bc77c81cb01fe3cbc151825f139a49d212fc37d18f6038c5c241ef84f63be478286b70d7a1afc79f8f410cb60b540f78eb91e5e097c7908f4510861dbc387431187863d1212fc1cb04bd0b5613d8ef90d7e3d0435e8f3f0c2a046c77580ff0012092c79e8667039608541408f211d7202b416a8f2f05423b1c02c921f11f21eac44c80fd0212225c8eb42d584f63be40e58f0504bf0cac1d8924e82373c4477580ff042a09ec77c81cb0012092c79e86670236241444c88f903ee0b64797921f1d8e240c44a890d1e0a0a840f9cf410eb20aca08dceeb01fe00241258f3d0cce09ec77c81cb042a07cc08d832f1e5e097c0f7c27b1df21afc1df8f408237072c13182610c26001400581f9247e0afa004c27b1dd63be40e580ff042a3c5412c8655001207bc78882d503ee23e444c8905123207cc13d8ef90396) (q (ReplayFast.packedGroup 6 0x248a966c74124ed25e64f489790a9d49de3e987d70c6d237e1be88df24ed48d679f83ba9e2b145c91a49af8b3e38aa4a3c5eb09fe161430348df91be0d544d74945928e25124c9c99306aa3c52965c9ef12d3271c4b452c98bbe1bfc963c4fd093d4aa62f4838925514b1642b8ec70bf5274e22a89d28bef15dc26e85f6a587146c2df49d3872e0d2c1a682c313a54b0633b86b4a57f13c426252bd8fa21ffa95dc8091c5513e62e884f90c0d4a961b192a4a573152c0a752b78dda205c42352a990124aa48ee45338bb214ca914c93d128627a44ca88df132648a40ce49cd939a04b44cb819d11d3251c47452b5872e0bfa959c2df124b275c49252b182a24abe4c788d793ae235a956c7cf0f9618da955c5d5250924d64f48934a5530d2471552a78bc220641b4884a917322e40ce4f159e2a0eda4efc9e113be20ca952c81910954a7e49e894313d2265446f8993033a164c2fd49b186fe26c471748a5914a279a94ec739097d476e8ed88dea53715e42f1817523d2067294ac81d103618da946c51b10361e82473c8e71e2a0ee2945c5ef103e0e8443952878a2e175c29952858a2e14ca93ec5df032949ee1f6852ea4f3177c2728463093549de09a896ea4eb171c2f1893d131627741dc85fd0ec220ca936c457094149ae0888150a4bb145c297525b932a264a92cc5e1108d0c562ee86c50eda0c52928c109059147a68f48150a49f04b44b740a58bde0ea439d88708147028c00880a4a47f174c42549038d4a240a13dc6710c9e09ea3b4c7170ed148a629f85faa44b1ec43dc92238e821d1c31b52078e7621aa399c87b0f9a17bc3d787b510261cca8fec80d06aa20c2399c86b0e5b1cb43998636a3af179c8eb51db93d2262a49ac5e71269475e2fd898b13d224d646f89e71269048e2f381229e87477c1db8f3f93263c564ca89429dd7083422a4edb8b121ab44014ecf9012477c7158ec793163ae64f489e69c63177437f884c9c5f179c3e3837f10ad38b64c591de9c57179c3e3838910ad274e13b8636939f1ab43c449cd8af217ea4dcc8571363279c4d7c9e9127a0eda4a4c3810bd2048e2e388991292277c29e89e1131a17ea08ec123023a00b24d3c40f08a5261e482883092e327844ef496f8bd20de40ba819c92ab25bc4f0895492a3275c4b8494f8a2215c4293894da3fe477a4a4c5e71012226442b89df13c227aa49bc96f13c2235249ac19d0a9a215a48cc39f10d90e3e40f87cd0bde21fc1c7886c922f19c44354905a3fa277a481c7cd0bde1a6431b881d0e5a21aa47bc5170f721b3c31b48ef8f5e1ed431b48db932a239a45cc3b7114f237c452c9e91279228609d87d905fd2266404883088db11b42df47fd8b021ffa0eec04303b91ba62bf85db0a6119fe2eb83ed0a61184e03f83c191ee276445642b98d0219fc2b6427f903e07de3ec886c82370744340811a821b18ac317810d059d076e4ca88da800f09fc7758f0500123b6c10b800d1e22076c79782d903ee071c37488eb13b223dc48b81f5000e0ae213fc1db1e5e3c1413f8f4507663c543fa8f3d0c2609fc1e081f71e0a002476d890712220acc3ac8f4105260a7c77c87fd1d8d0f060ed8f2f1e0a3d141d98f1500120f0476d427f84fe3c547a288990c272754309489984fe3c547a28f0500123b6c48883c1055d184e78280091db623bc37483c1845e1fd479e427f9e0a002476d822b055e229c37441f780123b6c78283c10dd23c140ed8f2f001a3c441978ef903ee0a447638eb90152002476d803b05263d041948f2111da23bc4ed89d5121e22ec15980c50e9e476c3ac84710d9609fc79e83158c9e1c420fbc1db1e5e0034788832f1df23c140048edb038e3bac16c8217062a3b1c14c8f410cd607dc47b89d911d6002476d82170dd10c5678280091db63bac10b800d1e22076c79782d9038e016418a81f48807071c197926883b7076c0048edb1e0a0f06115822f0c263c520edc0091db6071c0ed8eeb051e0a7414d8ef91e823b1c3b7890713aa23bc37441db87823be40048edb0dd2076c4758ec713b20a8420143c1801a3c4414b8f410cd6229418ac8f713b223ac374400d80123b6c0e3800d1e2a3c1411588a111d6276447b88991dd622e479783c11df20a5418a8ec6878322e479788991dd6228447589d9001a3c540048edb1e0a08ac1e081db24f1226645c8f2f114223ac4ec890300123b6c0e3828f053a0a6c44c8ef89173228447689db121e003478a80091db63c1411583b3055d229e94388ec9143003478a80091db63c1411586e886770cec477489d83aa49f244ccf411d8e1dbe35f884283b701640e3889903f2182430781db0ede210a44cc1c711ee23e44ec89db11d624140ed860b1085225e032856c8c0715542ab8602912b26ec49b4843816209923d5c7d10f1b1624359880087d70f3424083ea8edf4904475471583aa1e7c1664615931225421abd27311d507860e381e0867b1044229425f8cce1a4a122c7511141077e209802c80db0f3429083e8801b3c140048edb001a085c775821505ce07541178f3d0cee084c035806d003a38b471882cd0f3a1fe42b6400d83aa002476d81c703be0b9c1ab8327067a3be430a87ab0426091438a8f3d10861e3444a88eb13b2240c4cc876f001a02c412f8f40912b002476d8893838e076a421c0091db6) (ReplayFast.packedGroup 6 0x3b1c2fd496587b61494241896512e512de43584b70b7d4e2e2928697131a17e2454c4ad0eca22a44e4413d827a00b29c4c80910ad4e1e1d492dca70b15e42ff53838cba0ffa9c0c463097d4dfe066840709654df6408838323cd4dee32091d2a6f317e48ff8526a6ef04f408753759146260249bc937029d4dce38b937183fe0aaa9b7c1ff0605497e102925ea6db1b743b2536b8d0a4da29b3c03126cd4da60ff8258a6cf0d6445f8913055d48160279204a6cb48744c585fea6c71ce4409886aa6c31164256535f90020f64342842aa69701341ff534381c64b5a999c1ff05f54afe24785bea53f1acc227529d913622ea936c8f3117e032a934c7d11001495e019811300fe22ac457523d881e112a914c30d2685485e02280490a614836031856ca3df0fdc92e49e98b9e181a4f0c7a30dae20b24edc13f00592766413933293af179493649d5809a48f247bc7b111ed271e2f2934a8a5f145c29749bd8bc64a7a4ddc5e32451240e43d8902929f170c4a749b7872e47ba4d5c4e92539267e2f692be83bb19340ee48438392210a1f5c64507d5266e110920c933308a490b49958396495a4c4c1cb24d1067e2f4819e83eb07240fa45ff8bc617fa15ec1cd05790afe0e682be83f307240fc41fd839207f2132c1cb04c909860e5826084cf072c13342638396098a1f3c3cd07cd0fa61e683e8895f179425745278a22149a291c5110a4517f62f185fc90af179c42b419b8bd2066a0d0c5e9034121662f3885890ab179c42a44b38bca12ca256c5e5095912c62f284b083b3071c0ec497d932a25f244fc995113d256e4ca895a9137275444d48cd93aa2332458c9d5116125fe4ed897e9157276c455494b93b6252a499c9db126523b64ed88ec92cb271c4b2454f93ae153a4afc9e112bd258e4f0896292f727a44bd492b93d224aa49dc93b1379261649d89aa92a724ec4a948c993122322459c9891165233e4dd88ce8c2f276430b42bb93b20aea4c1c9d9136d230e4ec88c28c2f266430b4981933e185a4bfc99b0c2d16864c185a092fb26142d0497b92fe16824afc9810b41153e4bd854e913f25f42a7446192be1182007c89f001d226e44d800ea5b320440ba92d8a6bb199c0fdc1c903f517de2f185f6a6b704d40cec5e903394c162bc85f98bc617e293dc57f0bae49ea42dc5e710b547862f491e0922f17bc48b52518b1a4c12917c1d524a11ba628b86e88edf072c3b747ab86361eaa8fac1d5245d47b62f791f49e2307548f643fb87a60fea200c3d308011e8628d87a0821f147408741eb839e07aa109c1d10425181e2f586068a6f145c29b45318a2e14c229ac5170a6911be1eb846e87fb0f4c1fe43ff87a60ffa260c5ed0981106e1ea841a84f3074c13c44c38bda130a25fc5ed097d13162f684c4898f17b426348738bde21ca435c5ef10d521be2f7886e801b003478842cf83aa0b3a168c1d505a10b360ea82cc8593075416442cb83aa0b2a8eac1d523a921b62f7886c90e317bc43852d787324b5a96ec81325b94a363e9928ca3e716148f953598092126a9abc5890d5a20029aac143074606a62f881a8a6a716043db87fea6a310442b6534f87b610b29a6c4db0dba46f29a5c19b0b3a12ba9a4c40f09d6114a9a3c45909054d1600e8128a68704c48ecc5790bc6054c95791d8a68315e499e91dea5c74c8497183fea67f118c24f533d90a2265a94dc12d25354cee2c4888326731ab43fd533781f2028a48bc7d7122d1bb63769276a66b17b4207856ca667214c404889110621ab43d18800923317bc3e68918938724b447049579386255a4bac97513c513e62f584f8a663195435a532f8f9a21ec996c5ef1233207c48c45fb8bc617ea995c5e9025a0672994c4d126054c9e46b8152a64b22941dd5323927a0ee2990c817102a18da98fc5ab263b16f4427531b93ae255a98cd2af02994c5e31b88ef0f961fea98ac57b02a54c4e29e89b8a62321dc4099206a61f132c68e52e990260ea497449e793d2179c4f38856a40f17bc903530d9106204c2f787cd240d4c2e08d856ca61320442f383850f8e215a8ebd1d7260f14fc29e91e6a60b1f4418e8802a4db1d9425686d724d907de2f883a703ed149628885248a5f14bc93d83f30e214b462f492d0a607101c21749c393ae270a980c1110a6716042994315862a212297fc309055a0eea97ec7b71a154bee40186750ad94be63e687fea5ef0f6c215427f8bde21d413f48a3801e262445149cd8bd2273297ac12d02a147762f4838923b94bce2f7827ea53b103c94e4975932a25d2978c30f183d4bbe469896793d2259a5c7c6710e9905561568b8e829b055429f814ca5db1fec9468902a5d317bc97445338a2e14ca93dc51724f519fe28b867ea5d7265c4a283bca5d321dc39d886e938b271c4e252e78ab215ac3ff52e58bba4b8e37f8846a5c31f3c34c87faa5bf086c77e52dd8bde21d43e6886c8a671edc299507d9e0241f410d9044a3d7420c11e91ea9c63220c71852db8bba213245cc5e91171229e1bc812d076e229c4b752d9870e479e2f391e69373179c4dc52d78be2050c0c181a8a5ab15a42b382fea58b118c2df42fd8bc6171c40492c485f70bec2b582fca3cf479c0ce52d386aa0eda13fc39b04fd4b460ce88a7077548de28b9236925b278449652cf8a220f6c291492393d2)))) (q (q (ReplayFast.packedGroup 6 0x13746fb4dfd899a135c6fe55338d8a1c32a98c0f50a1d54be2c085d90f6e4972a96c735082a12faa95c4450ca6012420055298c9e195c3fd55278aee13442fc40b7820e02dc01655258aee17fa122c63b048927be26a871f13de215429e85490bf24f9425649ef93de27c44b4925b095a14ec2fc55238aee13744f355218092194c22283feaa3f1b2c32d827d0e21547613e926eaa3704942985519938a2642a8bc5d90bba4a62a86c6590cba2122771cee3045e088c11d8ed09dc7543411a821d1dc55436a868ed2aa2b1ce4283878aaa2706242df5511807e010c01d8f64a1a30cb486853798ae24de2866d0cd065e0ca486350cda2ce0cb4866547f8ae251faa87c4e10c0d5436114902ca4df196c937550ba976474aa84c58f0bf1541e43788710fae4a52a42c6b1290954162e285f8aa07171426d85f8aa031e2c25d8782a9ff012c0278530a9fb176c92e5469a8d217eaa7dc5c70b8a35caa12d4251a215276a4e898ca9f3233c08c54f78b3612b2a7ad1e5109953ce2d485ab069953c61018682a9df143433f850aa9db11ac016467f8afe19faa75c6c908dd53a610082a2a9cf49dc43854e581b6037c01654e3811a021401654e1901a20c2a6fd295259b21b4966886ea9bb15e42fd54db8c3a0b2aa28d45126b50d5e32091d306ae07e2a5cc097297153663e382fc9387270c19953778f8e0b7a0bfc17f26ed535e2ee870b10995356348807f29a722cc4d454d18976142aa67c4cd299b116425854cb84d20d1aa64c5b910dd050638f885a827b050409e54c78e761e0aa47c35f291d531695d8d86a9871b744068832a98301c422654bf82f211bc2df54bd872a21c24bec97d13c547a609a91e926b552ee91588baa9731ac4281844ea96f1c0414654afa96e52bc69c54b7a96e352c1c18c92a96f0e141c48c80a95f52bc69354b5820a051a9a2c011268952ce32f924ca963004c0118128a95f0e1c63f54ad8e020a12a55c12d23d24caaa54c04d2531529e03b9374a94b16442fd54a38cea19cc2b6549fa93e1302a50c5c30a4d527e15084bea93b258c244546f8ca251ba19dc33b06b9526e3e389e793ce17e2a4cc13102a1525e0848128a92b0f6c292479d8f3a4752a49c79923a952460588260a91f0e34a46c2690699522e1348282a91309a41a7548784e218da959c7c7256627b2929d253121d521620784e908a550de1be8135137a0eda374c17d286d0fd61fa81270dd1520e4da86e4a9034904132547186c651c24f3c9e7131551fe8ed9454a8fb177437f8498a8f71624356844aa6e703349b9547989fa03eaa3bc97111c151d616187bca8e70c5c95e49658ae625924cec0b9005911864ce8460a8e30e2c1e4546f8c9e2122a36c0ef098d51ae8ef9469a3ba262aa33d1d5032951960249298a8c70f5c2df54618e7621c28f6c73b23d9517e1ec849aa8bb0d84a2b545b911a3b6aa2cc1110329515e1c683c8a8ab170c2fc54538e7212faa28d1db23bd513e1ca92dca89b16a42de8194a89719c494a54498ad606a2160c1ff24be0bec160802ca88f200c40e881b0ce2194431b5445a52a21aaa21c175131648749ad5441924e249446d943f93da26baa1ec175070e20448eb543b83fe094aa1cc6c50c6d50d60099434a86f207c1a554358bbe48eaa19d23307cd50c63598802a85f09dc1a6542d8bbe16faa15d4211a054f3e0ba93cea8530e441e45427845a43baa12c6dd1a0d508e1f381e112a623d2a10c1bb1709507e35781eea83b1d1439f8636a83719641ff5419883615b29bec13526f9505e406897aa3ef105c07691f6a82b19741fd52f990fa4be2a09d25b0bf5504637f86f907fd503e40f8872a81b04440b6540b881e12faa04c9e324b617f2376c6f90dd9501e22c897aa80b1f2c3d054038b76127aa00c40726c14ffe2c686af0646200a9fec5c30ae2135c1ed938aa7f71abc19181eea7f3177c93c84630802196424f40eb81ce03ac01653f7a796213a542c61715094fd643d87cd10054fce100806ea7e321d440993ef8f9a21aa9f6c2c30f414fae2aa856902d94fa63558636a7cf198494c53e592d226429f1c4cd26c14f861c1817526b54f7e75c896710121c7c42a854909654f761ba871710e54f6e3a3874111dd4f6636287109347268c4c18724a7af159c26353d58e8e1a0a9e9c5b9109d4f464ac88e4a79f0e1c995497592ea20b244fc5e702621f1c44f89f110a94b2e39e84bea57312b49658854926f24dc2934431886210bc29092b8a79b12242cd882ca79716e425053c9809202721f9c57f0f720fcc92e53c78fb20e9c43953c5819a06a29e1c6b30d560ffa9dec17d06d220649de537d82ea4df29e0c05d01394efe4f681310a9d12de0be881f096d4ef6426884b0b7e195c3648710a777202442a53b98ace200a9dbc68508a14ed62328636a7670e8c9b753b18b3621529d7c59f10ad477690e8eb9135f26bc8ee53ad8fb20e9443649e98afa27a2397c63708d21cbc25f4345868a16fa9d5c04501394ea63a584c2a74f10c44aac9550a454e561c493951c554e9620784c0a7474b84990884aa743119c24d539f880e12ba9cec68f12fe26929cdc04907f94e6632b870ea72f11942df49db828a276a9cac9f111b606829c9c5871116181a9c8c587110a181a9c7d21d131617ea9c6d1ff0a4520f641e85be92e7) (ReplayFast.packedGroup 6 0x43ec30290f2ac2346243029178ac1f1204883560d873e207c867513183fe276c13582a2a19f05f41b2948ca17342e48679131065a45a285cd60d21920ca485c560d865e0cac896560b87aa14642b656098a2e52c2a5fc0230a3a52fab03d51b0b064e0cafb5605a29e45742408f98a7e7037c20993f2ac07453c7cc847b22ad58060bd846b017d45860ea81d1060140768b0901d0a42453aa0bc38106f6320264dc379193544d686c9135065a45f24aac4db099e2fba041c95508550206040800101054dbe0ba941694a70e943ec813b06324dba528ca5114a600b2532ca6514ce00b2afbc1251e29565e07293a589d64e92a4ac5c92929326e1bb837b193554de1119536a9871734a615395826a4e526fcc1d12b2d0e161bf83849bef37dc6fc5549846655229bcc5c326f14b1e2ef92c6abbf17bcafb54478cba511aa87c8091c5d4e862e8950e82b3017c0ac52f98bbe4e824d5c58725f107762f789aa838f071c0ee43eb807a0faa9c5c5710b864e2aadbc57d2b6d4e462e99390a9ef1c7ca7b8858a9db20241c091d690df0ccc497892d11b627acaef47d7898a130c20b94ec8fa717dc26e8991138a1daa396c7d70fa64a54396886e878b145c1e255ff89a2101c25655fda43a17a4406896f02ea15144bd55fb80c610dc20d55f988b23802afbc51907aa16343e6856cabeb20444f755f386aa530aaf8d165076644fa4abc07912ad51f628f947cabdf131c28255ed8af215d459755eb87a60f5c2ef84fd093557a62c094fcaa37176ca8d4a8b8afa173c92e4a8995122a3c38f8a8aabcf13dcae755e5904a16faaf1c5ed2bad46ce8d991110eaa46d2ae4c4f70935266e77195c9133640e41168eecabc30f4c1ea858b08a1577e0ba95dd870e576e42b95d98a9a06721a0c3410b7d56fe3ec95beabaf17841eb85192bab05f440c85bea8fb0f4ca978ab896471324a3d947d162f2c8c26684d7162d2c8e59184d1162951f61e983d728f9546e2c1951aaba7204c2f783d70a3217840bb85beaba317142668459293a5152ae7c3d307aa02542c5844cab9713c4ae555cd87a60f5c2ee86ff0941572e1eb83d528a557267718f072096086c841547b87a60f54a3d55c78b0257162ed8530ab87160429855c18b1a14641ea87d12b7f04ec2b6547fa8fe0672adec143060556ee5968b2107b62cd24abc4d32606255c3b555b990f64fba91ed5330e1a1b1c43549758b9625d429344e989d248f2adbc5cf0a6156d60ff83970605511e2968400a7d31a849f446cd8ce21b3431b48378b0e21f43e692f910e2511c436482f905e164441b55b39d8e4c22ad8c5910b3e2732ad7c8e92b5b27cc42c47318e6e1cc431b55ab83fe0c02a9ac1d503a60d3a171c7c705c54bae02c9534933307244cc4e818ac215949f94e6f80c2026a71ace351cdd39de4de83ba9cd339dc7344e79a5d6477a734ce811cd20ed473c55a9852a0d3aacdc03b2b35569e0ba932aab4b1abc44855a18caa5682ad1ce231cf55686126804703d5564e1239592ab1b01fcabbc8b311e5395e136826b2b2e55dc1094e35ab1a38d41168e56ab1b08bcac64e63854619f43a64e538cfa084a711d4bb06b1388622c880913dd38767118e1d1ca208c47104e1d846e08ac70e4e239cc6394c1168e22ab3f112404f559d807602a4acdd57f03c1566601e8358ab2f189c107802c9cdf394471082351cdd5656030805d054d39fe73f8e9aab032db472dc379178d39662f785f12b0239641c2956b19693966ac085ef0be2325c6d08d95870e3652726ce4d1cc6394410c8e589c9b5654726822b1cb5565610f82171ca5564e33b959180c2084aac7c6bd04c9563611d8e1c92730d7406088bf1271387e70f8e591c42086c7284e1f9c3e085c1108e1c9c3f387c1168e4cab171ae43724705894e1c1272fd58b2b1a39341178e5eab1b088c10b8e56ab173944737821d1cb1562602a807eab0f48ac73d537d8f8e4df2ac2c41d0a0939de73b8e67075e398aac1c5c7287956062f89581192b0e041bf837b192956062f785f12b02366c1bc8c9aab0317bc2f8837706fa32a2abfd4bb018155f645f83589cff39fc1da8e72aaf717bc2f5883f112155e62d885af0bde17c4a4483aaaaef008431b5575917e0302ab9c80923ad55be2e1943caabb17bc2f8955d0bde17c4ab78c6b2ae30e1c676556f8bde17c41bc837b18f10e161c48385193955b602b9558aad70e0c6e042d785ae2342ab4c8ed121e0acaab3c0b104c939de1d883b31ced559635f8264aac71d643328690aac30cfc1d5555f80b25562aaecce318d233961c08ce4aab701640fc5261800a4982aacc66b03f1555e0589252aaab1d3ca9955538dee18daaa8c0590cce07e2a2ac57128a9553e4c28900aa9b2dec2668b789cf700ec0ec42dd85ba39ec731822f1ca50b8e09a838928820b8aaa5c58d10050b7616e8e6f0466394216ec22b0472395a16dc2dd0a9a0b6aaa4c22f046a3bf2aa3c5890b1a02820acc1592969551601e83e72466030aaa1c03523a548b6323953f245a1b92aa0c0ad24a554fe01d91d2aa7b491c1ff804904b554ee21f9246a4a71afc159925304c954de02c9536aa730acc94480c4aa6f199ca9ac2b324c349840fc52d7815a0992700c40709a212ba6fec0ef25ad37e66fe8df909a2380217cc10b05f20b326fbc4db09aa)) (q (ReplayFast.packedGroup 6 0x2faa31c51928c55ddeb6092a702221e8ca505687ad0e262abb9d77317915dd6250849d08c61432b41c77d2d050c6609d83192b555dce26e8bd0aee3171c44c576f863256d2bb6c5b9258e5dae3818d02aed30394272976788c6130abb2c70b109d4f4e24e849f0a5a4f4ab63c17d2d8d5d8e40685c72dc2241441957618b86148abafc4632dde131abaec1112eb70d4c0ca575989ea1e12962c5ed25895d5e9f08c24adff118c26f96feaeab45f441591bcac8303a4b2057538bbe5d4a98ec5df0e164c7493e57538b761282ba8c56700dd517e2ef811128be1492ba7c94b134924ce49988f8ae9b20b436e8b98ae97177c384828d0cc212829acd35903295d2623184df28155426472921d12d2262ca8484aea58718dc22a92c2adff177cb7f545389e2514aba3c415133d5a6eb4d849a9e7b3cf4837821b21495d163428764ae8707fc1285741925a0cd2ab5c659253136860be95349b2b3654ab58da08ed30dd41d9876910e55cfe0388258ae7b55bc6c15447809a511ab9dc20500dd5ce64dd83b8ae6f13742ff5735a7fa361aa55d4ab25ea164cb12573392762402672c37919c95cc620395251316259c9f1572f872e591ab96d41312855cae1bc83811a955ca62ee870b2df55c9e02581e6a7f31bcc4274c4589ca4fe2621cc451885476eb14837923b6569ab92c0cd2d255c8e09a837d03415c860ea81d10609326e1c08c9a9b8b0de41c08dc4ae3f0884ab6571da43a25bab8dc1d503a60d1ab8cc04b2c995c5e1f69278ae2b0334b2b571390ee204c97257118e060a32b87c407099610b2b86c06704255c2e32c865724b95c2602a9256ae0f51dc4195705ac46334ab81c38313994d662ef85bb26b24802b80c4f72dff0fb424d489780d2225a4e6c5c71399589e2e39626987b04b409a8c3c9397185c4e556fd819a0682b6fc81f2dbd5bee23184e5093d05560aa961d16fd5be632681e091cf0fe490b94ff00a10676473819c8c07180c39c84ed0b4e16a425f856710d550062659400adef488cb5656f583fe1f641d28302ade70fb4a8d56f1819e4dd2b77c55b0b7d5bb61f6857f03be021c22656eb91f65562b3ac3ed0cfe4be4b3a56e98f0a54ac24e56e7880e2e6ab3ac3f52cea5862b72c59323c15b8e381849eadc3171c2fd56df8e765ab2b6ec4b90ad95b6e3a596acadb304b40cd56d78b9a20cc2cd8482897b12f42b656d5855a0ef2b69c37906fa349a6cac3891b295b461ed8d4cad9f0d545c94db187b636c2b66c5db024a0652b65c39726e1521604c9484ad9303fc95356c786ca0652b62c7d90736503ab60c5e12d815b0e1cb90cead8305f41b48194ad7f17348fe56bd91f622ea8f8c36923e15aee0ff825489cf16142738606ad731f641d296a68dab1b5423756b787b210aab5ac4e72815580e2649602a3db0e7c8f652ab8afa4aaa0efc3d503bd4f364b1897127995ace40c834d23f209dc38856b18c1a22bab57c94107755ab63ec83a510e55aae3ec83a528c15aa636d9374ad4f2204a30460391021ce427686030c0d5a964af88e0ad4722044a356a18fb20e944384db587020df46da54bb9332015c30941d9a9760762b4fc0710a0603eab4ec3b7117224fc2cf89de8ddb204c43b86ed26215a6e2dd8194ad33228c47f5697812e03eab4ac2050d3a1f6c20c8682ad2713ac720454188b2259c4bd854126c1375eb498dbb0702375ab49c379070e37c2b48c6fd0cbe0a1ab3ac9db2ce95a3e2d984c6ad1b19f412c568b8572084ab35c6192cd55796318862d07ae57926e1c3db1b855a2609d8302ad0f3ae442d53e7809e4f9ab42c3fd07f6491c024865304b55a0e3b8886a988b0f6c62245a18a9e1682b40c16f265559fe02592a088eb11d429142dfa8820e2416f42d182f20b4219bc1cb039a0cdab3ec61b0c3a2092b3dc109059d59e63ed87d523c945563ac9154acef4df469953838afa4aac9c195b6aceb104c1e2448b839e074c1414487890e163c245564fac9e3512b39c5570ab20c02b38c17d103e0d32b37c6590d921c32b36c6cb0e1959ae311870cacd3012c094566790564712b32c20104a9598e02e809aacc3080412c565f85f60c0c09f82ceacbb082c181565b901a20246ed56598fb221c28afd3e11875456e877915f0eb2456ab2bc1ff054514de32b86590a6d595630e862b0e194dbe2f4936eaca703943eb5651899a5412926c65b249938ae1c48e2aac9f0e1c6c6564d8cbe4a82b18c5db246f48dcb18543f91c650fab25c417098d59262ed85beac8f09a415456458bda103c1e2564384d20a92b20c0ed005958fe3988784ac7b135c5cb472d8e5a5182378c6f10c6d58ee2ab84a2aa2b54543c15639872a5182376c6ed109958de32c94a8ac6b018404f538d89ae0f6c9c685f8ac670d1c17382a48d9f16fc3679632a42717bc40f9213069958ce3a5846eac63491c29b562f89ae2f7ab16c7a32bef160cafb421184ee09d4108452f8afe14bab15d5b110ad58a62e294dcac4f4bd4b12d2af29b9588e2ab85592b694b661568b809b3704b496c4c9b86fa0de46cd4c95992a326c654562186aa229a8b2c60522c9587e1568b42ac3b0ab4666548986e205f440c9488a3d30e0445c859f137138ae098815123d2234c2cf8eb91c55586e0ba837925a1586609081270059585e0be839723f1585636e882eac27) (q (ReplayFast.packedGroup 6 0x43eab77c12d1b2234d41c08809072e068442c80cd0e2e5da46bd84a7233213dc07c8d651e6e5b2c03c8cda9aef171ca6e898b1d7235dc95d93a502225c026bbc5c729ba262c75c96ef2dfa5c146c383811012216438b871f2ed235dab82c3970b8e53744c58eb902fa5c141c088091c0221640c7812702421c5c38f971b2ed22ad4bbd8d08ae0b171ca6e898f11ae15e40968ad515a25c0408881270242589c0a78307061e01c41088cdeae03177cb7fd6c71a255bf669c838110122164697c7170e3e5da469756ef82fa36445648ac51a6a360c700818f024e0484bbd8d0eadd3109c3e953a58af20c2c1be94aa988b118c07293a5188935fe9978d7ea98b1cecadc5471861652aa6bfd4711afd4b1e92d96e09c03177c0ca937906a61e8c4a44d7f80ea065c2f983ad038a35fc61c8c371c0230c42b88ecf258e3092700c5df145a171c40495eb09fa380461287d1258e15dc61597010b5a59d2963c80907025b8417e898b0a9a487475c81a110b2033438b972f183d380651695eb09fa51a49ca8577019a30ac07d867f07da021c97c96189aff065c2f98075075a071409685791afe364c1c092a52b6226f469b91d51c0236148ef898b243a3ae40d08859019a1c5cb978d109c030e5caf584fd0bbe5c141a9818f06ca0edcae19379060e0c3c1fc94b319ba1abca1d4d7f8af204b427e817d0bbe171cb70898b131a263c90e89671d7225c446b96ff298a5bf408896c7032a0d4cb748d7f00e2054c183830f19be4f7c357943b011a52ca6bfc5df02fa2b44b778d7f0fa2171caf584fd01f603340cd859d0b3e380441988311ad21b5c3d186ad089e4b1c3c283ef0b724fb439856e989fa0e044048859034220cc38b80cd0dae5ba407d56fd8af25b844c788d7131648740969627029e0c1c187807101f603340d0838119be4da63579368a98b15e4b70898b1d7213f40be85df2dfa04440ca8353298a045408994371a722a4cb77976aa86f15e41859436aed715e4b70898d12e2262c75c921d0b8e04b41c092a51012215c42c889903422a4454a8d2f0f821c843d380d10d4d5316a628d30adfb15e4b70898f11ae262c90e812d2c4e053c18580711a7203ec1c096fcadff15e4b70898f11ae26344b8812d2bd613f40be85df2dfe0e5cb828353031e570c9bc83f70f461ec44a4882f15a21b5c39887850fce1e1ab82c17d032a5c6c08881270242053c0388344adff15e4b70898d12e2171caf584fd0bbe5bfc0ca937906a61e8c4a488311a720df4ad856ff8af25b844c788d7025a044409381212c4e053c185807115260d12b1fc275017d475646988d7243a263c8ea547190320da4718407580ea51c40dd960d1a0551c603a85f3032e0e3c0e2545fa4b6236c8ead4dd0b264caa03ad1d5037630a46ad92a51a5201d4b0b8d02a54b15e409683890f8e51a4ad8859323cd47fe2b891df23fe5dda8eac075032e17cc0e285df071a221c95291d5062e51c28eac81906d205f41a5879923aa5b02914c7c723cd01d603a81bb185206ec6ad85791ab2171ca348d290fa253744c788d7131a1a5c0968aa3154e177c2f992291122517c088818f2c4e053c183963f1aa652843d187ff0b125c1403c8d4cac7f049c090977b1a05517eb638d02a45315e42e394691a521f44a6e898f263626344b8812d15462a9c0be85df09fa5bbc6a8922902220654bb6976b06a6127444c83d90f464fb49bc8d5328be0c1c18d934119a601e46a686ad07de58faa2fc7d10af2171c2f993df19a627646a6840709a201e421649d99db616244ec53df8fa21abcb118800a6f31604943522989fa15e42e394691a521f44a6e898f11ae26344b8898b12ce48740968aa3154e17ccb13814f060e01c407d80cd033616747008d4d0d5a3b6c2c489d908a6113c1a9841124512786356844e89bf15e4b134345a9ca03ea03ac17d0bbe17cc0cb81c506c25e1cbc08b4517462e945d0812d0af2171cb70898b131a263c34b88d7068a2dbc0ca8111029e01e403a8b97099213545cd84632dfe517c5ce407594262844506836107165c6c0be807100f22e5c2c4807509be2e6a03ac5792dc226344b888090b8e177c23889ef00ea115c5ce83ed24f6278425043458fa20c5c5d188090b8e284c1c5817d0bbe07fcada937905f6157c2b28b9b09aa4f7c4f780cd08ae0d14151537988c617b43e8831707160d840be85df2c4607fc92f978905f6094c12c88010586011c32f809d2dfe1ef226fd749081e137c3a4844d24530fbc4e9461580f248a222ec077022a053a03ac8090b8e263c46b898b1d7226342bc812d27be1c7c4f780cf01a2215422e87c50f8201d40a7811502265dfc9bc40758b8e1a5c2bc807900ea4de43d3898126ea185408983e70a494de62e389710d2e15e49bc9761105a044c3229374af135c6c35086ab08aa50bc96149818f4a1e9c4c05787832e17cc0e283612f02515e446831728ad5e065a28ba3174a5e045c85783825a0682b77c73d2f065bbabc2c5792dc15e0e2dc84e3270254b41ea84550df612643298784af03171c2bc9468addf17b423184e32dde4e02bbfc7a726e95df62e18d6cad6705f4b5946a7819e1c8c9ba469b8d4e1a6abbdc39729ca09a4a4582892cae4a8a108c39703fe539412882fb04b20a8c161865504210bfe18382fe8d371a6c31b577988ce) (ReplayFast.packedGroup 6 0x17942e29406aa6b17644098846aa47145ca76c51b0f794ec63ec8872896712cc25885492761530640f886aa92b005400882cd0c4a084aa39c42707cd493613e924ca5a70ddc969546b8f9a21ec9ff54298702067a8b0c13b0fa245829fcc5df0e160dc44275161863a45829f9d2952ded4fb63999712a7af1aa434f9294a60f05d440893070bfd067e75c921d033d4ef62e385fca3df1ee42c091eea6cb4d94ad34c9b812e4fca64acc9b19294ee62b89760a74f1f549f653a5892259ba734c5732929395e0e88e5685830e5c16044318af610c225bc5ed096d38c62f093bc9803171ca764bf78ae64e9a49bc575126d2fd62e695f28947128c4014bed8f9a21fcb1c4bcda7ae21c25dbc69f0ff52ece3c484930f052eb61f683f50cfe15fc97c81110242077ca60814e9437160444387b728e51bce2aa93b887f30c5ca14427f82ea3ae490e88112bb901d61fc96ff07f201d4379836902fa177c50d85ed2bae56a440c92c50a3617b4a9a827f27f25d7a50dc3f900ea06d40db86f3143639a45d64baf87021c7cb744bad80ea06d40db83f9143651d41b488191c622ecc5d78bf517da51ac5d64baf975e4e945d24baf976e2ebc1c0871f2ddd2ece6008bb328d62fda379c17d10320da4a9a85df0aba158c3e787cb0b7e575c37984652a45286ea3a8bd514362f342b885c328d22ea43e895a8adff0e7c96e53f98e921d0c47793f8aa4723bc4275229826a48a2734c31d06d20e5ca918e692bad56a618e952284ff09fcad4834aaa4704ec0be881906d254d41cb834d060609d4105811d2d8151d60928532a56b1f34a074ecf86ca2e121fcc3f900ea06d4b068b849c0306d45ca4bdb8e96503a1fcc075036a06dcb8083f900ea06d45d243f9a56a2e8c2c685f311220fe40be9475070238045ed8ecf17212f6e40485c7175e2fdc5f687c7272a548c06691fb17b538060928e00a8eb5bfc2e396f32ee617f44c591dd1a5135fe8ee8d7ea56b17cc448858d28ea5c141fcc13b0fa20c7492887ff0ca20fe495a570597a62ffc9d28bb4a8eb51d42f9889124a20c742c687d10ffe194409d976925690fe609d83f8a8eb20242e3817d2e0a51d4a76859d13de2ecc7678bf6a8eb05f4b8296fea56b51d495a4935aa560124200865d100106861c08934833f067c0d0859f0a8d5c0603a81b52e022e12bb4c31d0fa204ec2c683f9aa360494b7983f902da0e5cada83030416027abaec17d06ca49f2b82c125172a38045d257018e0609a41b28288adff356c6948ecf1aa554264c5950912ce271a958d2b10bfd503e1cf940eadfb1abc40156efa3be262cb74d21d1d72216442d859f2bb15b963cc96698cbe1ef2b13c381127a250c4de8eb924b652942a354a1863620029efc31b27bd4e6614492a305054b0e3e788029aff262c2fe4d77821259a2697c20304b13116957814e91ef195c3de470f84d20a22291c8091065096e357825a84ff147428d82cc84ef363c13f8d3480eb09dc6bf81970be601d41d681c52c1a307c291839f2c1a4b7468845238bbe05f4a50812d0ed2583438789cd0b3a3424b068cff0af25b844c589672c1a177c0be85ef103e518c3ec96ad0e2e57fc53d8d0509ee59d42918d0a8e1f1da4b06870f1a111da63a597688e1f0df4387960d103e135467f87d92d5a1da453d881f2d5a1d1c38b85792dc2262c4b3812d2c1a177c0be85ef28c631142cd95ff11ee341468584f70a4523de47b93788ed315e4b708991138a263c46b812d073e583440f817d0222063cb13814f069a0c1c187876900e20a4c34282591999311640f96ad0e2e13542bc96e1131e235c98d898d12e21a5c4c589670b8e04b4b06817d0bbe06541a9883310621b5c32186d90f4629f453c93791a161e9462284f71a0a117420395ff0966115c05980d109420f64292842b02261a1e3439374988b207cb5687410e8e1c5c2bc96e11316259c2f79463188a148c22b95ff1a091c3eb068d0e8a47162440f96ad0e821f342bc96e1131a1a5c2e388270a46127438793990c9e113c4008071060e4d02291c81f2d5a0f641f7852324461e8c9f64c458bde207ca31849f0936196496142779aee35fc0cb85f300ea0eb40e2817d0bbe09dc61c8c37186a2064b608d2f184a4e9461785ed24f2118c02685bf0a2e31129d2c7c707021c7c26a885b13e2496c46d96e50bf934beb0b8c1e84ef35dc03a817d025a15e4b7791d51a5e2b546c98ad110320da4b608111274a52ac0a78d39060e0c3c038839719be0d2c1a681ff058609dc9f482589a5f5bbca2f89f12b625ba46bb81970be601d41d681c502fa4a9442c87170e3e34bcbb483971afa47e468456ef9aee01d40be83750702364c8fc8d12add335dc6bf8d911b1e4a9469a96171a1d35de2f98d7f00ea0eb441388910b8e065c0e2817d0bbe35dc61c8a2f145a30d440494ed0b3a27bc61785ed09ca49e4231976901ca130424f87490aaa159c2ad952908aa04026bbc17d0bbe35dca50d4372eba4e926bbcd770b8e53744c58eb9132e25144c788d7131a25c434b921d0af204b42f983ad104e22442ef84712dde5bf41cb96ff2b6227347d881732e0204440c79627029e1494a50916b0c9220ac1da96e92a895c063e8817d2d8e06541a983b7077220c4183961d0f46588c3ff56ff8bbe0e042bc96ff0222063cb1383af0766))))) (q (q (q (ReplayFast.packedGroup 6 0x60de10c90eab06b1f4418d96fc91031f44357831b1005180e44086029c5b5ba47165441826a5104b80583390f65aaab7ec58711165bf2991c27f26455f7e2c08f14a967133c36e88090a461c7c42a89dc92fb25f4a615419837a2e129d9c1430fa24eca27fc587128e13fc3568edb0b9e07bc2b39418a8cb53fca5940f183a2073c129401f803e009407897dea833112c872865d28c91cbe2b387cb0e5d4a3e9479418810715cc1ed84cb080e020a5c3cb8909ae2e1a845c7cf0d32200a82bd83321d2422c10b9056b06760cc824821f206d60ce10c822b2101478e2b591e3013203fc90158319dfa3b9410b8ed4b05f1944a25521f806e487ac16c0210056051cb05582b8b02200ac14d08d045e41e2c13c4f7093d512e3e697ad289621b2c09c7cd2f86552a98ac07926294e8e1d2839506494b8e0228128a5c317842c0952f0f6e14cc97087fb0ca64cec09392e2a61f54bc3db85d92a1a4e8a68cc2f305ea604a68acd1509a24c3a68acd19099a3452957d2af2931609606988c911fd608e2df8813241501b6020806c83f7015c333822903f5608602981f8b03f33946335815b02a1a32aa7c6672a9d6076024941ab037159c3fd5819806211ec90f581788f62f5aba7d74f0d2960560f68906b027082ca0c5165a2ca45aabb7c13b2edd5ba61c096e8b0233d0421391a0a3cf581c1fe45438a8a150c8f3580f93d62384408854712dd50c62c487d1063650c2c06c53d02a5602eb0c8532b01304f42b643c38fa2163492883c30ffd160e1c0827f06aa4c8a0b6c1250b0605b2258c7cd095e12c420287170ada16d4adc580790222162bded7bd28a94bb63e692ecb00b1634c01c7cd10f65f0c3fd58018b86171c6c257ff8fa20c02a64c5d90a2e14cc3db952f108e0134080941a825f0154097814e979b53245e657fd8d664392bfdc8c701a95fe638b8858a7b74f6c9f852638bc205f493196eead5f235cb575749ae920a848fd57f782ea2732bfac6530ff55fce30c86710f7a1feab76c58926694fde2ee870b27ed43962c48452a0ab4154844821721c957ce2f095f2a8e707540e882faa43f18fca394f3d8cd61afcb764843a4e6490490f860f1085075e0eb903704523cf20ebc1d7046a3cf2aa7c1f92a9e1a3a806d00d2002109c76450d39e9a471c21391ae9df3434c2138ef8a3a300dc8e857f18e02220cbda57ef8c9e1c323c0d7c30f015fb61d480ef10e616e42de84c70ad206a2ad2c7fd2b4a200298cd3190bf55fae285927b0a195a9e1ba96a6afd332441aa8c80afcf492413257e5990a0f6c64542cf8a360b3abf1c4830ea210aabf0c755105d05560aa8d0285030a0412855bf8bde56fabefc1d103a60a9a367c5ef10be1b3abeec57b293119ce33994a308825f6e2c08400accf4514831821921354726b3391c8a847010ca114bf787b62fdabecc7752f85492e189924b05795f5e0b5815d0ad921564b38eb926c2152442a57d58af20bf2be9c4db0bf95f463de8800af9f4b1c4f157cd920a5412437c81102ea0e1c43757c783065f1abe5d72d0771504e29e94129397272c3d456f586365bd217fc98b243a05d41bc896f02560bfab41c81327de174c9c896830f9a161c9ed87412e0a211c1b895290e215f262769392a65b1f3443e932ca72f4e5c31b57c7873a47e2be2c4e12ecd5a0e40987cd2d061ccc42357c39206206cadc52d38b8e15e4b9692d2af834f844068355243a49d2bdfc3a525b95ef6259898aac4f24f4b1389bb1d724ebe29e93aeaf2f0e8cbcb57bb8aee13743b589c924b65cdabdcc84b03de1ffc339932093630c2c4d85307a60e09fc4c557b782ae04140945449a89221cabdac81906ce213237dc6fb0c6d5ece2e7921727055ec632781eeaf5f1334a8295a913155eb63e68870a527192494955678d7a559a949c52100da4a4c3d6527f8a4249fc03657ab8ab20bccbd25495a92a4a82bd4c6772f495e9e381849caf4b046c109806b0ad95e8e335821725d5568613e95a08137006c009809aaf431d54ac5579f8ea6562aa7cc64903c21484a7c88f0857b1e4c15e5577806e55dc03f579d81621dbc06a88c912115e6e480890b2ddb07e40028264a5a70c2c96954998616526233fc4f707ea19fc1f692f902425bb4b0c579990220dec42c5797828603bcbcac17703510b7e3e382deaf27086c1169084af233cac2139174af1f16242c3850eaf1b11a42634c758eb21d7c8e54c6d98ee31d436e8c6caaef55dc0e3578b8b9a2112a4ed27125421954228484588b2133436e949d0bf9079e951828903cd20f6422883caf135e2488f875722315e263ad875923710b2e3cc82caaf0f0154bc0c03100fd252e31f899907ce252c47c577f82ce026a217c53f0a9610ba16bc21f05ad5dee2f8817728c50bfe4c589971256251419983b7056e0bfaadac7d1063656d2259c9671d7212cabbbc381101221641a4932aaee744648ab822b20e55db62c385d50c0d5dae2c687feaed3570c3de5761808e2222a9fc03901815446117953e818b02a4062501580c209040504f5faa2240547af80411ed5405601c803d20295d7e8209059044640bab89c5211ad9506615c9418ae0b204c2e9887910955c063e382e0addf178440c8369109959be3988782ac730d9c38755f3a89a2132aeec9bf1392259c92d85fd0bfe163c29d84acab53) (ReplayFast.packedGroup 6 0x7a4983943d09aa150c2e1853083d320342e381e9149e0de40ba91d715a907a6aef812b149e171c1aa880d06f205d44b788e1243a24b44b8898b24ea0ccc19a883323fa477c2fe87930d7a190c26687a903d21b9217fc13903ee2ad4513817507c220341aa85c71802290c3e686e113160bfc90e91e114611b86a9386e10bf90bfe1d282fe87c307dc09c8a2702ea0de41e98a41134254bc9838a3b148651fc96e8135074a28c209cc1f707c204e451746e1946e132426a947b147d12be26695a913164ef21f0c1f7064e2ad4316863107c2209c40685c7104a06ac521837b02ee5dec2ed85df147628e42b884cd08b25944a4d89e7131628c42a483a312ce12ba1f0c5f103ee0c9c316863107c22cfc52088252b822b9498489f124b6185c2e0977a8c2f2ad4a938b1f0bfa132426a85432b9e2ffa1f0c1f7156a0f4c1e5952f035627d45218a3b10220dec2b885c313425154a4d89e7131628c43e287c11d72615cae988590b1228fc3908a3711060e8c8c983db07c228e430b86ff135a1b848ce49a1956a13542a18a3e827304e4aef4543956a13442648b2328f62c7a298c3d3166254bc59e41f783ee2ad450a89a115aa0dec1aa880d1362287c298854302ea273456045438a860c3c183880d06aa26c450f837b079627dc5308a450af25b8417e81231316263c2a687c50f821e8c75c931b11ae1eac42c95d314b61c84531932903fe1abcb9f454386f60d544069621076e26e453089430a7a4b1a298c519142a209c19381f70bd62ad42ea95e502de268456a880d0bca14c422c85cd0a8606f4504454386f6603c2a1895e8a63146450a8827064e07dc2f58ab50baa57940b7858713422b541e98a2515c2297c0c4853095c35884bbb830f0e3e2b24c1a84f914e5287e00c802b004e008450f8a510f7e366a512c5cb144a2974b10985d061e2ca4c1a8a72944b06f451284f98b0e222c27c4a258b962824c2e8a22934307dc5128ab503ee18c4193862d142a209c412977b0bb617542ef8355101a0f4c1bd89a1165e2c9c4d88ae330ae162458d83db0746064c8b14a0b8a0651ea4d0c37b0c620c9c3168827104a5dec2ed85d52bda17041aa880d07965b8496982fd0246262c4c689970f8a1f0475c8971128a2164ae98833076e0ee43908643061e282c4fd89a1159b24541594a0b932e25141db830f132e25141db8307276606b45054a15956a07dc193862d0c622b3459a881106f62854533882502ee5dec2e085d50bb6177caf68b3916662cac8ef84cd08b2262ca4d89e712ce2b942a483a3095f12bc0a193c4942b2b3450a8a4e94430c6c9b44a1587a654bc59a837b156a06c4af68a1513e6265c98495d314422b845718b1b0b12615a570c3d32a5e477c57085fe94430f4ca9781b12bda2ad451084d10bfd285655a81b107a654bc59a837b2c16288450a8b1923be262c75c93092ba62b7458e83a311062c8c0d691992b9a141a50acab506f61344c2a8a14a653101c2689328942b0f4ca9781b12bda13442ff898b1d724c2450a5329a652054c216863f061e4e7250ac1ad142961560d88149003200841d181ad013a615403c937f141528860d881ad1441615679b8f2f11061432b05c6e307a654bc0d895ed0b12615c56083d32a5e0dec4088ab52c1661544f8925b23be17fcc2fc4d51661615698495d31a69582e2c483d307aa220c59186ad0bfe11444c580711d72215c2a387bf02a60c1c76d4b35959a07dc59a8a68a6ff0c6c9d94b3583ee28960d68a24959b2ad40fb8379249e4874474898b13e62b3454b937f2ba62cec8ef8b34aba7204438f8858a6ff493c90e898b159a2a5caf68ac123be17fc5998ae196462cc2566c3d32a5e2b3255cc3d3166a54bc59f449987a62ce4a978b2e83ef12640fb837902ea27345608a97837a284a0fbc1f7149d287e0a480190056009c01081472c16287c52892d314c1287e1aa837902ea229c4e6830b15c512660fb87cd0bde052401580210932051cc16960b0b022a5c1bb8a1f14ce2ce45998a7582ea514250fc3770bde0f5c28c88130bc216fc560816f149e514455c4499af7e2b320fbca7503622b041aa8ab503ee172c40691df131a25c441986d715c206c43e681ad014a2854c2a85890a1a12645118bf5143d12661e983d70bbe1262052c7cd01492b860d8985f14e9029643d80a494eb574c56641f7836229d4c3081f72ba62cca0fbcb2f2bda1f3496996e115c2262c0a1985503ee0e9c4b385890b7a596458c81a90e2e13449bf4a75b0c21f3443a887b10fa2ccc5988b2f2bda0d5496996e115c2265cc2a89450fee4ecc53a96d5861e5b52c30c7cd0b0261541e9952f03622b3454b985fa5a62b02c2ec35504fe160c0ba89dd2eee1d54291585b82fa0eaac2cc37f29b1582e2f585872c155d861269760b0af1f44c2ac5f10286582ac29c83f0e1961462da85af0ad94ca62bb93288e570d841a347298e52183c395584f86f2376ac26c5d10c0d612e1b1835f0e251bc637e86f0b09324ec48558478c7a109c03658458b0e21f43fd584384925932230c6bd25ad1026203840908c151f692d93bca61f51f49875841adc214f49c4530f8b024c3ac1fc57929b1536ea6d92a0a0633b5c1109030b07b08ac84248558e3e2152c1dc6af0f154b8644192e0af8b0334be258398f6e212ab57d6af02a5)) (q (ReplayFast.packedGroup 6 0x262c5d781f7163912ae2558ae9161628d4bde92a5019a5cbc56c44ab870238b4ad88a3a895313341e983d516222ae450a95dd16421d9c2c484a9055a114404b8a76863f187c31686270e9a2ad426685c508b204e41e983d50e3e2c1458885fd131a26444b189c5063e1b5c3868711090654bc1b382692b760a0c2c484a90896114407a8ae289531a14359876b055a29da18fcab50e3e2c442f984cd07a60f5418f8b3f11221b748de850501f216248918451055a1acc53b431f956a04e438f8b052c722a220cfc62d0c4e1d340108139063e2c140cf84ab09511856b1c8b3e89570e34316861f30965acc38644a982722c141b0870f1511067e31686270e9a0c7c30f8ab5099a0f4c1ea819f2e621c3459f8b210dba16241b1d1bb2bba1d9407c93b6863f2ad426685c50272297c38f819f0bfa262c25991dd019a2b94580972f1519067e2f98ab5099a0f4c1ea88872bba46bc8df80f90a0a3f0c2c484812e8a1142010c139156a18b43138a5d14aa298c010838f0e9a29a452f871f14ce221c1b14021805600640108027033e294409c8a5514ba2ad418f84a9256a29a2254ca63099a297c527431f833e18b43138a63156a297409c8a550e2e1d342f787cd2dfe2b8426683d307aa5cc4aee8a5b0eca1624342982d03ef0254228419f8c5a189c5318ab514ba13342e2813914aa067c52c84a903ee1c5c3a688650bde5bfcae08ae1144e4c14aee898b0ece259c52382ad299a09a4b8a8a4483ef1334b628a6914be1c7c0fb97bd019a0c7a254c62d0c4e298c09c8a55156a4bcc3a68a6914be1c7c53383639d52575a0cfca63156a04e452a831707160e3c5348a5f14ce0d8c44383c8801f284c5178139156a006401580270042282c58b89f51482003c52e8a5514b6116420385772ca2262c4c6898f12ce3ae44b1931b2bf203340cf8a51063f5cbc523419f963629a45058a5b0aee17144fb83cb033e2964717950f101e12ac0fb419f871a0c7a007cab5027228bc5098a0b162e27d452085e503762a7c58d819f001e2c1c5848b1115b2101c2bb813507121f1cb28898b243a25e42cc935a801f28bc5098a0b162e04e455a85e5079612a459689ff16422b9c2e284070aee04d41be85f91316263c90e892312ce235c4e3935b01a2033c2cc817112f21f0c0da8a430c2a0c2ca4c8153006622ac00788f9123a556415f82da895328bc5098a0b162e1d3c55a84a913f22c5456e85c51afd27e65058b172a4a262c8ee81b5146112ae1ed8483048a10aa254c3810e421c8c1e58579025a4a94ad8945f23aa17fc56f89fb15ba27c44c5898d131e11642e284072c5650a40d0896326361f040688171265201e4538419f9636282c3a7819f0af204b451484a913f217fc4c584ab285129c656a807708560f7435349f9965a2c84b288407131648744b389c709570334b6544a9825a12a45968b2114ee171403c830f23b112a6096857907961c8c39083812b6217fca2f91d5131626344c789f1285206844b1931b2c56033406880cf095612a42c981710f822a0c5398a7113f22b54994807726ea0f742154a83861e054c03c972f150528a609685790292006430f8021160e2c2420385c52ca2262c4c7921d12ce4c6c4e380cd2d965cbc53780a103d601e498191d905bb08e41198ed2833f282c00c861f033e2c1c5848a350aee570409d831d2ca256d44c78a6f26364a8470e82dd00e21a14981419f9636282c0da8a37148654941c0898b033e0334b978a289483282c5758b1b164606ec58c8b1516422c1c2e28a410bf92c66b988b19155a2c22591ca0b164527d65058b17156a1c5c4fa8b2394ba5cc452d49f5941627d458a8717162e04e458c8aad163f06ec5844aadaa4a2906b74898a93eb282c58b8ab503761c5c50589f507a654bca8d85c51482262c4b394011559290698293bd148127d638b8a0b0e9e2c7458f896713165944a2a857713e92c7e38b8a0b0e9e50044fa873b1c5a2c8258ecb07161650049f2945495d72bc457589a18aee50044b389a096371f3443d94c096332bc49978b2c95c709a431380212e5e0a9c120821295c3297436e8a6695ab4e7431f863b090529d62c48450863f0aac446862700420d84a2e9457063e084a52fc5c51c4128be5178a128c2f1c5c38f8617160928be5178139153d28be0d68a2f14bd2996345930294bf2ad41e983d70c5a189caf589e70bbe1d3424d807501ee13245348a6314b6101ca92898b12ce3ae4a7b8a4706ea591a527c7c714b2298c0fb837f0e3e5a1ca2a4a3f8bae570a517c81f0bde0f5c28c817d28592896125967e943f0ddc53a4a1589aa51544c7931b131a258c2e18577080e11641ed97e32e6125f640685e508b225f2504c4fd2f4d28062b8938c93eb2cc45058b1893cf0f4c1eb85df2b9126864c59650893317342e484988dc30e541e446178f9a21fca5e41398272284a2a1c4d517bd14c604c86b32bc104e609c81bb154d07de1e980190056009c0108a5f2a5e299209cc13903ee14c40de8a008a6304e40e08a12827304e456043e18ae6153a0f4c5cb0a4504e609c81e9149d0bfe1bd95d283d32ad409c82ff03d20f4c1f08ad50f9a577c095896f11ca48744b4898b23be14c430b85fd2a5e4c44c2f453187a6163c2e2951b16662e7459293f12bce1c5caff8b1887c30de455a813905fe) (q (ReplayFast.packedGroup 6 0x337a8f7d46524b9270e4088175070e270c9e751eb8d3223ba8ecc2e7068d47460be834c8f2b206c3ca88728e2b0d1c38a834ca39f2064895c5dd2ec943365bf84db16f14236025967b0c3a4a82436c7cd10d9420e3be985290cf16e443384c6a0b3175c2c0925ca07340e41188237209540e6875822d20b12a163218a84a05f171c5fa84db281114d61ff8534a05b136c9b647338e663e42814c81310ea213280ac3b9127a250c7caceb924b661027c9c17506f226ec1db4f918b121f3443d93389e1f2a2c9a592aa9dfb1d44ac54eed8c8a00f41f343c180f60f04ab64a87950e22ba772c641046a474a70dc2291c3539563d787a09c671c2c5604e218bba127a70dc0312975110632984412fb615b25ffc5d725892fc62c0856c85df0bbc2b64bdf801e537c3a6432f9e3a3bd41978f0e979b206c40e922329cd2ce68b58b39225d2cfe0e881d305492cf6bab8c0696730cbc8654b3589b65f34a614b1dae322c72599c6dd1bd919462c086510f721fea598c07926812cbe0ba9702920b241441646518ca6194492e49a3802a027a1e3c3c72da63202347c63b0d72268c3474b2b8f9a161c4d5865110052ca631b820d2cbd2c9691287eb2cb12c8e3dc92aa964343348954b1f853e426a58ed2710cbe5da258dc04b1111228618e88a0859f14741674b19abc6003a58bd5d927112c1e408837b076e26e4a09894296034a241594afb8eaa1ae424086e495e32bc4117822d1c652bc670d823b1ca92bae11195508c2301640e4927305761844aad4ae784465af4aa84ae58aba157c14982970605210e42188b695c7192c0f04ae18cd6234256fc6bf2aca1d64332890b12761c9256ed2832ac92b6602382492efd254e4a988c101952376b8f822111b92b5e079966295ab092c4444ac9ae320652560c0492ad52ae6320821d0cce1a4255ac75b05652a7e327877b0d6914663388518951f0594971494b884e252a546c5b70b4a065228cc51b0a32193ca1c4a898bbe127a543c60d01852a0e2eb849e94ef557c539c8ff11920352538d2472e324972537c5172c9115ce2b992ce94db04447344a67a852262a531c58b0132269a434c56710d212fa52dca5b1f6e468c23e91ac94bf16cc25f4a5b94b646f423d8fc094b711e42408fbc914b0eec452885894a33e4c7ca84791f21293e20e941a948f17442e9953286871afc056956d24aa09921a0c3430681291644887e7109d29061fd94152fe928eea0e93f0946b109c1f4433b86760782519c3812c4d28c60209292945f15acbd5403f807e53e24a5c037129528a61bc93069417220c98740838b92020a27fc88b09fd28062be97b293cf57349f6467f93ce19fa013c5c51401009601380248933171424c49ff8f9a61124fec07123a101b6324806c93f7011c80a487790ee4d8a4fcc04730851b5605e86d493ef175c8f749f5ab96003a353c7210d4d2766a2d89d8938f17649e949a5872e58ca22ec57508b926062bc94aa85bf04d416f49658a325792473c187242521762e48964804b0094a1a48458aee5cda407c57925e91c761b8931c8e371f3c33b954a8d27186431287cf0d42189ec1587bc8c2f05d42e383552e71185610683028bf320849d345418496593229dc5df0bb64a62298c64723a514562eb88e68a27192493f4227844e144c8f58239046e3bb2289c2271dca41e411d908c844f089c289822104463c5a289c2271dfa08a48754227843e089c1128f06846708cc289975f043e089c82542338a2a60a4115823321051456817902d047240e2289c217043a60da255cf1b04364172254c4cd17e10f2e3239542872b23ec0fa4363a3a61824aad431f918622da0fbc41d0835067e3a597ec83330ea43a580ef179a5fb442e94488273473c8d785212051003e50981bd1582284c0d6800e804313342e2853d0a9217e49f29360801f284c5178ab5001e00840cc8b2902722cb458f871f09aa0f4c5d78e2d13162c949de952f165504e609c8af12c1a2a1a0ccca2f1426003c0108139156a067c56481f7099a17142fe8997128a1f342f781991602513c9f892dd15d21c5c1ba83a515d62b5c2c492ff305a14c453641998c5a187c413870d0dba27f426685c508b20f4c1e585fd108a262c4c6896312e2120c01e819915d20c7c38b871b0e3a0d8c2cf8173105a03043d188bf2bd2260457d4363899a11642e285fd131a258c2418971131648744fe85ef0796478456b95c12d5a28cc403812d095e20b40cd85130a2a192406896f08333259c3e685e5072a21fc30b886d233a533440381990a8107de5178a13001e2b240cf87cd156a133401083d307aa0e3cb7f940f0e2e07dc36e83630b1a5cc4aee831f160e1d9404a93b686c71b7426685c507a60f542fe97312bba262c4c787670eca259c46b868527c6152c29d831f146a2c1c2c4845100e2025c0a9823914dd0c7e36e84cd2bba1d9422c85c50bfa26344b184830c7e211401e898b12ce4f8c20694cd019e1d9cb9882ad0d26269430680c083ef5834688419f959218b4313874d156a008409c819f063e07dc26685c507a60f542fe9731131612a45d78b0516422a3c2c483630dba1852254c4cd0b8a17f44c58967299a03345748b1123ba2b64b978d0283ef187c31684cd0b8a11641e983d50dae1c3438888272a5e12a44f784ab2bba16343b286850bfa) (ReplayFast.packedGroup 6 0x1c4c87d8fa91d2e3a6c0c4819124ce4994b3e864f0cb616fc8c1828320c602f4237951125d70394479957d1fed49267d48713204200e456e82830d961c3432b8659231a45d42908d8095bb547c32d90cb2a6602b456e918a9bf34924ab245379d36176c7d4853703121604ab54537a04214dc01c870d0d6e1b2c8658cbd815a5f9c0604965a31256b468e8965197a385436e8e04997b202465e4b339666377a4b2d1892b5a347474d81c50bb643ec2458289051a09ac1368df9024e0624090896529ca3fdc975830715aa460c3af8ded18c2374c4538cc4a5d7451497594ab22d6375c65752eb851e0a5c84d918b0cd6087c3aa92ea9bf3122c87d85db032a58c432f81790bb6570c3d883d3009e49c431b93e9240208546fc918300a6426c691c75f0c76553a68ecd230dba347265ecfa923120a24146825d27ce45d42408ddf197a371c1c0946d02ea5d02ad6cc63198e384c6f78e171baa375c9279323102223a43aa95ac9153530c13f89dc8fb7101c454471b844240f21e1c71b078518563ed8614a5f75b446a75229871248a21b3c3672f6a3a5c97d91e4abbb2dd403c8bc8869b11541a6459589a615ec3e3871f080e1652aecc4bb0545575e44683c8ab9f5d8479555cd855a31daae5c7032eb1572633581f92e661c92aded41b051912ce38f84b2a73f12048c4414186fe05029b9c20321dd0d36a43834c895b134c203939f26e612b230bc3790c2d52ce2e694b2a8830e24a20478190f61e02289c0410a251f5e94987d6a6d3073c9b44efd8c763bf251ac63f14691c163ab8704945f157c51752cd87aa4b321a8c81f06a13b9601a8ee49ddb12047764e558f963952595c87d165513fe27c84feaa231904a88402580360092353c0d10d4d12c62f784b088130f4420446738c3219ca43cc8792d051cbe3e7872ea8fb21ecc094781a5261e02976c87b25d9498e4119262a8db0e1cc074c4b83be114a608cc4b06f230429b6d6132c221d7c8c141d78752211a003c1d7000d0d261a4936c8bcb204442c8349249d151690e85e50a8a25ba9bcd47d1285325622c8c94a59b187c318946ca56f4a544394bcd87aa0f5c9e24847979a4b3237cc379033917663db85330bb2220c95b88190df2211a29ad3790a6956ee0a282050601291e43e87cd0b0e54a452355b9a6fa3512a3fc5770bf5338627e96e2992b132c9cf49df99c251fa4e0c3ab192a45aa454c765115227042cd89deab6b0c3cb1055b3a446503aa2ec87b28b94c961bf9324ab532514b6a55a593622ec2ac5d28d2445533e39c95b893ef145c4fb85d7272f11549cb53e5899a4f94a67556d8fa2160418d95a4aad7145cb859266a7cb4f942fe55538442426aaa8c4d51ad5549e260800e99c30c2c1878ce08ecf1b743b35407801e53922f2c5e5280d546e10690eea90b162ca42532387024c8a97bc4d725ed4fb6381870ea3c7159c35793ed23c544a68948d32a8db1cc41eb946d001d53e634a94d3010153de33d920aa9cf2e449be8b5aa9bf5f9464353a786164e9aa40c0b50d8652029dad4bb27695356302849ca76b127424f83ef276952363e8976ea70313849c0418383060e74a4654cdab66477aa60c1d1039e0942a5ec20704a552ee3849552a95745ac1d991448ba3174499fc4e1267d4f1e3ec83a72b790e8640993c686a30e840c18350a93730bc61589a1185951fea3f8c3a930f261cb70547f86123062a3dd5290ba61ed442352238e96003c911513ba52a4fba894c30919b10b66894908705b244eaa32c53f2e39518e1be8135033951762f7925122c257041d2982f2801516e101929494cb134c532476789b61d9aa24c7a32c2950e63c286050f054c9e4a0854d264d25764ee852290a321444ae54358f9a21fea94923c8dc321fc370542d8b4e16e4425542783de1f2c3de54158eae43d2a09c37b06aa272aa04c175070e2732a00c31d0fa25daa82ec5a90b72126a1b7c887062e0e441b783c88df7417411946ef8dde1bea8e7c367239d4fb627a80992ff91bfe27e86fea7a728249389710a78b131c00753b7a8fa278a259c4d509654b9637b826d05111bfe37f888325921e2c972846523d54ece3e68872a74f0dfc2bc83b713621644b9642e3a72a0b8c06681f105454e3688784271e19272e40485c70af2048cb7082fd131626343e087c51d7225c442c85230c861ae44e553259c5e0c2c99252b9851a0a0cb85966c913f1b541a04595a572165444f536d870e574a532c57b00f22992538d4ff14e2593491b536983a60a0c53d53638e6a5d1a9b0c233044e011c951533989ae5492994cf2b20c608d48c1531d88fa294298cc57926314c3e00785ed28c54c1e2d5834e8df31be437f952f255a013499d941aa5ff015c33394d48aaf15542ab8682a5c720641a752cf8b4e16ac05f52cb884e386a962c2430cee5c32877c7310549417682e92c52b264b2c877821721214b2e10c983ca0bb41748288237043e3b84ac9903ca58f4b1482e9051046e3b82962d2c51e3608ac78652c58462509a95ac8c912254a4e1ea83d7097e003a690c3d507ae003c27892ca9a371554c0d4d178e621e222b9c5c90ae5310e6218c408f67176440a87b31095345668a8d211a36135c68b5289825a4d02398c73d001e1cc2941c22d223d0b161628304a4ff4ab43ff525589b20f6c2435213a54a)))) (q (q (ReplayFast.packedGroup 6 0x21fe0cc81af03565e5c6aa847398662f046c688112b4906660bb8198817b2fe4285917d12aa2f9a00fc0bd08e6007a347c95f28d903c61859620803f03c42ea81b9037a251c00f887f0d1e2594c1a80a31e5630248b589c113ea2eec03c8b7293eb229c4efc30f16dd27065a48b571686122c99149658baa251c0de81b9306a3292347c5d5128e06f40dc983501463cac3478b4090ff007cb5c80f08d1f2d8c03c8b58803f007c1c2c9c116660e1200fc0f10baa251c0de81b90c061cec00785872f5a4fc41ba89650d1e007cbe1980327ea50e43d183070dae0edc49e893f243a25c44178c3d12de2f12347c9650e765eb41ba93f12316214c3a78b4b10fe0854357918313fe199434787a31772569c4708971105e35624b2c73b2f5a0dd42c3860316c22d7c007873b140a2d949f897c330064fd43d18307076e24fc4b896bf16d521fe05195dd1e5503c65cf81b5191a259443f8dd722d643ec2458cd90fa21abc18d8881283e07fc078943b0ab2096432f95ab01f21e6468b448b8fa2122c8a28edb046e087c1158dd292cb2e7c0da8d552d5627d43e68c8d2622481c39d9461100e0dd44ef83b712ca24fc57e8dc71baa25c4be185cd10661b5ca6349df8e7627d418389df0d5e507c07894c70f12195c07c8d2f252925960ba88b9114e04d461d487f93822ccc657448b85da0e4484d4473891611cc0dd83f9037e259243cce0f07b637fa245cbed01790e4611182170442460cae7906283fb2f7403c8b7c817b02f443f8391091606f45038b6910f22e845a28b93025a33248b589c10fa2161c45386f9060e0c3c5078a1303fa200c3ff8b6f2832462435086f511dd21e60de8a0f142621e25b4c1bd17292cce1d58d9522d5281e0de8b5a8df305d437c4711a0c639ec7d44385996a0eac64b838522d5122e0e2848b191a375c6198d551a8a04b40ba95a7033a2384474892d13e63634408833510b2362417f875b22fa03dc07c8ff71e560154bce448b8bc2204c9f8902910961b143d787b50e220f762459222872306fc1ee8391140d2c5e9be8d3487230e448b5964f1919281e0dd8c8d12cb36346a2937d176121fe0dc887e821b04342df487f90fe06dc05e8e971d3617842c689651bae45ac1d5813b22c257043e8940124a20c742b687af0f6a528c4779321109a49940bd921b06320c0435a820b087204749014965836a2d9a43fc1b9017a17842c693f10f9a204c426884b2a521ebc55e922287bb513c05ec3dd017a06e40da896523121634a1a43dd817a06e40da8cc517f102f605e83dd08e706fc0dd8b66817b0f7423980bc8a6f1c4c29b918888e706fc0dd8bfb03762fe40dd8bc103763a545f385cd0dba530c8c489dd26de1f3491e95290cb25e3c8ba847322f90f7643f83dd037a323243fc87f07ba02f40de8a07162e311c6318c6106f22fd48b589dd243a0e948af4b179b122c5c6ea8379114e45ac18583a51b652c5e36e918914061f3491e86570cb254a48ba95e90b12370c6e64a079b8e316c1bc88a722d60c2c1d28daa94072fd4a3b924e90ff0f7443f81bd195d21fe1ee80bd037a3a546ef8ded1bde36ec59985cd298646244ee87cd26de48f432c8fa908ee45d21eec0bd038a21fc5018c8f038a321c1ee8c909407280c50383791a8d281e6a3916b186a229c1858a069407280c1ee8ba2940f0e9469a4a0394060de45de4a03a2d62ef45a788a706160e945d5487f838a353c43f8bd092bb4864284917c90ff2f4c1eec6dd23121f342c3887e817b02f40de8d1d017a0f744ae8cc9187d25fe1bd8b5e92bb0f7438ccb6117aa19b61c38bb887bb19b48b583ab07ba2da438c8e0718ca38646ed95a72cb61734b834719a312175474b8e9b1ae21c646248dd90a46161c3e889dd2a524874b4092668e3309fc4ee85231b1d0f768b583ab05a619b487d895d16c20ab46298b6516d62db45038a0316c62d045ac8523101213642bd81ff13ba278c84d8eb912b6215c42c85490f821f143ac871915c210ac47c83dd12fd25764ae8b1717d6300c5e38b5717ea51dcad34b17a312175474b8e9b17322e8c404852313ba487475c8b1710ae05bc3df85872a52499a629c2ad0baa139ca188b83055a4b645bd94b316f125766588de31b82314c6fa895d2b4d32c65e58cb113ba2f4c291c5cd0a4532c613f8bb8994b028c7958c11abba2d2a336c66d19623292336d0fb22d60eac0fe8b6917a219b47038c651c32376c45395a7060e23842c387d10ffe25c43d196be8cdb2f0c36b8175102251b4496833504ba0a24a0c41fd87560b4c3aa918b05420a7414b8ff72136432c02c9567120e23ec0fa81fd055a19b45b08bd51772366c5a54c099822302461fcb5f06f62db2604d5dd1811304661f8ce51b8a0e0403c8c10987f57746298387187d33261c08e5a994b32946de984f1be532c66588b650dba2daa658ccb10dba36fc6c94cb19b6e378c1bc8dc8994b32c4664837b194936f61c083871b7936fe1c383811b7d36de1c083871b6d374e795906313f6426a68ec1bf01792576a3b94c2817b02f468e81bb0dae2574662cbc117fa2fec5b388a917cd257670a8e031ba6331470985cd04fe257268ecd1d017949260ba96a49a3b46240dd896597f62f9c36e8bf88a6f347468840bd838a259429b8fa9249258dc8ba803d0179539614a916a817b) (q (ReplayFast.packedGroup 6 0xa1414680f9231212045c4448b872245f47d491890902191487d803d050a007c2f9850f01ea032c7fb88bb116e23049159241136a559c57d90cb2316122c18491830ebe54dc149909a861319c4184448b83c2418a1c8cfa92312120432290fb007a0a1400f85f30ec20d9c065918b117648c47768421230619c41c89761051a1cf468a43919a3e0a34184c24d26610a1687d8fa91e5600c4142830922fa0e448ba924720c608b407b8ff71c4612d21c8c30922fa3cac87d8fa90916462429b874f0ef61dc48c18391231514de7d490fb1e560c24245918922fa0a14018801f0be6141425285372a3e432c05680c1116e49044619565231612ec7fb869b80aa035229bcfa91e5600c487d9063045a193497591d289973ea401890fb20c608b4326950b0195122e8be8031003e17cc3228481019622ec45b88c12462230c4da921f15f6460c8c587750a0a129425d8ff700aa02a406a4309850a3ea4795803121f6007c26480fb037606b40da8309091645d49239063045a12d447988bf1166032c06084d7000a5e0225ace7b20c5122e3a784c921f6108c23d8ddd196e3154a1b8da3096a122c8c1823b2e9e6062245cb1516261db435797c319de37ec245838122d512d687d878730760a7caa98cee861303946fb4285a1f63ea4795801f0be60a14184917d0a1e1dec3b8874f2306462c11d839122ea491c831839daad254421c8c23b2a82432c01884270c7e558c97f89a9213622ccbc382911fed0c2687d8fa9061245d49239063045a0bdc3a782b32b0e244217bc2f709b658ba184c423302d0a167d48f2b21f6007c8c483090e9e0a148be839122ea491c831822d2ad20f2a1c8c01f1e560c2401883d9090219145eb80cb2f2223048c189b50eea2bec8c542859f52462423e8b8717ae0a3421182848673108419c4367819648e4bcf433988f618fcaa243098be6143c8be847d05ef2fa426e8bd684c711f423d9189303a45d2130c951116d07f623e848122fa055621f9174805f0a647fb401f805e06f401781b90baa007c0be81fd02aa251c0518f2b04c243ec666822d20c65c9c0ca4261837217544a380a31e5605f4193826921f6432c14486fd04c208b4831967f032909863a7831124e64904a48826104c63fdc002860f0d7e07e458f918a82ab0bdc0df815521f50bde2ea82690e1e0bdc0be92a715920a0a17bc17d1d2e3a6c933865b05050bae33b933083fb007c01781fd283209a486590fb0baa251c10a83272eda1abc8c1879123121dc48c586650d7e098c48381ed05ee190431f9063050b491c8ba41fd805e007c0df81fd042a17540be83271d2e3a6c68182692c1a432c87d82eb23f20d9c8c482851312490448682b10eaa1d849b6918b22fa090c33895d924150bae13485d5064e0bac8c483670baa05f41cb92a72912524c0ca42eba1f6432c10a8339131107f687d81fd072e0c6ca5541fda1f607f4a5585d5283205f4193826923f20c241c841fda1f608542ea83271d2e3a6c0fe841d09ce227c86586b323060e74718871305d646221ced0cb21f608542ea817d064e3a5c74d82eb231249941b38819254e52243d794bf05990bae4c4875f120e07b434a41fd8baa25742c3976d283205f41938e971d3609a417583090722206495394890f5e16fc3ef82f903f90e468c4836782fa3a5c74d926703ca0a0a184d0cb0dae26241428907047e092c12488fb2136460c4cc8f2a85d709a40be8e971d360bac40c8b19254e5bbc93194890f5e1c1c6d092ad05f20d9a175ce971d361e448c492652fde499c32b81ee83fb12d42b6402f861206b40178309003e0e440d581af179e0e740fe8b8d07325c6c966818304d2208441190fb068e1a6ca5582eb0b120b9c3fd969121dd0e766fe839905a61d3c10a81ff21360e74265841d0d62460c33388d11202261455c869120c618fc90291748997141c265917c873b5c6c966818304d2590c41087370e621bc44fa4391805e0c2400f81af1aaa0e748b591ed1a660dfc6c64309803e00bc43c91ed21f63554184839722d65c6ca55831b0a6e0e0459d8cfb1a4a0e4413490cf05121bf4775909a8a6f0e5ca558c73072231f484d826923b10c266aa8309191a06d429b914513a730cc1858d328a6f47b429b8307076e24f46c691dd1a652546920899490f3007c01781bb061305f474d8a05038a0c241cb971b063a163492895c121161a944e9430996ce28140e291ed02fa0c2419193fb27fe478cb66968522ea21e44a88dab1b62369a4a8d43f12a235bc9fd832327fe478c3d18d810ae6358a43cc8791c090c265028b6723da2ec45fe8bcf16fa04d43e3830923d128168f6838d22d63234a2b8bb107122ff205ec6970ae500be00f817d064e3a6c05e8fa904d21c3ca4590cb0cb602b44ca8909117e03040178039006200f48108f2b22ea4d2c07f9637088614ec953956a8e571cac0be948f104253cca3345379b6a37c41c48d9e817b3a5c74d8e310a6d007e00f81b1003e06b405e4473aa6e426a05ec01f017a11cc1d1916b035e2f3c6c6837b1a8911ce05e801f140a11cc0d78d54940b06ac00f41fd96a6028c0fe8f2a93eb079414240bd803e029405e44cb97ce2fbc2658bdc90cf1ce4433886a93835e448c1487fa2ea4e7c7d440bd803e06c443f80bd035a007a43fc01f035a21fa4b2c4d917cd) (ReplayFast.packedGroup 6 0x1db433886c50cb6073c14f824304f61a568fd829d17bd1a46308801f099643ec79581f51f5200c4238917d019622ec47d88b724821824461827d05323fdc07d829300aa02a484d941904422e341e584d101a918267d48f2b21f6462cb8f909b0d76462c8be827d05223fdc07d9767094e2e2a1f3c60903f107d600f8471092645d47d48037019622ec45b88bf11f648c445892411226487c8c183e72136015c110971f231607d48658645a5ae183c0fc43e79f52124c8ba84710cee090c54f841d07ce182c96b951d219518462658f2b21f646247d48031003e11c406588c1136a22dc45d88fb116222fc489924108c2432c2388645231607d6461803105323fdc02a80a90526426c11081f50c2201ec15780d3026205c4185837d11711916bd0971f1dfa1914321909b230645d48c68243009e593229bd0fb29560f2468144cb9e5643ec00f847120c600d411685371f52132c8ba80cb092622ec45b88bf22fa48ac47d92411226550c304860b156a462c43c829905263fdcaad909a8a6f3cac87d9063045a00d400f8471231214c447988bf01963ea2254c0352afe3b92184c77506110fa687d955721950e7639c8be287235464a8142f58ee24f62142c0370c7e5624a69956284c70bd42b6406789522fa200fcfa904c61074142917500ce007c21f80492a4245f48c18391249a432c05690fb0ec61b041598911121a07b492082650c16183c3484391a0c60a148ba801f2a42460c7d48263087e45f487d822f0ec60e7200fcfa904c6019c14291750cb20fa4027924d219602b479590fb0d8214ec0e7803107a6107400f917d087a460c06088bb116214dc03f863d00a6463407f923a803f019c79583e9050a45d402790fb0d823ea4131841d0722007c4d491830ec61a52360c2152545007e7958fa921f60a148ba83e9009e00c40338263083a007c1c889130d8222ec458978100ae4a8c121909a8d83032c26d82b287d33ea4795803104c6107483190fb045a0fa4388439180620e421e5c03103fb0d64b58958880cf0a148ba82631f524624033843f2a4207f48be91830eba0f2c3c58be9012e49c21e5d183231245f43ae828d0f16347a033d189050a45d41e98263083a3ea479580310796073c027866127ce14ec87d86c11fee1cc48be843d230608ec3af863b25fe426c033923b2c3202e414492048e633cac7d48263050a45d48c483cb0d823fdc330804f0a764f9c0e7803107a6107423e80cb117622c49509205042a0a24bc080b900a6586491d46c1850a45d4330804f1f5200c4131841d06b222ec4589787042a4a821e5cf2b0062107483190fb045a0f2c1f4c8f3072322fc45980c10663001403f428584c60a1420e83911f5243ec3c89189113e11248c1863f0992007c2f988b5219602b41988ff701ea1cc48c587590cca6054ab243318c7e02b4aa284770b8a00f474a8e9906b222ec45b88fb2462490457583e904ca5594a48909b28aa1b048c5898b053a25ec198916a916b011c926489f9f5245f423d803d0e26032c305863f116e460c92095a110f34b5c8654791883a122a39ec0a9067100be8c5802f21950e461428fa9007a098c20e801f0be6418c3268391231243ec389917d0892460ca88822f11e623d445f898506b2558c7fb918b01ea1cc63b894d08e2700f4361c47b2866032a1c8c03d083a07f41c842859f52098c20e90fb1e5600f41429183047618fc29b88bb06b203047fb8005015a01fc86588b505322614ab1918a8a6f08ec0f688b12ac601fcac4918b096b015c58f8ff6850b3ea4131841d1e560a1425a84c90916462432d81cf007a007c74b8e951d323a6c342877b2a3e2b7486585e1015a030445d88b72462490496b95650c161b04361918b07ce0fa433885c50ae251544c5898d132225ec34b89c502de1d940ca81110a4e1e8c42585b92642608c2758a22896b10742459189007a0f648be844f08f6032c45d88b7246249041f3860b25ae432ca8f86b12a39122e01e84810723254c77642859f5243ec01e9063045a071cabb88f3000a55d2131cfa921f60a141319175248e4e6c024952120c6581c8c1803b2a2223cc45f8359096a3fdc8be80f52781098e14290fb1f520e4424582630a6d1b960548aeb00b229ca131c0470e9e098c8be877b0ee2460c8c586e5116e22fc92089130e263fdc02e87310e6f03d404f4731842a0aca389c65b0ede432c159827d042a07aa372c665008e00f41ac8ff700ba03d404f82150482426c06092610565098e01e8263096a22ec45b923124821b948c1863f08420f9a372c76d2b42462c35dd0cb015a559229bc48b0e9e0e447d4803d050a43ec831864d0a0e23cc47a88bf130a12d48be877b0ee2460c8c5822f2441141e831864d007a0782245c3911f520a1400f85f30916547c865850722fa03e42874507815a00f425a8339116e460c92083092aca462a245cfa9007a43ec00f85f320c6122c47988bf06b23fdc25a953122f912d613180ca8917071ca888215042e460c84d864f25810e467d4803d050a43ec00f91890c8a12041c8917d09161d3c25a850701ea13c40658ff7117623040549231136a55141f58afb0dca515435d898b12ce57fc6b54507a312191487d803d003e17cc28385371fee0d6446089b515f61cf48c54537808e0174a80824d013d12d61c8917d1f52))) (q (ReplayFast.packedGroup 6 0x260ea36897129862e62140d41713120eb44c1882706e617541a981bd132a2e444d48b9316b60d4ca36827f0b0625c449e82ad29860edc5b78b99060e07fc140933e93532e4c5cd82ff13e2236c5a293cf16b5265640489b1168926260de888b1741260e44282f1837a2e8a177c2f105dd257609686f892a7179c3e393bf2a1d25462e68d6c918300d411a84292b1a3b9231dc4db17950bce31d88c084c70bcc131406780ce2fe24a5c037146924560b4913a920315542b395288c131d2c00781d30c11042e08582c891a323bc93f48c1a2ee3c84213916c91734c843d091e4916b3dd47d08eb512963e7244fc047254121e62ef969a90d316043d887fa8fdb05dcc2d479187aa0f5ca934775802a0b223b8c5e12ba91db62ef93588e6f3d8c7ce85211f4d1cc625f8869082a5112142d277050905a632b97b082ab05a40aa907a8e5306540bb81c48e0b112499b41c3838643d4871823d1dfd06ce0d990431dfe08d487a46eb8486112402396348dcf6124382460b8dce182c37547258ad65d42388c81329ad1af602f920c8d77011cb26416982aa05a4821469580ae5e02348c5a9248519f62d493ca8b5716aca0146798bbe5bea323c655252d18c61858c2c81eb18c41eb922301e918ee31d916f08523c7a31dc42108463c8a313c1630251184628b8bf08c1f2054a3786cc8a1b19542864609852e211a29bc57d14e105a610d8efe82b705a40ad856c8a631fb42b6450d8e96003c0e982972895141e3d887fc8997189433c97f288e70b243d044618be260220d4c13d0351100e21395888197011c73740c793b60c02017c0a9005d000e063800301950fa63e88324870b15742da886a86c74d14aa342b590925c64af942858d06511213cc1ef27de1f3440d862683eb069c0e241eba4823cf20e1c1c31e4608dc8a041c3847608e478941b383663b5c11d905e836708bc1168f2282ab40c411682171dcd03d61ea93c4819310741ff409f884e0a12017c0310191007e87d809f22fa06cc8c1876302aa03d401781f5003e11c47d481c3219602b406388b7117e49044898995056608541118239213645140308e53053a0b9c59c41c38cb6011c13e829903d63fdc1208472836718440aad06321f605548c1801f08e2132a0aad06321f6007c0fa802f01ea06cc84d821708e205548658fa90076032c45d88b7245649048e9860b25ad06ce3b686710c9e1b140e8824704f60a7c34a415581ea43ec00f84711f5200ec06588bb245623ec14c8ff70526426c10b836281eb462c00f847102aa03d401788b503e9055686586bf1f524b5c0568609121103d687d801f08e2418c2989063013e45f487d918b0eb603d47fb81552f46426a0aac09f22fa43ec83180f51fee462c3ad81f52b2605541f482a904560bb48a24155a31643ec7fb809f22fa129c3ad801f08e20a3c8b58fa90152031c45b88bf1186260c48980d70e520e0415a40f5813e45f487d918b0eb6007c23880f52136085c7d4803b1602032a07ad18b003e11c414890cb1f5200ec1b340c9aabe5af4061409f805e055432d81f5008e073c00f8fa9092645d401e90fb08e209e48c587710d8a0c248c1863f0806432c05680c92a8a22ec45b841d11f6490413289950c1e0c9c04f909b04462bac4688ff705a603d425d93c1001e14340d981c3070a0a84423409f808e073c03082410cfa027c14e84e517bd100e0fa815504f2462c1849183005e196c023801f1f52124c8ba803d21f609f414c81eb1fee09041ac8ae7213509e601781550cb607d4023801f1f52124c8ba803d092a123c87d84711d2e3a6c1b390cb0d96568413e918303d61d6410a82490a6e0d0413c80a72a710d9e0568df901910556017801f1f52124c8ba8155117648ac283415582aa462c017801f1f52124c8ba803d08e20d640648ff7015a100a0aac02f003e418c7d4849322ea00f487d84710a0e23ac4799273117e0d640648ff7000a02b486582912136085caac402fa1f6007c23891890c8e460c3af863b005e45f47d483672316055423043678c763bf41b389b30006182645f80c688070a648654155a3120a7c7fb82930806432a017d1890c8e460c31d90fb0ebe00bc0fa801f08e23ea40aa860923161a44230d09b0446199c23090cb053254dc7fb469180c20904729925113f518268c4801f03ea00bc3238fa902aa43ec8c1875f08e21ae43328efd135a26cc4da92732482260c45f89150c12426c1118aeb1e7a2b8439282b11fee432c1bf94e48c13011c00f8471048218247fb80a9018d05560fa879102a9191e0178611aec207d2304c05d0e6d0c2622483088a63460c265cfa9007649b4a8844618d7a520cbcd44038d7a489cab3402fa31243ec831801f08e23ea4146802f2136100c8c1875f045e48b435c86bd23160a4c865402f807643ec323801f08e2085c29888eb11e623d492088bf136a1184017440383ea418c01d90fb0c8e007c2389593048e3334115914505da0b9c8b5912f03c223ac47988f5248222fc4da8403005f0d64bd0802e896b00c40548a872f0d07d630884cb1e5643ec00f847103ea45f47d48031019622ec45b88fb116249043048691230608ec2149781079612d2348c01f0996184487d8f2b03ea3ea40188471019622ec47d88b72482182434890cb25ae183c35d909b00ae1b0611081f88d77) (q (ReplayFast.packedGroup 6 0xc5e0df8317171a0c845c58b48976f1bd48f292ad176d2d265cf8b4916bf539c5d24b4996922d7c5d34bb989b62e625c6d44f035e06ec5d181bb037e0c5c5c58bb917222e4c5c68b9e96bf2d7c9528bc697730c845a24b8d965e2d6a3bac77529b52c5686891328e37013458a4217842e2e34bc9871a9753104420a8508842f2e3477082171de12e36786979320a11c56249828c830f061c01187148a4f15d42934b8b862e0d7a395d6c72732012c141435f871a0d7c134872a97133f044158fc4970f044426f4b6dac4a203a1c4c13507124acc95d4b698af204b499e94dc96c315e40968c4529b903d600780e501e92c4e26d902d2a324ef24d6cb131359185630a93f296af1b143a64b5384fe47746934b4b990231fc4b98c92934700744d14b4386be575a58fc38d163d2ccec28887281eb187c07a431f863e03521ccc3992e352cae3fa899a964b1d4488a4b238f9e4d4258fc35f07911c56137871493af145c5ff453987b2275a05ec0bd0a722cd24becb1f09b625f258fcc5d09aa316258ad2472b792c4e26d93b6862b204c43a93f110960c540f74b0184060a4c95b4855899e21524bfc5c917ed19b64bf866c95fb005cb0845378b9e14da570c03106b1027e11d809e95730514b9d48698f9621a2065c2410195141e3e58506945f15945174a41902a39524ecc0172e0913fe27f89d88a8b05d42a24a33874a2c92500c01722c9270e2e293e4930f08549b040efa7d22002075c0ef001e03aa411c823285d25f62668c5e8e8b0e043a2497392e64c224a8c6fb2b224b1a454c4fd0f0e1e2434c86ee911f27747ca89e28e8b24f4519921d1d72164c2c895da8e7f517c4a183b88e5b1e8c97344ed8f4647f44e1828089cf0ccc29f813324960a02270d089206608c477444b78b8e261a140c5c70501102626e868b081210aa17ac5810ff50a1e4478ab5001d0a06be794e0831716049af9058817b17344be4017837e005c1b884ed09c2204c2ea828109ce02f42c387cd2eda06f49f8947b0a12062c17a873f0e8a4c3c92c8a0f11dd02f698684ec802f1384140801709ce161c3968d4f017a13b4a1a8d591aae1b743e685871482354c97d91ac802f0a040de84e12eda02f427385090b0e13b4a1a85d5031e1f3428b86512b8a4aac9c184b707a6491c3d8801706e650749f797ad227616e420a8287098d1cb639684e105e2254445484ed0f9a0a042738587148206f4bb680bd0a1250d42ea81b914022ae436e8fc11d4e46b425b847718862fd4afe89dc957306e461a4ab58e965a82500c72d09c22ae2396c28109da06c40de835314261cb2454c4e10502161c0d884e7192213b43e68a41017a50d46438c8f0dba5f948d644e7837a2e542ea828109ce003c27681b1037a06e41a98b450e5b2d6c48c8ab4817b06f45ca84ed0c06003c14085d5128e063c2c381b10f9a06e427085eb017a145c32895c525564e0c50087b10022005c00a89030e5a200c57093a2817b0a0427681bd2eda17544a384e103622e645cb81b906a62e74301800f0f9a283c45497d92dfa27fcb5383070f4602f41db4ac99f1a2b2489149e5a232277e887847b1f190a1e14a828689db06fc276430d861a2ea2276c1bd09d926a64b0848289db13b41b8941891532d145ad8b9b172e2dbc09683db10a30c3c03c8850817b02f449f44ed89da06e45a248518af62144b8744ed935213841a981b109da3b3c4ef88a917a9277e5d18ba116b61a3e5018b9289db2e945ca82812eda13b42ea89470b0e063c0d8814909c217ac1a98b8506ca2e8c4bf85cd0d1e2e7428b92ab2b6e2c8c50093830f46004400a889915c227944a289de8d1f20242e685e70a222d6c5cd8b9302ea116434749df93be0eda57dc38116b52b8692388810d5e09540a3953d0fbe4a3a56ecf3b1d7a12047a548a997a622a45e84ac98902443a55cc1b9185926a62708b9887871f4409d831d291a0e5c1e1830289c306e40de81bf172a2d144d482812eda138400783531d9e28d455aca0f1726229c183830b1656223c5c84a3583622d6a4d4c28103625db427084f91d9e2e944d48ba0911f0e94423459590121652140c1bd0502223c5ca48a991522ee24a8c5cb12a10a060de828089e717ac279428190fa0a02511c57d242e29c404e49c3a8ca2772140cba5037a221414049b190220cd24cac26b2c010a060dc828093071f3c90548db9cc60aa2140c88b03623b3c2ea828106a62e8c4c18c2706f6301c2c1827f10de4df449e82b7076e0c1c61a961f132a236c5a3933323ee5d242708a2289e713ccb3a49839746202444581b11d9e0a040388353136225fc51a8307061e2d6c5d08b9317222dbc4e189a913061f4415b860508c64cccad58569293d288e2318a22950f02d49294a738e9253c2538c05f00c6483a51ad313076e4c9c4dc4a23a792126a454cb6111522f2a21cd4a30872106a140c1bd0501281e635957119c50a060df8281172919b63368b60940b32b41c38db886930d249e743e18a220f824fac3a31a6925fe1c0897e850306f414049b59a960d946894281850221f45d249b392c625c4b6b4281837a0a024d6c6dd0a450a0676781b105012096311862510490a060dc8280932b51b44b894c3169d262634296b70941236e2c1886f2c3e0adc5a88b47063607fc17f87d1060227c409588db12dd) (ReplayFast.packedGroup 6 0x12449ec86ad28210d865c28a790736176c2ef8d0b183e2cac8ef898d12e20aec1b48d1106c2340c1a98245286e344c53f8cff1a0e5b7c9798d0f28921ba21cdcbfd07364bcc60f82bb06c2340c1a98b2b286e33fa1cdc39b02fa207c9878c1f0dd32cac15d83691a22171ca6e8997128a0d4c1b08d03286e1f3443d8a7b19fe5b1468796d5199a1d04077c31b01dd0e6e1cd8bfd183e1e8c15d835306d2344459585c729ba26344b8882f10f6343c03a94248737091448c8d12871f0c6cba142bb8576203c60f43158bb61f2215dc2451a260aec18a817d064e2cac2bc839b2d8a2a0437496710da2300c03a88cb0b82176c2f085fb13222714473838f1a05239e68896c50e2e1f645958a7f1a0e5b7c6878767205a5874342831b28765b9407748cb862a05f41938a81103e0aec1cd8149261e232c00d801311ce582491d48cb862a05f4595807505765b141cd967125e615e4367851715ca342c18391df131e235ca2c92f4862b0c54a1547c9902621d4c1c43159a021f2459583151a225fdc60143159a0209144658d13060e2cac601812d12de48744c591df25fa0c52465cd010f92300c595812d253625bc088921d1316477c61148c793265b823e4cc0306f234023e1c11126311b0695791de85772e1467f94211a062cac2bc85e302620c2c46591df2682262c4c78997243a248c46b894529320aec9698a7906fa4784b9183bb02e6072453e840c839307240e682da881b015408980330a2204c41af88a3118e0b8647f8055124603543e1897905c2103436047c3923e23fc3e187c9057e1b0416d4a8183aa074c540881f069d29e60d68c7a8577508446581ad18f62cac2bc8d0323be263c46b949902260c2c09893410066262c90e9437143e4784b91835b02e6015415d8930919706b463d8d0b2842340c1858131165615e41be91d51302054c0198c3b1a225b844e6898b02e605c490e81192e46232c02a82bb94f229f415d4c3b96565084681830b06fa3086980898093c3140c4f04bfd848a344a594c74507020eda122cb8517fa31ec59582451a22171ca1e8c211a0109165948245184714cc6854c21984206d460f4c219652091468585331a222ca41228d0b0bb606ec6818381165605f453c8a7d2eb6272a604c8190f6e54bc42787ab28352ca61228d0b024a307c0dd8d0318060e041228d0b024a04442ed8b2b0af204b4952898123aa053c18392f100e233fc666858116525d0a601cbfd18f52ffe0a5842c81df17e4b1180ee848b0914407c1b51709091660f8245165650846818cff07eb15c42e185fb132e25144c788d713163ae4491837f0f8e0fd442d44858ae2170c2fd898f11ae26344b1880f16d2045402a92571136135c1ed88bb0909091659585c317fa0914a1e8c7a848b0914680448581821212122c24517fb06b45c24245965615c42e185fb1316508468185f3038a2ff41228c7b070238b403a94290e2e03346018c21175e129c5ff8c2298072cac2b885c30bf6262ca108d03285203347168717070256c46838d0910aa13346878bff872e140c35696cb0f0a43fc8ca8ccd24de08bc832424598f609145954bfd965617cca1081c517fa31ec122c075183e2caca108d031c5a0e042b885c30bf6263c46b931b131a258c4c58eb9243a04b4b15932b1a0a29f453c8d0708ba15243e287c10b3a05cc0b884d707b6009c215842d090618f403996a904892ff659585710b8617ec4c594211a0631ec5fdce2d28521c5cb924b31861e2cc2482c5710b8624125fcc74927012caea0c8d0c8cdf2cac10b405b901215d4288830b2882254c71592a9272a016c3378113022a05ccb4c955a97ef0d544ae4a8790120e042e5851102ea51b42c1835517825ddc4968a8713610ef626a937907792fd61858e2a97e30c3c1dd4bef864250f2499c5c706aa3e4a1fac57929b204c418593a72e024c241dd815306b624ccb8f41df87ea077c1e24beb880e13442bb812d2a1254925afcb5f17a12fa621b84430ad92f8e0e9948697ab5e2489291c70ec646fa5e9cb252222446c3a9911c964b2c943ae875722412c96592911297a346cc3ad876123852d7e3ac876323752d0e232849e965348148f74b1f8b8e2024447882c85c706ec1714965899e215438f89bf0ec9221e3d885f8879300540158109018d0e4e072940686df0f4c93c800e85ef0bdc5ee896517f10db63508258862f1a8469742e385c6221c1b6831707920e4c58f836f289e1b865af8b928cd34c84a7a438d8b2248a2171c1bf05c60e321c5d47316510b8e5cf82e317450dae3e2866927750b8e37085c705c62e94a1e8b9285c70b8c1b58317071605f403a8b4304d2208ca7982890e560a0c0f2870c871b06bc5ad42e3837e0b8c5c8435f822a044c44d42e386be362c0d7835f17a23234404836b2b720e3413494cb056e0b8a5e8c35f0dc236321afc1af16b60d7c0db86e1254a364a1afc1b70dc20d7c9528b2f1a9506de0db8b448dc30dac3704bcfa1223bc4118903c978f364c69b92a51921241636e89052a052f1631286a10f9e5f425e0c5e92492569a5c6c75d21e902de2e780170bd602dcab5828897171a84961434da84e200a0c3c187058f11540c2802d06960b1c1a646698cd2153a58fc317163d2c8e2c48b228dc30c5c3704b4984323b8218bc1bb035e0c5a190c5c52ef9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b32465c00f27d120de0078836830b003c0c242c1801e0b02463c00f27b51f260079320823b003c08e4791801e23ba380c00f12051ad600792768c6f003c94a4635801e48ea319c00f2401115600784548c5b003c9044629801e47922afc00f0c6d00b6007802c8a8f38d4bd2426984d20912255c41d0d69019600785650abe01940c2921100590606007856d08c206940c043dd8b1a2002086c2cf02190e9e5e784ab044a2d221ccc62b2b8e1ef2033c06712aa0e6426a8be6873325545f24371802e48fa1b2c093031e05fc07541518e020912049c2e3154618d41b28a9b06e22b440a88a4b02ea50f460085c315962adc04994751459024e049836515360dc4568837b0c6a0544525874502ea30045658399060e50f42e18ab71b361efc441935282a30d9454d837115a20dec31a81ab145a15e41ee88c7159618d42bc836515360dc4568837b1022024c1cc893d1282250c75c88d724b6151c0a891df022214cc55b439983a6073c1db8353295a09121b8c3651536024c31a83710732292a1b8c3651536024c31a81cf0c520e9c5658371126628b4183887b28d645844a88a6a874f4c340494399874e06ac5498a2d25a64ba4565436582d24da21a8c1d3039e0a2a049c63501261f2454d835106a65c6c3c8837515a20d9452581ab073228b4c1f8a9286cb024c54d835106a618d41b2862f03a6073c31080750c590d462f2809315361f2431a8351149609dc56889ad00ea2ac21a8c093153618d40e981d506a206ac5688a2d274e2a4c9a18a0e84ef05a43c8409386ca2b2c0498635035628b4969863281270d9431a8a4b06e21f2430b8933060e09dc51682ad141e29ac04994c08f930d94565437186f218d4bfb8aca86cb0d943e483710c6a2b442f28a4b145250f426d84d509ba170c5078ab115662aacb8b8ab68c6718cc54947c9835a283a319c1430fa20e8cb9043dd835628b40e881d5060e0c2c54981432ffd0d9630f8a9a831b178443a85330f9206341b24371a7e218cc310824506e20f7230fc3690c3d0e9e3ec81d103aa0e9c0a183048f23207c6d04635957a06f4507462d8e1a0a2a30fc8191b4117965d08277037a3622263d1cf04890f8e867824487ab250446b893d1d72487499593af25e90d962f788130bc2145c3e487b72a6a532493283710a5d09de13b8d9106ca0f5213bc27707ab323c0d68ba084ef0b8c6ab84c7186a2b1413b812d1a8e25bc1bc921d2fee262c6c791df25ba360c1d285330b020f521b2c2771a8e0d9400782771a8e20441c38175158a0f8c6ab81a1287a28a446985c50b8617d42648d711b06131c61a812d28be2eb44f88d652a5e14cc42c84d1009a048438b8ba12ca635ea1f1c2771a8e2c5c1f182771a8e286cb9e43e384ee351c1b2d5831b1d09de5d082770376355a13bc5e50c3e360c13b8365048909de30f8d8315862b1c19387911a6a2e846c782771b2201d41c08d7107c61e8c31a898127fa0c3c3168d648c6b0444b6043e3a3be262c90e8381265605c475c962b0f8250a4716898d0d2e2b1c561894f004e4ee408a8d6507c62fec3538d7a8c3f18d41be861f061630846c74635875a232c41386350489232e69a85db1b1e09dc1b4952f0a66364403a804d02220e046048981061e336a3c8c30b06fa15e409685e323be00ac4de83bb130251444c58173243a1d9e20697228c6b17940078ba11aae363c30f8d350b8e2b141b28d830bb65b1c08881270242137c5b08307061e01c41088cda86cb01d46b8861f1a6a0d949fe84df129e359418787a30c5b1eac66d436586ca187c69a8111289a5b0a30fc5c7064e178c5638ac3026a0df412284c7186a15e4a6e89cd061600ac4de898b02e6137c1dd921d02225c8cb63840d0bb6360a2f2cc35098f06d45d04499801e074c4ce43d7913a59ec3cf884e84633bbc847823120750f5600793f10f9a21d4409922f27b6290492c8391aa52488a1b7cd4902d30d9412240f5801e21240b485d30b0e5ee2015c579025a0df418591d502a500661c88766801f0b8c55386350032284c01583930f22132400783d507ae131c38b80f52b2e0dbc0d681b50326063c2f283d3ad8e09121b7ca1306de239c007801907ae18b4015863507aa187c24c870d163206b41e9959701ea0e4c26387910e2e13240da85e487a7284c473836f0c5a187c38681ad16320f4ca9782e3152e2c3c5868b0914b22ba458584db28aa262c75c863505c6284c007801907ae00ac1ea80f507262c44263838710225fe224cc2e3152e284c007801907ae00ac31a83d5035a06d4387959701ea0e4c26387910e2e132448f84990bca2c3452c8ae9287a2c422f2ca97123e12642f28a3d144e28dc5568a428bcb2a5c4658a6115fe2cec1c085e491974c144c5921d1d72232c52a979914d1232e465924f1609247e1718a1306de2a5c5848b2714722cb44658a5c8e1f1c3c12248e79a42284a465c5790702517cad889f110b21c5c9498bcd0992033453385fe907b1754be4480f901256ba374c4211e610e6e14c828886e75e5c0e242e385c609121b0d60d04890aee1b8824485130a24122428b851609164078361057609146898c1f28560eb41b992dd07360c2c1d28cfe873721d42f082bb06a62cac2f788130f9a4b749f883751e86342c28b87b70a6654bc2c0865124b2049c0c687fb107a) (ReplayFast.packedGroup 6 0x1c0b483c70cf25cacc1985e505760de46a485c70fa20dd41a98d4109aa4ef44c6899712e225140c0817f276216a440385b91036207441888332cbe0e2c3d186d70dba07fc69f8cd109425b5432983dd184d060615d8d4906a60c1c18d83bd055a33420bfc2bb02d2001c33c83791a92350438b8b932e561d041e398330bca13549de8991138a265c4a2898f2636262c4b387d106ea024c1a981b5184e15e4b6a8cd103fe4cccb1d965f0c3a1e6454087ab0d0a34f481684071a7e10ac2ef8538826706d45d140b5901a05d41bc85c70ae2477c50f97630502262c90e892b2bfa25bc1998335016a04cc15e891b2b1d048e96485b90dfd001e0cb80071799039e5d18b4525a62e42003c58102461f342ed85170be2024c00b81ad014a0ea40cf9387031e53bc94287b90f62284c0eb95b310e61f9c3f585b9103a18dc1c582cb02fe001cbca85690d06080c07388150301039e2ed85e502ee17c428a956b1631001e049818f02fe005ca7785db0a2e17c407381a506ca077c15c94ff0a2a485c6fb8257000e2dba091c197179a06ac5f38c3902d2309c1bd898906a62f440914be78b022624bc2898d12e22f9c1a9977117a31e8c5e84be7931215e40b483531a962f8e14087a3031e3c524c4c989035a063c2998ba297a706ac5a24bd18bb6063c2c09284979f049c28a4bcd8cf226260b481ad13122f1e1718b9497830b8c69d4bb785c634a24c4c35313122edc0d68bc1274e2e425e0c1ad176e26245e08b9106a60c2c7a1837717252f065db89891a62350c6c392d3270e36125dbc1ab174306b45a24989835a06ac5a281ad13122e742e18ba106a64dfc5b7830f055a2c1c2f2983317492e861a98e79170b0c3c9bf8b6e969315c42bc8c30931306b45c9478d99ba0c3c61b467996922d6c00b8c8d05760b8c5c28c0719063244bc28997128a0d4c5d085e52daa319c18d898f2636262c75c89670fa215e40b48c812ec60a0481786d70f46321c3c685df0cf207fc6428c8909ba0bfc2038c93074a58ec256926908ae26225d0cb85174260cc6494ba1802e32346038579057632441718c8306a605a464082812ec6190c406874f2f0a263c98d898d12e2262c75c8b850fa2171c5268a49282e504c58397d510b21e94183830f0a921f1435c84ff273a2a1497b8c84970b005c6468c7f05c6320c15d8169192232049698b5f980e2d260da8b5a967735646418c29281234ea596cba515f62e521b4c81906d24742595d6b10d292c9e0e78a370d752c665e98b5f0ebe2f42308ca3b0c2106a614b81a8962f1abc3c24b118d06157a34ec69d2d1902fe13580be961f005c4e98d54952f2f1c61b494d929a4ee216fc2df056e27a23e5c9ed124a2a5a2e8c57d0ba114be3e587cf0f9218a44274371910a0dc2122c52f048926564ca824494fb29f41224a7b94f6091238dc71b04890b1e1638244830f061c1224b0da996091205bc0b704891cae39582449617338412247158e2a091245cc8b904891c4638882449613572c1224a43948609120c1c18304892c169f682449603535c1224affa5ca0912574d3d304892b96b94824495a338cc12246f18de20912504ca0904892b2ebf88244958f4fdc1224ac5ac860912561d71104892af69fc8244956f5d741224aa7a9160912545d72f04891c7638e824494f35d2c122491f923e09124f4d489048923be4778244907755e412248159cae09123ddd4b704891ece8fc82448c5318a412246f78dee091237ac6f50489078e0f1824484fb09f4122426d84da0912138c271048909ae135824484e709cc12247038e060912146c28d04891c2638482448e0f1c1c12241e583ca091237ec6fd04890a0e141824484df09bc122470ba25609122bec70b048914be40a883b154d0dc64f485cf0afa005c29987b72a5e1ecc3dd83711092013440b8493283629e429746698cd209123ddc0172a1a1eec5454ab3a5720912558c0170f6e54bca868f0e955b20445e04aabac2e091202dc12d101215d418591dd28824c9402d88d315552a1e1aa88a7061e2a1a519c9031e2918562ed83a50b02570c78a865d14661ec430a4aab8442054a553c70714f12a8eb61824495375f1c1224a9786fe4dda549c3972cb92a0651d880094ff178442741eba4e607aa352c6a50abd03be368855e801f003c0774669801e19a253ec00f17c529ee00793b48717003c1c54a79801e2eda163c00f058d061e007818694d7003cb2040b7801e02da30ac00f0c2929a600793f294cf003c58048a9801e22a2279c00f09e522e600788b8922b003c48a460f801e183a142c00f05091cc6007873094c3003c98b48d1801e23423b6c00f0ed92976007945a94b3003ca8340c7801e031a230c00f08c106a600781a894ab003c89d4a4b801e4e5a0ebc00f03ad176600785d89487003ca5d49f7801e27da51ec00f23d51bbe00786ee8dff003c37f4a3b801e4ab2399c00f0e65211e00788469467003c5194a39801e28ea378c00f0de128de00794e2945b003c970472f801e1cba513c00f2895286e007947c9427003c912413d801e04f2507c00f3015276e0079804935b003c976499d801e5f0a4c9c00f2fb125e6007966e92ab003c9eb4951801e5bda1a2c00f0689084600782108ddb003c376491f801e59e2481c00f2c3123be007913091cf003c4ed46cd801e)) (q (ReplayFast.packedGroup 6 0x794145445f88aa11b42af442b8b524c1a204c6250c324dca1eeca09248a2b0a1dec70309390e2e7958f4f10563d2a1b7c5cf27250dae72089a30fad0d960f1828c858b4eac0ca421fa0fa138410f9054817302e40e9849911ce0b121a9c57d09390cd602b86132e3d0cceae3966886330c5c3c840ef8ce203ba189c05914ed0bee74e8e9f0ad90b2e165875b0ec2472a165d1bd0eaa46fa15ec31b2979028620e80a0857741b42138ede84f32e745e483db1795095e31b887282cb0854119899b02ca0c92115c22b1e0d077e2c6812883bb108431f871283af55fc8e94181a072060411a9040834b3aa43ac8ea4833f17b4b6e419da51a290a0cdc495257d064e35a8a5d10d5063e07b81c4831b1f641824181847640e20b4c6b5281d04fe04b83248247220c44040c78cba24d4a918be8813b18645e24007800e005c5cf8007002e0274059c1b51865027600b800705c6052404e8b0f1aaa02cc646835302d2031a04ec7d10292001c00b80b3191a0b8c6aa8353024605a46a2924f114e0de40ba88e111d20c1c187892d12e227cc66c82bb1b16203419a833304ba0adcadd81ff26660c04b3983a5027e363442c8717054e02742f288910e5a5f8204ec1ff002e001c1718d550576362c3e880930d5e50ec12c8801008e1e8c1c9809d2d7e2c246b74123800e005c0598c8d05c635541a9895d02d23512063c8a71a8902d60ee85b9299d02ce0038017035a2e7a003c169018e02d417180b3000e356c15d95831ab102f6049812281670b8c05a80c7000e0d4c3e680bd10f621d42f28d590302354c2b88b351a9e177c0598c290b1a001c6a985710a22171c1a996e105025d8c4c587a30dae48749b793e108ae34a424f84a1063a04ec26483d910024e2ca95940c8167001c1a98571166a353c28885c702ea04b4a6e82812ec6262c4c786430f4a1b5c36c921d26de4c6c0cd84570166127c25084c907b24e2c08a8113172a12841ec849f09922a845528769304e35446a6840701a21a1c2154181800e0d4c2c08181185215e45f141818b8e001c1a995f70f4653844f1925b0bee3534b7981b50c7617f205ec7cd000e0b8c55080c7016a05d40cb85e30126005c1a98181185207140c98579031e17940c68d29050e0e9455a86390ca24b744368d513002354c6ac88070b72537428880bd2ec60a044c6898f12be353c36b86d90f4a4c6c22f867d304e1a441ec86610ca6353407c84092d76334a0c6c17507062cbca288d59031a354a0c7d6ab262234a45978d588303001c700417f8af24d920b6c7cd01264fc443b89e70e661c5c6a88d4f1342353205ac679035a001c05a8b94818f001c5e040b5835e19e2003c2bb016a060406381691a92171c0bf80070cf20d4c0b685e5055a33445c981b5184e15e4bc2945f286e2734ad884b71316278c693859d0f46259c41983a50f561b5c36e8d3d1a7e12b42ef96fb1a8105b66a4809306a660cc39d887b1a4e26743c181350dae1bf40ce969c818f02d415d836f016a001c33c8353018e262cbc291df02d2309c6a58d432c5a2522063c0c70b3e001c33c835302da15e425b85c702fe517c4f188330c8604b44de83b7061e5e144c7931b0f4650dc2cc8eb9016a06042f1816915322a746a58d2719a2272cb74938906d61eac3d286b90eaa152469e8a85273a4bda0b6c0c70b3e3ae42e382bb016a06040bf80070cf20eb400b835302d22a6454e8c271a9616345948949111e5ba45a9984127120c1c3d188330d725004934898f0a7a15243e287c12bee1d5444886850d5a4c6c5428d4325ee34f2063c5c7016a05fc00386792ae626d205ac17f000e19e41a98175018e171cbfb9573016a05b461c8d8709da57da0b6c0070cf2031c0bf97f7101a24cc2e3817503020d4c0b682d3306617941569275062624acafe892929020cd20b6c353000e19e406380b502fe5fdc40685c702ea024c0b68c31167a16040c7416d818e001c33c8933060e20340bf809306a604cc2f29275243a4f840da8b9082671cec50d40c78576001c33c8175030205fc04983530266364c594943d102251b49be8a2904fe21bc183980129f617d44968d370992234c4c582b70b022f3c4d887d102da30dc3c6812d28be0c3c5d681ff13e2359c0638859108a029c929416d836a04ecb79831902da58d41804133800e19e415d8353033e34dca1b8132833f001c33c8175030205fc15d8353074a60cc2f282ad19ba07fc529831b05f630dc15b945f2b6224bc199418182fe0aec003867901260d4c0c081750c2e257437c83b92646518c61b812b1376364c69b9801024a18520cec30704f1060615d818102fe001c33c83530e7e04ce0998c36830305fc003867906a6171c80a873f07725f2c49f8943137615dc4b8925b0b3e20c49de81810f46309c61c8b4918563e4493d87cd17b625f2087c10f0059063e470921d125a25c493a833329c2179415b87a31359060600386792dc214fc8ef85c702fe0d4c30b83b9033a24fc2cf897110621e8cafb81691a8505fe003867906f20aec1a98169078e5cac6a498330bca05fc18e831b184e063c668417f800e19e40b4972b078e0dd40bf874b2762206cc1985e505760de46a487d106a6597c0ff8cd10302309c0c7d7851e7e5b520c0c81b0b6a1f442c688a1027656fc788967b266a4fac0da89a282ff) (q (ReplayFast.packedGroup 6 0x301c2bc82b51916170c8ef8b4b131626344c78eb912e24c6c3e8831b10b2215c38b85490f821f1417097e919220a04bb184ff0f4e1b5c35c8c85162e4e7427e8537190d0b8609980b2856b06b45248a4d000e024c28f9413141632420e0c12f102206b4a0b80b302ea50f45148c0126fa02f42648083014a0eb4003809314161abc61b94fb1a6e517c33f956d13e2359c3d8885909a21c5c6be878508c654b437740bd864202f4c0040b3825e06b4052800701260ad405981b5180e30e40ba8379102230048eb8c370b86282c61840b3856a02cc0528083038230e2162cc930106323215ac12f035a0b1415a81bd19b23234ada8d8a856b001c15a42c5800e2ba409781ad014a0ad42bc94fb0bf6262c90e924f1926319cbf4830f160d0ad60a887bb11060ad2097c1ad014a32046a5972b010635140da8c270af204b48ea82c51a7e58a44c59429019a04bc668830f079e054cb4f8d3c825f0b1469f80a51a96020c6a281ad19025cac0da8c2705c258a44c59429019a0eb40978d3d0a065a5a097c2151a9235146a595b10b8a475c0b981710b3a05bca2f89f12c561f143e08549254a349c8ea857915322a7400384851a86176cab681950f46044458f812f16c21b7c36d94a6890b135cb14898f2636263434b8579090a39a41ed8bfe879f0c3c98a42e1814a352c0418d45035a3204b9581b5184e56c4a2f89f110b21c5c9528d270fa204b40498a2d1106350c3008d3d166204cc66842c5858a02f46a442c58bbe02946a580831a8a06b464081b5184e001c2e38c012f0a05bc4c58195285204440668b6100e251e205ac05d0589029605a8007012602942a282f11b15029605a8093014a0c1c17083cf0d5e3364894830f28ba30ca1e7c0a501260c1c170887b0f9a02d4aa5983313a50b8643d87cd0baa161c9c9899310050296c1980b5014a06ac0dc8c8d1a66237c9978d44814b02940de81ad016a4cbc17040a5904e21ec3e680b5075a001c04980a50e762464a62899d0b52201c40d881d05c213e42c396a313fe1e8c301939327ea132419287830dae54a447b81930abe14fc3418255289a15a413e8111054e033425788e3079e235c1aa8c271a4e5f7469e44af878e12bcbc18c7f1912321464397dd25de3252257cb3d184d0f3e47088e512e225a441a858f0b9a12c46b542e198663234b108d44816b02942f980b4853704b490e85790bc60c2ca4c802b06fa5c8c8f083bb00aa00cc2cc817102e6228c45588c505c104ce0a886af11061e0a073c5e1102621d4463884a816b024c98684bf0c7660cc073932f078e02d46a097f7126630bc1838132816b024c43d87cd240e206c380881d0e7202d430a83cf2f5a138c39c95150dfa1bc420a886705360a12073d32f261a024c3e6887b240e206c38084af1726039c49983072a9512be1e3887b0f9a481c00385a9036a16e44038b0b289a044432181752fee0d546168e95095d190e6938c270af251c231dd30d097e21ec9868093000e1ceca62932f306626742d4881b19025fa463f92d3180e04cca3589db02ce319c58e93288a8b178437644bf992215146be80930c2a2e8a1e7d4cf0b7221ec39c8781079e12fa30ad4cf0b7221ec39c84f128a61e041e7c901079d15162a28d730e76024ca62887b103622a45d145458b8a13345d181b5186e53149979305100e35242a2898a8c03140c4e745f790ea1c422fac87d27dd173e1cb965682831f1c0a045978b8a5f4a2a7c12d07020eec968893d1282167c75c88d7301a215a29fc5cf144514e61118d228a6f15dc97b453581262a0207ac88501e914562c085348733186c1cc43c980460f220f3c1e705050af635082bc89db051454944b781be53a224ac2e310750d2e02196f881df074c07740e981d22652161c3972e3611541a588230586157a0eac1d50f32157a236c6330b7d0f8604989d487ab1c1c45c43cf8e6229621c4c3b12231048e2ba849506160e241e781cd00b5020e1ea8083111617544a381bd03620f840918b6b17c204b42bd883d306a2fcc5da840708da16642cb92288247222c2ea8947037a2e5c445808307aa0f842ea8947037a06c427c883d0b0e048c5588b9d16b614442bd812d17225b9c236c5e70f8e153ca1f43e18baa251c0de81b10372179c27c8b55169a2d0441e858702462ac45a88b47173a101c3e3813507c250fa1eac1bd03722d141ea81bd14690f5641e846d111606e42ea8947037a028c5b78381111617544a381bd002e0c3c25b932b02de13b41dd945907a913b644581bd0baa251c0418381096e493cbc1830f025a17ac276857b00f24c5471b8f1b11a62364b7491dd12b21c5c2538f452606180434282230f063bc40a88d19176913b65f08acb177512de187812d11c6235c98a8b9688db06f45cd4083837a06c45ad81bd03722d1423685d5111606f44a38b970b0e20f427c812d096e22043e88b9b01060c1cb1084ed173a0f6c4288b6e89db06e405180170bd6145c29b8d190506085c270c26916e5020e2ea93930b0e251c0de84f9002e1ffc84588030f461a1454f8083173a14dc14644b7973615ec2038495172111b62ea888b037a251c5cb8587107a06c40dc84f916ca2d3c5f283810af6101c2368bab092b4aa42cc895288db2d3c44080a316f20c3c03c96211e6e0e5c5de4409904207fc20490ef0de2) (ReplayFast.packedGroup 6 0x1ebc40b8a3d12f102ce1d1826929e61caa041c05b014a020c5d2405b814a033c09780b3000e2c140678133036a020c619812d070202cc049805b022203446c085d91b1602f4038813f17ea053c699821111a504fe038853d0af64e246b189ed012e235c66c830f029902f60678083012603446c0805b024e04840da8c33017a15ec6b18503068902f6067808300b603446c08127024216042ed8517022204cc0da8c33016605f40498bf51a66221c09f85030d5a0fcc05e90e4827f020c0678d630106033c0688d8100b604440da8c3302662fd4699825b11a604fa12dc083019e016c08881b5186604cc5fa8d330702084690e96e92f061c5c06682e0827f02cc09381210222033c09981b5186604b404992f5079e0c1c1088cd881a3033c0418d6f00b6044409981b5186602cc28f857529622fd4699813f01a225dc37192f5060e0c3c66c825b0fa2024c02582c081a317242928e6907b2034209fc5c9019e06d40418c330aea147c02d8111026604b455f8abb070201c4022814f126e04a446988d501fa487475c96e90d2e5e0c99585251cd2167c1ec864907ca358c42b85890d5a13a43e086a71af1016e0678083000e02ccb608d8b026606d46198abf15760f4ca2685db1b02016c5518d3281a327846b140cf836a02cc052825d0222034403a8281027e033c61c8d3906162db2067c13f0166034403a828104ba044406787a3129e06d41388b4928d234c2138c0d1070204fc12e80cf000e02cc03a80ff0f4604440da81ad014a024c2ec81210f721ec454b8b1f0dae0a34144971904e209bc53e86af297228ec4818a37083208241b68683060e1c5c39a8981293504fe059800701a2097408880cf0f46253c0da80a501260a6c61c8c310702176409087b90f6230dc58f86d7027e0a24146826f14fa5c64593831b0d390a6e05980d100ea0a0412e8111014a2db45b0830f00e20a6c5108cde853702cc0688075050253744c5825d02222db418780cf0f46253cb7494290e2e033414d96cb19ad0a6e059800701a201d414094dd13165ba438b8381131e235c12e80cf01fe04445b0807113c2024c2ec87b90f620b1409fc7a3163e1b5c144828d04de29f4b8c96951205034606787a304ba04440da80b3035a029400380931926301c2bc84af129e263464589710bb232442e38809105a1b5c38740cf8be606d405981ad014a0eb400380930536033c2ec95e901a2301c648978513163ae4a878c7f2ada49c455340d1819e57a404980b30bb217cc05283ad01a255b49388007154e02ca068c0b3000e01d414080cf2bd2024c2ec85db053609740da81ad014a0eb454b880901a230b46128d7f272a1c6c26484cd019a04fc1f9872f185d034614d8381035a06d404980b3019e17640528a97000e01d4af4825d02222604bea83070f7e4d5c38d40cf8536097408881b5016606b45a480cf01a201d41c082810bf651a44c58c251a5a34c475c898127fa58ac1838d2b0f7e4d5a068cb49180e31fc3608c8a819f06d45a4825d022206b400387d1019e301c64585c323be263434b852507b203441ee94de81a34d5c4f0830700e24c62067c0b30bf21f440da8b4905360974088807507020a042fd898b131a487475c96e928521a5c15a894f0a4a0f341ec864905fa28ac61693fd07ca30ac5fd933b26ae27846178c37151e03443918721019e1e9407e937485fb0f3406687170fa2024c4c08b61265658ac183803702e21f049ab82fd09e24d8c4cf84c30aaa11a4352926885fb0bf49fe8aa90d4e357a17ecaaf0d4e35aa15ac29b036a02cc1c0825d022230c44c0830f27be335a14dc25d022206d405981ad014a324c61c8075050235d45b6830706160c3c69c8cdf0d5e1eac9348d690b025cd212ec5e3036a02cc19380a5056a12c403a828105365f7c5a482fd0bf62b3c5698c391a72361c4c5899706160df4015945104ba25144c083bb02e6103217ec4b1035a06d415a80a501665b0454b8c0102e605c42ce8381053601d414083ad169217eca3482fd1316263c6128d2d15222a5469887bf0a9a1524a1488d7019a04fc69583cf090904fe2819357027e03ea14dc1ad036a0ad405280b32d822a5c258807505020c9c3d183d30bb62d242fd898b131e265c46b894505360e04a3496e9097e2c7c6968d310e2e1f9c36b80270f0a140c695429b853630e225fc4b1016601d414081b5056a0f4c2ed8b490bf6262ca3496e91a5a34c438b80270c0234aa14dcacf15a60a6c69c44b1856a06d405981ad014a324c6038c7f0af20dfca6c96c1192112be04991df2dc2322c2ec8c9088bf262cb7494290e2e033454542e1951602ca162c0b3036a02946c98c371ace5ba4a14812d079e0e5c38b80cd26e2337215ac00701660e5ca2683e28503024c19085d929f5097690e94292f0630e20e0c6d529d60a2a099c1ad014a0b1205ecc4b0ac2104422f40b3836a029405980bd025f06f46c640bd825e02cc0528c39035a324c927921d13160de400380932fee53746c98a0b017902ce0d69417010602cc09780a5075a001c04981c1186632340ba946d26fa24b44b88d330266282c6c5956d06aa1e8c4d8882f04ba1b5c1444133825e20440d694170106323492788e913e6216438b80b30e9e360454381331b1507060978811035a505c0598215014a1d3c0e08a4d1492)))) (q (q (ReplayFast.packedGroup 6 0x157a1c2c0052aed0da6325864d23510d1640c83e286830ab45ca42758482564208ec39706d209d43e8831d09da0474b604323a53a0d6218cca6b2c9600b217ec58725790b865bb84d716f90b7653587d6850f0e7cb3842858cda560438c42838fa2161c401427b8fda06520b4c39f02fa208c0b4420f8d6a21aa0d1c7fb07d207ba0c9c0071f1d03c62ea80f1002e0a3443e85870c0e03c40c981bd041e024c02d87cd002e197c0d1880304f617d452a85b90b7a206c40e87bd163a08fc1428ba9094214b493e427b841e21f432f80f1002e182414441a3841e197c43e80f10126005c0d186a114aa143414441a3841e197c43e809301e2064c00b8b1d051218942868a548327005c13d40f181e221f42c387cd2a52083c049805b274250d43d78a3881e306e40d180f110fa161c3e6952901264e8c42340f190fa161c02d8093041e0c6400b80f105060a1c8f981a30fde1b2c3e69529037a17bc30481930bea513412a86bd27550a1e46394348347005c0788283063221f42c381a30c0e1f34a9481bd0126016c2f78803106e0b74284857d091e0a5c1a089150cee1a840dc8287037a028c43e81bf05fa0e9c170430da0824b7c83c42e1812620dc0de8b7305c22e0217ec0a318222dd4c18830d16890b7604988370b0e1f3443e880312aa0bf2078c87d0b0e068c3e6820f0126005c078880305ba206c40e88cb2e32513216ec1a301e2016c2f280930b0e1f3443e8803122e083c2fa86c5265a284ca9488d10e2e21f42c3805b286a47cc3e688030d0a068c30384c90dae06fc0de8b9d17462e4c5cd8b95172e172c1aa87da8347016c2d48a470be903c61078307063221f42c381bf037a016c00b85ef0c0e068c18a87b1286a2c74249848f06360c8c51f81b1031216fc40f82dd17462e4c0788b9485bb309c61b8c071852237c61241a390fa161c303820f06321f34a9481bd0126016c00b85ef068a50d447b91f30dee123c312881b0b7e29545ef81a3050e0e1420d801125460c8c16e4391968a04b40988b5c85bb4cb40df81bd05b90e1699681bf037a1f342f797d705bb2e545d182dd17250d164fc87ef0e224fc43d7862927ce142433d8450863321f41c285870126146c3e6839085fb0a5c2fa427b8ba640a2107c9ab13fe2764049805b10fa1f342c380170bde0bf413d824b0d421aac18d8a2714aa0d14465932d0a364a34164820f003a106c14b93a106310d1636886c505150c66a1a828a84f706e400b887d00b627fc17e827b274626aa13dd7ad04f6191c14642fd80b627fc354869f012621f45138a55052e161c4ec91f3286a005c14442e187520e9416ecb4501e32d6c0788b90858b001c07340cf97a62d1416285c710a6033c3708b9116b6179403a8bb91afd0b162e38809104e0eb42f9885315f6223c3e8831d16b6016c2f2943d11222e4cbb580750f465d32160c5b70d7a18ca15ac07d061e5e02140c007151909c62da85a50cbe548c3f5884c847b001c11e851727ce16cc1408271053715f4710427184e208f428b866129d90a061388517047a198428d87bd0a2e08f49f3843f0502073c9388aff06310a0611e804f0a2e4f9c33085b50ab615444fc854108a6548c3f5849325b509c6138823d009e145c9f385b70a3a189c93e42718aba1544400823d087a145c9f381cf0a36169493886a314f509761478288847b16942db823d04b7001c0ca423d8ab61544025823d0a3a145c0258161025108f622886b32939084612082a6841f1fe42b682e9021506de1078682835f08f416e416d800e0a0a0adc1090059041e28e8107020105468668b7c81db105c07684c0827704ec26984dd1af104ee6b184d51abd02f62aa855900dd029666c8ccf18ce484c6094083859e15b202dc08305c6016c05281bd1aa9029604182e300b6001c04981ad036a320c6148579014a35642e396e1131a25c405e817d265e09a43878d5b0dae1bf49528809105a34a43d18397058617e4a8d40bd80b630a42bc8d592dc2262c90e8c831a762cec9f08d5b306634a2059c4cd268d0296171805b000e024c0b68a0b1106356c6a985c3287a47fc69d408381062d6c02d81af1729020e02d8b95111a016c5ca81bf173e001c1fc8bed17222e9495281b680b7029402d8083019e2e9405e8ba302760544059807516b502ce02d80bd1746020c06780a5174a02cc0a8c5c7172650f41aa8b5b160e06ac5c28b448277020c02d80bd1746171c0528ba5141a2844067874f173204ec5c9837b287a0d544478b5b0a462c1c0d586df0db60c1c3e88b4509fe5e14bea830f28262e5c4c785490f821f149ce931b0a6d04ee02d8b99017a2e8c04180cf0fa205448ef9629277a2e745a2963d099a04ecb228b9a82a3016c0528ba502a22d6c22f80ce82a3033c059c007016504fe6be83551a8102ce1d18093154609a420480b281a30dfc1dd893d12863ae492d94a51c5d033e02d8083014a02f406780d0826715e49579784819f160428b81330106029405e805b01262e945c88ba3019e543c2e385770af227c45cb8b4524b61ab4b7985fd173213242668b9b0bda1cbc207815b134d04ce05e808300b6029406780d10aee15e42ed83f30f7257dc5a6412f800e0a32068cb9d0ae2033e5d28b9130b22e8a05ec093000e02f2041c05b01062e7a05ec5e111060544424884d0f6a) (q (ReplayFast.packedGroup 6 0xcc59483c1170642643e6831d2615141614882888563001c144800701aa04bc7d18601213219ac15886071fea556c05488f90c1a1412303c0c300ba2b62300c007025e011c87b80d50e2e030c12096350dd6107421f917f0b7a45c431f9563130a2b32158c0071f46180447c860d05623fd405485048563001c097860124e6243487b9143008e035438b80c300ba0a548b483b3056216f4126959e8c03001c87b866b2286035416b955f22d20a547fa4505800e04bc0608003007a11c4a9d917082071dbc48488bf15c1035600390f7025e040c7928505228608e406a4505800e04bc0818f2507ba001c09785051fea43dc0818f250e2e030c32a917f0b7a54dc84c806115b1040e00385051fea43dc7d18289025e015411b823b044200c48a1917f2132195433b828f144a001c80f82150a0a3fd47d180a9025e073c38b82e304d209b42af810305ce1dd2081c00722d2030c508912d039a040c45588c501a6065c14287952519141600385051e4a43dc30382888a0b04bc00390f705120a4484c822301a911260b3914286d71d6c25f43358eae12fa175c41d288d06ee1b58b7a8187001c146800721ee06ec84c80c30442088c79280d5aec245fa061c007066a3fd402c90f70c024614aaf88f911fe183445988c9097e1d6c8bc80f9000e3c948bc83351fea016c7d180a900625e1c57e80d5083a12940618504837706ec25f80071f460cd47fa90f70c02461402d875b0b7a45e412182eb083a11241e58f248377001c300918521ee016c10a81bb0eb616f48bc918905d61fd42249143046e3c920ddc007042a43dc02d81bb05d645fc11d82391e4a450c0b389fa8377001c144828f22d2180487b83352d2606ec8c480f91e4a08ec11b862722fd06ee00382890c02461419a8ff500b645e425381bb1bce09a40d68dcb06f232fa300c0070c02426414982888c03001c3108fa301f23c9401890f704420cd47fa8289051a180402d862f2b121074323824b22864d9c00386148c5f22bc3068ae08c43001c30083350c4203ea313c7f522851806003917f0c023c9487b83351fea2bac939890d044603e48bc8763056518561d9829722d1180600390f7066a3fd457588ff116623e430682231f460a3401880a92f0e4b2c20e9171248e030e23880c2866b03dc19a43c18442015c1e04335800e03cc7928fa300620a248bc90f70c0245c421183348c03001c0798f251f4600c414490f70c02107419a4601800e0a24313800705120a3492384711f4603cc792917921ee18043ad80310442185219ac291053242648c282210669189e14c91848c435d841464615aa720acc00296eb1221184e0038215049608fc8bf909907fe1a52305c29f1fe90ffe003841d084e0ffc8b84607800e08843004603915e18340014601852242622fac29321311576049855e8a47157429142e185c22de22e7c75f097d160e3ae84be8a9f1d8c25f450d840202f2276c00714fd0096003802486c701141b1418183021432268c0570c89128e6fc8475815a13421f5c6e70edd0f76124889e875b1ad420d43458152075a1a0c7d1094506560ca91c7238a1d5488f42f1807a0fac91980c083af00ec0eb419598ea448c3a8875f224903d60258ad4816f189430e87c90e1502d6362958b0e990246879941521f1005e310862f0e1a0d42007c1bd03722d140de800f01e22e92007c341037a06c45ad81b901ea016c23882f116de005c1cb8b0d15461e7c134817d10461f442c385d5012607fc18d800f119613b42e782592876065405a8091016e59a2178c4bf0d1e03d4178434181ea0bc418784bf055a03c40d883ad101206f45968b5b0b0622942a78b930e2e1c7c03c8aa317362e5c2dc96b4850706e40de8b4481eb03c40d881b9068206f41cb8b4501260a0c0de80f106820dd402d83710fa212fc5b78ba5173a2d6c5c982ad01e90a0e4428017050503d62ba85c90a2204b49c884c9110a161c00b946d04fe586c5568697137e0c1c40180f50d0a1e8c23a876a85070c6c141946f07b90d060d885f506820d14a0b4341a722132444281b1037a0eb425f8a01220a0d041da8b6f228e0c6c1a286e08beb06f45d2428386360a0a1b1c58106c512167bc84851f821d7c7df45d9a35a1d7c8d540d981b23cbc8c784272329036606c8f2d0852464206cc4230dd1035e06b800501b1174e2e987611719174e8bb875f21e516f687b917f0eb246122d4c2012b2a09622d2cfe91fc214847e3459f8eba1d8c87b413b827612fa2ccc7b12fbd15462c094a0860b09ac48142738f621ee448182730abd020e04183048a9b294423d931d2295151631e86650d1915062bc92b08a6f0484bef45238ab6146c58844bd90c612f2286cf172a923b52284c7d12a5e1604a50927089e313c430544ff80ae184c0fd438d9afe164c1c644f1a472000a10dc21b1e310efe32983be89c7138c93844e9806600dc7b2407b806201ea271c6b32489134601880c0899b177c25044bf80b61792258c0071f5112be1729560890b3d74a9b8fbe88d3202436e896488bf1e1458c85e488371824435418d91ce0632204c7eb10da0a5c9f742cb8596448c892875322310fe611f971887e7239c18243e98fde397a122c849048a212a1f2cb010afa19f21eec5d30b0e005c5c580f50f5e19a21d3c0930f621ee430883a38832) (ReplayFast.packedGroup 6 0x3e8233cc0071d1119b600390968cd7001c82f4669800e212a32ec00722cd19460038f9a8c93001c7ce4647800e3fc2322c0072279190e00391628c7b001c8ba463b800e3c7a317c0072185189e00390f08c43001c8494615800e45b2309c0071d05182e003884e8c0f001c4244601800e21322ffc00722e517d60038e908b7b001c8bd459f800e43e228ac0071e4d143e00391808a0b001c7d244e1800e462a25ac0071dad129e00390528893001c73243ff800e3a1a1e0c0071c490ede0038e968743001c78e439d800e45da1cdc0071e450d9600390f486a3001c8a0434f800e3ca21a3c00720850c4e00390f28623001c84a42e1800e3e7a16bc0071d690ace0038f208563001c843428d800e3b9a145c007227d0a260038f7c850b001c77f4279800e3fca12fc007069d097600383468473001c8624223800e431a0fdc007217907d60038ef483bb001c7f741d9800e3c4a0dfc00722f906ee00391828353001c84d41a7800e3fda0c1c00721f5027e0038e8b1d26399c7138e47013e3a120b5c00723a105562c4869f06790546c0f8a06826f04dc01640e7882a29ca00fc007003d0356003809301cd032e0bd977880d710642b6806b0d05030e320821d04bd028e003975324f9026e7a591c5045242a204cc00702a9019e1d2818c8003001c033800111164622000c0070186026c03380f1037e02648b482852e3617941348b0d07c61e7c57e800700024614145859f22fe19543664099800e000404c9184813706c4033c2e300cd026614b828880cf001c87b80990356001c03382152312035404d917f0fce028c79282370c4d028e003918701861c14051952122f210748b886490e263e8a04dc007018606ea04cc00700ce462400091850186071404c877321ee07d48bf4099800e030c0338b950bca0ab487b4067800e03548c48001230a030c04d806722f21ddc285809916ea2df45ac8b7916fe165c4c596e90e962e0a04cc007018600048c2918901aa019c8bc80cb1fea1ddc04d81c50a1e10740a480991e4a0204457860d15c23e8a033c0c30136071406a84c902d60bdc0a880670d66298a0b5c0070186026c0e280d5231200048c2877322fe05ac170836523ce581c8b88b9d04f210840ee8b6317ae2f74ae88e2d073a2f620b5c007000246148c4877322fe1d3c06181c5029210740b581a703062df20d3c007083a0524061954d03070264a7c8f2482d707140a48739290a2e545be8b83019e220c5c0409b8356026a065c77729a1026e00380c302d605dc14680cb2132011c14490f706a23e8c0cb8001230a026c126917f03060a647fa418381520164c128aea8137598c04d81a882d7001c14680071e4a030c5a280d5231205ac80f87290296176c8a18b9d27ce45c429087eb230d05ae0038fa31e4a00c4000918502d622ec57080c11fea02b414c90c882d7035400388b1009604447928fa301862d148c48001230a0a240b5917f0ee6222412190990d2a107428782f722f105ae00388b111f63c940009185018605ac5ba8b7d16f217142bc85fb131e235ca4c81fb0be905ae00386851e4a00048c281e507fe184cbc3860b04b103560038001230a030c23880d5083a05ac2ef8fa3000622ec91588fb116207640c19061044607140d38f25096a1a547fa829f2131069e00380c3019642643339821000e030c56c914321ee556c16b8ff5034e45a2111c007039e10740a480811e4a058402380890c690766003816b018607640e290f703eb001c11d823908923c920ecc007018606ac87b81bb851a08ec1118f25019642620b5c007000246148c4917f0ee619c406a85df0fea1aa4049816b037622443e48a448377001c8a18001230a21948b483b321ed035600380d521ed060e01d937a82bb00ec0ec800281ab001c8c48001230a030c1a880d522fe1dcc2ef828d05125dd493887e70fea1aac1219245009e145407795f7024202dc0e2889110be4f1c94681830591035600380d51fea001c000839b230903560038471000246147d18289000622ec47d8aeb0be901ee00382888003001c000815d213100060038fa300f645e406a90f70eb60acc488890f11f61834aac8001000a03020aec0070a0a001c7d1807b22f20354097871701863fd405484a7062642640ae8f2521ee1d6c15992b50d3505760e78047048206ea03dc00705623c947d18031051243dc0ae914301aa0b8c061807b16ea0ecc8b4828f052a42647fa971f2d7a0d6203dc2e3018601ec5ca416b81862e5203dc00702ba450c17182b11e4a43dc26480d5025e1c5c1d98afd22d205ac2de824321325c7c02b88f911fe18344598fa3000e030c570807b1fea05240fa416b800e43dc0ae9143076645a42648afd23120b8c1588f2501aa04bc061816b0efe090c84c971f00ae23fc4598fa300f6052418589f5038905ae00390f702ba450c1d99169056209640b1c00704b9057600382b11e4a43dc06a812f0e2e0574125823f0b7a4264b8f9273062105762648afd000e035406182e316ea0c1c264871723122df40ae81c5168a05dc2bc85ff132e25141db837502c64d540b582a509c25d8c1bd8b8107422e0a0b5c00705ce0a444d290b916e5058e5ba8b7106fe0ddc3f18b8325162dca0aec00701aa030c1718b75060e0ac479290f71d1a3a3c0a4815d02c605ac0d5901f16b2))) (q (ReplayFast.packedGroup 6 0x2d6c5d28851001e2e64293921d10e35ba45d797830e2e5f145cd452797462f1c06780f10b962e940078b99050625b44ee85271132044455b875c863b5bd43d342878fce007a067cb9f028607140a48bc71746033c5d28bc71746050c0e2831d0fa20e94b44828717262d6c437c4e7097d1e960078b988d0f06e45cf461780b61e9a1d4c0cf17490dce5e38381097e185c5b7428b82862d6a0ccc80b0f4a24120a1cbc706e603c45cf837306c206ac5a28143061604c42bc8ba32f0a263c46b81530266044496985f306e605dc5088a19142e016c5e1819907522efc26a828b173a1b349d987170e322ef4bc58a150032270c05482ad2e110a2e3e697df29de284c3ae828b0fd621c21b9cbd3174a2e8c0a1837f0f8e5f540d88b9e82872e440a1817726aa03340d881ab06e62d145cf84bf174a12cc5cd4143978e06c40bb93550d0e06ac0a196f5168a2e8c3ae8b9f2f0a265c25f95a916dd21b63d3801e90d748d49c24287ad8a0a4c143440f881e0472433c26d00f5215eb76811c8ee3044438c45858b0a04723b4c4c909b20aca273c76909cd12ce26a84b313164e122c7c29902d9153632681d688df1c342378770895f16742c7938f23c109861308474816f153405b42e385c612ba13dc2e304f50dce171837282cb0b8c0b2418f85c6063a428c2e3165905461718150909f0b8c502484d85c655b2425c2e32af521261718e58907b0b8caae483b85c62a9241bc2e3154120d61718ce890630b8c52b41c585c60712417c2e31a9d208e1718d5090430b8c655481d85c6379240dc2e31b71203e1718c4c900f0b8c6ce480585c637a2401c2e31bdd1ffe1718dea8ff70b8c6f047ed85c6334a3f1c2e318d51f6e1718ce68fb30b8c67547d785c633b23e5c2e318a11f161718c4e8f830b8c60a47bf85c635623ddc2e31aa51ed61718c288f4f0b8c448479f85c632ba3cac2e3192d1e361718cac8f0b0b8c64e478385c632ca3c0c2e319050eae17183aa8eef0b8c6ad477585c6367a3b9c9030c691b0636091c08edf1624bed476d8a2e08f4922475dad9e2e8a3abc26b00f5061601681852c7d025604a811c8db3113c08e46b98b4e16e430043c38f2219a2159d40b023900361598f2f0652003217fc07b02da0b4e32d870c823b12fc08e83611a7a0b4c17f81b11ac50bfe169811d270e359c1e182d305fe1ae496981ab16990b4e1698c8485ff0b4c0d68c8485a7047436c82d30eae04741e182ff1b52139c1b08d968eaf04741b0876d0ede06d43ae87570786315c3b48c408edf035408e476d823a28743b682c517c11db61e18757023a1da41b08bba8ed30df4be0475d8eae047406a83610786359c9698d3c8eaf047436cc0f11ac51ae61698d2a85ff0b4c56d82c502390bde350855085a70b4c08ec11d1ad10b4e17b80f105fe0b4c1e18d6309ce0d8469e4617855a2fc2273c61706f205d41aa880d12660ab4bfb9275243a24ac273896e8a870de40bf42ffaf7e359a17bcc85035a2e5a161c4d505fe3b1c9c2411d80b61d7417b817d023a358c5cb81ad0db21ae4642865b00ea4a946958aab2cd60b0a17bcd3d0eba0bda0f4c75503d22e7217bcd63172e06b464283c306f604740a497f70ead04761e1805b0ed230ac0dc811d036a358c5dd817514523004264854305ee2f846af846305351da63b481ab036a2d8a3b4cba118151d760de8b968eaf0b8c1e185f3145250f40e285c5097e13546af8d6715ca35723a2c2ad0e651a969e78387101d0f0e1718d4c823b358c08e86a523be262c90e8eb903561d5c69582e3023a214c02d889107851a960be86a51ac1047630f811d0356016c3ae85e51ac651d465c8da50e8a0e3426d8d6c8ebb358c0d5875d0c3e04723aecd2b23be262c8ee8c848eaf543c4d78cba8ea7543c18581310f9518f60df84b108f618f23a2c0751ac5150e2a18bdc87130e248cc40d186160342371c0930dc51d0609a8579061639da39fc63b09020b5a168c17d05a106de20c81b68e770b9c40282128e7309ac0b641a385c6068a087c633021d1cde129829302d918b60be862c8e6b0b8c6aa470f84d21c3a2a3c51b0c4a151c4cd473387021d141dd4731882a2fe2192c2e306491cbe8808f01084e43f2396c0930036004ca5886348e5716ec12d40b7a292454c2408a50800f001c05b4091800e0242179c00705e51ca600388788e47001c43f45d3800e174a00bc007002d09c6003827084f7001c13d4721800e2c82122c00704890f9600383e4850f001c1434169800e05a238dc007116917de00385f68717001c1c542c3800e0b0a0e0c007038110ae003842a8e33001c93e4715800e4b6a388c007138114be003852e865f001c19743d7800e0f5a18ac00706290b1e00382c6830f001c0c3470f800e1caa385c0070e291c1600388228e03001ca1641c3800e070a0d9c0070365183e003860e8dff001c3b646fd800e1cda37cc007263d1bc60038ac685b3001c16c46ef800e52aa376c00725c51bae0038afe8dd3001c55941e7800e079a373c00716711b8e0038a0a8dbf001cb3346db800e271a36cc0070e1d1b36003944c8d83001cbaa46b9800e2a9a355c00714f11a9e003971a8d4b001cb66469d800e44d2347c0072be1125600384948d1b001c73f4635800e18d2316c0070c591a1e00389b68cff001c7ba467b800e) (q (ReplayFast.packedGroup 6 0x73c33093e7009e545c923857f09e902ee2bf81cf067a114c1ea8413021200b40bd8a6f017603ee07d800e838b5fac0e29601027913d63db852f1001022e9f3808b0a6504962d8825a811704949f340898116058404585e10092479c04480930c69022e04584f5025d022ec0e843700921c1ca8b8ac109ea54843db85ff0116021c0498739141d022e049808b123e17c41e282458e72239a045c57f250a024c28b87070dea0c941228097011620e42f88611020a00b490a816c8c274a140d694b48bff1c1c2bf86f50bfd13d6a90866127ce491c2bf84f50dea0f742ffc7b70a6917e63a4855e8be317c42f581c489eb01ec92393e700921984a8b81cf24e2022c182863488533be421084291ded108e86b90d508463bea227c44f023a17e42ff84f51e0917fe21084291e0517e6227811d22223c1c21191088beb34b4318882e8be746e421391a28bd347142e8cf4b084e46b22e5c26d02d9167e7b78f5115d63d9a2c5c4bf09b655422accc6306aa311a0efc10903be2004934879c83bf16040ef43eb8b160472163c6a7058d08ae7a4928320e906be8568fdf21d643b41f590e8830306040d7903904563b722a4c6750ce2131211ec55b047a57ba29fcf470846469206cc0d90db114f653a811c8a4f0d5466e452586ee0e0c3f1451597821cd43da817f0f0113c6096961a837306e4000419d833a1d7c29c84f11eed04ee84f8fad027607e20cecffb1f5e06748504503851e299a037c2010d6a01bc2b483a30d424f521d1c55f0c6e1ec4a02406f8bde0e9c037928d074514062138f34897b17bc2d787a70f6e2af21a1cecd2006109c8074195832a12fa18bc6350eae240a0ced55b02775af40014009839e1ca497c85df093616cc2d6849d0afa196c23287a70d6a13cc82e827d09ce012c10a929f023a11b409d80092f6e13d41a187f70fd20c5c0ce4343823a214c94784bd0a0246d486b90a506863ee2280cef93022109c35f8adf0eb2428c00295c889eb441c213911089e7160444b890289cf012c0e781091aee00b42c0889688db073c3f388cb2bd235dc3d0445197aa1792224c031000622ec458844920ee0d9c855444984421a520d4cb2b0005069e0df81a9034e060c0dd87632a6d0ffe63b8c0502661f8a1fac3272cf50f9e08e8501001d0f062ed85ab0db6096a1dcc45102390ea622483ff0a321d6c2fa43918f921774305437f8bc211b21b9c3c10c26109c33c4357837e1d6c27042fd89ea047217bc85f0f4d0bce409860a837306e42cf875f0a1d081e142820706c9088e11184270c5d0b7e097865703d10b563e6861681cb039400742bf8efa1e9a146c29502d90a2e9d987a6843b199c10e83568507156447397a8840f109c31341b98eaa1d441b241b18a2a17fc213850e83570a3431084270cd9065e22782f30239050e281811c81a317fc23d8504813b429c7de900b22ae468c83980a90c9a08640eb400f978e050c2f9809d001e065c5ce947501a1065e04e800f10322a8c5c88197013a003c30f82c51749065e0a191df13160fd48ee8b4503562d6a0a1cb9f01e22e94007809d10322a8c14181b1001e02745c88b5b06160b7a068ca9b0389003e00780d50139003e5c98ba5001e2f1c04e881101a2050c5a28b9f172215e471783f502620c2c4f68b9d11ae49ac299414381a22e94007809d28ea06ac5ce81b9032d034625f8ba5178e0dec068809d0286081c08e87ab0f6e2e748ef956f13163ae4ae98b9b2f2e2d6a103cba5178e050c26e8a2901a24dfc5ad4143801e2e7a068c14301a21b820dcd37d299a2d9a0cbcba5001e2d745d3956f176103460a18ba5001e2f1c0d58b4517222e7c25f8b6f0af20ab40684143974a003c5e38b9f097e2e4c5b782ad02862d6c0d58b4505865e5c5cd4143813a1cccab7830f173a51d45a2400f801e2e92091c57d025d003e51a805b0bca2f1c0918b9303722d1404e83491736003c2e88b98824728d40cb86e0813b02745c88123040e050c0a480f10389048e0a18b5b040e2f1c1858143013a05241c88ba506fe2e8ca8789ed124a5c044f5897110124c943e389b906aa1d4c0919395255201642c981710dc212fc13482ad051620b436b807a85171e4c15f8921123a0b5447e83e70f51081e5e38ba3168a081c1d486871689081e0a18b5b06c21a1c5e38ba3097e139c5c941e9825e59b40b641c986aa5d8a0c5c08b0239033e185837d0aea17a4a2891df0e82517c099802b02e6262c493921d03921d9a04ec09d019e0a0c5e3828b249e238c98d88e112e22e8c1aa80f1114e0c1c02d85e517ee0ab450182070fa22e945cc8b6f1b361a943d5853d0a9207a43ad818b023902760a18b5b019e03c45d28bc7019e0a0c5d182f7173a15d42e582070b0e024c5c985f9001e2e644388ab7127a25b408883730a4a0c6c04e83d905fa290ca6a42f7978e033c5c987a5040e17e406785d50b0e4a140c48093050617ac3e8887113ee24f417b837286db05bc088825a840f033c0788ba5040e2f1c3d280ce840f1e8c2938b9d0f621ee428b8093178e033c078828300b617940dc85d50bd61f440a18ba309e614fc438893d13ba2d6c428837306360ee43ae817d1496081c1b643b991320ee42c997e12eed21c690e8bc7019e03c4141805b0bca050c5ad885110e1149e5e380cf01e20a0c02d85e50286) (ReplayFast.packedGroup 6 0xf1e875875b22a1086e35a821a86a3189419cc05b09550c0e207843309890ac606d80ca84c3145c2f7885f14260404af441fb8e9e21b20c9c1ad037a35141e38193063633440ecc2ad097d064e1d8837503b203e43478193012e077626e84be83270ec41d98375032603cc0ee80a901f21a3c3778cd1055a17940fd8351045e0ce425392710c8907ee3bc9761025d07661ba83b10dde0ecc0ec8303032609840fd8cd1055a08840e185e505621dfc257c29101f50c0e3e8837524be0ecc1d881d90126064c25781ff04c2597c18181fb017223ba257c1e32e8512262588a6b01f5112e0a185e4882f19140ec8351084e0ee2206c74f09ba1a2c255911086fb105c55c432384be15b218ac405269e103a10ccd4500b600ac0fac1b5184d05ce36e84be82e349c409740cf846210fa019c40f098900ae01581ad019e209c01985df04323202099c00f01f61ca406f83f10c65033e015830b019e04cc952837d130204440498d490bc2096c0b79451058a3742099c1ad1901033e2f281ad00560c2c09880cf09ee05c464f83c1099204ca0b8c13109b604ce9808540819f176c2f2802b0af20c2c952837d1302044412d816f23c248744c59503108a0a14ae283ed00660c546e44033805635240d6802b0af2178c1859785026607d44c5921d019e00cc5778aed193e0df422589cd04325e0c0b985db081a35b2067d78513163ae4a8781ad19522c0c10c80cf0bb63742019c5e501261b7426d81f500e204cc08881ad005605c419180e501d21d2c07d843300f200cc2ed821904b631a42dd81792fbe0c640f182de80675e144c689630b8e15e401983db1366120c25797e880675e144c689630b8e15e457c8ca3006612bc2444323af0a26344b185c7035a15e46508af3095e086406784890bb600ca0b8c5e50dba04cc0889785131a25c44b181ad00565e2c05983cd07b2571c0198521019e5fa4b0a4033af0a262c90e81f5026600cc57a8ca306fa2734bc1817102e60154191402b8af20ddc2f2830b026213f401596af02a60ab446b898f270a21140d684ff012e319a27fc1ad0a1113f603884fd0bca13fc0d685030a13132426a80fb01ca3222281d38513163ae498480d5192513fe1bb830b25364f842a18111243a13244c580fb29ba03942e0825b0b760a6c2c544fda5a6179427e802b0a8601c426484d501f603946be44fda5a606b464844fb81ca03ea27bc1ad194d13be2f0825a89d7145c27944e9844a103c08e44e58ee2253a268c2310c6d10d620784c0801f10d400744338866003a047c08f001d050e0a1800e812f025c0074087810e003a04ac095001d12de27e800e896b13ec00744b189ca003a24bc4ef001d03de07b800e81f303e4007408d811a003a071c0e3001d06f60de800e810b021400740df81be003a070c0e1001d037606e800e81b7036c00740f381e6003a0d6c1ad001d11be2e693cc847b16cc11e42b580620ad2229c56129ed0b062d882c0889b15643e2444b86fa1d02223c22109a1111611484fe827f04fc41143c9971212c21e0c57d07810e462be839086c716341b142778fa215420b4c27702d102ce2e280b2805300a41e44443806213a21b4c64106d110762be871487f710741fd4401883a10021fec41d07f90476229811c887f112c08e443d889a047221dc43d023910de21f811c87db0fb408e43f187e2047221ac4f7023910ce275811c811f023c08e4413886e0472208c43502390fbe219811c87971ac408e43c58d5a047204bc09702390ede351811c87270fbc08e43718d3e04721b6c6a902390d3e222811c85f710ec08e42f3888e047216bc4430239021e043811c850b15fc08e425f88260472118c411023908962c4811c81731f5405c421b83a2140a10cc37d02660db44e641f5af0a15e4098830b267906d60da800e83e739f473883b5076d07b6185837d130204441e941e187360b5c0f0827d050a12d40d995110c8223d44c2849683c30b5c1cd8665003e07d405686bf03c20a14ab2875915be241c485885303da24ec3d387270afa20fc03284a503e60d3a0f0c4b505ae00ec0fa86bf015a007c1328907245607820f9c5452b0a065a0f0c1e103e6192c1cd87e7069d07e6134825e838b17cc7a2417b876a3e6478d8261218105562ad968e81cf1acc08e40bb846202ec76f822520b502ee10c821a811717742be82f280cb02240e7804f0cc21db49f392472a2e15fc045817b24e22b5410a823f0dc61edc18a853306e214bc2848065245e29040c2866302aa104434180bb053209f4305985101ce15fc20e81ad0c260eaca578053038a3cc47998ee90a723c020e2c1c51fae0f2c7bb41c583f223fc45986951f5e3eb429c8f7e817708fc56a84110d0605543db85090a6648bc37181cf06e20c542bf80bb164607140d68613075612da0e2d4d10389039e07397ea830b1f242e940bb883a15942b08849092a397471482fb1c3638fa032d3e7009e1984a8b817b15aa1edc93886e3039e0dc42999247011247c413e80650aca15842d685b10bda4394376850b0212326c1c9818480cb013c330951727ce1edc8f8827d0dea20640bd8ad50a12073c29786e306e214cc04592470afe1db404480bb08660f140828065038a4d24309801b08dd05160a286348ba718a430544f58ba600020bdc17b067b013c9e1927082f7))))) (q (q (q (ReplayFast.packedGroup 6 0x6e24e801b0046119c54183e0811705c424e4007800e15f40498a8906a616ac1e085b30b5a119435c829b0e321e443f487dd009a0bac11897b70ad9001e00781230116013c003865f05d614cc200408b87ca001c3f481230afa028c02580072e32133423285ad07ca0c7404980f90f6e1f9c3f587912f6e0ae412c4007800e048c93886f0800f0df438e857d0536133455e88170b5e024c00383210bba016c46583930a3e57dc1fb8277030a0c1430886630bca15f438e82150116131c4138471035a03dc1d594af296a014c104813b0d1206748818f7f0f5a000c45f89d0860b1064182439386fa1c742be829b099a0134355840086fb1c742be829b099a013455e85dd012608941f683ef07265edc2979850864708c41db83b8864315f403d431d8bba15f42d9876d094107e63d981f9072e524a18cc39f00310c561b08018860309a400c40bf8a3a16cc2db80bf00590b163bd867709550a6e2d385b90c15036e06d802c84e703949d4425d8eee1c7c4114219823a1b6412a828527cd082e33884aa840b0a6c2dc841c83eb0cac00c41a18ea212fa0c9c761097d05e6196801882a71af4050413385ce525430e86190e7500a612e801983ea00a40de8d451782006406ec3cf097d00660d680191901032e2078433087901e638f93e2803300640de80791a8a00a406e817923be262c0d08d4a803312fc0de8d4500f2477c4cb894501ba07d401481ad055a5b541dd837525ba5fa40de8d4500f2477c4cb894501ba00a415683bb06ea4b742e181f50af22db408886cd27661c5c6a48019012605e469f81330e3101e60bc80dd03ea06f46a28579019600a40d6821915ee206c6518d9902a60c846b685fb16da2da44c58997022201e44a286cd034237440c982c51b9d06863999429055a033422580fa83271f4402d85e5055a00649ee83ba824b168c0924153819608646cc87d1035a328c57b80dd037a351401481f50bbe054c03c8225001e064c6e784df02220a0412d80250e5216c41914193835a032c651881b01ba06f46a2802900b617dc2f287451ba1054e0fa81ad0196328c096881b01ba06f46a2857916d2054c2c985910b8e06820bcc0dd03ea06f46a28579019606b403881790326328c0968b6902a6164c2c885c70642068646981a11b9e17dc6e8419381ba06b40de8d4500e207d42e18b69190105e606e81bd1a8a032c0d681f50f0a4a2440d40dd805207d41878bc08197024c01482150b0213f42ed81f50292032c2e5812f0e725c2c06e83250cde0834105855d1206166206ec093005208542c084fd0196172c2ed812f2e1628ec39c85171c3a4b1c0c087790fce179494295e901ba13cc21d80fa825713443d340dd805207d40de8d45079e2f02065c5810bb6485c0498029042a13f40fa814901f205b409786cb2e1628ec160825b019657a406e80a1069e104c1f684ff00b61ba206ec029042a160427e85db01f204bc0b686cb2e16024c51d81bd1a8a145c04380610d7a393472f805b0fea179426e8ea28197024c51d85810a2e08543d8852d0aba033c05080610d7a0fa47264029835a07d466884a70af606f46a280930a121f4418d802900e2023404280dd0bb6032c31a87b1113a04440bc82412cbe0c041ba812b029e4754640417982da0af413940dd99a200a40468093010a18cc03881bd1a8a07d4253857b01ba096c38c80f901e6169c2e08d3f0bf612fc6a184d7142a263c6a0931b062a130206eccd100520234049850906361f440fa8149296204a447381092b55032e6688029010a142404985db0b024a1413b8903049a1ce2014c1f5029200a406e872d19a214e40f281e3094e032c06481792a5e3522065ccd1037a129c6a281f5035a320401480230a72078c04984891a822fac066826b019505e666881bd1a8a171c25384bf108a26344b884dd0a72078c014801b0126037431a811103ea06b4640812d0a822f040a4872d0b0207940648d3f24ba1b743d19615105a0ebcad840dd8052334429c81e503c606f46a284a70bbe176c2f0853b097e352469f8d4302f2285413e8d4101ba4b3a014ccd10a7207940f185090126239c0c9831d0052177c2ed853b1a9205e66688bc100b61794284831b094e34fc6a186dd07b600048a583b5221500a6668853903c6024c28488e703260c7418d87d102f208140ff8028840b024c28488e719a20c6c3e881bd03ea052401681292b762274b7a884c82f333440c9807b0a72078c284831b0fa2024c0de84a704b618d42dd8179040a497cadd91f504b20a5cbef86af09c60c6406f80a32b0a03ea18eccd10a120c6c3e885e12b560f5c277817923ea1be20c9ccd10a72078c0498509037a351425381930bc2016c2be80650bca54bc69f8d43142a4ff46a081110c6a03841be4193978214e436b8cd103c6024c28488e7063606f46a284a71a92171c02d85e503264dac3e9419383ea3344253857b037a35146a496e1131a25c402d85c70a7209f436b8509063606b40c98c812b6220cc18e817a8a7333441c78508894f08642538d26819f0dc4067450b81520d7c45d45099a4e08660de82191781140e2d3872a89ff10fc044811c89fb49c4ae2971929f90c8e0bc83f1005a239c19143cf80f2211426e868b131e4c6c46b842f079d13de2318434894f039c18d81ff012e09621fec04907f9) (ReplayFast.packedGroup 6 0x1fbc23942d18032039c1e285e5030a335460984b319bd0516009821b0036013448196370ede100409187032f6e104407381bd16660512160c53b0c69096e02d965481c7098c00e80e305550076131801d0053006c2e582cf003605b40e9801304360124a95853b08024a6422f852305ae104c0918703005217ac51d82c10ada5edc12d402988be012410d802914761e9c16085ef10c2040200ec2cf0092176c00d87390026086c2e5809302da0074134802d00320b44064808685a3024c009821b05a228ec53842d1803604bc38185e50246017c0248013010a0b44085804e85a317941f685170026086c2558673097a01aa167c013003605b414ac29501f50b2602d870c84c7006c0098263056f0124158c4af02d9098e0e880130436006c29d816d0522098c31a806101f5098e00d816d0522004c10d873903a2098c100890308020a1604b80fa84c7006c0b68291025e004c10d853b0e7207440c480fb036a06f403080a1069e104c48180bf2f6e2b04568870309220c1401442578d6a095a10dc6590ca6117a10cc825241501be6678c1306161fb2009c06f00260f9a0f8c6c52f19062e02d828a82ef074c10d4145821621b20a1c6cd04b61784145410b8a4e1fb206dc3ff18e501be00d812f0026050c007806f01b620fc219816d01ee10ec1f7843705f61324134826b10ea024c09786590dea28ec29a816d0bca06b40da8145021605dc0f886f5147614d42af83d505ce151a085c093025e196437a8a3b03fe59941018a0f07aa0b3c08594a9024a15b20bbc6590dea28ec00c8151030a05dc4c5892303160f540f8c20d0649062e0f88307056e0b9c16d8cce828b00644cd825502a206140bb898b028a1c5c155868305c60f520c2cc1919e633ec1a48c7282ef165c9c28c16828b487475c980718f21f5c9278c1c81b7006c09786590026050c007806f0dea024c0b680db10260eb206dc01b00260bec21b83ef0876050c007806f028a06b406d94af2d7605440c08e351336098c5788e7081b7006c00982fb086e0fbc21d814301ee003c0378145035a04bc32c86f5012605b406d8297051e0eac48f868314c105162f096c907a504ae097865903d214cc1fd401380361c2c09780930cb203241fd80110026016c50781e881d707543cc820d05a1036e8348fb11ffa466c79b80a90951031e00d812e80df04bc32c81e8809f0df404887630eb6143a014cbb308a1006e027801b24e24f0c014406b9d4639cc3ad8ea8805301ac0148065003609f40e7804f0cc214ec9f380c9036a49c43b6805b003a022c075818f00de036a045d5332caa0a9c154820103fe18cc166849524cd01ae00d833d0052013c330853b00364f9c064828500ca49c43b6805b00d501be12f818b04020862035c5eb04fa073ca9992670c66062410085a9246e0a9c3ef8896805306f403d81cf009e198429d801b27ce00741cf927100f606b401481cf009e198429d801b27ce0074064806501f60fbc0a185e504da09ac134802d15720804164872500de1e9c06380ff0289007600e81210c6900a600d93e70cc2013c064853b24e2073c0c58316803749c400d808500521c642dd805b00361984027853b24e201ac0958a89001e1004045850d250d022e0e7808b02ee1f9c3f5966082ef01ec366841b156e1c640bb86eb0bca05160928599074e232c0a2827b295e44148cd875f233904ae24980fa81170804392406b81be006a014c01b00b61984027853b24e206240de8085078249c4042804f036a4d14294852d00ca19843b68493091a03dc740808500f600a42df86d301161894095806b05ee0bd2095c1cf1195022e0e786370f4e031a014c5630e4a16fc121823f0da614d200dc04f0cc214ec0e7863500521004481808b003609f415840c785ea2b543fe408b839e013c330853b0c6a00a4200890309261d5a014c00f009e198429d81cf0c6a0fb4bdb808b08e2019493880c704fa1bdc0c280290aa617ac2f785610bda1e9c08e8e431ce638e41218b8f089100a602786610a76073c31a83ed2f6e06d4319808b018e1bdc0c280fb092209f46bb80650eda04040de82fd005204ac18240298bca007c01482a117a90bf6938804f0eda073c1db841108821e6c521418587da019493886610eda073c12682d708260f7451d8801069a212c2b640c7809e198429d81cf0c6a0fb4bdb92710eda2a242d68465018e104c51d82d70ad9031e0738184811706d41f68d770cc2013c29d806524e2073c38182fd079601ec3c5845f1512022c34886d10b5a28ec3d0876f0fd60a4c06382588117022c24f84650ab90f3e21580188783037c07d43bb86e2157a1d0c801082215b21cfc0df0931099635b826480cb001c03241f58c5a006206cc6d9073e065c06c816b03e90e7e214842282f342c418990e10c5a05e21c9c3a1084e190a175c6e700530bac014437d81220e743ac85bc864335dc0b6431d8f6a0d5461b43058f4e08944b542eb85d62c5213bc019059e09da175c32b065242ea13bce7506523a82104d0590a5a4be404985d7093616b448185170f9e14ac35e819d89d603ea045c6250c32001c04587bd0bae16ac24e852d04b5022e24e819d0c4a022c049862311950676097808b03c6188c30c876f0a6a09240c2c07b08be05c614c80fa8277013430c868300d608c4011c9030801)) (q (ReplayFast.packedGroup 6 0x24c0d6920b148621941b0886903de069c02480190f46134c26e80b91c11017e338824d095501268dc90a71f7a4364805868b1086000a011c009002a1c243628093003605b40118125053203ec37f804900c6021c02f86110801008e0118014804b005497c802300490056063849c8013002408080690bca0054165802325f101a63818786802b01a400485e505961c2400a801b04fa01acaca83c080d7040402581b50126240c0f38d772f6e04a200ac16d04d206f400485e505961c24035801d040a177c00c800d093616cc231801501be03ec043808500be018425594a30ff2027426984dd19e6382440e83550dbd005600485e505961c24034800d0032040410281b5035a029400a8045003e0ac410b810b025604a41c7922e82570e3c0a340a5812606f4004810112061794165870900d2003482e820f0bbe126c23185b3003201ac00e8205036a06b401697b7021204a451d812b294619dc3fc96730df60292095c709148612aca0282250fde15b421c801f258e042a094c5df0936118c2d9905d00121794035801d012628ec35088cb01ce50140fb8530820300343944009837a06d42ef810100f605b4381801b0e52126c0258463025203ec00481e6825301ec0b680f3023f012c10892a281930c9c09d40bb817603240d7410180d206f40da8093035a177c00682690e52126c24e835320ba0ef400c827d022216cc2d684630e121e9c51d828b0bca5ab41ba8295051e01c40228159245e04049a2811f0ada10e402781650252042c1838097026e04ac09dd7e90f0104de471921d11ae262c0a68845089904ae0ba95a726b63092094c04f130e094c085411f8fe61fdc1299546823b1af444b80fa819f08940674107a34e44343b191a0820308241d140e384de0062064c76322a902ee1e3915880470034026857d00b6124432c80930bbe006c39c816d0b1e0a5c13481bd031202ec2da85af05ee211c10c84f701da008a05dc189009a06f4063805b0afa024c0da80bb0f4e09842f78107025102ee0c480c70d8a016c00d816d0cb2024c2f2858f052e0f8c423829301f602ec5c789d72a5502ee0d38277020239cc75287631d4502e61aa80b9100a203cbfb878c8173203427289750aea1f12034c5df0dee2d0a02ec0190d4e11540b540298a661e9a006c01300360034014805d00920adc4cd405d802600a422f80e300d201742f585ef0c2e007202ec0130052086c00d85cb01760174049852280bb004c00d85cb01c602e410d876f0d7a017205cc21b012628ea02ec0b9001a004c071821b0ede085402e856d046206d405040b9803600a400680bb0466038c009821b0ede08542e585690ad6017c34180c90aba0bbc0b680b9055503260af83248177004c071821b001a006c08e8625041a05b410a876f01760184b4581d101910476009821b001a08543b780e30036172c0e88a3b023a01842af82130a3609142b6411d8ad2156c340805c81c7004c014800d00360ac44cd40c9902a041416040bb8036147440a816c80d315f4044405d8ada104cafd80c901ca5d9a014c0690026086c00d85cb012600a428b851b08020eea014c01b001a004c10d80690176038c08e82170fce387c2e58093147605b4135802908025f7c27980fa8053004c10d80690176024c00d85cb023a003402e80e3042e1f9c1b883c507da0e443d3802904ad0476009821b001a01a405d80e30036172c0498a3b02da09ac3b78215069e54ac28b83510abe1a6408e81530d7a04dc339411d8bca39343fa806a81c7006c2e5809302da09ac3b78215002619dc148855f01f601841a7952b005a028408f87b1250d02ee034801304361dbc00682150036172ca9092990192145c1b883c50176074451d855f0f62038c2f287f5145e01ac1df40e383a2085400d8e1d07421ce414140bb80d2004c10d92992a42003400d8e1f042e1f843f380932fbe1ce40ce406980ba0034009801b0092013415b812f059e026410b87790bca19bc82b80bb043e1d6c366830d05160ebc2be873509b620ba02ec00d0026086c00d85cb27220174024804d056e04bc0b6809904d201a41f882c880d301a4095836f07f501a62c39391042a13e4c2685e509561fd4398905709a604fa02ec5870026006c2e5821b001a08540498a3b01e217ac03480c9080205b427c984d0a2e09ac25587e70ce60a0c09e88e7255601740ab8897296901a600993910036086c02d81e90822161c00d85cb0026086c0068215012628ec2f583710abe146c2b6805b0bca0d3c078816d309a09ac13487f508c20a0c47380bb20ae0eaca57875b20f9017615582a704d609a447383aa801b004c0a2800d003b1e24228400d8036172c009821b04c6007459f82a504d6051402e80e3158a016c006405d9476148c2f782572766155c09d86cc801b1794027845f00320aac59f821b05a20b5c0a8800d0022017403484010ede0472006c5e502c20b6c2be939107f613a40da8185001a136c26a8cf0801b003484e8fab1c36465216dc1bd0f4d05860248ad702c20b0216bc2550092100404b42d18b020b4412982550fd6017451942d18216037c507414581c6098c00e8ac500320aac06682a504d62cfc009821b0036172c09780e501be28ec0a286cd058221cc0de81b501e6005416886cd0032016c095812310da042c128838f1196) (q (ReplayFast.packedGroup 6 0x6c2031c12f0dae1794051868b084e01d4147825500d2018c1aa81e1036101d603a872e814700bc14780990e5d00be09786d704aa266c034806306aa06c41cd867b0cda00bc13c40999e623eb47fc9067015208b42a640758eb21402024c00900d604bc36b816d0022004c0da81ad01f2016c25b85e50962003c25a84c9052609544cd8269052e0064024806906aa018a035c0110012004c0da81ad01f2016c25b800f096a1324035807b0bca09a403a8297010606e203ac07b04d2020c024406b801203dc25884b70dee09f403588db001212dc25a886d002206d40d684c901060e5c00484b70bca12d4258800f00ea36346998d8b1af2165461940758012132425a81ad012a12dc2f284b1001e549403a898b18fe32246498eb9028102565db87350eee0e343c0408381060062035c00904fa00440da81ad096a13241b0801900d6020e04a851480d717bc0088009002603e402d84b70bca003c25a84710e22081c1b98049010621840d8819b03c21d640c4844304460d9c33d406980d21a2c0358c1a81071c44432804880df019c035c06b18ed014e8878f0d084e447a024c3930cb900460d685df001203e402d84b7001e12d423886eb0022048c097816d091e1c24134804904aa5aec0bb94ae809309a40978375002606d40d6809301ee03e42f280490526014c345822b030238d415f8a3b05161fdc12b81b70b6a1b3410694b50571014e00c837502a2149412b820d199d012600c8375035a024c4cd82ab02a220f4292884724460bdc28d85bf021606240d5871b00a2000c31988bb00a60e52008c3750012004c07b804900220a8c13e80a32cfe0024009837501ee0044151827d0146012c0248269211a006413582ab0dd606d40d6809301f2016c25884b70c321d340c68325044e01ba008c04906ea020c03d865b0021020e004801300b612dc25a827d05260654051867d2e322af41454011809200243758375002606b42ef809301ee03e402d84b70962003c25a807b11b60aa42be848f0bde0d8435a88470e8e488c00c82f70a3616fc0c48a3f002101be2928cce80231b5c2f292a3002207dc03780eb026620042b7808302160cac3458efb217e08dc85940838386020c3ec97631069020e1bc8c77039231ca037c3750bca02d43d187eb0fd201bc10384170e420cbc0e18427076620d44a687da80df042c194832b0d1642da024c0090dd60dd40d6809301ee07940f1804903fe080c1008187295e212431b80bf0c6605dc0cd807a809300240f28375002606d40d6809301ee03e402d82ab05460964135826904fa028c33e8049063652bc204958a80b7002425884b7096a004c04986eb000e016c32a806f048606d407b808306ea0a8c155827d171e182417b80a30d6a11b2041c05b00de090c0d686eb001212d425884b7099206d407b80990106145204cc36104d22e3c1534083801203dc0da805b00de090c0d680070dd6024c00984b7096a132400c809510da0a1c04188cb20b24a341518d7704fa028a04ac355019230dc0bf8d8a8107002407b81b500b601bc12180070dd6004c25b84b5003e21b43f0886510c20a9c13e846d014501be02d86550012004c25b800f0956082c07b8677054e09f458d80a280d705fc67c40638fc601bc41a405b835a001c0498685001212dc2f284b50962003c264812f02da1b5c32782690032018c02d82c5036a03e407b82ab06ea01a4035857703921452037d7f70f8101ae1ba84ab0c4a00642f2806b106a1e7c40e87c52b4e4f44532406b80320d5400f886d013221844a88ccf18e601bc46f406980d233e44018c631c120ab42bd895680d35494bdd898b243a019cad395cd0f05019e60d82ad0f95016e0338215001205b4134812f035a001c25a847100b60afc1c794af07563ec40ae906880cf03e4004405b825e00240b686a10dd6193c049806314aa05dc02d4063825e193c004816d0dd612c425b800f171e1824149820b00b71fd407c82508093012c0e7810923ea35dc01680bd29f900960c181bb0ec606fa011c3eb012a10f200ac01906aa33e42268cc7061e13c2004c0230e52002400a804b008a163c07d40158bbe008c24d84630b5a16cc394818920ba0094004805b002a1c242be86c5036a024c0248063171e1ad41b08067108e18249d682a102da48bc14297192b15019e04987e70fe6562c08e815a80c7024c36c8097010e00b40f3924d0e1e042414982970032018c033898307e5018e0b2832500de042c16c8cce8093177c011849b08c616b42d9872903124174012800900b6005438486c5012606b451d804907c60064031827d05260a6407d806900d6211c5ef8453014a52bc1f982bd06820ba41b18082814b3ff48cd8fb123321cf48c9406b8126002402d81bd002a1b14384802500461ca42ef849b08c615f482e85b30b5a01241f1801900c60a6407d806904fa28ec0c481b50f4e0984a4b958b0fd61fa439b815280d32e3c338860909561f9c042815b2b15018e0498a3b036a05b403180fb01b2139c5c7958b0fce0baa031c0f30546090403080a08093002402d81bd002a15f438480230e520a5c150816d01f60f7402f80490e8e1e9c0f786932e310126004805b037a0054384829702da0a8407d805f00461ca41ee829d06ea11c42be85df0936118c2d685b30312044436b85e5036a) (ReplayFast.packedGroup 6 0x706079807481af03e403ac011040209f403a80d700260aec07b82930381088e02a831e838306f40b284a50382109c75f8eb10dca3b420e0d0351ed61b947e740d78022080413e805901ad01d6008820104fa016403a80d782e241c203ac01104fa004c07b807505263b8c06b8ebf1db23ac4768817d807a2b9c1ac40d78d0a27f406b8f511f964b2c7e740d7ab1222b445792730c1a0d642cf4075840241b476f8fd31ee200f411d81fc802309f402c80112092004c82380d71da6109c219821f01ee004c8238ed3084e0f9c82880bf209e3da47278e511f9a2b8445d9231308e404c03a816b8322544a03ad051068e20e410b82bf00ea21841fa9045065240fa06bc01104fa016407c90488023004402c8f8301ae03e475940d7802201647c180131f02109c11a957700aa03dc7aa40118d0a035c008844f018f05c40064011818e035c00980a902d6004407b8fe082d709f4342823513360a4476140118152001434280d7002605ac07b801082d755dc07b8ec281af00ec02c80c7000a02a410e80f91fc60a4484040c78c82566a05fc83f02bd01662a78059017e1b2c13e80c7055a3e0482386412b3a03cc7f040c7817e09f42a78335099205c47c4904d1e1612a400288c0817f153c02c8583018e442a02cc54f0b06132402c825705323f9c39e8f8680b3108431f854f066a1c4c7c4854f04fa18fc21087131ed2010c14480bf09921a1402c882704623dfc1a59423067623ac47881c9112a230c1ad829906f2035c7aa40bf9f1a414401d86c280b309f421083d909921a140e9829904d60a4c158817d0562057c06f868507b2132421086d90a9e07040b585ef010e023c05f863310be088c53781911ebe0adc7b98f691eaa016410e42b787b2153c23d873d0b4a0752158c54f1f1a1cf47f5417d8e96103c0be8616846321941188225052908c6118840f02d50ab6044865903d90aae19881d6817b196405e82050565016e02d84be8303060425f416b82d612fa037c06f097d019e03384be804b009425f416982d212fa02fc05f097d02ee05d84be820f041c25f4029805212fa0a1c143097d022e16584be800f12fc003808a82cb12fc0038164809f013c25f42a5800e17d203cc079097d0a8e20684be805700ac25f42a1800e0ff214ec00707f5097612e84be852b001c27f428b89ea12fa044c00701110a1e1d484be82bf12fc003815e8333066425f42838ed212fa13bc357097d09be003858a82b712fc003815a82b3001c0ac84be83f707ec25f4157800e055c25f426d858612fa134c00717dd054625f800702a1098e2ec84be8123024425f414d829a12fa00bc4bf000e005a130c469097d097e2cb84be8383001c0e041a5834a12fa12dc905097d09664b284be84af2c9425f4253962612fa128c349097d091642a84be8257001c09584be847b12b425f4129897e001c0944237a4aa12fa092c125097d08ce81784be824712fc0038122844f285425f410b800e042c25f4223800e1b3a10fc0070da9040625f80070201086e003971284332ebc25f40df897e001c06f40bd817a12fa10bc00704b5084e00396308423456c25f420fabea12fa106c7d3097d082e4f784be8413001ca904207a69a12fa102c4bf000e5552101d4c3097d03fe00380fe84031d6425f41ff8e3e12fa0fcc0071b5907de3aa84be83db001c16441e9800e35d20f0c007105d07560038d6c83a3001c61641cf800e34b20e4c4cf097d070e26c84be8377136c25f406b80d612fa0dcc765097d06de34584be8363001c3fd41af800e35ba0d5c76b097d069e0038d72833b001c643419b8e965b6c2dc82b2831b001c6b54187a87a02d2052c375014906160038a4e82ef0da4ace40e381c658020b1c1bd0f3d053e088814f00e203ea08dc5e10f921802087c01b021e18640f2865f24d20612087c01b021e14d493488010c46159c13a83b8821f043c00d81cf0f5e046c35d83b904621e4431488668237043c00d81cf03c609040bb83b90de6210431a410f8036073c0c386d9077215a42b382310de6097c400811b03c60e6400381d5210601ec135810e8237073c08d81630c5609b4534800900f5058e003811b03aa420c0b192d4830f011c12092a0830b046cac883b880b7219402d4183a24e060c4159122830317ac2f7805a82fb161421f417781ce097c1dc416b8e9e2d5a041c32701050056193801482d31d3c105405f8e9e017a014c74f0051050e3a7814281171d3c04541658e9e561200cc1ed003100ae193874f005505860fc801882bf1d3c16f415b8e9e07a20acc74f05fd055e3a7823c82a71c3c00c41518e9e0b4a0a6c74f077d005e3a78016821b0c9c086414782d2006209fc327027d05060b58018827b0b1c00c413b8e0a006209bc327109d04ae3a7943482531d3cab541258e9e2f7a091c74f24cd042e3a797ee82031d3c63640eb87a6006206fc74f2cd50366b608018817b1d3c9d240b993d2006205acaab003102961f180188147206400c4075903e0062035c74f0e9901a60be801880c70cfc00c405b8e9e1e9a028c397003101268e481ba805f093409740119d863f842138fe4801f078c02840098c0a0afa003c0070022002400981b5035a03dc07c805b096e1794258800f096a1324238806b02da0124134801900c601a48c8828f005d01a604182070eb2)))) (q (q (ReplayFast.packedGroup 6 0x3efc0ae959d08f6403c07b91b8803b0104035801d0092196c13e820507ba3efc86d91c71e9202b4251401d80d60104021801b00ae196c13e8151040a0f7435b801d00ea01fc8938f0d1f1a01b470d967f047e421203fc4c904023f0c27090dd1e9a02b423a823b117622dc0d683e711624904040826702920cac0414075a71a080486940578036060c2a786c100ae03e42e840578792006c8d6803d00ae0854124823f071642a401f81a880af0f2403d8195052601d404d90a90716015c03f803f0c0501d60b382f30345010e020806b0dae01242e78182808301ac02086d702e6060c0c981f70d8204bc00980930caa092c07a9761042601ec3fc81d50272010c0b480ca808301ac02091cd025e092c07a92710426409c8d6803f0435010600f810b0d921b14365864f01be1a140498041105201d41aa81e1015e1cd4129816d04960ce452a80a104b902be0f0807502161b2436386c50d961a142f585d5021a02bc09f825901e21dda057c1e10506125c34e407581be024c327810b0d9607d4363814105ca01d40da83248083042c36386cb0d6e193c10b80df012601ac7558ead21be01d47e280ad0fca1fe409580ab205602bc2ea80c303ea050413382e505f2241c1668325029a233407e81492362010408b40c386aa0cac39a8b1f0eed02be0358ead1d56085c09180eb24360cb489c40ab8312064409140a7820e08048cf40a188660aca036cf8d216a406c88780ad00da48cca9f4075849605b2035c06b0fd61fbc32b8205003a004c03a865703da085c47b95230732176c0c4812280eb0694739406b825e006c3f587ef13f201d419987970fe20654ae284cb2dca0e64050806b00a6173c8129137039a014c13185cf1e9200dc1e6819500f63efc14c8481068606d40ea80c503a20154285406b8fd61fbc0ca87f100d502863f587ef224647142a791bd00261fac3f789f900ea06543f895c507320ccc2f484cb0f2e01ae1dc840f00d6102403d407584e227e432f87eb0fde1f7c3f880ff2e320fe403a844f006a1b642a781930a7d01d60de807b0096065403a84b90976067c1dc83432f6e014c2f4851f090a098c05482f080eb1b440b283230c1201aa030c65703d9017e32786c5040a19c42f0860f078500fe049807b025e006c5648a5b007e098c7db91ad0caa07dc8d782990612010c8018add094a0116054822315c100fe097801b0e46296c564807b012600fc7e085cf03ee05cc7df8fc30caa19c4077811b008610cc1ed81690496581428383b50ffd010e33886d1052e049201fc12f0036296c564807b012600f4240803f01ee03e48088add15c2015445d88fb1162010c8e285e9047601fa021c655008642a4149867723960ce452a843300fe076412e40438442556434a8169239500fe23f8481025e006c52d84c90e462b2407c8add007e1a14125824322ba42a41da88dd0372272492d81bd0bfa1cd201fc12f0036296c07c8add090201ec8e281950bd20a4c70d90a88013001407d8fbd1e8a44640188009007641cc0b6822d00061b2c8dc810b104e00fc8d1816d0532051201fc1bf0c9a0cea01dcf4504fa43640568475117622dc47d9241088e5594853829f237d00d60e286d88013001407d807b0532022a002c0f90012001409789f900361b043038a5b0361002600480f91f7a0014079900b001646e4104864f234600f4acc88bb245600d413e907315c61fbc8e04035913e05b2005c00302da196c1ee400981f20014124824f02da000c8dc4005a2323ef4002812f011646f400d85cf234646e4245865500bd001600280f3201500167de800520e65dcc01d95a2800b3ef488c801b04fa011c8d19599117e244c157821503cd000e03a8641002208bc001834504020164002850505c2004c32481c711d649cc57582930cfd0016001801100ea08bc32080592b3a224c47588ed24e6243c575800500120a5c1498f7680130ec41574005845e190444988f3116656741008fbb00263ed402180f908063aea001c00301f2000c009801100ea08bc10080f70016001400484271dca23ac939829313323f62004c003000a03dc00980110d0a0d0c302816504fa02fc1008075045e002c3208eaf1d8a3b2ca8888f102ba4a441ed87ad104e1d2c00440058022080403a822f0006004c07b800b0c820a4c01a8eaf1d8200ec0eb8005043900d63208ee5006a23cc45982ab00fe015c7a9400b8d0a3b24800900d1eb60e142544003802201d4117864104020164001803f2a2200ec47988b300160aac0b88f40801700441008059001605c4c08400b802201d4100803f2a2223c44678641045e075c005803b00b219640c2829d009a147c0b88119204500fe02c81711f75000e008807504fa1b2c02c81d3055a01140428097011a03cc11786410dae3d648058fff2a22075c05f88f111e6029c00580af20124a4445f802d007e000c7e4885d02121ea43c98fec808b1b2c156801100ea08bc320820104fa1b5c02c80f3035a06f40da90071c963d648058e491ffe54440eb80bf11d623c447988f5000a002c05780ab201249cc94888bf130a00fc0018fc908fe011406180a1083e109442e80610f521eb47ed880b0f1e209c9ae85a1026a036a061c0f300b20a4c0618fda80eb1b2c03a82ad0022080413e805901ae41c47b6906b052640dc0e0817d1fa1) (q (ReplayFast.packedGroup 6 0x644138173001200043278205001a007c189862708f60a2200fc01900c605cc0048001104e00a40f686cb0d8e081406f80f702da07ec00f81570f9a1fcc035c5ef2d5a0a9c12197a480c700640b980090002209c01481ed0d96081400980f901ee05b404f8157003a02ac03180410aaa0894bc6816480c70064009817300120004413802903da1b2c0b6821706650116070964a805300640b980090002193c32d882701f203dc0244009800a209c1aa83150c2e0074180816d02b2006c35b8009229e3e64860803d1979002600c8005104e00741aa83150c2e0c0403d81590d8e01a434686c914de05b400b865b01be07d4b7281ef0d0a07cc055801b036a01d42e68173076a449c036820d13a5001600c800501aa1f34014806302e61734406801d008a097c4c68971105a1e8c0da80090f761604af488010036194c0ad400980320114031802904be26344b88203000a035418e8019008a15c428880630052097c4c6897104061a5c4c5921d101a173400280d5035a03240ba96d900124dbcbd780cd176e115c09f96db275210cc53686cc80c7001406a87be80af006417084810c29013612f8018808b0014078873480530c540024027807e0062010c0192c1e444a002c0050eed002600c83832886097a002c1b50009001e00c85c508b2083a002c7b5003206f400281bb0e69001600c81ad000e002401481630b8a15e4a82898b000a20444b982450f2a2084072843301f610d43e8808f011216cc281952f2f6e215a002c019035a00a40b185792a0a262c75c8009000e028c0028433104207fc01080a510b5001600480d9035a00a40b18831000e0114112804d1042103c01380052ec20a52026c0190af254144c788d71316259c0ff89c300f203342a5814e800b08942078027052a03cc0028087011e0dc41b687e10fce04bc0b680e3027a018c1ea4027844a0364065804d004d011600480d9022206b401481630a8204c405a8794805306f40148734807300e406c40298032002400381490b8a50f406c811116da00a401cc301064202e2014c0d9024e009e18380d9014601a42f080b902a6058407381de8013006442981bd035a00242e28027287a01a403a8094804f00240de88530c2e00140d680070f06015c05740098032001c0de822510a6185c002880302e601ac40e8433019602f48de4007803206f40d680270052001c3c68805254a1714403943d00fd001e0de81ad0052214c30b801f0292001c04183870191001e00c81bd035a00a42c085db0a2e214c30b814901d6049c09080930602054c004803f031e5c2c0034029804e00e40148009002654ba014c027007200a4a978127003606140974039803206b40de878d100a4a942e28187100d00a642981bd035a00a406c878d100a04dc0bf40278032214c0de851f07b6009c07c80f3000a0a847ff86170c2a3ecc0548827018600e449c4027803206f442985e7008a07ec00f80c302220364277881102de009c00c811502220f6c2e4851f0a221b5c383883f01660a7437e83d108b618ec0608073117620dc1af404580320f6c0d681bd0292214c03b818f0026059425280c50c2e400c79d80451f6d031600c81bd0186044427780c50dae009e37c87a3004e1cd2062c019104e030c1ae8931118606b40a481bd022213bc0b780d91022045403b8165094a004c0c783db0b9214442f380b308b624e47ab869b1d6d02ce00c897b135101de00c83db0a3e06f442980b31e72468c7d980770c2e209c061811102961b348a489390fea1fac056919f09da000c21440c380320f6c0d681bd1cd24e2c4b6879f04fe477405a87748167006c14e8659025d02be03588208137039421a407f80d201d2035c019101217340b9822508b20984122868512c22774241882d07b21e8c68d83b880af00641128433019602f4103401983c206b402b801900d6069a00cc19d00fe026c0578315015e178400c80b503f102be2a1802b0992077413781e90336073a04dc07f033a0e04ad8945f13e221640ff87170126026c2a18269031a13243db85330a6e028609382dc81374a9405a81ce8103044406c406b80d601a44138075104e00740f081bd00fe05240358069062a0c0430b807b02b205b434681f30c361b1c364801b015629bc1cc81d5054a407203fc1b503a101d6180805102760562035c06b035a0672035c1e110de015e0de81ae8083200416a81ee803b00740de8617008206b41838315036a015c1198c332c42323202bc1d12c420672024c1b302b605b40978639000619ec13c83450cd5010e264819701e60a2c02786c5040a05640a8863900b219ec13c866b06ca07641a24041803a06f40358307035a1cd43c080410f7657dcbef8b870f6901060f08735037617340b981ad0f0220dc41d830728aa262c4c6921d12c601041ed93fd036a120c05987b50b3a116c5b496d900e60d7cbfd404183c21cd40dd9455131a258c2e68173035a1e043fb87f5060e06d43da84df16d201c402080b3104610cc274404183c21cd40dd819928aa263402081111316259c28885cd035a1e041ec852108ee032c29e825b26de208c20295b100d24f8c1ba8717028501064b1817308de144c243401d803a04bc00e80410086056c0b68639000641d47df959d01e6403a021c041003a056c0b686390cb2000c8d590750456) (ReplayFast.packedGroup 6 0x5403691131f0e442c07b80f9007a3f9c78480a900aa2b8445d88b7117a22c446188952f0201f403f8215000a035c069406d80c601b402d40158866002a002c01500090026004806e80cf0024033407982f6001200cc0790031036e06e8004805700ac00240d990d6001206bc543000903461368004819f1cfc00c40cd87120012065c2b50009032611b8018818f15cc00c40c593420062061c227003102fe9278004817b002451840bba932001205cc219000902de5148004816739a400c40afa7fa0062053c481003102961ed80188147116c00c40a188b2006204fc5c9003102762e280188137002459b4095876a0012048c30f000902361d8800481130764002408786f20012042c377000901fe004835a80ef120c00c4071801236ba036c1c9003101ae0e1801880c706ec00c405f801233d202dc0091c1101660048e16809f0024705404780123842021c00919f100fe0048cfc806b002461b40338012318a017c37b000900b60048cc68053002463b402380123302010c009193100760048cca801b00246c5400b80320024002800b037a06b400e800d0042331c0dd812f02da056c00184fb0c9e025c88881d918ed0086002800d0126002c0de81ad003a178401084fb012e021c04780f30c6a0c0c21a81110b6611ac481802d020a0424021803f0e0207643d18c73129e31c2006c093001a13ec2f0800b012e011c04380f30c6a10d4b8c92a30535003600c8009000a002c0de840f035a007466385c50036008c60784fb00e2025c0798c77086a0c3c3e18502801713ec00e81ad001604bc023800d0bc20092006c0190386002c097801b0126003428180ed0c6900960048c9080170064012801d035a070c017800b0052016414e84fb006602fc02d4033803200cc0e1827d006a44547c1910721620f7c1ed80ad18e2030412088b703d6420201ac0050032013c01981c3076a029c1ed80f318e2092405d400b800a44640df91b9076a000c8ab816d0016006c01a402981ca00bc102883f00b609f407d9601008e00a404281e680b7006401281c302da000c7dc91b720de192c072804bab3a4012017c7070cb601aa014c0190d8a070c0128093040a17840148a410bf100a60da80fb012600bc0b680470ee600a2017c00500060a5c1ce911107624652014c0471aee18d2012c019003a06b40e181bd012617b4342804b00521c5c01286d70d8a146402f8205037228ec3f989c9023a496c0ed895b01d2039499c81b5141e03ec6618c0d00e210c44bf40258052009403d802f02e100a601480598126016409080a0805300a402cc50301ca130a014c0190386012c14e8029004a1a1404985ed0312064407280fb010a00bc126824f048e0234091816d00b2027441c8062804b012c07280248097193c32a812e803b0074025805b00d700640e1812f02da1b2c001815b021618e4019906f1f720d14072900480b70074097816d0006012c02c805b01ca00640978707038605b400180fb011200948378fb902ee401202dc019000a0074097816d0006012c02c805b107217840e186d70126039407d8071011a021431a80630e2e06e44df89c9243a256c217896f0601018e2f68029242a13142b3802d021210541ea405b803200140e1812f012606fc8dc83890e02017c14684c280b3006400281c3025e02fc0df911923720ed43f791568097001400e8093037a06d401080e5060603ec21a8285010e023c2d385b30b7211ac281802d12065edc0848043007e0764025815f0032001466c8c1323b600e2025c0090cd23372021c12f0126010c30b886310ad010e52080cf0c5100fe4f28018804304bc0b686cb055a031a00ec01b003a140c04d81bd003a140c07686cd0502024c2f6803f00420dfc02384fa8043006400280090386140c02183db00420764ae38cf68043006400481c31f060084ae3865b01be33dc1518e0c8087468c1398616807f00640048005038606f400e850301da06d43668281012617b40f181e50c6a0dfc2ed8c371b1636142a183db2346185c3a581468067006400281c303b206dc88840258a920ce200ec019009600940e1840f003a195436c843f012e021caa3401d800a0064012803f038606440da8093008600cc0c9836b00b20ed405b805b08f600748a6405b803a3e5a02cc019032206d4000801d01a100ce00c8025007e070c0c881b50126016c7c0847d2216007401980f300b2113a02dc019004a00fc0e18191036a024c23c847b1f0e00747c483351f0a01660738b1a807f001400c81c3007e18f432d804300b20ed44ef4059ac060062021c0f507ba1b62012c019000a003432d8025223218f41da915701ea0f7401a4025801a09f401280e5023e03ea014c55b14bd00960da8191001a024c00ec65b040a20fca97852f1aee1d241ea400d803e001400c801d00f60ec41da800d016e03d414b845e801b0064006918e803f00847c1401d80ae0002006d19709023eaa004c1bd000a006400f882702e6002400080df0052076400b801d0c9e042c14382050d8e1b2c2e5800d04ee062c30b87e10fe60e9403592c5004a0dac06840258b7a08e430a82e1062202b401e81eb2501007600c80050052209c00e801f02e60024000804f004a016c102868f0cb2010a014c0190052007c0b980090002209c189809106ca1b1402c81588053))) (q (ReplayFast.packedGroup 5 0x274a3f898b12ce002430b81bf0022035c00b804f254a03340288070802f00040358003035a002c04e947f1316259c004801101ae01a430b8ea3080e031400c80c30e2e011c2ed85810252022a008c0010046007420380188013002c04e800128fe262c4b38003035a036c035831501ae00ac0118029004202841d2823c800b035c0124003836a00d2000c1bd002a01b400081ad036a001400886cb04fa000c08581ed0c721964004818f01e61b62004c301011206d40d6801701f20124046800904aa0a3c04c9190802f3ee4025906e802300040b6865b0022025c04792a0802300040ac86c502da196c00d8005011206d40d6801500da004436c80f7054e055c1548375002e185c0fd81a5012a02ac108823f05da04cc00483cf04f5005e000865b0036001404481b5035a085c00a806d0bde0c5405580092b8e08fc11288f70081004600081590d8a1b1c0b68005011206d40d6801500da00440c780170c2e062c18a80e706ea002200bc03b1f79004600081590d8a05b40028089036a06b400a806d054e0aa4121837500ce0024014804300be0c5404e95b10142082c01f4005836a06b400080df0dae00540368005002603dc008816d0cb6005c34281ab137e272490e925b009a00b402d8033017e02e402e831900b1005e0008005002603dc07c801102da056436281570cb6005c00f8e3d1eaa3e047598f7b015602c41e6844300aa072c1328f61120e48c4458889b1296044c03e401f800a03dc07c8001002600440ac86c5002e05b40ab865b003e3fac7228fe11d863f74055803d1c3602b411280c11faa22ec08792310fd616944a5401f8002001400980f701f200440b681590d8a055c363865b002a01b4054801f117622dc91888b12482099485a8e611de642bc0c580ab0886015403e83cd12960dd480b80cb01b2026c1af401f81522b84060803d1e05005e8598fe51f0a3c1c081911c80231b2c13e8011021601847f28f8502ee412a002c001002a01b400286cb0022042c88840059cda39ac06f801702da006c32d9107015605e480c95c72dca02f488b40018002005c00a806d035a009c0da812f0302185c00d8005011207dc2e7806f062a015c07b80f9019e007c053803103fa191a00fc5050cf621940738651010e0402002c07b043e04bc00d801f01ee03e40028e3b1f0200dc3f3865506e23e2c31b80bd02d63d8201bcf811d6600dc7c281a11f1221941498f7f1ee60c540428444800b029c7818fe100aa2b8445d88b12f02032c87387f5221208a40d0907f05264432000c001002a01b40d68027036a185c002806f811a020c18a4005825e006c0da81ad0002) (q (ReplayFast.packedGroup 4 0x1cb3b40038002000c6c64001800a00040268579131e235c005802b010202ea005c009000a01344c5921d035a001c05f8c7e801306d40048000800f06b4006800f000e002c00280031af209446c6400b80020014006800f017e238c46b931b11c21a5c4b1892d02ea021c096800b002a1324009857b0022005c04f80a50166031c22e81110f461b3427686d7019201dc2cd83d101460cdc06088bb06be01cc205842c802f001c6c04011aa5e0002007cc8d000f0014031800d01ae000c64980050022018c00680d70006003c08880af002a001a007c005001a018c06b8003000e002c00980050002140c006802f003201344c58eb9300e1c5c06885e100c6035c00180f90126005c0078635008a001a00bc01718dd006600280630112024406c4017800a005406d8c6680230044000800500c6003406b80032a5e004c005800680230014031800d01ae322a002c005035a2d7a006c0b50001001e6498007191100160da8001000a0026180803902da0194a974005800203540028063016e30e2002c1bd036a30ca001c0d5000306f400180690012004c00081650bda039403a83150602185c03d816d02b2037c3a181f102aa0a9c2aa856704ea5e9412181fb047e01e40294003800206b4035800d000a000a004c00d0016000c0d6800100d6) (ReplayFast.packedGroup 0 0x1bd035a00040048003191a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37484 : (runProg 6 (evenMask 217) (s37484,get4 s37484 0) p37484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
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
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h80 h87 h88 h90 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3102 124),Z7155,(R u1 Z3 1)⟩,⟨(R u87 Z968 87),(R Z3976 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1781,(R Z4900 u8 8),Z1781,Z1781⟩,⟨(R u80 Z2479 80),Z5819,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z166 u8 8),Z3298,(R Z7506 u88 88),(R Z166 u8 8)⟩,⟨Z1139,(R Z4326 u22 22),Z1139,Z1139⟩,⟨Z1962,(R (R Z5236 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z6572,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3506,(R Z7662 u88 88),(R u1 Z411 1)⟩,⟨Z1410,Z4548,Z1410,Z1410⟩,⟨Z2093,(R (R (R Z5432 u22 22) u26 26) u90 90),Z2093,Z2093⟩,⟨Z2775,(R Z6821 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u109 Z659 109),Z3735,Z7788,(R u109 Z659 109)⟩,⟨Z1582,(R Z4797 u8 8),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5638 u26 26) u90 90),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2887,(R (R Z6975 u70 70) u88 88),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 Z3150 109),(R Z7264 u64 64),(R u65 Z27 65)⟩,⟨Z995,(R Z4032 u8 8),Z995,Z995⟩,⟨Z1849,(R Z4959 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2510 113),(R Z5984 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z191,Z3324,Z7542,Z191⟩,⟨(R u87 Z1194 87),(R (R Z4429 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1994 u70 70),Z5261,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u124 Z2663 124),(R Z6626 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 Z492 78),Z3561,(R Z7682 u88 88),(R u78 Z492 78)⟩,⟨(R u124 Z1458 124),Z4620,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2175,(R Z5489 u22 22),Z2175,Z2175⟩,⟨Z2801,Z6850,Z2801,Z2801⟩⟩,⟨⟨(R Z749 u16 16),Z3774,Z7820,(R Z749 u16 16)⟩,⟨Z1614,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1614,Z1614⟩,⟨(R u45 Z2312 45),Z5671,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2942,(R Z7004 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3196,(R Z7424 u88 88),(R u1 Z44 1)⟩,⟨Z1018,Z4116,Z1018,Z1018⟩,⟨Z1877,Z5003,Z1877,Z1877⟩,⟨(R u49 Z2526 49),(R Z6072 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3380,(R Z7596 u64 64),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1292,(R (R Z4452 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2044,Z5296,Z2044,Z2044⟩,⟨(R u49 Z2699 49),Z6734,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3616,Z7736,(R u107 Z556 107)⟩,⟨Z1506,(R Z4734 u8 8),Z1506,Z1506⟩,⟨(R u43 Z2216 43),(R (R Z5601 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u87 Z2828 87),Z6871,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u80 Z821 80),Z3827,(R Z7842 u64 64),(R u80 Z821 80)⟩,⟨(R u80 Z1663 80),(R Z4854 u8 8),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨Z2329,Z5716,Z2329,Z2329⟩,⟨(R u43 Z3011 43),(R (R Z7033 u64 64) u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3241,Z7457,(R u65 Z117 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4236,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1913,Z5047,Z1913,Z1913⟩,⟨(R u113 Z2558 113),(R Z6404 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z3462,(R Z7637 u88 88),Z333⟩,⟨Z1385,Z4492,Z1385,Z1385⟩,⟨Z2077,Z5358,Z2077,Z2077⟩,⟨Z2755,(R Z6792 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u80 Z602 80),Z3671,(R Z7768 u64 64),(R u80 Z602 80)⟩,⟨(R u78 Z1548 78),(R Z4774 u8 8),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2235 107),(R (R Z5619 u26 26) u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2856,(R (R Z6905 u70 70) u88 88),Z2856,Z2856⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3875,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1745,(R Z4874 u8 8),Z1745,Z1745⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5766,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3083 124),(R Z7111 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u45 Z3108 45),Z7161,(R u1 Z11 1)⟩,⟨Z972,(R Z3984 u8 8),Z972,Z972⟩,⟨(R u43 Z1792 43),Z4927,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2490 49),Z5845,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3305,Z7523,Z176⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4344 u22 22),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1967,(R (R Z5240 u26 26) u90 90),Z1967,Z1967⟩,⟨Z2640,Z6582,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z440 65),Z3524,(R Z7668 u88 88),(R u65 Z440 65)⟩,⟨Z1418,Z4560,Z1418,Z1418⟩,⟨Z2098,(R (R (R Z5436 u22 22) u26 26) u90 90),Z2098,Z2098⟩,⟨Z2779,(R Z6825 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3756,(R Z7793 u64 64),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1591,(R (R Z4805 u8 8) u22 22),Z1591,Z1591⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z5643 u26 26) u90 90),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z2891 u88 88),(R (R Z6979 u70 70) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3165,(R Z7291 u64 64),(R u65 Z31 65)⟩,⟨Z999,(R Z4064 u22 22),Z999,Z999⟩,⟨Z1856,(R (R Z4981 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2514 113),Z6000,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3337,(R Z7563 u64 64),(R u1 Z195 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4433 u26 26) u90 90),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2012,Z5267,Z2012,Z2012⟩,⟨(R u124 Z2668 124),(R Z6708 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z509 u90 90),Z3581,Z7688,(R Z509 u90 90)⟩,⟨Z1467,Z4636,Z1467,Z1467⟩,⟨Z2196,(R (R Z5588 u26 26) u90 90),Z2196,Z2196⟩,⟨(R Z2811 u23 23),Z6854,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z776,Z3799,Z7825,Z776⟩,⟨(R u87 Z1618 87),(R Z4839 u8 8),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2316 109),Z5678,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R Z7008 u64 64) u70 70),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3206,(R Z7428 u88 88),(R u65 Z65 65)⟩,⟨Z1029,(R (R Z4201 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1882,Z5008,Z1882,Z1882⟩,⟨(R u49 Z2530 49),Z6145,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3388,Z7601,(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1301 u90 90),(R (R Z4456 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2049,Z5309,Z2049,Z2049⟩,⟨(R u113 Z2713 113),Z6745,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z3632,Z7748,Z565⟩,⟨Z1514,(R Z4740 u8 8),Z1514,Z1514⟩,⟨(R u43 Z2222 43),(R (R Z5606 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u87 Z2832 87),(R Z6877 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3831,(R Z7848 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1673 u88 88),(R Z4859 u8 8),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u45 Z2334 45),Z5731,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3019 43),Z7047,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3255,(R Z7467 u64 64),(R u65 Z127 65)⟩,⟨(R u87 Z1070 87),Z4252,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1930 109),Z5197,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2587 49),(R Z6464 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3467,(R Z7646 u88 88),(R u87 Z342 87)⟩,⟨Z1389,Z4516,Z1389,Z1389⟩,⟨Z2081,Z5377,Z2081,Z2081⟩,⟨(R Z2759 u22 22),Z6798,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u80 Z609 80),Z3684,Z7772,(R u80 Z609 80)⟩,⟨(R u78 Z1555 78),(R Z4780 u8 8),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2239 107),(R (R Z5624 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2865 u64 64),(R (R Z6934 u70 70) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z3881,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1755,(R Z4879 u8 8),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5774,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3090 124),(R Z7116 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3121 45),(R Z7169 u64 64),(R u65 Z19 65)⟩,⟨Z982,(R (R (R Z3999 u8 8) u26 26) u90 90),Z982,Z982⟩,⟨(R u107 Z1818 107),Z4936,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2497 49),Z5862,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z183,Z3314,(R Z7530 u64 64),Z183⟩,⟨(R u87 Z1186 87),(R (R Z4421 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1975,(R (R Z5245 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2651,Z6590,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3547,(R Z7673 u88 88),Z459⟩,⟨(R (R Z1435 u26 26) u60 60),Z4588,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5441 u22 22) u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2783,Z6833,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3761,Z7798,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u87 Z1603 87),(R (R (R Z4826 u8 8) u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2300 45),(R (R Z5649 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u49 Z2898 49),(R Z6994 u70 70),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3181 u64 64),Z7402,(R u1 Z36 1)⟩,⟨Z1003,Z4076,Z1003,Z1003⟩,⟨Z1863,(R (R Z4985 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3353,(R Z7572 u88 88),(R u1 Z206 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4438 u26 26) u90 90),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2020,Z5273,Z2020,Z2020⟩,⟨Z2673,(R Z6716 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u43 Z522 43),Z3598,Z7708,(R u43 Z522 43)⟩,⟨Z1480,Z4680,Z1480,Z1480⟩,⟨Z2203,(R (R Z5592 u26 26) u90 90),Z2203,Z2203⟩,⟨(R u87 Z2817 87),Z6858,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3813,(R Z7832 u64 64),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1627,(R Z4844 u8 8),Z1627,Z1627⟩,⟨(R u109 Z2321 109),Z5693,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z2975 124),(R (R Z7015 u64 64) u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3210,(R (R Z7433 u64 64) u88 88),(R Z87 u70 70)⟩,⟨(R Z1036 u88 88),Z4206,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1887,Z5019,Z1887,Z1887⟩,⟨(R u113 Z2550 113),(R Z6304 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z318,Z3418,(R Z7611 u64 64),Z318⟩,⟨Z1306,(R (R Z4466 u26 26) u90 90),Z1306,Z1306⟩,⟨Z2054,(R (R Z5341 u26 26) u90 90),Z2054,Z2054⟩,⟨(R u113 Z2720 113),Z6779,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3639,Z7754,(R Z588 u16 16)⟩,⟨Z1518,(R Z4744 u8 8),Z1518,Z1518⟩,⟨(R u107 Z2226 107),(R (R Z5610 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2841,(R Z6886 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3848,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4864 u8 8),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2357 109),Z5742,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7076,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3262,Z7476,Z141⟩,⟨Z1077,Z4280,Z1077,Z1077⟩,⟨Z1943,Z5202,Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,Z3493,(R Z7653 u88 88),Z348⟩,⟨Z1393,Z4524,Z1393,Z1393⟩,⟨Z2085,Z5390,Z2085,Z2085⟩,⟨Z2764,(R Z6805 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u45 Z631 45),Z3710,Z7778,(R u45 Z631 45)⟩,⟨(R u78 Z1565 78),(R Z4787 u8 8),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u43 Z2243 43),(R (R Z5628 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2869,(R Z6943 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z936,Z3885,Z936,Z936⟩,⟨Z1770,(R Z4885 u8 8),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5782,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3094 124),Z7138,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3141 109),(R Z7232 u88 88),(R u65 Z23 65)⟩,⟨Z991,(R Z4006 u8 8),Z991,Z991⟩,⟨(R u107 Z1830 107),Z4947,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2506 113),Z5871,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z3320,Z7535,Z187⟩,⟨(R u87 Z1190 87),(R (R Z4425 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,Z5256,Z1990,Z1990⟩,⟨(R u124 Z2659 124),(R Z6599 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3555,(R (R Z7677 u64 64) u88 88),(R (R Z484 u14 14) u26 26)⟩,⟨Z1447,Z4600,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5476 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2789,Z6845,Z2789,Z2789⟩⟩,⟨⟨Z738,Z3765,(R Z7807 u64 64),Z738⟩,⟨Z1610,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1610,Z1610⟩,⟨(R u45 Z2308 45),Z5657,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u113 Z2928 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3186,Z7406,(R u1 Z40 1)⟩,⟨Z1007,Z4092,Z1007,Z1007⟩,⟨Z1873,(R (R Z4990 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2522,(R Z6028 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3373,Z7584,(R u65 Z232 65)⟩,⟨(R Z1275 u26 26),(R (R Z4448 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2028,Z5279,Z2028,Z2028⟩,⟨(R u49 Z2682 49),(R Z6725 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3603,(R Z7732 u64 64),(R u107 Z545 107)⟩,⟨Z1493,Z4704,Z1493,Z1493⟩,⟨(R u43 Z2210 43),(R (R Z5597 u26 26) u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2821,Z6863,Z2821,Z2821⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z3820,(R Z7836 u64 64),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z4849 u8 8),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z5711,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z2986 124),(R Z7022 u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3235 u64 64),Z7448,(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),Z4216,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1892 45),Z5029,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),(R Z6356 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3436,(R Z7622 u64 64),(R (R Z325 u8 8) u23 23)⟩,⟨Z1371,Z4476,Z1371,Z1371⟩,⟨Z2061,(R (R Z5347 u26 26) u90 90),Z2061,Z2061⟩,⟨Z2736,Z6786,Z2736,Z2736⟩⟩,⟨⟨Z593,Z3656,Z7760,Z593⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z4768 u8 8),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2230 107),(R (R Z5615 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2847,(R Z6895 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3866,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1731,(R Z4869 u8 8),Z1731,Z1731⟩,⟨(R u109 Z2361 109),Z5748,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3044 107),Z7088,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z161,Z3293,(R Z7502 u88 88),Z161⟩,⟨Z1093,(R (R (R Z4317 u22 22) u26 26) u90 90),Z1093,Z1093⟩,⟨Z1955,Z5207,Z1955,Z1955⟩,⟨(R u113 Z2612 113),Z6540,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3500,(R Z7657 u88 88),(R u80 Z397 80)⟩,⟨Z1398,Z4531,Z1398,Z1398⟩,⟨Z2089,Z5410,Z2089,Z2089⟩,⟨Z2771,Z6812,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3716,Z7783,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R Z4791 u8 8),Z1575,Z1575⟩,⟨(R u43 Z2249 43),(R (R Z5633 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2877,(R (R Z6958 u64 64) u70 70),Z2877,Z2877⟩⟩,⟨⟨(R Z959 u23 23),Z3910,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1775,(R Z4894 u8 8),Z1775,Z1775⟩,⟨(R Z2457 u16 16),Z5792,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3098 124),Z7147,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3103 124),(R Z7157 u64 64),(R u1 Z4 1)⟩,⟨(R u87 Z969 87),(R Z3981 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1782,(R Z4903 u8 8),Z1782,Z1782⟩,⟨(R u80 Z2480 80),Z5828,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R Z167 u8 8),(R u124 Z3301 124),(R Z7507 u88 88),(R Z167 u8 8)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4336 u22 22),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1964,(R (R Z5237 u26 26) u90 90),Z1964,Z1964⟩,⟨Z2626,Z6574,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z414 1),Z3517,(R Z7665 u88 88),(R u1 Z414 1)⟩,⟨Z1411,Z4551,Z1411,Z1411⟩,⟨Z2094,(R (R (R Z5433 u22 22) u26 26) u90 90),Z2094,Z2094⟩,⟨Z2776,(R Z6822 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u109 Z660 109),Z3737,(R Z7790 u64 64),(R u109 Z660 109)⟩,⟨Z1584,(R Z4798 u8 8),Z1584,Z1584⟩,⟨(R u107 Z2272 107),(R (R Z5639 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2888 u88 88),(R (R Z6976 u70 70) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z3151 109),Z7280,(R u65 Z28 65)⟩,⟨Z996,(R Z4036 u8 8),Z996,Z996⟩,⟨Z1850,(R Z4962 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3325,Z7546,Z192⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z4430 u26 26) u90 90),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R Z1995 u70 70),Z5262,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2664,(R Z6672 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z496 78),Z3572,(R (R Z7684 u64 64) u88 88),(R u78 Z496 78)⟩,⟨(R u124 Z1459 124),Z4624,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2176,(R Z5499 u22 22),Z2176,Z2176⟩,⟨Z2804,Z6851,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z753 80),Z3793,(R Z7822 u64 64),(R u80 Z753 80)⟩,⟨(R u87 Z1615 87),(R (R (R Z4836 u8 8) u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2313 109),Z5672,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2946,(R Z7005 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3199,(R Z7425 u88 88),(R u1 Z45 1)⟩,⟨Z1019,Z4120,Z1019,Z1019⟩,⟨Z1878,Z5004,Z1878,Z1878⟩,⟨(R u49 Z2527 49),(R (R Z6100 u64 64) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3382,Z7598,(R (R Z269 u8 8) u14 14)⟩,⟨Z1293,(R (R Z4453 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2046,Z5298,Z2046,Z2046⟩,⟨(R u49 Z2700 49),(R Z6736 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3618,Z7737,(R u107 Z557 107)⟩,⟨Z1507,(R Z4735 u8 8),Z1507,Z1507⟩,⟨(R u43 Z2217 43),(R (R Z5602 u26 26) u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u87 Z2829 87),Z6872,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u80 Z822 80),Z3828,Z7843,(R u80 Z822 80)⟩,⟨Z1664,(R Z4855 u8 8),Z1664,Z1664⟩,⟨(R u45 Z2330 45),Z5720,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3015 43),(R (R Z7035 u64 64) u70 70),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3242,(R Z7460 u64 64),(R u65 Z118 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4240,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1918 109),Z5049,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,(R Z6456 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z334 87),Z3463,(R Z7643 u88 88),(R u87 Z334 87)⟩,⟨Z1386,Z4496,Z1386,Z1386⟩,⟨Z2078,Z5363,Z2078,Z2078⟩,⟨(R Z2756 u22 22),(R Z6794 u88 88),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u80 Z603 80),Z3672,Z7769,(R u80 Z603 80)⟩,⟨Z1549,(R Z4775 u8 8),Z1549,Z1549⟩,⟨(R u107 Z2236 107),(R (R Z5620 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2859,(R Z6908 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z921,Z3878,Z921,Z921⟩,⟨Z1748,(R Z4875 u8 8),Z1748,Z1748⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5767,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3085 124),(R Z7112 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3111 45),(R Z7162 u64 64),(R u1 Z12 1)⟩,⟨(R u87 Z979 87),(R Z3988 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z1793 43),Z4928,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2491 49),Z5852,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z177,(R u124 Z3307 124),Z7525,Z177⟩,⟨(R Z1146 u70 70),(R Z4356 u22 22),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1969,(R (R Z5241 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2647,Z6584,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z3525,(R Z7669 u88 88),(R u65 Z446 65)⟩,⟨Z1419,Z4568,Z1419,Z1419⟩,⟨Z2099,(R (R (R Z5437 u22 22) u26 26) u90 90),Z2099,Z2099⟩,⟨Z2780,(R Z6826 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z3758,(R Z7795 u64 64),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1599,(R (R Z4806 u8 8) u22 22),Z1599,Z1599⟩,⟨(R u107 Z2277 107),(R (R Z5645 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2892 u88 88),(R (R Z6980 u70 70) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3176,(R Z7292 u64 64),(R u65 Z32 65)⟩,⟨Z1000,(R (R Z4069 u26 26) u90 90),Z1000,Z1000⟩,⟨Z1858,(R (R Z4982 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2515 113),Z6005,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3339,(R Z7565 u64 64),(R u1 Z199 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4434 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2015,Z5270,Z2015,Z2015⟩,⟨(R u124 Z2669 124),(R Z6710 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z512,Z3589,Z7700,Z512⟩,⟨Z1468,Z4644,Z1468,Z1468⟩,⟨Z2197,(R (R Z5589 u26 26) u90 90),Z2197,Z2197⟩,⟨(R Z2812 u23 23),(R Z6855 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z3800,(R Z7826 u64 64),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1621,(R Z4841 u8 8),Z1621,Z1621⟩,⟨(R u109 Z2317 109),Z5682,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2971 u26 26),(R Z7010 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3207,(R Z7429 u88 88),(R u65 Z69 65)⟩,⟨Z1030,(R (R Z4202 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1884,Z5011,Z1884,Z1884⟩,⟨(R u49 Z2531 49),Z6147,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3412,(R Z7604 u64 64),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R Z1302 u90 90),(R (R Z4462 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2050,Z5312,Z2050,Z2050⟩,⟨(R u113 Z2714 113),Z6746,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z579,Z3633,Z7750,Z579⟩,⟨Z1515,(R Z4741 u8 8),Z1515,Z1515⟩,⟨(R u43 Z2223 43),(R (R Z5607 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u87 Z2833 87),(R Z6880 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3842,(R Z7850 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1678,(R Z4860 u8 8),Z1678,Z1678⟩,⟨(R u45 Z2335 45),Z5734,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7068,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3258,Z7468,(R u65 Z128 65)⟩,⟨(R u87 Z1071 87),(R (R Z4262 u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1931 109),Z5198,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),(R Z6470 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3488,(R Z7647 u88 88),(R u87 Z343 87)⟩,⟨Z1390,Z4520,Z1390,Z1390⟩,⟨Z2082,Z5380,Z2082,Z2082⟩,⟨(R Z2760 u22 22),Z6800,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u80 Z610 80),Z3686,(R Z7775 u64 64),(R u80 Z610 80)⟩,⟨(R u78 Z1559 78),(R Z4782 u8 8),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2240 107),(R (R Z5625 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2866 u64 64),(R Z6939 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z932,Z3882,Z932,Z932⟩,⟨Z1756,(R Z4882 u8 8),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5777,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3091 124),(R (R Z7117 u64 64) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3134 109),(R Z7190 u88 88),(R u65 Z20 65)⟩,⟨Z986,(R (R (R Z4000 u8 8) u26 26) u90 90),Z986,Z986⟩,⟨(R u107 Z1819 107),(R (R Z4939 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2499 49),Z5864,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z184,Z3317,Z7532,Z184⟩,⟨(R u87 Z1187 87),(R (R Z4422 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1981,(R (R Z5246 u26 26) u90 90),Z1981,Z1981⟩,⟨(R Z2652 u60 60),Z6592,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z463,Z3550,(R Z7674 u88 88),Z463⟩,⟨(R (R Z1437 u26 26) u60 60),Z4590,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5442 u22 22) u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2784,Z6839,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3762,(R Z7802 u64 64),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u87 Z1606 87),(R (R (R Z4827 u8 8) u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2301 45),(R (R Z5652 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u49 Z2902 49),(R Z6995 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3182 u64 64),Z7403,(R u1 Z37 1)⟩,⟨Z1004,Z4080,Z1004,Z1004⟩,⟨Z1864,(R (R Z4986 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u113 Z2519 113),Z6010,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3357,(R Z7573 u88 88),(R u1 Z207 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z4442 u26 26) u90 90),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2021,Z5275,Z2021,Z2021⟩,⟨(R u124 Z2674 124),(R (R Z6719 u70 70) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u43 Z525 43),Z3599,(R Z7711 u64 64),(R u43 Z525 43)⟩,⟨Z1489,Z4688,Z1489,Z1489⟩,⟨Z2204,(R (R Z5593 u26 26) u90 90),Z2204,Z2204⟩,⟨Z2818,Z6859,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z810 80),Z3816,Z7833,(R u80 Z810 80)⟩,⟨Z1630,(R Z4845 u8 8),Z1630,Z1630⟩,⟨(R u109 Z2322 109),Z5700,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2978,(R Z7016 u70 70),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z88,Z3211,Z7444,Z88⟩,⟨(R Z1037 u88 88),Z4208,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1888,Z5020,Z1888,Z1888⟩,⟨(R u113 Z2551 113),Z6312,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3432,Z7612,(R (R Z321 u8 8) u23 23)⟩,⟨Z1360,(R (R Z4467 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2055,(R (R Z5342 u26 26) u90 90),Z2055,Z2055⟩,⟨(R u113 Z2725 113),(R Z6781 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3641,Z7755,(R Z590 u16 16)⟩,⟨Z1519,(R Z4746 u8 8),Z1519,Z1519⟩,⟨(R u107 Z2227 107),(R (R Z5611 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2843,(R Z6887 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3849,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4866 u8 8),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2358 109),Z5743,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3037 107),Z7079,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z150,Z3263,(R Z7478 u64 64),Z150⟩,⟨Z1078,Z4284,Z1078,Z1078⟩,⟨Z1944,Z5203,Z1944,Z1944⟩,⟨(R u113 Z2603 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3495,(R Z7654 u88 88),(R u80 Z384 80)⟩,⟨Z1394,Z4527,Z1394,Z1394⟩,⟨Z2086,Z5398,Z2086,Z2086⟩,⟨Z2768,(R Z6806 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u45 Z633 45),Z3712,Z7779,(R u45 Z633 45)⟩,⟨(R Z1567 u90 90),(R Z4788 u8 8),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u43 Z2244 43),(R (R Z5630 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2871,(R (R Z6947 u70 70) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z956,Z3886,Z956,Z956⟩,⟨Z1771,(R Z4887 u8 8),Z1771,Z1771⟩,⟨Z2435,Z5785,Z2435,Z2435⟩,⟨(R u124 Z3095 124),Z7140,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3143 109),(R (R Z7237 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z992,(R Z4012 u8 8),Z992,Z992⟩,⟨Z1833,Z4950,Z1833,Z1833⟩,⟨(R u113 Z2507 113),Z5970,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3321,(R Z7538 u64 64),Z188⟩,⟨(R u87 Z1191 87),(R (R Z4426 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1991 u70 70),Z5257,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2660,(R Z6600 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3557,(R Z7678 u88 88),(R (R Z485 u14 14) u26 26)⟩,⟨(R u124 Z1448 124),Z4604,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5481 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2790,(R Z6847 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R Z746 u16 16),Z3767,(R Z7811 u64 64),(R Z746 u16 16)⟩,⟨Z1611,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1611,Z1611⟩,⟨(R u45 Z2309 45),Z5662,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u113 Z2930 113),(R Z7001 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3189,Z7408,(R u1 Z41 1)⟩,⟨Z1008,Z4100,Z1008,Z1008⟩,⟨Z1874,Z4997,Z1874,Z1874⟩,⟨(R u49 Z2523 49),(R (R Z6054 u70 70) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3375,(R Z7587 u64 64),(R u65 Z233 65)⟩,⟨(R Z1276 u26 26),(R (R Z4449 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2032,Z5283,Z2032,Z2032⟩,⟨(R u49 Z2687 49),(R Z6728 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3613,Z7733,(R u107 Z548 107)⟩,⟨Z1494,Z4708,Z1494,Z1494⟩,⟨(R u43 Z2212 43),(R (R Z5598 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u87 Z2822 87),(R Z6868 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z3823,Z7837,(R u80 (R u78 Z817 78) 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4850 u8 8),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),Z5712,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2989,(R Z7024 u70 70),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3236 u64 64),Z7450,(R u1 Z104 1)⟩,⟨(R Z1041 u88 88),Z4220,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1899 45),Z5031,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2555 113),Z6364,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3437,(R Z7626 u64 64),(R u87 Z329 87)⟩,⟨Z1381,Z4478,Z1381,Z1381⟩,⟨Z2063,(R (R Z5348 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2742,Z6787,Z2742,Z2742⟩⟩,⟨⟨(R u80 Z596 80),Z3658,(R Z7762 u64 64),(R u80 Z596 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z4771 u8 8) u26 26) u90 90),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2232 107),(R (R Z5616 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2850,(R Z6898 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3868,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1742,(R Z4870 u8 8),Z1742,Z1742⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5749,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u107 Z3045 107),Z7089,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u124 Z3295 124),(R Z7503 u88 88),(R Z162 u8 8)⟩,⟨Z1126,(R (R (R Z4318 u22 22) u26 26) u90 90),Z1126,Z1126⟩,⟨Z1956,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3501,(R (R Z7659 u64 64) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1407,Z4532,Z1407,Z1407⟩,⟨Z2090,Z5411,Z2090,Z2090⟩,⟨Z2772,Z6813,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3719,Z7784,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,(R Z4792 u8 8),Z1576,Z1576⟩,⟨(R u43 Z2251 43),(R (R Z5634 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2878,(R (R Z6959 u70 70) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z960,Z3926,Z960,Z960⟩,⟨Z1778,(R Z4896 u8 8),Z1778,Z1778⟩,⟨(R (R Z2458 u16 16) u64 64),Z5795,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3099 124),Z7148,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3104 124),Z7158,(R u1 Z8 1)⟩,⟨Z970,(R Z3982 u8 8),Z970,Z970⟩,⟨Z1784,Z4921,Z1784,Z1784⟩,⟨(R u80 Z2481 80),Z5831,(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨Z173,(R u124 Z3302 124),(R (R Z7511 u64 64) u88 88),Z173⟩,⟨(R Z1143 u88 88),(R Z4338 u22 22),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1965,(R (R Z5238 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2628,Z6576,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3519,(R (R Z7666 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1412,Z4552,Z1412,Z1412⟩,⟨Z2096,(R (R (R Z5434 u22 22) u26 26) u90 90),Z2096,Z2096⟩,⟨Z2777,(R Z6823 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u109 Z663 109),Z3739,Z7791,(R u109 Z663 109)⟩,⟨Z1585,(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),Z1585,Z1585⟩,⟨(R u107 Z2273 107),(R (R Z5641 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2889 u88 88),(R (R Z6977 u70 70) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3153,(R Z7286 u64 64),(R u65 Z29 65)⟩,⟨Z997,(R Z4048 u8 8),Z997,Z997⟩,⟨Z1851,(R (R Z4979 u26 26) u90 90),Z1851,Z1851⟩,⟨(R u113 Z2512 113),Z5994,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3326,Z7552,Z193⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z4431 u26 26) u90 90),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1996,Z5264,Z1996,Z1996⟩,⟨(R u124 Z2665 124),(R Z6688 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u78 Z498 78),Z3575,(R (R Z7686 u64 64) u88 88),(R u78 Z498 78)⟩,⟨(R Z1460 u90 90),Z4628,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2177,(R Z5502 u22 22),Z2177,Z2177⟩,⟨(R Z2809 u23 23),Z6852,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u80 Z755 80),Z3794,Z7823,(R u80 Z755 80)⟩,⟨(R u87 Z1616 87),(R (R (R Z4837 u8 8) u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2314 109),Z5674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2952,(R Z7006 u70 70),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3204,(R Z7426 u88 88),(R u65 Z63 65)⟩,⟨Z1024,Z4192,Z1024,Z1024⟩,⟨Z1879,Z5006,Z1879,Z1879⟩,⟨(R u49 Z2528 49),(R Z6124 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3384,Z7599,(R (R Z270 u8 8) u22 22)⟩,⟨Z1296,(R (R Z4454 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2047,Z5303,Z2047,Z2047⟩,⟨(R u113 Z2708 113),Z6741,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3619,(R Z7740 u64 64),(R u107 Z558 107)⟩,⟨Z1510,(R (R (R Z4738 u8 8) u26 26) u90 90),Z1510,Z1510⟩,⟨(R u43 Z2218 43),(R (R Z5603 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2830,(R Z6873 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z828 80),Z3829,(R Z7845 u64 64),(R u80 Z828 80)⟩,⟨(R u80 Z1667 80),(R Z4857 u8 8),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u45 Z2331 45),Z5724,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3016 43),(R (R Z7036 u64 64) u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3246,Z7462,(R u65 Z125 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4246,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1924 109),Z5053,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R Z6458 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3464,(R Z7644 u88 88),(R u87 Z336 87)⟩,⟨Z1387,Z4508,Z1387,Z1387⟩,⟨Z2079,Z5372,Z2079,Z2079⟩,⟨(R Z2757 u22 22),Z6796,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z605,Z3675,Z7770,Z605⟩,⟨(R u78 Z1553 78),(R Z4776 u8 8),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2237 107),(R (R Z5621 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2861 u64 64),(R Z6910 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z922,Z3879,Z922,Z922⟩,⟨Z1749,(R Z4876 u8 8),Z1749,Z1749⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5769,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3087 124),(R Z7113 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u45 Z3115 45),Z7164,(R u1 Z14 1)⟩,⟨(R u87 Z980 87),(R (R (R Z3997 u8 8) u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1801 43),Z4932,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2492 49),Z5855,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,(R u124 Z3308 124),Z7526,Z179⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4364 u22 22),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1970,(R (R Z5242 u26 26) u90 90),Z1970,Z1970⟩,⟨(R Z2649 u60 60),Z6586,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z3545,(R Z7670 u88 88),(R u65 Z449 65)⟩,⟨Z1421,Z4572,Z1421,Z1421⟩,⟨Z2100,(R (R (R Z5438 u22 22) u26 26) u90 90),Z2100,Z2100⟩,⟨Z2781,(R (R Z6828 u64 64) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z703 78),Z3759,(R Z7796 u64 64),(R u78 Z703 78)⟩,⟨(R u87 Z1600 87),(R (R Z4808 u8 8) u22 22),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z5646 u26 26) u90 90),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2893,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3179 u64 64),(R Z7399 u88 88),(R u65 Z34 65)⟩,⟨Z1001,(R (R Z4070 u26 26) u90 90),Z1001,Z1001⟩,⟨Z1859,(R (R Z4983 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2516 113),Z6006,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3351,(R Z7568 u88 88),(R u1 Z200 1)⟩,⟨Z1219,(R (R Z4436 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2017,Z5271,Z2017,Z2017⟩,⟨(R u124 Z2671 124),(R Z6712 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u43 Z519 43),Z3591,Z7701,(R u43 Z519 43)⟩,⟨Z1471,Z4648,Z1471,Z1471⟩,⟨Z2201,(R (R Z5590 u26 26) u90 90),Z2201,Z2201⟩,⟨Z2815,Z6856,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z3810,(R Z7829 u64 64),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1625,(R Z4842 u8 8),Z1625,Z1625⟩,⟨(R u109 Z2319 109),Z5686,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7011 u70 70),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3208,(R Z7431 u88 88),(R u65 Z70 65)⟩,⟨Z1031,(R (R Z4203 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1885,Z5015,Z1885,Z1885⟩,⟨(R u49 Z2532 49),Z6296,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3415,Z7607,Z300⟩,⟨(R Z1304 u90 90),(R (R Z4464 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2051,(R (R (R Z5314 u22 22) u26 26) u90 90),Z2051,Z2051⟩,⟨(R u113 Z2718 113),(R Z6747 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3635,Z7751,(R Z586 u16 16)⟩,⟨Z1516,(R Z4742 u8 8),Z1516,Z1516⟩,⟨(R u43 Z2224 43),(R (R Z5608 u26 26) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2834,(R Z6882 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3845,(R Z7851 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4862 u8 8),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2337 45),Z5738,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7070 u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3260,Z7471,(R u65 Z130 65)⟩,⟨(R u87 Z1072 87),Z4272,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1936 109),Z5200,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2590 49),(R Z6472 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3489,(R Z7649 u88 88),(R u87 Z345 87)⟩,⟨Z1391,Z4521,Z1391,Z1391⟩,⟨Z2083,Z5381,Z2083,Z2083⟩,⟨Z2762,Z6801,Z2762,Z2762⟩⟩,⟨⟨Z615,Z3707,Z7776,Z615⟩,⟨Z1560,(R Z4783 u8 8),Z1560,Z1560⟩,⟨(R u107 Z2241 107),(R (R Z5626 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2867,(R Z6940 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R Z933 u90 90),Z3883,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1768,(R Z4883 u8 8),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5779,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3092 124),Z7122,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3137 109),Z7195,(R u65 Z21 65)⟩,⟨Z989,(R Z4004 u8 8),Z989,Z989⟩,⟨(R u107 Z1827 107),Z4942,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2500 49),Z5865,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z185,Z3318,Z7533,Z185⟩,⟨(R u87 Z1188 87),(R (R Z4423 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1983,Z5247,Z1983,Z1983⟩,⟨(R Z2653 u60 60),(R Z6597 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z474,Z3551,(R Z7675 u88 88),Z474⟩,⟨Z1444,Z4592,Z1444,Z1444⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5473 u22 22),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2786,Z6842,Z2786,Z2786⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z3763,Z7803,(R u78 (R Z722 u70 70) 78)⟩,⟨(R u87 Z1607 87),(R (R (R Z4828 u8 8) u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2306 45),Z5653,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2921 113),(R Z6997 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3183,Z7404,(R u1 Z38 1)⟩,⟨Z1005,Z4084,Z1005,Z1005⟩,⟨Z1866,(R (R Z4987 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2520 113),Z6012,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3359,(R (R Z7577 u64 64) u88 88),(R u1 Z213 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R Z4444 u26 26) u90 90),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2023,Z5276,Z2023,Z2023⟩,⟨Z2677,(R Z6722 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u43 Z531 43),Z3601,(R Z7722 u64 64),(R u43 Z531 43)⟩,⟨Z1490,Z4692,Z1490,Z1490⟩,⟨Z2205,(R (R Z5594 u26 26) u90 90),Z2205,Z2205⟩,⟨Z2819,Z6860,Z2819,Z2819⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z3817,Z7834,(R u80 (R u78 Z814 78) 80)⟩,⟨Z1636,(R Z4847 u8 8),Z1636,Z1636⟩,⟨(R u109 Z2323 109),Z5701,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z2983 124),(R Z7019 u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3232 u64 64),Z7445,(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z4212,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1889,Z5021,Z1889,Z1889⟩,⟨(R u113 Z2552 113),Z6330,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3433,Z7613,(R (R Z323 u8 8) u23 23)⟩,⟨Z1362,(R (R Z4468 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2057,(R (R Z5345 u26 26) u90 90),Z2057,Z2057⟩,⟨(R u113 Z2726 113),Z6783,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3653,Z7756,(R Z591 u16 16)⟩,⟨Z1523,(R Z4749 u8 8),Z1523,Z1523⟩,⟨(R u107 Z2228 107),(R (R Z5612 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2844,(R (R Z6889 u70 70) u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3854,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4867 u8 8),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5745,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u107 Z3041 107),(R Z7083 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z155,(R u124 Z3291 124),(R Z7482 u64 64),Z155⟩,⟨(R u87 Z1082 87),Z4292,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1949,Z5204,Z1949,Z1949⟩,⟨(R u113 Z2604 113),(R Z6530 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z3496,(R Z7655 u88 88),Z386⟩,⟨Z1395,Z4529,Z1395,Z1395⟩,⟨Z2087,Z5401,Z2087,Z2087⟩,⟨Z2769,Z6809,Z2769,Z2769⟩⟩,⟨⟨(R u45 Z634 45),Z3713,(R Z7781 u64 64),(R u45 Z634 45)⟩,⟨Z1572,(R Z4789 u8 8),Z1572,Z1572⟩,⟨(R u43 Z2246 43),(R (R Z5631 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2872,(R Z6950 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R Z957 u23 23),Z3898,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1772,(R Z4888 u8 8),Z1772,Z1772⟩,⟨Z2446,Z5788,Z2446,Z2446⟩,⟨(R u124 Z3096 124),Z7141,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3145 109),(R Z7256 u64 64),(R u65 Z25 65)⟩,⟨Z993,(R Z4014 u8 8),Z993,Z993⟩,⟨Z1837,Z4951,Z1837,Z1837⟩,⟨(R u113 Z2508 113),Z5972,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3322,Z7540,Z189⟩,⟨(R u87 Z1192 87),(R (R Z4427 u26 26) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1992 u70 70),Z5258,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2661,Z6610,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z486 78),Z3559,(R Z7679 u88 88),(R u78 Z486 78)⟩,⟨(R u124 Z1449 124),Z4608,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5483 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2793,Z6848,Z2793,Z2793⟩⟩,⟨⟨(R Z747 u16 16),Z3769,(R Z7814 u64 64),(R Z747 u16 16)⟩,⟨(R u87 Z1612 87),(R (R (R Z4832 u8 8) u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2310 45),Z5666,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u113 Z2934 113),(R Z7002 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3193,(R Z7410 u64 64),(R u1 Z42 1)⟩,⟨Z1009,Z4104,Z1009,Z1009⟩,⟨Z1875,Z5000,Z1875,Z1875⟩,⟨(R u49 Z2524 49),(R (R Z6056 u70 70) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3376,Z7588,(R u65 Z239 65)⟩,⟨(R Z1278 u26 26),(R (R Z4450 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2041,Z5287,Z2041,Z2041⟩,⟨(R u49 Z2688 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3614,Z7734,(R u107 Z551 107)⟩,⟨Z1497,Z4716,Z1497,Z1497⟩,⟨(R u43 Z2213 43),(R (R Z5599 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u87 Z2823 87),Z6869,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z3825,(R Z7839 u64 64),(R u80 (R u78 Z818 78) 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z4851 u8 8),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2327 109),Z5713,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z2997 u90 90),(R (R Z7026 u64 64) u70 70),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3238,(R Z7452 u64 64),(R u65 Z115 65)⟩,⟨Z1042,Z4224,Z1042,Z1042⟩,⟨(R u45 Z1904 45),Z5032,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2556 113),Z6372,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,Z3439,(R Z7631 u64 64),Z330⟩,⟨Z1382,Z4480,Z1382,Z1382⟩,⟨Z2066,(R (R Z5350 u26 26) u90 90),Z2066,Z2066⟩,⟨Z2748,Z6788,Z2748,Z2748⟩⟩,⟨⟨(R u80 Z597 80),Z3660,(R Z7765 u64 64),(R u80 Z597 80)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4772 u8 8),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2233 107),(R (R Z5617 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2852,(R (R Z6900 u64 64) u70 70),Z2852,Z2852⟩⟩,⟨⟨(R Z906 u22 22),Z3873,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1743,(R Z4871 u8 8),Z1743,Z1743⟩,⟨(R u109 Z2363 109),Z5753,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3079 124),(R Z7095 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u124 Z3296 124),(R Z7504 u88 88),(R Z163 u8 8)⟩,⟨Z1128,(R (R (R Z4319 u22 22) u26 26) u90 90),Z1128,Z1128⟩,⟨Z1959,(R Z5217 u22 22),Z1959,Z1959⟩,⟨(R u113 Z2614 113),(R Z6566 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3503,(R Z7660 u88 88),Z406⟩,⟨Z1408,Z4534,Z1408,Z1408⟩,⟨Z2091,Z5417,Z2091,Z2091⟩,⟨Z2773,(R Z6819 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3722,(R Z7786 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1578,(R Z4794 u8 8),Z1578,Z1578⟩,⟨(R u107 Z2269 107),(R (R Z5636 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2880,(R (R Z6973 u70 70) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z962 u23 23),Z3930,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1779,(R Z4897 u8 8),Z1779,Z1779⟩,⟨(R (R Z2459 u16 16) u64 64),Z5798,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 Z3100 124),(R Z7151 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3105,Z7160,(R u1 Z9 1)⟩,⟨Z971,(R Z3983 u8 8),Z971,Z971⟩,⟨(R u43 Z1789 43),(R (R Z4924 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2482,Z5834,Z2482,Z2482⟩⟩,⟨⟨Z174,(R u124 Z3303 124),Z7522,Z174⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4340 u22 22),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1966,(R (R Z5239 u26 26) u90 90),Z1966,Z1966⟩,⟨Z2634,Z6578,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z437 65),Z3521,(R Z7667 u88 88),(R u65 Z437 65)⟩,⟨Z1413,Z4556,Z1413,Z1413⟩,⟨Z2097,(R (R (R Z5435 u22 22) u26 26) u90 90),Z2097,Z2097⟩,⟨Z2778,(R Z6824 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u109 Z664 109),Z3741,Z7792,(R u109 Z664 109)⟩,⟨Z1588,(R (R Z4804 u8 8) u22 22),Z1588,Z1588⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z5642 u26 26) u90 90),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z2890 u88 88),(R (R Z6978 u70 70) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,(R Z7289 u64 64),(R u65 Z30 65)⟩,⟨Z998,Z4056,Z998,Z998⟩,⟨Z1853,(R (R Z4980 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2513 113),Z5996,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3328,(R Z7556 u64 64),Z194⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z4432 u26 26) u90 90),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2006,Z5266,Z2006,Z2006⟩,⟨Z2666,(R Z6698 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z503 78),Z3578,(R (R Z7687 u64 64) u88 88),(R u78 Z503 78)⟩,⟨Z1466,Z4632,Z1466,Z1466⟩,⟨Z2178,(R (R Z5587 u26 26) u90 90),Z2178,Z2178⟩,⟨(R Z2810 u23 23),Z6853,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u80 Z758 80),Z3795,Z7824,(R u80 Z758 80)⟩,⟨Z1617,(R Z4838 u8 8),Z1617,Z1617⟩,⟨(R u109 Z2315 109),Z5675,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2963,(R Z7007 u70 70),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3205,(R Z7427 u88 88),(R u65 Z64 65)⟩,⟨Z1025,(R Z4196 u22 22),Z1025,Z1025⟩,⟨Z1881,Z5007,Z1881,Z1881⟩,⟨(R u49 Z2529 49),Z6136,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3385,Z7600,(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1299,(R (R Z4455 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2048,Z5305,Z2048,Z2048⟩,⟨(R u113 Z2712 113),Z6742,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z559,Z3620,(R Z7747 u64 64),Z559⟩,⟨Z1513,(R Z4739 u8 8),Z1513,Z1513⟩,⟨(R u43 Z2221 43),(R (R Z5604 u26 26) u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u87 Z2831 87),Z6874,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3830,(R Z7847 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1670 80),(R Z4858 u8 8),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u45 Z2332 45),Z5727,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3018 43),(R Z7041 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3252,Z7463,(R u65 Z126 65)⟩,⟨(R Z1067 u22 22),Z4248,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1925 109),(R (R Z5195 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),(R Z6460 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3465,(R Z7645 u88 88),(R u87 Z340 87)⟩,⟨Z1388,Z4512,Z1388,Z1388⟩,⟨Z2080,Z5376,Z2080,Z2080⟩,⟨(R Z2758 u22 22),Z6797,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u80 Z608 80),Z3680,Z7771,(R u80 Z608 80)⟩,⟨Z1554,(R Z4779 u8 8),Z1554,Z1554⟩,⟨(R u107 Z2238 107),(R (R Z5623 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2864 u64 64),(R Z6932 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z930 u90 90),Z3880,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1754,(R Z4878 u8 8),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5770,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3089 124),(R Z7114 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3117 45),(R Z7166 u64 64),(R u1 Z18 1)⟩,⟨(R u87 Z981 87),(R (R (R Z3998 u8 8) u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1815 107),Z4935,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),Z5856,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z180,(R u124 Z3309 124),Z7528,Z180⟩,⟨(R u87 Z1185 87),(R Z4368 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1972,(R (R Z5243 u26 26) u90 90),Z1972,Z1972⟩,⟨(R Z2650 u60 60),Z6588,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z455,Z3546,(R (R Z7672 u64 64) u88 88),Z455⟩,⟨Z1430,Z4576,Z1430,Z1430⟩,⟨Z2101,(R (R (R Z5439 u22 22) u26 26) u90 90),Z2101,Z2101⟩,⟨Z2782,Z6830,Z2782,Z2782⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3760,Z7797,(R u80 (R u78 Z709 78) 80)⟩,⟨Z1602,(R (R Z4809 u8 8) u22 22),Z1602,Z1602⟩,⟨(R u45 Z2299 45),(R (R Z5648 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u49 Z2895 49),(R Z6992 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,(R Z3180 u64 64),Z7401,Z35⟩,⟨Z1002,(R (R Z4072 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1862,(R (R Z4984 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2517 113),Z6007,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3352,(R Z7571 u88 88),(R u1 Z201 1)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z4437 u26 26) u90 90),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2018,Z5272,Z2018,Z2018⟩,⟨(R u124 Z2672 124),(R Z6713 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u43 Z521 43),Z3595,(R Z7704 u64 64),(R u43 Z521 43)⟩,⟨Z1477,Z4676,Z1477,Z1477⟩,⟨Z2202,(R (R Z5591 u26 26) u90 90),Z2202,Z2202⟩,⟨Z2816,Z6857,Z2816,Z2816⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3811,(R Z7831 u64 64),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1626,(R Z4843 u8 8),Z1626,Z1626⟩,⟨(R u109 Z2320 109),Z5691,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z2973 124),(R Z7012 u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3209,(R Z7432 u88 88),(R u65 Z71 65)⟩,⟨Z1035,(R (R Z4204 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1886,Z5016,Z1886,Z1886⟩,⟨(R u113 Z2549 113),(R Z6302 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z315,Z3417,Z7608,Z315⟩,⟨(R Z1305 u90 90),(R (R Z4465 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2052,(R (R Z5340 u26 26) u90 90),Z2052,Z2052⟩,⟨(R u113 Z2719 113),Z6758,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3637,(R Z7753 u64 64),(R Z587 u16 16)⟩,⟨Z1517,(R Z4743 u8 8),Z1517,Z1517⟩,⟨(R u43 Z2225 43),(R (R Z5609 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2840,(R Z6883 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3847,(R Z7852 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4863 u8 8),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2356 109),Z5741,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7075,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨Z139,Z3261,Z7474,Z139⟩,⟨Z1076,Z4276,Z1076,Z1076⟩,⟨Z1939,Z5201,Z1939,Z1939⟩,⟨(R u49 Z2591 49),(R Z6476 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3491,(R (R Z7651 u64 64) u88 88),(R u87 Z346 87)⟩,⟨Z1392,Z4523,Z1392,Z1392⟩,⟨Z2084,Z5382,Z2084,Z2084⟩,⟨Z2763,Z6803,Z2763,Z2763⟩⟩,⟨⟨Z618,Z3708,Z7777,Z618⟩,⟨(R u78 Z1561 78),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2242,(R (R Z5627 u26 26) u90 90),Z2242,Z2242⟩,⟨Z2868,(R Z6941 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R Z934 u90 90),Z3884,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1769,(R Z4884 u8 8),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5781,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3093 124),Z7128,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3139 109),(R Z7215 u88 88),(R u65 Z22 65)⟩,⟨Z990,(R Z4005 u8 8),Z990,Z990⟩,⟨(R u107 Z1828 107),Z4944,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2505 49),Z5868,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3319,Z7534,Z186⟩,⟨(R u87 Z1189 87),(R (R Z4424 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1986,Z5248,Z1986,Z1986⟩,⟨(R Z2654 u60 60),(R Z6598 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3553,(R Z7676 u88 88),(R (R Z480 u14 14) u26 26)⟩,⟨(R u124 Z1446 124),Z4596,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5474 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2787,Z6843,Z2787,Z2787⟩⟩,⟨⟨Z724,Z3764,Z7804,Z724⟩,⟨(R u87 Z1609 87),(R (R (R Z4829 u8 8) u26 26) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2307 45),Z5654,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u113 Z2924 113),(R Z6998 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3184 u64 64),Z7405,(R u1 Z39 1)⟩,⟨Z1006,Z4088,Z1006,Z1006⟩,⟨Z1867,(R (R Z4989 u26 26) u90 90),Z1867,Z1867⟩,⟨(R u113 Z2521 113),(R Z6026 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3372,Z7583,(R u65 Z231 65)⟩,⟨Z1254,(R (R Z4446 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2025,Z5277,Z2025,Z2025⟩,⟨Z2681,(R Z6724 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z542 107),Z3602,(R Z7726 u64 64),(R u107 Z542 107)⟩,⟨Z1492,Z4701,Z1492,Z1492⟩,⟨Z2206,(R (R Z5596 u26 26) u90 90),Z2206,Z2206⟩,⟨(R u87 Z2820 87),(R Z6862 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z3818,Z7835,(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4848 u8 8),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),Z5709,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z2984 124),(R (R Z7021 u64 64) u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3234 u64 64),Z7447,(R u1 Z91 1)⟩,⟨Z1039,Z4214,Z1039,Z1039⟩,⟨Z1890,Z5027,Z1890,Z1890⟩,⟨(R u113 Z2553 113),Z6332,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3434,Z7618,(R (R Z324 u8 8) u23 23)⟩,⟨Z1365,Z4472,Z1365,Z1365⟩,⟨Z2060,(R (R Z5346 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2734,Z6784,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z592 80),Z3654,(R Z7758 u64 64),(R u80 Z592 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z4750 u8 8),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2229 107),(R (R Z5613 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2846,(R Z6894 u70 70),Z2846,Z2846⟩⟩,⟨⟨Z883,Z3861,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4868 u8 8),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2360 109),Z5746,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3042 107),Z7087,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z156,Z3292,(R Z7500 u64 64),Z156⟩,⟨(R u87 Z1083 87),Z4312,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1950,Z5206,Z1950,Z1950⟩,⟨(R u113 Z2605 113),Z6536,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3498,(R Z7656 u88 88),(R u80 Z388 80)⟩,⟨Z1397,Z4530,Z1397,Z1397⟩,⟨Z2088,Z5406,Z2088,Z2088⟩,⟨Z2770,Z6811,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3715,Z7782,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1573,(R Z4790 u8 8),Z1573,Z1573⟩,⟨(R u43 Z2247 43),(R (R Z5632 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2874,(R Z6951 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R Z958 u23 23),Z3906,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1774,(R Z4890 u8 8),Z1774,Z1774⟩,⟨(R Z2456 u64 64),Z5789,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3097 124),(R Z7144 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3147 109),Z7261,(R u65 Z26 65)⟩,⟨Z994,(R Z4020 u8 8),Z994,Z994⟩,⟨Z1840,(R (R (R Z4953 u22 22) u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2509 113),Z5976,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z3323,Z7541,Z190⟩,⟨(R u87 Z1193 87),(R (R Z4428 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1993 u70 70),Z5260,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u124 Z2662 124),Z6612,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z489,Z3560,(R (R Z7681 u64 64) u88 88),Z489⟩,⟨(R u124 Z1457 124),Z4616,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2155,(R Z5484 u22 22),Z2155,Z2155⟩,⟨Z2795,Z6849,Z2795,Z2795⟩⟩,⟨⟨(R Z748 u16 16),Z3773,Z7818,(R Z748 u16 16)⟩,⟨(R u87 Z1613 87),(R (R (R Z4833 u8 8) u26 26) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2311 45),Z5667,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u113 Z2937 113),(R Z7003 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3195,(R Z7423 u88 88),(R u1 Z43 1)⟩,⟨Z1017,Z4108,Z1017,Z1017⟩,⟨Z1876,Z5002,Z1876,Z1876⟩,⟨(R u49 Z2525 49),(R Z6070 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3378,Z7592,(R Z244 u70 70)⟩,⟨(R Z1279 u26 26),(R (R Z4451 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2043,Z5294,Z2043,Z2043⟩,⟨(R u49 Z2694 49),Z6733,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3615,Z7735,(R u107 Z554 107)⟩,⟨Z1503,Z4732,Z1503,Z1503⟩,⟨(R u43 Z2214 43),(R (R Z5600 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2827,Z6870,Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3826,(R Z7841 u64 64),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u80 Z1661 80),(R Z4852 u8 8),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 Z2328 109),Z5715,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2999,(R (R Z7030 u64 64) u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3239,Z7456,(R u65 Z116 65)⟩,⟨Z1062,Z4232,Z1062,Z1062⟩,⟨(R u45 Z1905 45),Z5038,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3460,(R Z7632 u64 64),(R u87 Z332 87)⟩,⟨Z1383,Z4484,Z1383,Z1383⟩,⟨Z2076,(R (R Z5351 u26 26) u90 90),Z2076,Z2076⟩,⟨Z2751,Z6790,Z2751,Z2751⟩⟩,⟨⟨Z599,Z3665,(R Z7767 u64 64),Z599⟩,⟨Z1547,(R Z4773 u8 8),Z1547,Z1547⟩,⟨(R u107 Z2234 107),(R (R Z5618 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2853,(R Z6902 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R Z907 u26 26),Z3874,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1744,(R Z4872 u8 8),Z1744,Z1744⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5763,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3082 124),(R Z7108 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u124 Z3297 124),(R Z7505 u88 88),(R Z164 u8 8)⟩,⟨Z1130,(R (R (R Z4320 u22 22) u26 26) u90 90),Z1130,Z1130⟩,⟨Z1961,(R (R Z5235 u26 26) u90 90),Z1961,Z1961⟩,⟨(R u113 Z2616 113),(R Z6568 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3505,(R Z7661 u88 88),(R u1 Z408 1)⟩,⟨Z1409,Z4536,Z1409,Z1409⟩,⟨Z2092,(R (R (R Z5431 u22 22) u26 26) u90 90),Z2092,Z2092⟩,⟨Z2774,(R Z6820 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u109 Z657 109),Z3733,Z7787,(R u109 Z657 109)⟩,⟨Z1579,(R Z4795 u8 8),Z1579,Z1579⟩,⟨(R u107 Z2270 107),(R (R Z5637 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2883,(R (R Z6974 u70 70) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u87 Z967 87),Z3970,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1780,(R Z4899 u8 8),Z1780,Z1780⟩,⟨(R (R Z2460 u16 16) u64 64),Z5810,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3101 124),Z7152,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37484 ok37484)

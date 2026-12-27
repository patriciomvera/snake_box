import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s24868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83567178874896) (lf 57349) (lf 57349)) (node (lf 1958055) (lf 1044951123436044330) (lf 1958055) (lf 1958055)) (node (lf 1990867) (lf 828752502127525924) (lf 1990867) (lf 1990867)) (lf 16980598971)) (node (node (lf 110511187370119) (lf 10603560990) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362543157) (lf 7674593206973476683784) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 140753058922600) (lf 1810635) (lf 1810635)) (lf 3522833)) (node (node (lf 117110136316053) (lf 123158993305676) (lf 117110136316053) (lf 117110136316053)) (node (lf 175926223028280) (lf 8781388846397831544844) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 8707664936990316838954) (lf 1990851) (lf 1990851)) (lf 3391821)) (node (node (lf 8191210140627843072142) (lf 8265096218100487585864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893197963) (lf 8707601871202370748430) (lf 13893197963) (lf 13893197963)) (node (lf 17114718443) (lf 140753864458356) (lf 17114718443) (lf 17114718443)) (lf 3441023))) (node (node (node (lf 1335435) (lf 109955994943504) (lf 1335435) (lf 1335435)) (node (lf 8929061900174174208146) (lf 134154580099188) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 1098969579281874982) (lf 729159) (lf 729159)) (lf 139104664527037)) (node (node (lf 11476787339) (lf 13690830888) (lf 11476787339) (lf 11476787339)) (node (lf 4362543129) (lf 1062952875280138248) (lf 4362543129) (lf 4362543129)) (node (lf 8389369933) (lf 846770199440212004) (lf 8389369933) (lf 8389369933)) (lf 3178789)) (node (node (lf 10671546503) (lf 918821190502809630) (lf 10671546503) (lf 10671546503)) (node (lf 125907840344261) (lf 1153019370537369612) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 8781713122063677227050) (lf 15638241477) (lf 15638241477)) (lf 3359067)) (node (node (lf 1351717) (lf 950360685840629772) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1062952875682791438) (lf 121509793800333) (lf 121509793800333)) (lf 2105581) (lf 1144021517937393688))) (node (node (node (lf 9463472261) (lf 98966247473176) (lf 9463472261) (lf 9463472261)) (node (lf 101716973740197) (lf 8559919828922833928200) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023623) (lf 1062947379332612146) (lf 2023623) (lf 2023623)) (lf 9445881521099734106334)) (node (node (lf 9961593089371192508422) (lf 102266661453876) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916399583387) (lf 6272532573176966791180) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 855787294299766820) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162419)) (node (node (lf 101715631349897) (lf 113254932676648) (lf 101715631349897) (lf 101715631349897)) (node (lf 8486430125394151096454) (lf 140750105968652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1098981675520393272) (lf 16577781927) (lf 16577781927)) (lf 3309929)) (node (node (lf 10847144904496058220550) (lf 950367283447365652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8191291231262545068174) (lf 765699907515662356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727329415253) (lf 13691805772))) (node (node (node (lf 10134560903) (lf 7822230218754297856024) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 103364831543304) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368585) (lf 130854501482606) (lf 14564368585) (lf 14564368585)) (lf 3293443)) (node (node (lf 10134659219) (lf 139650460008506) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 801728703997820940) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 8781695104366632828964) (lf 843877) (lf 843877)) (lf 3440961)) (node (node (lf 12550627475) (lf 7527172400960118521908) (lf 12550627475) (lf 12550627475)) (node (lf 119310502109321) (lf 801728704132038670) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 140750240579646) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408249)) (node (node (lf 90068884532266470469812234) (lf 17181179987) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396576851988690042896) (lf 6789203541226405904404) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9298262528114529304756) (lf 116561319460928)))) (node (node (node (node (lf 548875) (lf 360464) (lf 548875) (lf 548875)) (node (lf 16040419471) (lf 140751649718314) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632900) (lf 936838893184614436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315707)) (node (node (lf 109960357789828) (lf 109961766567966) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362543145) (lf 846770197561163784) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 1099009161700474990) (lf 2056403) (lf 2056403)) (lf 3375385)) (node (node (lf 954862087250813074) (lf 123159127523406) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 565315) (lf 7674593209172499939340) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8707691958588081111082) (lf 1876069) (lf 1876069)) (lf 3440975)) (node (node (lf 123156108132504) (lf 8265096221399022469198) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535388872717) (lf 8560036925811680657422) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 9002947964452679057476) (lf 1958119) (lf 1958119)) (lf 1335312))) (node (node (node (lf 7158066364012550996100) (lf 112155286831120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579221) (lf 1098994320709419076) (lf 31339638579221) (lf 31339638579221)) (node (lf 778263) (lf 103365502828586) (lf 778263) (lf 778263)) (lf 9445872513900345000124)) (node (node (lf 1155085) (lf 16912449576) (lf 1155085) (lf 1155085)) (node (lf 12416614552) (lf 8560145008904202862600) (lf 12416614552) (lf 12416614552)) (node (lf 14832804045) (lf 8781415881189735350308) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 10330573028832560988180) (lf 8264979101420431556638) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670172896167502018) (lf 7674674273965792755724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 855787295239290930) (lf 15906676901) (lf 15906676901)) (lf 3408225)) (node (node (lf 88253503491431971867082756) (lf 1062965519932293132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8117504253868195217548) (lf 8781532962685419290638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105553) (lf 1597480))) (node (node (node (lf 10000375941) (lf 112160387203096) (lf 10000375941) (lf 10000375941)) (node (lf 103915996995733) (lf 720654014831771656) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 103366442352696) (lf 1777753) (lf 1777753)) (lf 9408965512754617893054)) (node (node (lf 10671480967) (lf 113261777895476) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150620029098) (lf 8559928838321111941132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315920) (lf 1071960076413943844) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326259)) (node (node (lf 7969714099905612644488) (lf 139646432968744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 44535120437257) (lf 8707800028486463782924) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 8560172056890246201400) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244397)) (node (node (lf 57727112241189) (lf 122606553661476) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 882793497827508244) (lf 1712209) (lf 1712209)) (lf 68727329300565) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 900803493190172696) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 1071944681372106760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564270233) (lf 140750240350270) (lf 14564270233) (lf 14564270233)) (lf 3178761)) (node (node (lf 1220629) (lf 14227767360) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 1044923083876270092) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 1153052357497307172) (lf 876647) (lf 876647)) (lf 3178821)) (node (node (lf 34636696870935) (lf 9298086853637220974644) (lf 34636696870935) (lf 34636696870935)) (node (lf 8560262142083443769540) (lf 882793497424855054) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845590604) (lf 1098986073835339844) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3506553)) (node (node (lf 1053944578863022218) (lf 950360687451242532) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027448525) (lf 7674674278363839266836) (lf 14027448525) (lf 14027448525)) (lf 139654554599654) (lf 1135017070347386952)))) (node (node (node (node (lf 1138821) (lf 13422362640) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 1062965522482430002) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1098968479770247204) (lf 121510330671253) (lf 121510330671253)) (lf 1711436586065756252)) (node (node (lf 1006739467) (lf 123155906297886) (lf 1006739467) (lf 1006739467)) (node (lf 466969) (lf 7010591485112017682440) (lf 466969) (lf 466969)) (node (lf 2056347) (lf 846768000416923684) (lf 2056347) (lf 2056347)) (lf 3490073)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 7010528436916257636364) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1044938479052324906) (lf 7047258149) (lf 7047258149)) (lf 3244369)) (node (node (lf 303139) (lf 950360685572194312) (lf 303139) (lf 303139)) (node (lf 100344237589254090412032012) (lf 8560054940210190172174) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718415) (lf 8707908152260916215888) (lf 17114718415) (lf 17114718415)) (lf 109964249595920))) (node (node (node (lf 2483101701) (lf 918844280247222288) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412501) (lf 140753327775852) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827033) (lf 1062942981286101034) (lf 1827033) (lf 1827033)) (lf 2089087)) (node (node (lf 112159649513604) (lf 524332) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638576115755) (lf 8707800026287440527368) (lf 34638576115755) (lf 34638576115755)) (node (lf 778319) (lf 8707664933691781955620) (lf 778319) (lf 778319)) (lf 3227943)) (node (node (lf 84122774184073) (lf 1144001175226941470) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670172895966150788) (lf 9002839847275296391180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 8560226096787239862322) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539297)) (node (node (lf 88255274414894044026257412) (lf 950352989393338382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854109071898083468) (lf 9002947934765865107470) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691) (lf 13087703092))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573461) (lf 8559928836122088685576) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 1062950677867495480) (lf 5973385241) (lf 5973385241)) (lf 17249050849)) (node (node (lf 44531361898509) (lf 139650057355316) (lf 44531361898509) (lf 44531361898509)) (node (lf 9224227823600260169882) (lf 6051198665889813790732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622460577) (lf 8707718976887310499876) (lf 123709622460577) (lf 123709622460577)) (lf 3424567)) (node (node (lf 7969822190145161560200) (lf 98960341893164) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 99135164195684672269221896) (lf 1153049057351761932) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 8707908139066776682552) (lf 7449976939) (lf 7449976939)) (lf 3244399)) (node (node (lf 31338833158153) (lf 122607493185586) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 1071944682177413140) (lf 53331750412361) (lf 53331750412361)) (lf 139104664576181) (lf 17046986878))) (node (node (node (lf 40134925950983) (lf 7527172385566955733016) (lf 40134925950983) (lf 40134925950983)) (node (lf 4228325427) (lf 6789140484234552836104) (lf 4228325427) (lf 4228325427)) (node (lf 680011) (lf 1098986071956291652) (lf 680011) (lf 680011)) (lf 3244301)) (node (node (lf 83418980840614172431630340) (lf 112163608428616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341883) (lf 6125057699778824273932) (lf 8523341883) (lf 8523341883)) (node (lf 1925349) (lf 855787294433984550) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 10551960982613777367054) (lf 8265096210403906191418) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769480) (lf 6125057700878335901710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980484325) (lf 1098992670905106512) (lf 16980484325) (lf 16980484325)) (lf 3391869)) (node (node (lf 59926403915789) (lf 950352991003951142) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556937) (lf 1098981673104474132) (lf 123709085556937) (lf 123709085556937)) (lf 206715166064696) (lf 1008922877850550356)))) (node (node (node (node (lf 1138823) (lf 15033171984) (lf 1138823) (lf 1138823)) (node (lf 102816485367955) (lf 1062965522885083192) (lf 102816485367955) (lf 102816485367955)) (node (lf 8117540287063797563540) (lf 828753601639153702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139105067245757)) (node (node (lf 10403029131) (lf 12080021544) (lf 10403029131) (lf 10403029131)) (node (lf 3825639465) (lf 1153022668803866632) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 8781397866791225835556) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 10268893331) (lf 139654889193596) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 1153014972490792972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8707718980185845383210) (lf 7852564517) (lf 7852564517)) (lf 3490133)) (node (node (lf 1351843) (lf 1004417075240370184) (lf 1351843) (lf 1351843)) (node (lf 112713566560397) (lf 8560117990604973473806) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936145) (lf 9003083079038570184784) (lf 17248936145) (lf 17248936145)) (lf 10939990040))) (node (node (node (lf 4630618117) (lf 1135019264605519888) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 6272523563778688778248) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 828760198708920370) (lf 1728711) (lf 1728711)) (lf 141304358985919)) (node (node (lf 13691363460) (lf 14227767340) (lf 13691363460) (lf 13691363460)) (node (lf 138001528627387) (lf 8781695088973470040072) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827023) (lf 8560118002699601379364) (lf 1827023) (lf 1827023)) (lf 3244331)) (node (node (lf 88520954912905) (lf 918833285130780712) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503794375) (lf 936852085981970444) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 936852088934760504) (lf 7449927719) (lf 7449927719)) (lf 3309923)) (node (node (lf 125355399856260) (lf 950350790772703252) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929465358) (lf 8781713106670514438158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699) (lf 1335360))) (node (node (node (lf 2617319431) (lf 83567179005976) (lf 2617319431) (lf 2617319431)) (node (lf 101716973625493) (lf 7674512142180183867400) (lf 101716973625493) (lf 101716973625493)) (node (lf 729161) (lf 107764757299268) (lf 729161) (lf 729161)) (lf 3227907)) (node (node (lf 1225023080250851336) (lf 113262180548666) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 138551150198964) (lf 1153002877862707212) (lf 138551150198964) (lf 138551150198964)) (node (lf 8302034753247350751392) (lf 8781587017975575740452) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3506491)) (node (node (lf 3959676955) (lf 7822257255745224917044) (lf 3959676955) (lf 3959676955)) (node (lf 128106595147913) (lf 6051198666989325418510) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 1153055657374416952) (lf 16846282987) (lf 16846282987)) (lf 3277173)) (node (node (lf 1400875) (lf 129756533358700) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 7231862348601457147924) (lf 44535388905489) (lf 44535388905489)) (lf 1135041812513980628) (lf 4496818216))) (node (node (node (lf 40134926082057) (lf 9298077831044803428376) (lf 40134926082057) (lf 40134926082057)) (node (lf 1396149973103820822) (lf 8707601867903835865096) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 614427) (lf 1098992669026058320) (lf 614427) (lf 614427)) (lf 3293455)) (node (node (lf 117108257235091) (lf 138551887888456) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325179) (lf 7010501415318493364236) (lf 17114325179) (lf 17114325179)) (node (lf 1925351) (lf 140750106181670) (lf 1925351) (lf 1925351)) (lf 3424585)) (node (node (lf 105014166282383) (lf 1135019264605519936) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893214411) (lf 846766899428884494) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 1071986466303623276) (lf 1957999) (lf 1957999)) (lf 3506557)) (node (node (lf 1400975) (lf 116011094589482) (lf 1400975) (lf 1400975)) (node (lf 1008921229322191048) (lf 9003074038853966594068) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523833403) (lf 1135030264486920288))))) (node (node (node (node (node (lf 155653) (lf 1134990677302771728) (lf 155653) (lf 155653)) (node (lf 1564815) (lf 1062965521945559082) (lf 1564815) (lf 1564815)) (node (lf 1728659) (lf 103365100175396) (lf 1728659) (lf 1728659)) (lf 17114816755)) (node (node (lf 110511187370117) (lf 98966650126366) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639465) (lf 8560036922513145774088) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 1071986464424575084) (lf 2056413) (lf 2056413)) (lf 3178773)) (node (node (lf 117110136283269) (lf 138552156323916) (lf 117110136283269) (lf 117110136283269)) (node (lf 21475369022) (lf 1153011673955860492) (lf 21475369022) (lf 21475369022)) (node (lf 1990819) (lf 846777896424374314) (lf 1990819) (lf 1990819)) (lf 3457357)) (node (node (lf 8191210140077751713934) (lf 9298086866831360507980) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8634004080183119200394) (lf 8781388847497343172622) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958123) (lf 7674728344649111994430) (lf 1958123) (lf 1958123)) (lf 3473791))) (node (node (node (lf 1597579) (lf 98960341893136) (lf 1597579) (lf 1597579)) (node (lf 1089973376418857106) (lf 17181597884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729111) (lf 140748629737510) (lf 729111) (lf 729111)) (lf 139104127525053)) (node (node (lf 13624270987) (lf 13825065000) (lf 13624270987) (lf 13624270987)) (node (lf 3825541145) (lf 1098981672299167752) (lf 3825541145) (lf 3825541145)) (node (lf 15101305045) (lf 7010528450110397169700) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 1253401) (lf 927828389891768350) (lf 1253401) (lf 1253401)) (node (lf 112713432342661) (lf 846777894411108364) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 1153051258388316202) (lf 15638241445) (lf 15638241445)) (lf 3391835)) (node (node (lf 29140078370853) (lf 116011094343692) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886822541) (lf 1098981672701820942) (lf 130305886822541) (lf 130305886822541)) (lf 1941713) (lf 10940039198))) (node (node (node (lf 10000343173) (lf 102264782405656) (lf 10000343173) (lf 10000343173)) (node (lf 101716973740181) (lf 8707493781512778776584) (lf 101716973740181) (lf 101716973740181)) (node (lf 1630359) (lf 1071954578587369522) (lf 1630359) (lf 1630359)) (lf 9445881521099733975230)) (node (node (lf 9961593097067841052678) (lf 12080119860) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 138001394393259) (lf 6789041407241773760524) (lf 138001394393259) (lf 138001394393259)) (node (lf 12986944728738600517712) (lf 936852087592583204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195187)) (node (node (lf 119309428072601) (lf 116553870213160) (lf 119309428072601) (lf 119309428072601)) (node (lf 1646665) (lf 8707718963693170966540) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 140750106329144) (lf 15503777959) (lf 15503777959)) (lf 3342697)) (node (node (lf 126455045701766) (lf 1062965520469164052) (lf 126455045701766) (lf 126455045701766)) (node (lf 8781650092566125297806) (lf 801728704534691860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389566549) (lf 13826023502))) (node (node (node (lf 11208302727) (lf 837753097870065688) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460757) (lf 936836692550746120) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 134153036365940) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 10403094675) (lf 13422362688) (lf 10403094675) (lf 10403094675)) (node (lf 4362592315) (lf 828750301762093068) (lf 4362592315) (lf 4362592315)) (node (lf 876645) (lf 1153049058962374692) (lf 876645) (lf 876645)) (lf 3506497)) (node (node (lf 12550627467) (lf 7822320306140008218676) (lf 12550627467) (lf 12550627467)) (node (lf 128106595131529) (lf 828750301896310798) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 936856487249707076) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 10994736881380117200906) (lf 17181696160) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396644407632502259728) (lf 846774596413046804) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1135041811574325428) (lf 138551552344128)))) (node (node (node (node (lf 548883) (lf 12080021520) (lf 548883) (lf 548883)) (node (lf 16040386703) (lf 116011094655026) (lf 16040386703) (lf 16040386703)) (node (lf 102762089264516544363790356) (lf 1044925284241702948) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846250171)) (node (node (lf 109961364447366) (lf 112160789856286) (lf 109961364447366) (lf 109961364447366)) (node (lf 4362543129) (lf 7674611221371986198536) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 140753864228980) (lf 1728667) (lf 1728667)) (lf 3408153)) (node (node (lf 7822230218758660702340) (lf 138552290541646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 581699) (lf 6567806579146423091212) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1153022671085568042) (lf 7315726437) (lf 7315726437)) (lf 3457359)) (node (node (lf 15033704606) (lf 950349690455752712) (lf 15033704606) (lf 15033704606)) (node (lf 59928820162573) (lf 6789167509130851991566) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718415) (lf 1153035866970128452) (lf 17114718415) (lf 17114718415)) (lf 1597456))) (node (node (node (lf 1089541) (lf 113254932676624) (lf 1089541) (lf 1089541)) (node (lf 64325255864371) (lf 140751649931332) (lf 64325255864371) (lf 64325255864371)) (node (lf 581655) (lf 882798996190953514) (lf 581655) (lf 581655)) (lf 9445872513899808129212)) (node (node (lf 42334217707533) (lf 17046683688) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515672) (lf 7674728314962298044424) (lf 1515672) (lf 1515672)) (node (lf 16980353237) (lf 1153014974101405732) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 10330573028832560988168) (lf 9371783745845017919518) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7822338331541218279556) (lf 8560117989505461846028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 936852088532107314) (lf 16443547845) (lf 16443547845)) (lf 3440993)) (node (node (lf 88255274414894044227608610) (lf 1098994316951322636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8707800064226900869260) (lf 8560226076996030562318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1153052362330144976) (lf 1335340))) (node (node (node (lf 11074117765) (lf 113259898847256) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460787) (lf 6051171642093026263048) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288981) (lf 855785095008075832) (lf 6510288981) (lf 6510288981)) (lf 17249067261)) (node (node (lf 13892837519) (lf 116560312827956) (lf 13892837519) (lf 13892837519)) (node (lf 9224227824150620029082) (lf 8707502790911056789516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890961569) (lf 1098981674178215972) (lf 123709890961569) (lf 123709890961569)) (lf 3391797)) (node (node (lf 7969822190145161576596) (lf 927851479636181032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729259970569) (lf 8781587004781436207116) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 8560226100085774745656) (lf 15638257865) (lf 15638257865)) (lf 3309933)) (node (node (lf 31338833174537) (lf 116009886548010) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523156041) (lf 936836693356052500) (lf 44535523156041) (lf 44535523156041)) (lf 68727329169461) (lf 15033983072))) (node (node (node (lf 13356032135) (lf 954846689523925016) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 1098966279136378888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 1044942876427747396) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 46732801155093) (lf 15033172032) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523358271) (lf 1062937482385784844) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 6789167522324991524902) (lf 942187) (lf 942187)) (lf 3195205)) (node (node (lf 10551960965571011592206) (lf 9298167918430513791028) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7969930299079227113608) (lf 1044923084010487822) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429720636300764741676) (lf 140750643232836) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3187075)) (node (node (lf 24741897609229) (lf 116011094540324) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 8707691946493453205524) (lf 123709085573321) (lf 123709085573321)) (lf 7852597305) (lf 927853686511222860)))) (node (node (node (node (lf 1204357) (lf 13690830864) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 116011094704184) (lf 3959857203) (lf 3959857203)) (node (lf 134705007206549) (lf 140748495519780) (lf 134705007206549) (lf 134705007206549)) (lf 1711436586065690716)) (node (node (lf 2885787659) (lf 138549069316126) (lf 2885787659) (lf 2885787659)) (node (lf 35737953542185) (lf 7674674271766769500168) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 7674593222366639472676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522841)) (node (node (lf 2080579607) (lf 139652204838996) (lf 2080579607) (lf 2080579607)) (node (lf 1613893) (lf 7674611223571009454092) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1062952877561839658) (lf 7315693637) (lf 7315693637)) (lf 3375445)) (node (node (lf 319523) (lf 116011094310920) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947084) (lf 8781415869095107444750) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960209) (lf 8781695128555888640080) (lf 16040960209) (lf 16040960209)) (lf 112163272884240))) (node (node (node (lf 4630585349) (lf 1135017065582231568) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 140753864646772) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777863) (lf 1071950180540858410) (lf 1777863) (lf 1777863)) (lf 1720444884832075870)) (node (node (lf 112159649513604) (lf 13422362668) (lf 112159649513604) (lf 112159649513604)) (node (lf 11585104751532957909018) (lf 8781587002582412951560) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1040479) (lf 846777896021721124) (lf 1040479) (lf 1040479)) (lf 3326247)) (node (node (lf 101715094462613) (lf 98959536521256) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630279) (lf 1153022669072302092) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9003074055346641010738) (lf 1892455) (lf 1892455)) (lf 3162467)) (node (node (lf 125906229436549) (lf 116011094360078) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 1153035863346249742) (lf 1695823) (lf 1695823)) (lf 16443662515) (lf 12482723875))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447589) (lf 8781289765007005958152) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 1098979474886524984) (lf 6510288969) (lf 6510288969)) (lf 141304291885280)) (node (node (lf 44531361898505) (lf 12482773050) (lf 44531361898505) (lf 44531361898505)) (node (lf 139100906021045) (lf 6789068428839538032652) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345441441) (lf 1153029267752779812) (lf 141302345441441) (lf 141302345441441)) (lf 3359035)) (node (node (lf 1269787) (lf 918833285130780716) (lf 1269787) (lf 1269787)) (node (lf 99135754527523827993837576) (lf 1153051256375050252) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742763) (lf 8781695115361749106744) (lf 7315742763) (lf 7315742763)) (lf 3285391)) (node (node (lf 57728185999397) (lf 14161510560) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523123217) (lf 1098966279941685268) (lf 44535523123217) (lf 44535523123217)) (lf 139104664461525) (lf 17047249022))) (node (node (node (lf 22541666230281) (lf 7822320290746845429784) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825623079) (lf 846766899026231304) (lf 3825623079) (lf 3825623079)) (node (lf 1007699) (lf 140750643003460) (lf 1007699) (lf 1007699)) (lf 3162383)) (node (node (lf 10182981059645083369476) (lf 113263120072776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823216705567) (lf 6567779557548658819084) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 936852087726800934) (lf 1990885) (lf 1990885)) (lf 3342661)) (node (node (lf 88521357615247) (lf 954873077803057216) (lf 88521357615247) (lf 88521357615247)) (node (lf 8560262142083443753096) (lf 6272631653468280750094) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676941) (lf 140751448539216) (lf 15906676941) (lf 15906676941)) (lf 3416479)) (node (node (lf 1351104630041640972) (lf 116011094556710) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432137) (lf 140750106034196) (lf 14027432137) (lf 14027432137)) (lf 2056315) (lf 1135023667417153620)))) (node (node (node (node (lf 1204359) (lf 16912449552) (lf 1204359) (lf 1204359)) (node (lf 837768498751226002) (lf 116011631607876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834406036) (lf 103365234393126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139105067180221)) (node (node (lf 11476770955) (lf 12482723880) (lf 11476770955) (lf 11476770955)) (node (lf 3825639449) (lf 882808890184990728) (lf 3825639449) (lf 3825639449)) (node (lf 8389402717) (lf 1153012775078117412) (lf 8389402717) (lf 8389402717)) (lf 3473695)) (node (node (lf 10671562903) (lf 86865713889310) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 6789203536828359393292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 8560226092389193351210) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 1368227) (lf 950340894631034892) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 855787292823371790) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105583) (lf 8781713156148537688168) (lf 2105583) (lf 2105583)) (lf 13087473688))) (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (node (lf 11363446580124630417428) (lf 6789032397843495747592) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023635) (lf 103366039699506) (lf 2023635) (lf 2023635)) (lf 141304358953199)) (node (node (lf 1171471) (lf 15033172012) (lf 1171471) (lf 1171471)) (node (lf 103916399648939) (lf 1153051256106614792) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089183) (lf 8707691955289546227748) (lf 2089183) (lf 2089183)) (lf 3260715)) (node (node (lf 101715631349909) (lf 954862082686615592) (lf 101715631349909) (lf 101715631349909)) (node (lf 13490512007) (lf 1062952875548573708) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 1044938479991849016) (lf 16577798375) (lf 16577798375)) (lf 3342691)) (node (node (lf 1026919682161262724) (lf 950352989795991572) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100949364644900102929432590) (lf 9003083042754686468110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224480056519836713138) (lf 1597504))) (node (node (node (lf 2617368583) (lf 954846689523728408) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 738678308946083848) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 114361827065936) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 1225023080250834952) (lf 116560715481146) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16912982202) (lf 738678309214519308) (lf 16912982202) (lf 16912982202)) (node (lf 9445746397716005191840) (lf 9002947946860493013028) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3350935)) (node (node (lf 10671579283) (lf 8264979113515059462196) (lf 10671579283) (lf 10671579283)) (node (lf 128107132035269) (lf 8781316789903305113614) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 936853188714823742) (lf 16040943819) (lf 16040943819)) (lf 3309941)) (node (node (lf 10994520700901422022666) (lf 129757338665068) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 53331750395921) (lf 7674584206371291693076) (lf 53331750395921) (lf 53331750395921)) (lf 1135041812513980596) (lf 123158389325864))) (node (node (node (lf 79790579942186610048679940) (lf 9298086838244058185752) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1396146674166186006) (lf 8781388844198808289288) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1007643) (lf 140751448309840) (lf 1007643) (lf 1007643)) (lf 3326223)) (node (node (lf 117110136283283) (lf 139651399532616) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551866527) (lf 7231862344203410636812) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 8560226090190170095654) (lf 1990887) (lf 1990887)) (lf 3457353)) (node (node (lf 8191075032088930599054) (lf 1135023662652096576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15772262603) (lf 7010501416418004992014) (lf 15772262603) (lf 15772262603)) (node (lf 13503584176538450182222) (lf 1099008064067895404) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3359103)) (node (node (lf 1958059) (lf 950363986388828202) (lf 1958059) (lf 1958059)) (node (lf 696403) (lf 747687708834709540) (lf 696403) (lf 696403)) (lf 17114833147) (lf 1144037463741677664))))) (node (node (node (node (node (lf 548869) (lf 10603446288) (lf 548869) (lf 548869)) (node (lf 1958079) (lf 1071972721200316458) (lf 1958079) (lf 1958079)) (node (lf 1744981) (lf 855774099891798052) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 83572078723204) (lf 102265185058846) (lf 83572078723204) (lf 83572078723204)) (node (lf 3825639449) (lf 8781397851398063046664) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 1099008062188847212) (lf 1810587) (lf 1810587)) (lf 3277077)) (node (node (lf 810731505810817156) (lf 139651667968076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926223028280) (lf 6789149493632830849036) (lf 175926223028280) (lf 175926223028280)) (node (lf 1597603) (lf 7231952432688632627242) (lf 1597603) (lf 1597603)) (lf 3490125)) (node (node (lf 123705863954585) (lf 9298113888429124780108) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679437) (lf 9002749776382260445198) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 1153035866567475262) (lf 17114718439) (lf 17114718439)) (lf 3506559))) (node (node (node (lf 1335443) (lf 1135006070465789968) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 950373883738456132) (lf 1482805) (lf 1482805)) (node (lf 680007) (lf 801734202898137130) (lf 680007) (lf 680007)) (lf 9445872513900345131228)) (node (node (lf 11476885643) (lf 14227767336) (lf 11476885643) (lf 11476885643)) (node (lf 12416614552) (lf 140750105935880) (lf 12416614552) (lf 12416614552)) (node (lf 15101305037) (lf 7674611236765148987428) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 31337759285257) (lf 6862999530218191224862) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377247941) (lf 7010591487311040937996) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 846777896961245234) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 55528894308389) (lf 950367282910494732) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306960629901) (lf 140750105985038) (lf 130306960629901) (lf 130306960629901)) (lf 2105577) (lf 13087522846))) (node (node (node (lf 11074084997) (lf 10201071640) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025331) (lf 8781280757807751200776) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023575) (lf 1098976176351641650) (lf 2023575) (lf 2023575)) (lf 9445881521099197104318)) (node (node (lf 10671480971) (lf 109963242962996) (lf 10671480971) (lf 10671480971)) (node (lf 105015911276715) (lf 846754804666581004) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348696) (lf 1044938478649671716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227955)) (node (node (lf 119309428007049) (lf 123151745286184) (lf 119309428007049) (lf 119309428007049)) (node (lf 40136939708425) (lf 1153029266142167052) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 7231979461982978293816) (lf 1908841) (lf 1908841)) (lf 3178861)) (node (node (lf 31338833174565) (lf 140751649538068) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 828750302298963988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389566517) (lf 14228414548))) (node (node (node (lf 13355786375) (lf 7527109335172172431384) (lf 13355786375) (lf 13355786375)) (node (lf 134702322458773) (lf 1044923083607834632) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 17181409440) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 12013707411) (lf 13690830912) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 103364831576076) (lf 35738356244511) (lf 35738356244511)) (node (lf 942181) (lf 8781713118765142343716) (lf 942181) (lf 942181)) (lf 3522881)) (node (node (lf 837756402512576650) (lf 9298059832039456702516) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128107132035209) (lf 103364831592462) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478765) (lf 1044942878306795588) (lf 68726792478765) (lf 68726792478765)) (lf 3449251)) (node (node (lf 12550758539) (lf 950350791846445092) (lf 12550758539) (lf 12550758539)) (node (lf 114912858317001) (lf 8707664924895688933396) (lf 114912858317001) (lf 114912858317001)) (lf 17114783987) (lf 918844288233209928)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583311) (lf 950367285460631602) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632852) (lf 1062939682751217700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072701)) (node (node (lf 109961364447364) (lf 113260301500446) (lf 109961364447364) (lf 109961364447364)) (node (lf 532537) (lf 7674647250169005228040) (lf 532537) (lf 532537)) (node (lf 2056395) (lf 6272640672762163413028) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 954862087049461892) (lf 139651802185806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 6789167508031340363788) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 855787294702420010) (lf 7852597349) (lf 7852597349)) (lf 3539279)) (node (node (lf 123156108132504) (lf 950352988990685192) (lf 123156108132504) (lf 123156108132504)) (node (lf 59928551661581) (lf 846770197963816974) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089199) (lf 1153051260133146692) (lf 2089199) (lf 2089199)) (lf 10939269136))) (node (node (node (lf 872488965) (lf 138546787123216) (lf 872488965) (lf 872488965)) (node (lf 29140480991253) (lf 1062965524495695952) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617996333166321254422) (lf 936842191719497770) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 9335178535360133824700)) (node (node (lf 9887797105876965343236) (lf 12080021548) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416614552) (lf 1153029265873731592) (lf 12416614552) (lf 12416614552)) (node (lf 16980353229) (lf 846774597486788644) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 954849988058808350) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412634141899923931268) (lf 8707691942095406694412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1098981675117740082) (lf 16443547813) (lf 16443547813)) (lf 3490145)) (node (node (lf 88255274378863047984037892) (lf 140751649472524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132620) (lf 8707800029585975410702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1990771) (lf 1597484))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 6124958618387998687240) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 882806692772347960) (lf 5973385289) (lf 5973385289)) (lf 141304359002337)) (node (node (lf 927828394254614662) (lf 123157382692916) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9224227824150619963546) (lf 8781289767206029213708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890896033) (lf 140750106165284) (lf 123709890896033) (lf 123709890896033)) (lf 3359031)) (node (node (lf 7969822186296669536392) (lf 954875276826345512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729796874249) (lf 1153035863212032012) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 8781587028970692018232) (lf 15638241481) (lf 15638241481)) (lf 3342701)) (node (node (lf 57728185999399) (lf 122606956314666) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412365) (lf 1044923084413141012) (lf 53331750412365) (lf 53331750412365)) (lf 112434676543674628493180980) (lf 16912769148))) (node (node (node (lf 7305658333200028598407) (lf 1134990677303099416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857884217955877012) (lf 140748226887688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007709) (lf 1062957274937262148) (lf 1007709) (lf 1007709)) (lf 3293449)) (node (node (lf 10182836929063844724740) (lf 16912449600) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823350956063) (lf 1098966279404814348) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 846777896155938854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)) (node (node (lf 10551960982613777399830) (lf 1144016568389730362) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560226109437932765320) (lf 1062937482520002574) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016824868412175078228012) (lf 1062963873886077008) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3219847)) (node (node (lf 59926403964965) (lf 140751649669156) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448521) (lf 936852086518841364) (lf 14027448521) (lf 14027448521)) (lf 206715971502168) (lf 1008918479804039244)))) (node (node (node (node (lf 1335429) (lf 13825064976) (lf 1335429) (lf 1335429)) (node (lf 3557187603) (lf 950367285863284792) (lf 3557187603) (lf 3557187603)) (node (lf 134704470204565) (lf 765703206855852070) (lf 134704470204565) (lf 134704470204565)) (lf 1711436585663037532)) (node (node (lf 2885804043) (lf 139648580960286) (lf 2885804043) (lf 2885804043)) (node (lf 35737953542169) (lf 8560117987306438590472) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 8560036937906308562980) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 204823) (lf 138553498501216) (lf 204823) (lf 204823)) (node (lf 46734412161093) (lf 8560054939110678544396) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1098981674580869162) (lf 7315693605) (lf 7315693605)) (lf 3391829)) (node (node (lf 352291) (lf 855758701561626632) (lf 352291) (lf 352291)) (node (lf 114912724082885) (lf 846777894545326094) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 8781713142954398154832) (lf 1958125) (lf 1958125)) (lf 123158389325840))) (node (node (node (lf 1409392645) (lf 1144024264971190288) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 720652915320127496) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023641) (lf 1098971778305130538) (lf 2023641) (lf 2023641)) (lf 1720444884831944766)) (node (node (lf 13691363466) (lf 13690830892) (lf 13691363466) (lf 13691363466)) (node (lf 105016045559987) (lf 9002947931467330224136) (lf 105016045559987) (lf 105016045559987)) (node (lf 778271) (lf 7231952429390097743908) (lf 778271) (lf 778271)) (lf 3162411)) (node (node (lf 101715631349911) (lf 4295327784) (lf 101715631349911) (lf 101715631349911)) (node (lf 5302198343) (lf 855787292689154060) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 855787295641944120) (lf 7449944167) (lf 7449944167)) (lf 3195235)) (node (node (lf 98967120789636) (lf 116009215361044) (lf 98967120789636) (lf 98967120789636)) (node (lf 61028331806735) (lf 8707908115977032499214) (lf 61028331806735) (lf 61028331806735)) (lf 16846348531) (lf 12483584058))) (node (node (node (lf 1105927) (lf 6862900447727854010392) (lf 1105927) (lf 1105927)) (node (lf 103916265447573) (lf 720657313366704136) (lf 103916265447573) (lf 103916265447573)) (node (lf 794713) (lf 140749837697080) (lf 794713) (lf 794713)) (lf 3162371)) (node (node (lf 44531361882121) (lf 109963645616186) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685099188) (lf 846758103201513484) (lf 12685099188) (lf 12685099188)) (node (lf 141302345375905) (lf 8560226089090658467876) (lf 141302345375905) (lf 141302345375905)) (lf 3391803)) (node (node (lf 2080595987) (lf 918844280247222316) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527527676485877768) (lf 1153055654421626892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 9003074058645175894072) (lf 7449960491) (lf 7449960491)) (lf 3342703)) (node (node (lf 57727112224777) (lf 14966816928) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412305) (lf 140748226986004) (lf 53331750412305) (lf 53331750412305)) (lf 139104664461493) (lf 4295295011))) (node (node (node (lf 40133852274697) (lf 9298059816646293913624) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228325415) (lf 7674584199774221926408) (lf 4228325415) (lf 4228325415)) (node (lf 679963) (lf 1062963872007028816) (lf 679963) (lf 679963)) (lf 3211535)) (node (node (lf 10182981059645284720644) (lf 116561655005256) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8523341855) (lf 6789140486433576091660) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 1044938478783889446) (lf 1876163) (lf 1876163)) (lf 3375433)) (node (node (lf 105014166282395) (lf 1135017065582231616) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663051) (lf 6567779558648170446862) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 1062977068025610344) (lf 16980484301) (lf 16980484301)) (lf 3441021)) (node (node (lf 1400999) (lf 950357389318963242) (lf 1400999) (lf 1400999)) (node (lf 15101206733) (lf 1153029266679037972) (lf 15101206733) (lf 15101206733)) (lf 8523849851) (lf 1144030866671910996)))) (node (node (node (node (lf 1597575) (lf 17046683664) (lf 1597575) (lf 1597575)) (node (lf 1089973376486105250) (lf 127557510332520) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 9002984002601856041108) (lf 882796797167697958) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304224719037)) (node (node (lf 13624254603) (lf 524328) (lf 13624254603) (lf 13624254603)) (node (lf 35737953443865) (lf 936852085713534984) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 6567806592340562624548) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 10268893319) (lf 900806791724859422) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 846774595876175884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 8781587021274110623786) (lf 15906709733) (lf 15906709733)) (lf 3424599)) (node (node (lf 1400995) (lf 950352989259120652) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 936852086116188174) (lf 114912724033677) (lf 114912724033677)) (lf 1958097) (lf 1008913529116033048))) (node (node (node (lf 4630683653) (lf 10200875032) (lf 4630683653) (lf 4630683653)) (node (lf 11363716797751741530148) (lf 846753704886501384) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1728663) (lf 936846589766008882) (lf 1728663) (lf 1728663)) (lf 141304358953151)) (node (node (lf 43432789811215) (lf 16912449580) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916399648923) (lf 6051171644292049518604) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826975) (lf 8781478931584518651940) (lf 1826975) (lf 1826975)) (lf 3309867)) (node (node (lf 101715094446217) (lf 109955995140136) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503843527) (lf 1071960074803331084) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1062952878501363768) (lf 15638257863) (lf 15638257863)) (lf 3178857)) (node (node (lf 1026919682161262724) (lf 950360686377500692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131405532717199) (lf 738678309751390228) (lf 131405532717199) (lf 131405532717199)) (lf 2007157) (lf 13423370312))) (node (node (node (lf 4764852231) (lf 810731500105793560) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025301) (lf 765699906710355976) (lf 134702591025301) (lf 134702591025301)) (node (lf 729113) (lf 127555966599272) (lf 729113) (lf 729113)) (lf 3260675)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 138551150198964) (lf 747685508469276684) (lf 138551150198964) (lf 138551150198964)) (node (lf 9445746397716005126304) (lf 1153035864822644772) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375425)) (node (node (lf 10671579275) (lf 954862082686713908) (lf 10671579275) (lf 10671579275)) (node (lf 114912455598217) (lf 738678309348737038) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 1062953978281427006) (lf 16846250155) (lf 16846250155)) (lf 3252619)) (node (node (lf 10994736881380184383522) (lf 134154579869812) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 53331750363153) (lf 1153011674492731412) (lf 53331750363153) (lf 53331750363153)) (lf 1135041812513849524) (lf 109964249595968))) (node (node (node (lf 79791760533807327459983364) (lf 9298113859841822457880) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1396149973103722518) (lf 1153011673687425032) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 104576584825608356753915930) (lf 1062977066146562152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375377)) (node (node (lf 99516071190661) (lf 113263388508236) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325151) (lf 7674584201973245181964) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 8781695105466144456742) (lf 1892547) (lf 1892547)) (lf 3539273)) (node (node (lf 8191210140627843104918) (lf 7822338331533634011208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758980235) (lf 7674584203072756809742) (lf 13758980235) (lf 13758980235)) (node (lf 1648386740300103782) (lf 140753327587436) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3383707)) (node (node (lf 1564839) (lf 950367284923760682) (lf 1564839) (lf 1564839)) (node (lf 1745107) (lf 765702107344224292) (lf 1745107) (lf 1745107)) (lf 16980599027) (lf 1144052856904466556))))) (node (node (node (node (node (lf 90119) (lf 327696) (lf 90119) (lf 90119)) (node (lf 1958031) (lf 1098994318964588586) (lf 1958031) (lf 1958031)) (node (lf 64327135043605) (lf 882795697656070180) (lf 64327135043605) (lf 64327135043605)) (lf 17114816699)) (node (node (lf 900803497552822404) (lf 10603724830) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 466997) (lf 6789167505832317108232) (lf 466997) (lf 466997)) (node (lf 1728715) (lf 140753327358060) (lf 1728715) (lf 1728715)) (lf 3293461)) (node (node (lf 954846693886673028) (lf 116562057658446) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 21475369016) (lf 846767998806310924) (lf 21475369016) (lf 21475369016)) (node (lf 8929278100447367282850) (lf 8560118005998136262698) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 10805821592) (lf 9372081008709192351820) (lf 10805821592) (lf 10805821592)) (node (lf 59928820162629) (lf 7674593210272011567118) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 8781587035567761784900) (lf 16040911055) (lf 16040911055)) (lf 3539327))) (node (node (node (lf 1597587) (lf 109955995140112) (lf 1597587) (lf 1597587)) (node (lf 31339638579237) (lf 1062965523690389572) (lf 31339638579237) (lf 31339638579237)) (node (lf 679959) (lf 828755800662409258) (lf 679959) (lf 679959)) (lf 9445872513900345131196)) (node (node (lf 13624500363) (lf 15033172008) (lf 13624500363) (lf 13624500363)) (node (lf 1515700) (lf 7674701293364533772296) (lf 1515700) (lf 1515700)) (node (lf 16980386013) (lf 8560054952304818077732) (lf 16980386013) (lf 16980386013)) (lf 3260709)) (node (node (lf 10330428896601853558792) (lf 837756396404949022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111747289221) (lf 7231952416195958210572) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 8707691962986127622194) (lf 15906676933) (lf 15906676933)) (lf 3375457)) (node (node (lf 55528088969221) (lf 950373879980359692) (lf 55528088969221) (lf 55528088969221)) (node (lf 8707854109071898132676) (lf 7674728318260832927758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1908945) (lf 1335336))) (node (node (node (lf 13221568645) (lf 109961363914776) (lf 13221568645) (lf 13221568645)) (node (lf 103915996995749) (lf 1152998479547695112) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002143725928598) (lf 140749435043890) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9445881518900173848766)) (node (node (lf 113810124955787) (lf 112162266251316) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010609527555859234970) (lf 7674485122781442850828) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348688) (lf 1062952877159186468) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277107)) (node (node (lf 6789122479188201341064) (lf 138546787123240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 57729796874309) (lf 8560226075896518934540) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 7674701319752812838968) (lf 7047028777) (lf 7047028777)) (lf 3195245)) (node (node (lf 22542605918217) (lf 116009483894820) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 103364831641620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852433461) (lf 14228676692))) (node (node (node (lf 13355835527) (lf 8264979098121896673304) (lf 13355835527) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 1062937482117349384) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272217) (lf 1098982773421408318) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 13825065024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 882793497290637324) (lf 69823350956091) (lf 69823350956091)) (node (lf 827459) (lf 1153051257985663012) (lf 827459) (lf 827459)) (lf 3547567)) (node (node (lf 1302559) (lf 9298077846437966217268) (lf 1302559) (lf 1302559)) (node (lf 128107668906121) (lf 855771899660582926) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 1062957276816310340) (lf 68726792233005) (lf 68726792233005)) (lf 3473785)) (node (node (lf 15772115115) (lf 950352990869733412) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573325) (lf 846777894947979284) (lf 123709085573325) (lf 123709085573325)) (lf 17114783975) (lf 927851487487967304)))) (node (node (node (node (lf 1106053) (lf 524304) (lf 1106053) (lf 1106053)) (node (lf 1071961176328683662) (lf 1044951123972915250) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 119311307415701) (lf 1071946882005975076) (lf 119311307415701) (lf 119311307415701)) (lf 14020088513050675347548)) (node (node (lf 1138699) (lf 116558836432926) (lf 1138699) (lf 1138699)) (node (lf 466985) (lf 846777894142672904) (lf 466985) (lf 466985)) (node (lf 1663131) (lf 6789149506826970382372) (lf 1663131) (lf 1663131)) (lf 3473689)) (node (node (lf 954862087250813060) (lf 123159530176596) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1630403) (lf 846770197829599244) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 936852087995236394) (lf 7047258181) (lf 7047258181)) (lf 3178833)) (node (node (lf 15033704600) (lf 950357387037261832) (lf 15033704600) (lf 15033704600)) (node (lf 100344827939109294114947140) (lf 7674611224670521081870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958095) (lf 1153055658179723332) (lf 1958095) (lf 1958095)) (lf 13086752784))) (node (node (node (lf 1409359877) (lf 139646432968720) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412517) (lf 1099008065611399276) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777875) (lf 1044928582776586282) (lf 1777875) (lf 1777875)) (lf 9445872510601273245884)) (node (node (lf 9463480452) (lf 12482723884) (lf 9463480452) (lf 9463480452)) (node (lf 1531963) (lf 8560226073697495678984) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 7674647265562168016932) (lf 794719) (lf 794719)) (lf 3211559)) (node (node (lf 88520954929301) (lf 1134993975837982750) (lf 88520954929301) (lf 88520954929301)) (node (lf 8412670170696942895236) (lf 8781478918390379118604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 140750106279986) (lf 15369543845) (lf 15369543845)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 950349690858405902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854107422429315212) (lf 8781587005880947834894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679219) (lf 12080930868))) (node (node (node (lf 11074183301) (lf 123155503644696) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573477) (lf 7674485120582419595272) (lf 134702322573477) (lf 134702322573477)) (node (lf 729173) (lf 1044936279357980728) (lf 729173) (lf 729173)) (lf 17249067233)) (node (node (lf 9346855575561) (lf 138550545711156) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224218816401005428890) (lf 720657313635139596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345474209) (lf 7674701308757696561188) (lf 141302345474209) (lf 141302345474209)) (lf 3408183)) (node (node (lf 7969822190145161576584) (lf 1144027563506122792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 99135754527527676485877828) (lf 8707908114877520871436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542600) (lf 1153035866164822072) (lf 128108541542600) (lf 128108541542600)) (lf 3162479)) (node (node (lf 57727112241161) (lf 116010423418930) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523155985) (lf 1062937482922655764) (lf 44535523155985) (lf 44535523155985)) (lf 139104664576213) (lf 16913031292))) (node (node (node (lf 1122313) (lf 1143997876692058136) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424645268) (lf 6272631650169745866760) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761883) (lf 1071964474192019524) (lf 761883) (lf 761883)) (lf 3326217)) (node (node (lf 10182981044251920580612) (lf 17046683712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228341791) (lf 140748226920460) (lf 4228341791) (lf 4228341791)) (node (lf 1892581) (lf 8560118003799113007142) (lf 1892581) (lf 1892581)) (lf 3260741)) (node (node (lf 10551960982613777399822) (lf 9298077849736501100602) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262138234951729288) (lf 1098966279539032078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980484331) (lf 1071971073140834384) (lf 16980484331) (lf 16980484331)) (lf 3375485)) (node (node (lf 59926403964941) (lf 140752454975524) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206735) (lf 1062952876085444628) (lf 15101206735) (lf 15101206735)) (lf 206715971371064) (lf 1008922871206674499)))) (node (node (node (node (lf 1597573) (lf 14227767312) (lf 1597573) (lf 1597573)) (node (lf 92487031319405306755432466) (lf 1044951124375568440) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406084) (lf 801732003874881574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141304224768189)) (node (node (lf 9597722763) (lf 360488) (lf 9597722763) (lf 9597722763)) (node (lf 4362543157) (lf 8707691939896383438856) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 8707610890496253411364) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 253975) (lf 139653010145376) (lf 253975) (lf 253975)) (node (lf 97926681115943860034904130) (lf 8781415867995595816972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 140750106214442) (lf 7852564549) (lf 7852564549)) (lf 3473749)) (node (node (lf 417827) (lf 950373879711924232) (lf 417827) (lf 417827)) (node (lf 114912724082829) (lf 7010591488410552565774) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958121) (lf 1153051260938453072) (lf 1958121) (lf 1958121)) (lf 138551552344080))) (node (node (node (lf 2483134469) (lf 927853678659469328) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864341) (lf 6051162634893771505672) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777815) (lf 140748898172970) (lf 1777815) (lf 1777815)) (lf 141304358985975)) (node (node (lf 112159649513604) (lf 13825065004) (lf 112159649513604) (lf 112159649513604)) (node (lf 105016045559979) (lf 1153035862943596552) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843423) (lf 7674674287159932289060) (lf 1843423) (lf 1843423)) (lf 3195179)) (node (node (lf 101715094462601) (lf 98960341893160) (lf 101715094462601) (lf 101715094462601)) (node (lf 13893181639) (lf 882808890453426188) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 882808893406216248) (lf 7047274535) (lf 7047274535)) (lf 3228003)) (node (node (lf 125356406513826) (lf 122606285127700) (lf 125356406513826) (lf 125356406513826)) (node (lf 100948774286038799349235726) (lf 8781695092272004923406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243) (lf 13087752250))) (node (node (node (lf 1006706695) (lf 810731499300388888) (lf 1006706695) (lf 1006706695)) (node (lf 134702859493557) (lf 846758102933078024) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288921) (lf 104466222415934) (lf 6510288921) (lf 6510288921)) (lf 3187075)) (node (node (lf 1225023080250851340) (lf 112162668904506) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 138551150198964) (lf 7231790286609372577804) (lf 138551150198964) (lf 138551150198964)) (node (lf 9445746397716005191888) (lf 8707800041680603316260) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440955)) (node (node (lf 2080595979) (lf 954875276826345516) (lf 2080595979) (lf 2080595979)) (node (lf 128106595147973) (lf 720657313769357326) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 1153051259327840312) (lf 15906726059) (lf 15906726059)) (lf 3482023)) (node (node (lf 57728185999369) (lf 122608298491966) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750395977) (lf 846766899831537684) (lf 53331750395977) (lf 53331750395977)) (lf 139104664330421) (lf 10939269160))) (node (node (node (lf 40134926016521) (lf 7822338305145354944536) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228276263) (lf 8560027915313891016712) (lf 4228276263) (lf 4228276263)) (node (lf 1007691) (lf 1071971071261786192) (lf 1007691) (lf 1007691)) (lf 3244303)) (node (node (lf 99516071190675) (lf 123158724870216) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819325087) (lf 846766899294666764) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 1062952877293404198) (lf 1876131) (lf 1876131)) (lf 3408201)) (node (node (lf 88521357582479) (lf 1144024264971190336) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302231115) (lf 6789140487533087719438) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598604) (lf 140753059151976) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473789)) (node (node (lf 1564843) (lf 950360687853895722) (lf 1564843) (lf 1564843)) (node (lf 15101206729) (lf 8560226080294565445652) (lf 15101206729) (lf 15101206729)) (lf 8389615675) (lf 1135030259721961539)))) (node (node (node (node (lf 1204363) (lf 4295294992) (lf 1204363) (lf 1204363)) (node (lf 1089970077883973778) (lf 129756533588076) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002017000365523092) (lf 1062940782262845478) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304224653501)) (node (node (lf 10403045515) (lf 13422362664) (lf 10403045515) (lf 10403045515)) (node (lf 4362543145) (lf 1044938476770623496) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 6789167521225479897124) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 10671546515) (lf 927828389891735582) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 8707664920497642422284) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 8781695107665167712298) (lf 16443580645) (lf 16443580645)) (lf 3490135)) (node (node (lf 1466531) (lf 950357387305697292) (lf 1466531) (lf 1466531)) (node (lf 121510062301325) (lf 1044938477173276686) (lf 121510062301325) (lf 121510062301325)) (lf 1941737) (lf 1135014318682636312))) (node (node (node (lf 4630814725) (lf 10200907800) (lf 4630814725) (lf 4630814725)) (node (lf 103916265447603) (lf 7674476113383164837896) (lf 103916265447603) (lf 103916265447603)) (node (lf 2023647) (lf 1044932980823097394) (lf 2023647) (lf 2023647)) (lf 140204578889919)) (node (node (lf 9961376916589078724614) (lf 17046683692) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 138001394393267) (lf 6124958620587021942796) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1153022670682914852) (lf 1843297) (lf 1843297)) (lf 3391789)) (node (node (lf 119309428007061) (lf 112155286831144) (lf 119309428007061) (lf 119309428007061)) (node (lf 13893165191) (lf 1098981672567603212) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 1071960077756121144) (lf 15638257831) (lf 15638257831)) (lf 3211625)) (node (node (lf 1368103) (lf 116011094409236) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 747685509006147604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389566579) (lf 13691543628))) (node (node (node (lf 9597689991) (lf 7379508360984463310872) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 828750301493657608) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 129754989854828) (lf 15101272277) (lf 15101272277)) (lf 3285391)) (node (node (lf 3422724115) (lf 138550948364346) (lf 3422724115) (lf 3422724115)) (node (lf 16912982196) (lf 765699906978791436) (lf 16912982196) (lf 16912982196)) (node (lf 9445746397715736690848) (lf 8707908128071660404772) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3408193)) (node (node (lf 12550660251) (lf 1135006070465888308) (lf 12550660251) (lf 12550660251)) (node (lf 128107668906181) (lf 765699907113009166) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 1071961177536184382) (lf 15772246187) (lf 15772246187)) (lf 3375481)) (node (node (lf 10994736873683535806474) (lf 134155385176180) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12396644407632502292552) (lf 846770198366470164) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1103514964915290292) (lf 112163272884288))) (node (node (node (lf 79791760605864921497911300) (lf 10603528222) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1515577) (lf 846767998537875464) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1099005863165591656) (lf 1810643) (lf 1810643)) (lf 3440913)) (node (node (lf 117108257235077) (lf 116561923440716) (lf 117108257235077) (lf 117108257235077)) (node (lf 139650796044446) (lf 8560027917512914272268) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990891) (lf 846774597889441834) (lf 1990891) (lf 1990891)) (lf 3375437)) (node (node (lf 8191210140627843104910) (lf 9298077857433082495048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15772278987) (lf 8560027918612425900046) (lf 15772278987) (lf 15772278987)) (node (lf 1648378493627318350) (lf 140753461805166) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3408255)) (node (node (lf 1368207) (lf 950373881993625642) (lf 1368207) (lf 1368207)) (node (lf 1728707) (lf 801730904363253796) (lf 1728707) (lf 1728707)) (lf 16980599019) (lf 10200743952))))))
set_option maxRecDepth 524288 in
private def p24868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x254605c893303ee2a2c128813f05ba29d40fe8203150213845274935840a385c16e8a750322080c712493381720e6e15a8a9c827f02e409f8a9305ba29d40e281db83fa2a0205ccdfd03b638e451f82dd14ea265c4cc8a9d05760afc15e8a8b03da2ac41cd80b5816a004405c41db9266076c1248a9c83b70b7453a8951156a146449982251bfa0abc09f8a9303222964137803b057606c454586a10ed61ad40ed828d1269076e09f8a9305ba29d40c881c5150207fc527809503b52546499824b153924ce09f8a93033e0b7453a8e1b12a20a244994e1b846608d452c8e1f1569382e16e8a750322382c70d8a8a9c670b7453a81910496092455a8a590a3200ec0d74dfd953a37f45588ab71c1b187c16d4dfd9bfa0b7453a8251027e2a4c0c881c5150207fc5278e0d03ea2a2c2a9809503be1ae43ae86a51bee2964718c24905a9383616e8a7503da38326fecdfd05ba29d428a8251154e04fc549819103561a843b586b51c162a2c2a98275150207fc712cd9f149d382e09f8243152537f616e8a75027e2a4c0f682431515094609f8a9305ba29d4119823514b22ad40cf82509be714ac2ed46b78aaa367a270c05b03221adc0e084e109d206ac7208d9e8d6f064435686af0ed61db435086b70356138c6cf4ddb886610d46ed425181ca09446fe4d9f812a077a531c4a30835090e0fa81f71c162a0209fce2505ba29d47018ab1027e07b46f9413f85ba29d47198e3d156a146471282af027e28fc01b8a9d047e0aec5458e310472296453182a4827f38cc712819f05ba29d44cb8999027e00ac01f803b155629641218d9f0b722a7412182bd05be04342558e3f89260274722413f9c6638f455a819f05ba29d44cb89991c7e390c1128239043e2a7452c85b90092043408282df027e12ac249809d082e39161cc80b69c870b7453a8e331c7a2ad428c8e25032206c46f986a10ed61ad47018ab105ba29d471282af032237ba71fce3f1c49390670286a09c7f0af454e4e3d833e09142d9821e9c771c943784e3985ba29d40f58df29c6f381c35043a58d421dac35a82dd14ea06441028e1703b90e6e1cd83a5092538d619c83709c67389410c82a69c630b7453a819103621a843b586b503ba076c2aa80951566081c5274e2f82760ab2716c3990925389671282d5153938ae19d80289c530c24203831a9c4f067c6cf43318a4a0b7453a802b007e00ec01b8aab14b228fc18684150661389611f8a9c9c332acc29c85551c31001e35a86ad03ba076c27480070381388e11282a680d701ac0e14e2180a2156a70fc5b31b3d38760b181610051386e049855303bd38660ca86ad0d6a070400381de8cb71ae432d8dea9c2f155455946558caa003270ac16105951d263ae874886630e8c1984e138612145c203831c8d8309dc54041bd8332013c12f81bc8d271dac36046678256199c3494e11891a0eb23adc5cd01e6198e331875a9c1f1b143ae86b88c4f189c241862e8eb30c34198474d8ea61d6232fc0df0dde197c342829101e11d160cc804b0369195e2a9819501260e342b587450cae1ad40ef46658cca1d32703c76b0d5938060cc80530a5e06ea32dc65b0d611cee27686650e75298e09d8a629be737cc5454def8aa607722b6c1990b6614b40de8013043d0b766f78e010ada37ec5558199036e0b740da456d8ada2a4c1388e07151938360fa8a8a9c1709d455346c78cbe1b1a701c5a1156d37be540856d1526380c5468275154e2a740cc82471bdd382618680530a5e0cb2343c30d00a614bc19746638cc61a1a703c247153938163b586b49c0715b41398a928d871abc3b686c29c0307f455343b189560b7a1d5c3b109020eaa338c6711bff1d743764dfd8b6608822b6c1991bf62aac6ff82dd1bfa06da16ec04f14b2012c51f802b00260c240cc84f30a12148c294852d03662abc5588ab5071a101c18e86e90dda195c32d86b50e661d247008a8b032a154c04981ef03c215b4157860d05ba2a72700c1fb03ea2acc54085510a6a064c27685af043e2a326ffc199036a37f61298a9c9bf70664029852f037137e63ae86a49bef145401d81b09beb157c05381e89be70aec54e4df18cb61cdc2764def856a086c10e801309e606f26f6c4a308be13626f5c19500b607026f4c77d0d29379e29386249bcb10b434c87650e39378e02c8537038137862f88ddf860a37763b187650dc1376e25b84d309a2190424683be9bb31d5c37d4dd7896e0f9c1bc83c09b7f12e46df4dd5832606440ca8c8c9ba7026c0574dd186be0d5c22345b5888e124c2da85070c0a17a2304c60b0c12141a6e7cdaf03060dce0ae802886db0dcc219836c8ab70c3420a852b066115662ad855909253736234814c9b971ca46e4c7730e29371e3b987289b8b0ddc1c84429885218d26e1c4b9066e0de41f283c09b8312dc1f58dbf866e0f126dec6070c8936ee25b83f1094a135a6dcc6010c5936de1bc83a69b6b12d422e8113054205c409586950efa1a226d9c4b502b217e40b782c98c6a054634e872f0f09051e0a88437028d0b1e1648491058d36c629a85550afd36be08f815b030536b614b83009b57057c0be4da9842609e26d3c45d052217ba6d2c2e91b41368e257844b092e13126d0c11702d9130624c84af07b6115c260409d813202742494d9f81ca087a6cec1910359) (q (ReplayFast.packedGroup 6 0x39ca756ce5b0dc1105e1fe841684bb0ff412e43558a8e116403b833507a60d52755c04d015d39ce3258e729d5312b42ba86249d4f12b43124ea58dc20c1a751c72f0ed217c2750c289060139a61fe84ab1cd13a7e17583048e5b1cb439786e3060d293e25a8a4e9d3b0ff47344e9b87363a662f78e8b9d161dc274bc2e502260c0427086f69d2b0bcc164c4b3059139fe73f85ee9d2717d47474e91820603ec0144e8f8b8a1a92746c37909253a2e3b987609d1317dc743c5c50c210b26164816c9d0b118c0a54e83890612141654e8187f6170c20643a5874a0c0a73fcdc90ec11b562e385ee8d4b12bc22a849b0d491b3e13c82b30d9e1dcc36a46cd8efa1b3273ecab50ebd1c6e3be871b085939ee2f285e70a0d390617485338a66390273cc47b147d106e231841a9cef12dc1fb846509ad1b9637386e48e171d5c3854e7580ea04aa739c58d0c89054625a82f502a139c62e285ee9b530a1c6d44e61896639826fec4af0bf20bc46fe4e6f85c60c026d5c4bd05f636aa736c64d1cd7129c26d4e698202106a733c401092539962fa8a3e9cc712941fa84d69cc30bc431a4e5f8a4606da0a8c5f502a23682531c3fd14c51a7e373869e8da31d943684e5d8e56396e3b2868c9bdf1df46f7415182a228fa72cc7730ee2184a72bc5f9132d395621686890efa1c6a34ac6dd0dc61df439786950e5a05b423784c4949f14cc0b6499785d61dee4cb8a4e874b0e943bd4e53897a0bdc6d54e51897a393e17b835e9c07380c34a4e4d8c0a180c2834e4b80920414724c01f016d391e25d860705f61922722c3fd0952106a721c3fd0835105e18f84169c83045c37b4e3987fa105a719c72f0e59086e072821a9c630454094408d89760bf42c686468117022c007808c9c5f12ec17e86429c4b04ec6a14e1f842634ba70dc58d0c8138662fb86109c2f084c69445858b0216142834e0d895e368c393877d0d2a3682705c4b31bf9380e3be87269bdf12cc6f74dfd898a1c9c3be8def8ef618d2358c45107f61ac26f6cda31ba30c0438ac72d0e5e1b8a35ac6b50e29371e3938ab58efa1dea558c601151712b42ba862a950317d4527c4b305d618d251fc4b305ea18d24ccc2ed0d59265e3bd877d12a31b74180493582b217dc25a811704260bbc15986d50ee61a5c0b64933866e0dc239bc7730ee11bde25a82e502b205b2378c7150ee61bda360c6110d3a368a35ac7730efd1ac620681290d171c543b9868a8d5b12cc2fa839b0ee21dcc3bf86348d4b1844262869d9b8e1dc232dc5bd0c2116d63718da50ab71cbc34e45438e5a1cbc3b445338602138634a83a58efa1b721cdc5f50c210d7e08d8daa86af12dc6f6433182ba05f212ec4a9063e1062128c2a108ba04aa121c5430a82111a035c19b0a8601aa0edc76903571cbc34841338d261a82005c2551c5d001e2908dd10a9d000e0ce82508003000455380b9151a000c15881db1515000e05c8a8d03562ad42d782dd14ea1464117819104862a2c0038a81040207fc12e8ab3149e02540f186b90eba1a943628737042e000c00581b109da07b429a813283570b7453a81ab0a2a1444099c133156109760fa82011c2e2a2a121c0b9151a000455381db83ea1b020d6c191056207b46f741ab956e06ac2d28aae8357380c55881ab15262a7430e81ac8357000455380b9151a0b7453a8191044e090c0e98a8b056207b46f78e41035506b612b82de8353089416f41a78ea215f20d2c2250bb5001e0008aa7017209dc546400185ba29d400081f71516001c0f68ab103fa2a040e481338b3e2aba003c0070eba1ae449a4007800202e454682dd14ea06443528737000e07f41028a81156607142aa85391526069455a8133054e2ac41128331036106960c8822f0b5e1ad40d8413385ba29d40c882a7044a09746fb8a58800f1b1432c800101722a3416e8a750322139428a8519034a2ac455a800714b2037c10b82af153a188400082dd14ea07f454082d7038a095c549400785ba29d428c8ab50a2a2ac428d8aab0002069c273819100a210542ad83a3147e024c0fe82031502293c0e2805b1526003412e80dd021900060ed80b9151a0b7453a81f715160e6c55881ed03520894116822f044e296455a8a9304260b7453a81ed0a2a06444cb89991bde001c35c876b0eba1a8435881ad0056000401f803703822aac51f85330a6e0c3429584150ab60e84557832f021e0e64086835f06ae04cc01280e30b690e6e54e81f715160b7453a819107360abc1018205149e2acc04a85550a72196c0f141a983ee2a2c16e8a75035213843508a4f0ed6083470c439b83ee2a2c05c8a8d05ba29d40c88203040a293c55985550a7237ac35686af0ed61db4350873507360e9455a85190b5e06bc35ac00509d90e9631082da873702e454682dd14ea089411782d70c422ad20d4c2dd14ea06440d481ab005600fc01d80370a2a14645558a59147e2ac455a83a30ab50b162ab8251813607a209fc6210a4a15da05cc0b9027e0e6c128413f85ba29d43788a3f006e04fc05c81910d6a0abc1628e3915160e940d446b5953a38c416e8a750de228fc0c88a59156e383455881f11bee1a843b586b51c151bc609f80b905ba29d4499825103ee2a2c4a881ed153a2ac416a824b1c66092455a86a914b21c9401d86f1016a0e141d18e131555) (ReplayFast.packedGroup 6 0x3c9623084ab0aea0fcc12e831f1e493d1e03a8f129e8b11041e34f43817a1d3a7a0ce5b0d813cfe04b80b29e7b11140be4f3b885604aa79cc48d075d3cde02380869c5f17ec7174f35810e006c0824f3385fa3cc630386429e5f1c2c34d45fd8bfa124a796c04700820eaa795c48d075a0e9c026832e9e530e9c793c0971d553c961d383ab06fa3c8e02480ae8d171a2c0934f2188f618d278fc1e505993c7604e80b29cf337a455a8da19cf236823aec45f0eb9031e06380ae9e3717d43194a3f947e39f46d34f1982be060a78bc043010d1c2602083a88d831a6438486c083b73c4c0ed8da69e170bd47858a3e9dbb17e431a45598b7a3b721dec559077a0e0a78ac2910be13c4e08a829102553c4619a83b69e1f011c1954f0d86f6124a785c7850ab605c2784c58f0785372e6e584088c37186c2494f079b921ca42624f05871e3c0e38187169b531b346d44f018e52130a77fc29102513bf608f80289df717d431a4ef9891e0f1a53ac52b065902e605c822714e9178e1bc83be8bbb178c27985dc9def170c24f8ef39cfe10321a2c45107f6170c24f8da70ebe1d8438d8dc9068a102223cc479076d3a7e08f80e68de31bc41a846618cc21c826fbc5210659378e2308e429b9f19543414db38b86369a6cfc5fb0c851df62fd86408b9f173c3204773871e11dc309476d80a20cb23b5c043008e10623b2c065088d1d8e2de80e908391d7625184d68d8312c477940d987a6036234ac49b0d8112be25786948cbf08ac32f4757897a373a3aac28d1d3d1d4e22a8dfc8caf07bc32b474f85e636ca3a3c1931b3d1d0e0e78de28e7306446fb472f830a221a0b7c4b502dd132625784c8842f065c10b41c1832607020efc19503bd07860ca81e083bb06540ee41e3832a078a18cc30906310c6e184831a862f0c2418b431d86120c720d8c19103610ede25883b6881b0fec206440987f61022263c4af098d18d6259863482d712d40b54171896a05c2319c4b30c650eee25883ba877312c41dc41af832206ba32ec72f0cb919663ae86588e3f1db438f46eb8eda1baa351c76d0d451cd63b687468e071d5c381442d8eca10b2399c7650ec51c763b9871c8e031dcc38046cb8ee61b2a35fc7730d7d11f63be847c8da71df436946db8db61d52392c6db0e851bce36d86f28cf31c9433c466d8e4a19b2342c7530d0913b63b584ec8cab1dac32a47238ed61d3a339c76b0ce513b639984ec8e431ce4276471f8e6a13b223ec72108f91c76391847c885b1c74216465d8e3e10b2006c65d0019196632c800c9d2b17e40ac8e949deb045c0b6c4b502d9130e25784c2882f118425484169ce7046c0be4da5896a3692736c5fb1ce50cc625e83308437067c10d435f897a0d7a709c4bb1cd936f601e8e128d6f065435b456d849e15b2546c4bb1b7906ee0cc81ba86530c34194432f861a0cba2ddc4010b75039e20180e6836f06640db41b9833206e20dac1990369070e0cd81c289bb12dc26e44db896e136a26cc4b709b1135e25b84d6883f0ff420f441987fa106220ec3fd08390e0e188838286570c34195432d861a0cb21e0c4b90781137e25b84de86830c3c1a041e9833a07a21e1c4b907850efe25c83be878b12e41e243c789720f1a324c4bb0c91190625d86408c8b12ec3224a7585ba29d205cc0b9151908860cf82208447067c111421f833e087a10ec19f0439060625e818082f712f40bd417d897a05f20bfc4bd02fd190e25d86428c8f12ec323474988ca1d22162c19d058937d60ce8df49b7711946dd4daf897a36ba0c1c4bd03053bce0b58479076d3bc61bc83ac9ddf39f42f74eed808202122e7c5d30b9e1612775c56f1cf518be2b885d50c5d3ba611b823919653a8e037831306d51d2625b84a507e21362376c7490dd91c1639787049cc71b9c3bc4767896e398a1a9c07906a5131625784c48df7110c1b846918bee1a921a9c3fd08ba0a8c2a38ea30be210ac3b387690eae1cbc37d869106a6049c18980e908313a8e22e82a300f2151c751812a9dcf063c6324ee5830a052a771c4b7030a0d7a770c44f0b8617bc3b087718ee61dc430845ed8ec217b276fc4b5022605b272fc1991cbd3b760748e429db703a40a545ff88b2151c2f845fd8bfe17f42834ed9890a124431646f98eca1be276ac5711da93b5e37083009d5f129c75745b5896a16d276ac56f0a0d3b4e2538e769d7717ec75d4e1b8c9617ec70d4ed18bf60bf47394ecf8ba217542c24ecd853e395a6f0c54708b20bb46f04eb1896e129c7584ecb8be237bc3af4e6b896e39aa764c4bb0b1a3b2270dc4bb1c351b163ae86c49cc317e473040d980ee0362705c4550bf20bcc7054e6988c639a2764c2fd0c893b1e25e848505fa05f2762c7070de9102e1fd840a8e3312f42538467030a136a346c7190d1916d62da830481b30d5406c86f90eca19fa751cea30d213b0e0cc82689d7309a475c826a8cc3003439286609d8318047604e698bae39a220dc3fd0956106a760c2f91ce53afe039812a9b4312d417a8da09d7b0a3c2f74ebb85c239ca75cc04f03713ade15381469d6b0b4c6324eb39bb21a3a542c5f10ec61c663b28ea48dcf1cbc38c46818dce1a0253dcab914f6072454247078efa1c1a758c65109b504b602080ae824f04b421181269d5f194473b4e4f896e06147274e738976))) (q (q (ReplayFast.packedGroup 6 0x124a3f3c7eb079a0f5c3f347eb8fd60f443f2410f861a0c440874de7861a0c442568575075d05b66f3816ca0ab0a847f8505389461062828c4671c253db63938de91ed9413e1378525209b099c2d985d88b13003c00c80b28b0716242c18506a097250c2e18946a0931584283474383261d0a099c133042d275e4eb82caa08f012c80250458a4640de02581b883bb15540ee50358b5e085a780c4591e01409629189e293ab40944ea49e3808a06e24ebc1f7059d27564f189d5206e0b4c81a89d6a06f12ec25b865293af40dc4eb50438a7e070a81bc4bb097a40dc4b6c92712da24c232bc5130cad410629f903f80c6070a81ec3b51b6140ee164887ea073033c02b807a9c6f38dc818503785d612ec25e82e305d224aa81ac4bb097a0bfa493c2f505e2249a4b6c2ef12d940ce29a8548a063016c817c539038140b604b80cca05714dc0e05027898e13242359026a0531c9c7c9502788420eda7c9c44b1f25409625b84bd0315408e0e090218a92407e39286b2a03b119c26d46718466332a056c039063219c40564d9d806e367280dc5b3043d161e2c3833d077d0c96254837907d215cc19283a68bfb12b42fe501986c61484023832e99df114c1e884c2992b114c2644a83844609b253bca83197232540e58a76950733bc0e281d1150533be54a81c719dd1d6625584ad0eb1405e00a9015804202ba809c5270a56189a780c3d71e0133fe5ff8c17039230fa58eccad19fe07ac58e4cb199623332689ccc303d62ce264ec26f01ca088a587cd13193a2c3c0f68af6993b07bc64e4d139676331c0f58d12a02307bc6b6500f8022007c083500d801e006c083500b9aba34340f78b34a01304e40425007808a401629481b895af00ec01f803715ad380e34087309bcf112c7014d0187ce135a658cb4103d6345a650c52d036d32760f88ca08ba712ac2e98de71c712c7e64381ef186d2c2e0f68bce95e72c2c57981ed03d62c7a579ccb103de2bca585cd01193a07c45855003803e0432800c09d0b9e02ba7ffc529036d3ff6251845f09b53fee24d845509893fe621a808c9fef12642614e5d88ae0f7403a84c91cba3c4a7fac04f083d3e96027805308313b7e27b80150a0604142ed8e428593045c22a82f505923e94262430b805e3b7c0b8847502ae055402b842d01e60c2c6e743738c560dcc31445598e66396c2ac427b8326065c13d44718d361c2c34c84b5017a0cd42168471076d3fce2c88a8c9fe31174094455988ba369c2ac81289c4f117c2518ff10b66389c7f94fef9c723fbc7214ff38bb614ac20c4ff19c8638e40728fef80a204127f6c483090a0b3272ac58d0c8e191421a85e709061064721852b1c992656258811508ba0cd403a8f47132a39527f5c38100513fa61e283c30886123c0c1425d88c209722e7c049009a10621b9c5fb1dd6173a0bfc11f030205fc09083729fcf39ec3234fc980963f227f2c60f01563d72780c315092e37143808f009fc712341d3467582be05fa104c6eb0ce9056e1048182823f056c08f817c9e0f125c7834e9f82b63a7a30ac5ef1d1618521dcc37707713f8630082ca9fbf12343224efd82423bf27eec44f08b221ca7dcc45d1f713f6e2e18e7e9f7f12947df4fd988ca0fdc26f4f4788ba3d1a6c7c3150b86363a73fce7f08111ac607586b09faf0e0c24946918b8a1a427eac5670c253a262e28e8889f713ec2ef4fd3809e3f4629681ba9f9f11b4262453d8a7a14ec2234fcd8a5a177a7e0cfc118c53f2e2ba80b29f9314a40dd4ef3893a171c779440b862a102a731ce6307353f1e2e28eef8bea3bbc31a45438bde150c2614f8988ba3e22358c49f0d613f1618a8f029f833f0461d4fc387de13727e0c22f18050b26237846d05913bde2278ef69f7f0fd426e4fbd88ca136a43ec5c70b8a21f273ecda71cfa3982744ce991d113eee2e1844f0bdd0cde19b83ed06e112be1748117095e0c027c4c49b0b8a3e242624fb99cb63c4a7dbc6430c8a179477585851f6b17543134f2b9d5e129c1fa85751e562a2a6dbc5751b6d380e7018f92821f12b42ba83a68213043c00981088d6304542e586b09f67170c3084fb18022021a7d7c5eb16a13eb602580ae814302840144fab81960f1a7d4c5a309ad1ac614286b09f4f120426b4ebf85463afa7d2ce790e4d3e8e1f483c29f43018c7764f9f8622124a7cec5c30d493e6e29685d89f3316343234f978b1a2a327cac5570aed3e4e24b84c29f23162c1df4f8f8b86076a7c6c44503053e2e3c08da09f13150c6d34f878e4238ec18c4f85817a05aa7c1c737093e18426d9cda30e561ccc6d94f818b8a369a196ce431c72189407f852706593dfe2ee8d809efb045c74a4f7b817a3c42781c49d1b8a3c0c2044f79894a3dde1fa84d88cbb19743b44b29965208d457e4f758ede0b846f74f7389f6176a7b8c315168a3dbe29583289edb045c0b54f6b9c6613127b4c097015d3d9e39985ee9ecb16347b1c6070c913d8619b83be9ebf0a1c2f74f5d88ee0e4a775c5711dd53d6e21a844502910cae026832a829711140a54f079e0e10327acc1831eaf031406480289eab17ac6284f5387d20de478440c7809a031a7a8c60105a618b26dbc3e91b6d1dc62fa87709e9f12f422084390c9205d42494f4d8866110c0a64f4b8a5e1d627a4c11b029d3bd617781591de9) (ReplayFast.packedGroup 6 0x374643a82e91e2a0a3446684551ba221ea76fc46709b125be0128ede90fb0dec0f3856090eb43348608875122921ee24d84c48afb15f436d86aa8a87126c22a854290eb3c54860860f21b2437c4b790bb0c9e171c7fe89849007430414b90d7100617741548c53216a21f2401c749052e0d5c1e483e7216a200c43a90dd10f5435e86082970c1e435a86fc4a50c9e407286ec0bd08b20ba408b847102e14366860860f2172436286dc64f09b9376e0898ddaa1b30a5c86bd0b510f14306174908ea173193c7df508f8b8a0a5c18086e10e6617bc847846f149d17be21185eea16742e45274f8f9cae237a6f9c4191be6390a307d0b32182128486b90d921ae42cc860860f06ae0fbc468880b1f1e232286cc8cd08aa13143938ab5084e234286bd0b321ae433446650d7a186183a864c28d060d1dce2508772a16742cc8604f6788463d9a860d0cd2181430e3278ffca183245430784a308be0d5c174811720ea0fbc40d88f92192242a307d0cd0c1d41962228f648c1f430430785dd2186128448788f51196116414b85c520ca322c86ac64f1225430e8608910a0c7113c83188faa183177486085c31916183c85988c5119a0c548618713156a109c869c64f11a1430630788f9119e0a5c73f460f8c1e430446550d185da17d43bd50c1a1662444307d0c10bba434c46685c319160fdc3278c790b86127422788d105da183c14690d0a1a74304859c297216543461c38fdaa18343042e388ce8b6b0a3417485b4a19f04541748278a19b115414684aea19716941b650c9866a3dea863c31521854316147893ca1830ba414690c0a187113c24e8408a183113c7cb4f7b817a0ddc7bd50bf8e661a62194c527065142ce1748117216537be1768def060242e621190b89fab12847ea50bd894238621a7c459093a0c5420485eb069d42ee14b815905ca42ec2118a4ea1770b9414b8dad21733d9c370508d8ca241ce1f7875ca0ab0a5c72b4f7b82e23cbc7bd4fc3822e37ba7cbcddf0bdd3e3e05e837705da109c3c187850e16156c7bd842b02e1157e2af83829b8b0f3c6e2471d8c12124a213c2ed1df5055e05e8377094212d40ac82e50bee05bc0ab8697084e1c727bdc3cf076d3d061ec83771ef50d161a28f8e9e2b193c715c2f91f2d298e22f8a628cbb0c3c715412b87f6117409585ef06661972751c07503b506ae293851d06d104ae22e85ef0ec21da46e481ab08123a8c0954ddb80ea02f419a8f4104a110968468760871f193c2c583ef1f86376c26b4157896a055a0b5c5850c9e19020abc377017a0f3c845816b084a1c7434b41558c9e39da02ec313071d003602e815502ae003434280ec90cf0a342f746d1851a390443346c3851a16d213ec37720e509e615087331cb61b4478a8da720aa094413c827d0b5e037c10b86c30e85396625085670602293c36f847b1cb142de2c68648a16b0ba40898129060142ce250908e8253117436e86e10d9a1ccc72d82791b4e08c409450b19c760c6a857c4f70a06176a7b9c4ef1ee542b66598d25045a2f9a855c2430385166627e85010bd242021e0c3c70b320f027a5c0531e9542a603a8a6ca027404c1944c9d993a09a2853c0e5044137de22f8a6314ea414a2abc55703d10d6e1ad8df69d03113c74050a589e213fc2ed50a3817a0eda850c05f0109183e2fa860ea137426c628509f89e213fc2ec509d8a5a40da84dcbcf024a299a307c60f1df510c621884929303113c22c8980a1330f347fb4f8b813602ca34cc6991f15425e3b78ab51cc936fe05d83ed87da36fa2f2c5e51f313b761798edc8727159c0558392a0e30fb48384dcb80c602221ebc3d7062a372c2614ef385363bca7f2c7370e0212842b38fe4a12b0f6c7fb50938a5a18b2848c76b0291217e14b82a110bd24ae17582e31255423e1808a4f0dbe11ec846c7371d0d24ce23283eb1265422e1bb80bd02d63cbc1db508985d20a846ef8da6a10f044c1508deea10b421462f4f5d88da3d726f7c2ed060a293c36e847b1bdd42166be84d51ad93c866f48ab51e4205ba6cfc45d054217c24afc64d1b3d25764af85c50b8625724afc95f0b8e25ea841c1e909e206ea840c30f07fe111a83fc20103fa192208cc21901cf0464073414b886a052a83ec11d00d941ee7ff81b70a5a189283cc33b00d941de02f804101113d9617c8f648dab113c36a507587ee1362839c3fb093a1c723e2c7c50f8e00a2838c58f1ec11ab625085c50d5941be13782670b66088a836c11d0102052273fc459093a0c542e38e7e8ceb0bdc33a506b85ce41a26dfc58f1b7d41a624e90678b861ab2832c5c51d35418e25083151fb53bce22e80eb1de511ce2598ab50e3611cc31a440b893a102a795c6511e553c2e22e8ebe83b711740ed4695822e3c2a2e5c5cb0d29249e1758926a013010c8044671846e19c278ac45d1e293c4e22e8f129a0312946805061808a06d27eec45d1fb9414e22f90529fa709947e94feb8bf20b9c31a45e7878a0f0c19f8fea8bcb179c2f28e4d0b0a19121dec49301460ef2826d04d04dd417e0af84bd0c0212b42494cfd9a7a2c8c1c68d368c1f1dfc39b860e9933117c2518e3894f733f453d81cf03aa326282ec30d0a0213d423184191c7204042ed4cfd957233f40e38ce09a27344c687505b802e416601180aea0af068458747eb8c02)) (q (ReplayFast.packedGroup 6 0x7140d750ff8922060a86cc2fd0b22032c7f44e75851639ba718c28b1c611a2e290854e8cc7116c73a408188d21974014808106d5102e345840a81e3037c20385af01e2198c2e64c4781e2436418e40ed81be03b25eacbd5045a311a87ecaa5069635aa701c3db0156131c70180d68cb7196c531415b85f6057c7988a8d088a056a87dcc4b184e0ac461c50f988060ff4086461b8c46186a780c0ab1e01424623180ff212143de2d9821c80ff015c01680cf00fd43b6287874321070c6437586ae9d3b05040424dc787aa41b21dec3bd1f190b7603b83d905b92f662318e9c8abb15740f44afb9a5a332c1138d4095af2b446e38fea95a311542644039848e0aec8768221003e420a01acad7006a2b4401e8afa806b00d401c8bd89b9f17ec253864d0c5103be6e780ee898f12641ed84c6a1eb12ac2fd8624a1e7038c08245e187fa10042f050f18e4e2ad47f5872b022a0bac13c50ef823606140c050ed8026004415d81e909fe0882874c02d0a160e34851c34b06310e96175826b874a2a02133c26704d53c861768f20a0db126c263442187aa05c4393842092570ba4495498188aa2602205c44d081540a6234906c8ab30a442ac500187fa4002196c4ab065911c61e984709e8b3d143234f2f86f6158276ecab51db911ae1ea90ed2051108605e83d521d21324237846b084205bc79790a2a1db0f540b84c9587ba3252875c293060d43a61ea84c702e21c9a873c1710db902e605c8a92a1cb0a042574f6385f23d8a871c5f50502265a3b8c7710e51184e2fa86128e43100c200821e8b93115c14584ae8b8317042e4872088f314ac1d341718e0e37a405e817102de10ac23c405d8ac60172870c7150991152e2a6854a9f3f012c7c5454b8a96141a7cdc3ff1f3d099e7cd8266a1bf32ac67381ef160543761bc83c2a1b7171c7af469d8d3a184a86cc6850ddd39c614b8e70a1af0de41f483ac9f470de47d1432587fa12e41bc83e90b0e0c92746c4b91d190c9e1938418a1ab1bac39f471d86f20f947b04325864a1c72733c5070c12399a7c8c37907d23e42868c1a319c533ee5578cd5038e33ea78fce1d1e3e00a2545c5fb0c962a2a767c5fb0c96399476786409c13175c73246998522156434c4937886a386a42ece43083e11847044299926e216414c885c926f0a6c1518936a19f07b461450c38b7a219a85fc0310a2a06ba859c04f0219422670381c09ea312b47a846b38db61aca53ac41914ea390a7b5cf6b0dc50b9617282ed11c13fc602781b49fbb14cc1804f518aea3d427e7c297053e0a8442b411981ee0462299c4550a653e0e08b82e902e114ce36e86e3156a38cc2994f7789560ff4300861d057a38b471c4ef78bae298a4afce13086a257a74bc2a918913a2e0cf819d058d378e2558de29d033aa412b8a8a9ccb192c2fd8ea89c3317dc7c14ddb8efe39926e8c33507960d426d2c2f91519322e0f2820e930f149c2928e38930b17147af49838092041a3b4c9690ed11ad677d86b5104925a67198ffa90f7113c24f85c310ce3a2c70c4879851a3152432c031035d1ece1d28fea8c1f244447c8315120500361468fc3001914ce7e786348233058408c400da1760032128c28d0a650036307800d12323c54128460fa19a003448a4251801a237a095d0b3060100363688251024604ac30782250f660404006890e8f671b4412881230256183c112800d121e0a3409582510da2118c08b82e9149e0c04237847b0dbe1cdc30885bd1c8a240472c88ba8da3115443d87310dca0c2e14682e906090946095860f04a24334427822505d20a8415790cf1dad0946095825106161b42128c87908aa21ec3938de90e56183c11282a11d2e36cc128430b85423a5c09588dc84a3044c72d825105423fc422e84b50f660c2a366c6cd21762192185c2e906151b361508e9711ad04ae41c812a84f71b943aa412b8256048c3078225001a04ac233827b0d9a42ec1e483ef07ee236440690dd11a91b361ab90d509bd09ee09581230c1e08944b4800d8b86127c22783fb096a0a34174811710ce3f6c77b875f061200f46f486cd0e3636940b8827b001925a64b48f15122525a6095846706ae128c1e490c320ea23ec40e83ef21ba2432272c21709ca06c2095c8390255259e24f85c31331259622785c310cd0d161c68848825704ac1fa874906ae3f747df864f096a25940898913068a23ea4b2c12b1f7e193c429412b92ca24144b284b50942259c42982a10226244c2e1896908ca0fdc0954969a0c6244a4b3c96506ae0f241f783f710a620744868ddb11f525964b2884912ce23fc2e1908892cb12d44b282a10226117474b864f1fb23ff478a88d5068a236a4b3c4a308be044c15082e90ab23b5a4b2c64f1fb23ff4423884d062a170c6398f6f191521e685d88428c2b113c2e1861490070e3c2c583ef0902120c1df84410c81183e30788cf100620e614690d0904b127c7404803904a2344307c60f1006430416489149007209486089188c1f183c25289651005183e8608297104a183c41c8987210e21e44b38985217e1b524b3c4670c1e0d5c25183c920ea0fbc4bf90dd130525962338f7690eb127c70c482590ea374441290cd12d5209643a8dd10c1e259c3a484a512ca436c1e483e7104a43744b44dd190ea374446090bb851a390285ac2d918ad) (ReplayFast.packedGroup 6 0x1b947c68f6105b60b7c472824706060b841684f8d8b42168c63d4f87809e3dac8028f609ef717ac6314f6b809e097c0da4c8190ba12ac6408b1f0b4a3d8416f8f5584a63d167aa81ef1e8a30d27b3c5eb184d3d566428f5518f93d8662f81ef185132066fd841d08c2167c2d085a318e6320463d834b071220c27a2cc270bb717ac61745778c42176c27f85769e57101c786c817015623fa2edc2610bb516e62dc82209e0f09847e84eff880e00f43adc0df0b5e08c43ad412984f204540944eef9eae1d5a6eec297060d361e6fd841c9567377443346f78202298a2acc1150ab11a5e559834b1b0d0fae23283eb1f4e3d82214c77f0d2e17e421486f680a7014c7fa4ee9831e062c08d8f1887270ddc1c94ec78e2a131a340c68101ad19de22786598b863bba05fc6590cee02fa744c5c31e0d03ee08180fa9c7b3f7c7a24e378222394a707c3d31e2103ee07d8f569bab046c6e7c2f71e3136a622c85c31f89367616382cd02c2406a4edc11b030a276a696c7331f7533ee72d8ed6841b1c741068dc2995b143c8514c9382be181c17d82cc9913322464981cf19f532260d081d519f5320e17681131ef5294e5db8ba90696294a63cc4a9063e0e9a379c2fd019619242468491078e110c0c146d7893e419a367cffd0276298a337c19f033a0b42211c5f70b8a0a5c109866f08de3a1c744876f084636a2337c2b30d9e3d9c36b407d8de619bc03e4c75869602b208ec11d0ec931be0e4808e90cb146443245338a660c0a620c0130445308e6c085eb1aed307e0e881cb19212db65b68be6983b35041188be697932f24115823519592f26659822f1a492db67748d408ae315c47da462f830a082209ac143026a111a2e8c51503e236720b5c5fb094e373c315862f0ba23bac0b5427b84f61cc25b4cf6b0605265e146899696cf1cc437290c8834f37c40d34a55860639e436e49df85522cca4edcec7203925a62fa851c8d173c34283467987ce4372330c6e50c7915f62be863d851a39ba22bc49b08ae3dac73a457d92d21b8a29dc1151dfd1476145899689d70a843bd44e59afa33340f68d1689c73e34324447987ea15d432884a70c56189c795848d08f1137e1508e56887f0bdc0c143e18ed629d20efc4a30ed637da0eec18f02f906c61848f868267138c2758133036106b61ff8401090e122482440b3870e0d2418c40078a7615f40d684e5000e02cc711853f2082410c0fe81f504020a9c1f0854f0d16169c2d285090a3e077c609803b03ba07b4614823f184907760d888b10d42381463482e303ba30da0efcc0f186629a46448c6f18ee07b41a481de8413119c26f41df8a2a00ec28e843e800f13942be863d03fe14fc2cf8c0d188227644ed8b6d0076077c82090430b4e001c53381f50402006c02a8c7518da30c46418e3d0692034c28d8095076a321406082091c5113962be84e4835b15f40d684e5977a2efc272859f179d13960ff8b572082410c52a81f5040201545e08bd10b4e07b45e580d3076a19e20d6c53b0afa02cc29f81ad0a3e153c82183e1a0520aaa10bc3b507c106b633081ff0a7e037c0cb81ad13ba30445b789df03be001c01d851518e20c242d38c79070e4104535805706920c643748655012a07d461a41ad89ca19842d781ff01be07f40fa8217035a1ce62d28c3683bf10dc03441ad9792154c0f686a11c0a06b40ef809516cd085e5ae8c0517fa154c10b44e5845a08c460842b18d7237e436284e4842f025415881e31c1e085a330c59f0b4a321a31ec59f183d15f629185b10afa306a2d8c253036d15f62cf81f50a4606dc6fd904504a631645728c5f0cae30a2034c06b038601a4223453b8166410421a844502920aaa28ec6a9080e42c221fc2390e7102ce2d28c228107080c1028082811f38dc0d74083a08210fc155813d02820a9c112825304ae08fc091851d06860d8c04181f70b3e16945b4859f0a76304c01e83091baa146c696808f190a31046188c1f19062db42d780df00b614e42aa80950cc1023e61b851b007a07b42a98bc90d421aa47028e3b03be0c640478385016514ee5de803f16ae2efc5e0859f0b622f3a28ec43f054e08fc12b8253044a0aac0a0813d0246410429d854f0d162a0c27985090a3a17a4318863d025a15f25e4c1ed0e712da66038c6d16d22f2460e8c2b007616c60f685b08afb34b45738c0718da2f246378c1d03e21ce42a885390af934b6577803503ee169c696901501be415c2038c47071231ea82bcc85186a2dbc6088c2103e216c280acbc10cae2f3a696cc4115e630945ff8c170b622d82665cacf01e22b825fac0af17c702640bd4a8380320044044443f8b3e10fa41bc83717ae332c1188cac906f20dc5f1822f17e120de11c822d1a591d1e1da88368c7f00640088084887f0aac29d813d087e153c27985230a3e17a417c82a704da088c2dbc01b0026022221fc363028204f421f9041054e08940fb9025006a300c82b8c2916ca306c62f85b18a2a06c43508e050aa61d1a21fc6bd05560a9c09e843e8a9700ec01f8bf4887f010429d90250b6217a417c863f087e152c044854f0036147c541454b8b62405482c854a887f10fc21d856109020dec78e45b18b6216dc13646bd8082374a1b3c14506ce022a35bc519047200ec0d74679812a1adc06086790d79440e28881aea203)))) (q (q (ReplayFast.packedGroup 6 0x2ff41298ca1186a094c0da8745036e003c009804f008a2b7c27784f30a462f0452e838d185e101c1b18361039e070c60a43619272105c49d40e398520b5c615851300a60d0c02a8bfd01c6328472f85db18690d6601e8e2881c7038c12f803d17810b5e02a8dfb17f9038e12f8261178230d416b8e2880a7038c52e805517fa158c6fd8c2b0066014c61785231cbe41140dc8c8515be013c130838d178230d416b8dbc80a701545fe8053009e06d412f8c2880a7038c52e805517fa37ec615834b0066158c5e08359190a2b7c1c690e906c2004c16b8ca1036e30d4279840700a60d8e118821f1849014e4b189610952014a16bc26105ad0d866fd8c2b036a3c1c16bcc35080e0b5a1accdfb1856144c025909d036a30d42038e2918520b5e1238253184a197c61340e380aa2ff461480451e0e30d48128c2f036a094c7b3407b950602ba02ac56318fa14540f681f1139a2b7c03d8a5d0082038c09b82d70112022c83b805500ca018c09e8145088e3054585803b01062f3c0e4853703821abc3518e23035d020e2cb808285af010416b80ae826f018409b808485af0d0c4e68c7d0032025c31f8b5f026e04f40a28007179e0af416b40078b2e0d640038447037e020e041820e857b072429b805b2045038e0f681f115be01ec52e8041139a158c63e8a6703423cac15e80e3007e00ec6368bc104c6092405a80af184a006400f8a83082e0d84083813104e60b5e8558c1481c70af411281a11e5607b403d8a5d03e22b7c28a856305ae1a843558e070e4a0d8c5e781d306ca0d0c07143658082022402a8063205630521b1c51503da07c456f807b14ba068479582bd044a0b5c3548e3b00820d8c044907700c62d7c60a81c5011e165c619436383da01ec52e85150342158c1a1836306ca3d14616838706310b5e0d7910103a630548208c2e857b0684795856303da07c456f807b14ba0af416b8041139a31f453380b5015e0e7c1d0809d05be185c61b439f83da07c456f807b14ba02d402080af06fa158c53383a7095a0b7a16bcb0b007601044e68c7d14ce068416b8c81016a02bc1c2839d073e007c04e8f45080e36f432f8c25057e16e216bc041139a31f453380b5015e0e7c16b809c857b07b40f88adf00f6297402089cd0ac631f453380b5015e007c08681050952118c04e82bd073a0b5c71c42bd83da07c456f807b14ba01042b180af016a0df463c8a8280f707b40f88adf0a2a158c0d0803100f63d1415e8f2b03a210447b08bc1009213a461680b31c761aa405a80af035e007c1be8235021a0e9c2098c3489d3012405a80af070a0e7c00f810d020a1014231831d1c7238ec354901b035e089c612441183420af479581d10ac601ec7a2803103da07c456f8515044a42fc3548e3b016630b47c38cad0b4e30ba15ec563034201ec7a281ed0a2a299c15e822504ae095411f8c8116163fd461286b7080e16bc35386a90e9a38ec2e685671b790af60f6873905790e663768568857b158c0d0807b1e8a2f3c15e8c8107320e142bb4399869607540188515063238ec3a586a90e8221942a484e90b8a15a215ec56303da0e6453340e38a9214dc29a8c15040230ca03dc56314ce31f40f681f115be038c03d8123057a2c2c09282ab184d103e06f903487333d5416f42bd8ac6299c63e81ed03e22b7c071807b024627340d082bd05223caa15ec04d04aa0b7c16a810921e6392c30084111c59038e026830d139a07540e881c71fea30bc6138c150a4209540cd853f05be0b5407186090eb21694312407b83da07c456f804d006214542b182bd17823f141cc81af0d5219b47da807a8733299c02689cd18fa08940718c81045e309407282df05aa04342558601081e189404e8f77016d038e0268e21082a0e841cc810d01c6124c16bc61905bd0af60f681f115be273428a856318fa299c7ef8225045a08e46128c350a560b5c02682df05aa1d6415e8e3e85af186415f82d69fbf01340188fdf035d3fd60ea81d1038e30bc0038c269fbf1aa43368fb500f63f1602680b51ed20e745af80d318593d860d08f609f6b015c7b48b5e9f0f0e1405a4f619e56049411981d101d201bc0a388569eab187461b4f4598da301a795cc0103da309a642cf6115c9320661a81ed190931f64e581ed13b131b663681ed18552c2e5858bc0979f30bc0f68c7c94cf433c62f45778aee299c0f680b515d616845774a6d827a0ab2533c0b515bd15de2bb8c8103d62f3a2bbc57714da3d845338045204a41847838f5494cf299c0f78a5c94db15dc29489e30b4229b2640cbfd03de3caa2bbc577190207bc0f58f2b981a16846094c818aee2ff45e7c1f11862168461b487787120354418457790ee167c2948c811e9615dc5e78c5918e231ac2d885eb18992f3e43b852919022f3c75bc04f03712f3e2948bcf17a62f1c2d88bc50bd6167c5e64bcf8a5201bc7958c630b62051c6298125163f212405587fe90ef32047a5806f1ec22c7c75b825f04a6051c7a281ef190a426c6368bcf080e205c05588769e8b01bc0a38c31178230d46138c2b024a0e3420388769d6f320458f806f1cbe3e1c7a28eb705593e360558816963f3d8413085dd0c3a2c7a640cc810aee3d841308b1f0c3a0b7a2bbc52d0aee16846324c819f0e298c42e8c810906121425580ab01aa24044818ffb0e62) (q (ReplayFast.packedGroup 6 0x22c423384a709ae19841f788b68cc33abc45980bd1f061a6c3858f41116904a6370828d0251197e1698ab08cbb22f432e84671d61197645e88b10cba194432f8eb5055221e232fc2ff125631a232ec9371c250c8e1b8836d0646197232cc0cb1ea510ae3288766828b01d40a2434f9dba395c74a86f50e2610ac1a7461985f6057c83281dc8c2f193c40145db8cc21cc22e6c101083916e614685f08aef119c0c28f788ab7117c251851582261a62238c8b308e216e428a88b11d5e003228ac8b10e92156c2bb84a70946145445e45b991663f642c0c64f117d15de23390748ab7394444045538dae205a290c5bd17b1145645a88af20d622e2274c2e70f6511c623888b288eb032c33a447191623f6475783f70c9e0d5c41f88bd117e0a8422e88b905d61962223c471085a11d47c24145852a0512209c3351905104638d8713218d102e7d28fd087630ec47c1438f894e0e3c45b8eaf1166202441f80751da220fc40481871102257c05e82e11b690ec608b84708743009c00b81051bed05b61ed816c873f12b46db411d823a02221b9c26119410d9e0218f3486cb16042b043258bae43d218bc11505160bbe67d86628573307c53f42478086042a0a2c0eb081504de08a8ebe826312a419240f38ab63bd2076c023004e05947cd40e385c6385a060c62b04ae1892041c1871ff9015625585fb06e5014e1fb875c800f0ad411f821c800b015402981ef01062b6c0038c07009a00147958c031392271c05a80af07420274060813105b5030615f82b917fe09c46024083800a001c02981ef010637ec5738c4d00963c1c63890450bd631aa041c00701050016003805303de01540028c03010737ec62c4005800a020c6fd8ae68107094c3a2400581062b6c603800518120e7405a4005809a27244e380c114b604dc0028bfb00c63e840a290aa800b0d845ae804d026e142c2a980e30d0614dc0ca82ab054e048c09e822504ae08fc5de8c1117fe16bc609859b181e0ed46d887511be2001407640e396ba0254702872303c6038c81e8c0e81c70abc2c68205180a060449382ef05c624c2060c50b069a03045ae80e303fe2fec0798207181d03ce29a80f281c7073c1b240c180de02ec04a805701a6091c60783b51b62038c060424794b62d741a6824704022fea123c537039e152480f8dea837b14e41da80c10afe038e36d867a80f7013405a82d505be02bc1d086010139001e02981ef00aa038c03d80070107020c1298e5f0e8a2ba2003c07b00aa001c041407d80ae00cc28983490166034c03e41318c2e304a06ec195012a015c32a4007800e01ec071805303de0374574813104be1d12098c04b1e0e31fc627803300de0c4c5e68147024a08dc20380f1187e091c43083b1083d03c6203851301e10376003803301c6144c02981ef0a4606f48228ae3159e397c092822504c2091c5768ae1080e332c06f80dc81e3037c07880dd8ace311a003c07b01c6014c0f78055000e03740988a35208a2992098d025008a2ba46278f0720c231fc12f8247179a04c461f40dd80f60154041cc0b0b4a304a003c39f138e272456d8a5b1816010409b836706c2001c045808900c6020c08e4007800e0954536407b81c6014c0f7805501ba0d0c1a5831700f60e7e1298745036a011451a407b95b6296c020807a86c7118c71c4317862e03741a38055181216a4609431781ba0d2c18b8ca106c641842f58a5e86c74184535431781ba0d2c1a180e300a607bc130831714d60b5c576431781ba0d2c1a1805303de17ac52f8ae305af011403d4131880e00f4289865f1f0e0c7206ec0e300a6065406e831700961d1484e81b904be091c12984ef073e0d840988095207e0b5c02d8363188a09cc62943638a260c241b1803d06b21ba42f5865501be30e21cfc0dd01c60c5c3a28253213a104406e80e3062e1d14129909d073e06c416b439f81ba0c5c84e80e30e8a091c12981fd073e319c622827118a50e7e06e8317213a038c3a2822504be091c129839f0a2617ac1ac90fb18721ba4349840e873f2f4c1b1c5eb17890c5e02980e301ba144c0f78317194206d483081b715da003c0278a3509de2b3c1ac86e91c0e1d0c0e18adc862f09841298aed0bd62b8a16bc39f183104c65b785eb16c5037602981ef00aa2b6c05a805500a607bc56d80dd17f607fc5ae89c9138e144c1c28201181e0b5c18c802b006600f452d8bbd00c63e84044813108d242aa16bc6e90e4636c460983b50b52302206ec05501ba296c0d8c1cf05ad037618b853700aa014c0f78adb0a8a038c289855300820d8c600836116ba02d405783850c7e037409e8bbc81bb016c04a81bf061206540d883190b5a1ba470386551bd6037406f8cff047e087a1b1c1ef15b6010429b81cd06c637ac7b48b5c862f14dc02a805303de2b6c0718513005600cc01e8a5b177a02d40578f69070a007c31f8b5d027a3cac0e68deb0d5e1bac18b84050bd604341318c108823297c2f58a6a873f17ac610436583fe2fea1b1c51320410d860208f6885af14dc1a5851301e740843a140e38ac601546018c85009606d4822909d044a317463180e3178e3dec62482411876037c01e84070a26319416b83590dde1a1407942d7868e16a462d40e3a13a318c025904518ba06d412c85eb1891014e61480e3184e0b5c615805300aa) (ReplayFast.packedGroup 6 0x100c4c146b3937e04944c94431885e10c22bfc1c70a7102ce06980b280b7034402d40b3870e02ca29cc53920621acc2bf479f871a28922f0c5250bc11e761c58a268f271e4c5a28d8b071636323cbc34910ed1e4e3c98d9707122d4a3c9c387071a2d32338c3d9155508d65b6867117ae08d45f8421792ea0c544bd41bd8bee062a02dc05b037902ce05983491bfe1c4410b41bd812206f23c8c5c3218d0c6e1a5831a8f1f00cc876455f8e9a3b3a28bc49f0f1d00b60169038872712841c945138a2e3bfa1b2c60506c9077e22f81de8167144c05943d789320f5a207c231081d0036306800c814f029c2af478f889e3f6a196c46306591e2e22790da85333f3c14c477186e6361a3b1c04f04b206d23a0c1a314e232e40e78c8e864f12a419346f384a60e660db81b509e200440f4431d8a260e6418e4393879e0e4a119c22d04651bbe6d584451c8d1b6e3258fb68a77164437944e385fa16440658e3d0de618dc27144d18b22046c17e80cb0de6060c2208ef8882317ec3258644821f113c1fd84b1066a1042076c7bb01da14ec08784d10f961eb43e784b706220ffc1d287d30c0e045c174828d1cb2293c3e08153094a124a268c10f01da1eec36887ce821f14ec07687c3021e13422fbc4a709ba1a0c2ecc467030d043e757810f0f821ef43c583cb066a1fac0a981172115134607684d10f960b243e94599852e3f72268cec10a750ee621a877c81db03b429d42798c9e350a076c3b90f961eec3d2815f0fd616643e180ed0bb2134408882f704f116663d284d1088a0bec3278f3084f309e43cf83a50f4109e62cc87d321c60bac54082790f01166600b801d0f2e1ff4175879d010e26543f444d19e2a1eec3d284bd0b3211942fb84d309a21e943e187d305ee1bbc36d87bc8ddf0bac6c246db8f220f4c27e87928bef394c3d245d98f4a12f408d85d9124e0ee43e545d98f4a14ec1dc82fb1dc61f2a29dc0ed0f6d125613f8eda883338e4132841887731e9407683b90f6d0f362ec872a87731eec1dc87d3079a11a424a87271ff61f3a24acab515021f3a234c4ab0e810f3623483cd0dde17cc3a089970fc23e743f14469879a1bbc2f9874107721ff42fb86a4879b0ee41e687d30ec60ee41e687d30fc21f8c1fcc5f51f390f3624a843702be12fc3e1831107fe417c1e687df0fc20bdc0ee88b108d21e3c78087dc879b0c441ff905f092a0ee43e987c10f860f3418883ff20be10dc21a815f097e12f4187828d05d60bdc72981dd026a11a41fc8d46892b0ee43e9849507721f0c22a84bd002e009c011801d0f761f043e290990e561ccc2cc811b21b643c43cd4495892a0ee43e1831107fe417c29d87d30ec61f843f186db0fb91d8e1d287ce8db733bc2e187708a770fcc1dc84bd061a005c187801d06d6166408d808487733b0430386ef092a115418684c50e4e1cac38387331cb614ec1dc87bb0f9e11844c288670f361b6c3d8453b8c0e1bbc24a8455098a1cac3998ec1002e009c011801d0f761f3c4b287c488c3369c3b1853a8773181c37784a905f6057c21a843708c2391c0c1857901760ee21ddc44503b90ee63e187e707720eec19a87e48feb0a341758fdc8f230f3c1e587908fd712dc18883ff094e1faa346c28b0d1a38c23bbc7030eee3f523f6c5f50d291f1e17b87a99dd219d22fbc7f50b861ff2076c0ed0f761f0c2fb845505c61ea43c583d521c23a822fbc7ed061a005c013830f004600743e587c707ee3abc37583690f9e1f142a2849f089e17dc3fcc5c30bd91fc625181548fdb11a423087c7002e009c011801d0f361f1415082e31bd91e761868017061e00743ce47c7861a005c187801d0f961e7623283f712611d0e43a85d90ee91a3e55983068bb31ccc433445385c61d0a1d0cce716a607ac69140ed8f761f0c22987bd0f1603b43e98feb0f021be41aa87a881db13f4157864f074203b43cd879d0d1d0e863e0878b061a00742ec905319321bac1d08f170f36098c03a8aa48bb31f3c186850109ea1f1c2ec8d8e8fb70b9c36b479d861a32642eb83a08f2b18341c744fd861a005c18880231005114e3de87c30f7613f41e884530bb6132227ec4fd0fda11643dd87950f3a18f436e86e1156a1ccc7f587fb051a219c2de8e650ff21f6c7dd87f08f3b1e7403a893712733ee437049379cea1e723edc4a920b913f63e1838507f20f2c3ca801709fa13d400e854f0fb602242a38077155d24c6042836a924f119c2cc4879a0a63f4c64c48618b7a076a2f6c6110e6e17b2076c4bb094e17ec326871901d9200e25283f5015e0ea21ebc44b07ad1ece5e48afa8eb3070c1074233846630e23a8c281149d1d3682d8de68d1f005c0138023003a1f143c587c10f7a045414584510cc601d418a868f0e9737646e8474382b238323a0c6010ddd043e1fa810e8e733eec2e18e190ec11bd623184188ddf12f40af8f9a8ddb115474446eb8946417236dc5bd0b9b118c2e6469b94ce300a34ccaf5161a07b45964689895638e2341c4a709ad06f62a881bc86b314341a58358876f0cd418a83771ba23b141db467b82023a12330cec31d71197608a84df05d604a43aa438f917a194445e865d11620e3c404447385d6045433184730d110e3e38c883f051a0454757838f116622fc17582ee8cbb220432e88bd1012061c32884670ece))) (q (q (ReplayFast.packedGroup 6 0x10c1848d3682ef0a0410585190a7e15943038603043a0b842fd82d90922120c0bb857b037e15ac6f9813b03b915ee140820b0a3214fc2b2817705c217ec30386030922120c25d857b0c6e42040bb82d91be6077409d80f901fe33b40cd8f568af705dc2fd860705b2180c24884831be638940ee45658c0e0b842fd849102fa046c2b2456b9a4a09dc676456585b23a5a29fc2e90c0e03cc2f98e8f125114de09d8e428a330ba430388850502181c301821d05c217ec16c84910a3205f408d81090552177460e8d248a3303cc30385f30a3214dc2e588dc8a6f181c2f9853e8a33181c0c288db01e6181c358884284170a043038603043a0b842fd82d9092210dc29b817d041609dc69281430551082e21b849105c214dc0be81830c0e17ec07982e90a3210d416c85f30416134c46e85cb11b514fe74789708417191c1058cf88a6f181c17488848a3310dc170846308be077442a8f8912510d762e28d40842b117c6f990a705520d7205fcd350c72350a021c281172a34945f38215020a00ac024804316462a3c04880cf00ae02fa273c63918c903ce30385fb05b2180c46f821d05c6084c69480f305fa224a079c5fb0c0e237c10982e30be6056415980f30db10f460ea8c9086bb084c69242b185ee3d620c8c1910f3e28b2123c38d143507860a0808a835f0d7478741ad929e0bd448f41a7943a284c2f58a20820f401c083419187121e72099c6b90d8a103a092c0df02660ac40f041079322094c4c9408f84e627ca03fc273137100ee1fe8403087a10bc086814c800f001c4f3803b06e627e201dca070076001c4f3804f140e1d8c0dc89f70a461fa201dc00713ce00ec4fb807f1402148c2d889f880ff26ec00389e71bf627f4203807f131a10e4217854506960dbc1fe88f4807701fc4dd843d085e09fc0a6807f131a049400389e703320ff46fd89fd080e216c0e581d713e22804291853f007501fe03f89f7000e279c4f190250a5a1faa03fc00713ce418412989f880c714440e485370a9100ee2cf8597035900b611c808e800f282401d8007131a07542bd40078f8600ec0038a09020e146401689f7032211fc21785a10b4a19442d48a0109b215ac0e481410aca27c40238246807700ec5048107005a27dc2d08a0313f2139c16f82db0d42095411f82af0d2626ec20789f48077001c3288a08800f282400381a7112e0f444ce8063131a00c4083851900fe06bc35587250b4a28042b5803a8af716945004063834e001c50481070a32225c1e8899d00820d842cd89b1140a018c03f87bd011e27c21e8c1f11406187c4fc41a787a2069c4fc43d18b4a28220d3c0071412187c5018107005a27dc24383fd08fe28040e481d513e226340d389bb00c60104023899d13fa0ebc0f88407071a255a031c02d13ee018c1e8424780c602120d3c3fd0806095409e8246800f28242d28a01000e19942e089ff034e194a1e8ce9d1395069e5018a090b3628142a8856b020e146431881a713f2139c35086ab0e461c942bd83d10a9117062d48a088acb27f41848a031402121c1fe843908fe10bc4ff8369074e0d1c1c3897f12aa0c644be85651c761702003ca090b42001a2b5c5370a6a27c41008a0489cf00b44fb86b70ba226ec4ce82550bc1069e244843b039241fc4f840079406041c27389f9005a27dc50485a5140214640c8848908020ff421d86530b3618c450286490aa214d400389f50b5e069c2e187ee89cf280c50485a514021fdc01689f713f2041c45e81f1133a01fc4b5823f13ea139c31885af141214640c8859b140a154429a81a689cf194c50443f1838e023a1efc34b0f1d09d623f842f0b423ea2083ca07005a27dc4fc82570fce0b7a07ac2f705a101fe11282390bc226ea016c02d13f100ee2a485a9069a27fa016c27513e21f94016824913ea07f413889fa805b272c4dd803b005a1c8413a89f104fe122c21e847f085e02d41c281ff136208040fe8a050306061c0c5814d097e018c020808906860fc473b89ff0b4a0ed450083df03a6440c6fc8710805b1c8413a89f1133a00dc07a898d03a2139c50091030d5219b403f89bb024a00b4083407f9402263403f810783fe26c203fc3fd080601fc016834b024627f4028810689cf03d44c681d1133a00dc3f2872104ea27c41fe81ff1362015c04884e7005a048c09289bb201a410a273c1910cd219ac35181af10ca139c50386550496098c4fa80df137503d613a89f101ea074c8208a0081eb09d44f88201133a066c24383fd08fe272c3d889bb01ea280429f90190b3e06b44fe83af1406147c1c687fb129903d613a89f10402281401b872107fa440c35386850cca280c2b58943054203d2332c5a1141115ae01b872122061aac39286650a6a14441fe81f10aa215242b583430bd60e1418a8a071ede27f23fdc407140d1f963f2898d04ea27c41fe90410fd61f9c2ee47e58fca26ec390827f087a10bc03781d1024a053442b47eb940e1fa62f58a008fcf187450447e587fa100c2f0810d00a21f944fe8721133a121c23f8a03075e07c41c689528fcb0b7c30f8a088bc3012487c42b58c42178213ac27504e627d4200840304460ad44fc47b187fa100c02187b08f8700ac3dec031007626344dd87bd139509d613a89fa8e430894113872113e91ef61fe84030f6304e408347a187fa) (ReplayFast.packedGroup 6 0x209a4adc07500e624f24acc1871891255e2ac877492ab39844a9c5590f0117b62e185ec929f01341d3494d8a8a367a49dc18b18a924de3298d42926b16f449440f1807a03c2498c0b509524002494c4a917b1249e32883ef0bed0cae6c5832b169924962d181f70c4a030414683730829103622785c308191d863b08866923f0a3434746fd8dfa038a44bc2a9215921f622f842a86cf0d9c0ef45e78b62179a305c60b10f913ee27784fa8ba3032c2e840b3806602ca18dc50f06351dc67b587708b070c3c2c147218c0e1c821dcc64d07711dde231877688c3117423048779d163c7a30ac49f0c2905ae325816a857b144415e487580de3222214c2f3085121961e58da888470b8c211467b97b2095c33d485b9ffa16a41ab40e18b660382360c2a10d8104a608a812884bb0974131841690af0bdc3f2447388ba11ca29cc3b50a71058e0b1837d1ccd21561468f969007128c3fec45f0ff71fbc73a47f78542117419a84728fdf156437047eb85fa179207dc2fd0b1a395407d86468fcf09543f3432782060c9a3f4cc8900011f9e12b8a628fcb032c2c783ef1fd11f0e1018f528f7b0fcc63c837d04ba0c7c1f980f901011e3e1bb878e8b0713d4280858280ab192c02a47b1861e0c441e3479f8c021a2a3cec31f07551e3e1e58f108eef03fc193468b82be0bdc3378f588c13182434543b7889a0f2c1db476da02619ca3b4c58f07cd160e2c183111f5603b2396c1f115c91c9634383aa872f0e5c05a4673862a35aa061c67301850f9e1f385e28e23032c6ea440d9cc610320eec15f05ee0772208c64f0ecd05fe0bf871108211b6603a83d3156d05fe30386d8823f0bf429d811f01da05fa29dc2fd0a76032c222818082fb10d421b817c8e471c8c72346478c8e191422290fe8e470bec2228f188e430bec0af82d08e23162c076417d8c8612440be45858b2203b42c242779a4a33b413b8d348dfb12140bd419781c612140cb46db84262f8236cc2d30db51b3e1508f471d5a39ba362c2a1055e1b0608a82eb025304a418046b985f61ea235bc167030e0032333c6670df915861bf85608d630f6400046ab891a123c16546a99cc2244a353d09707351a861ea8b6715a11a66866888e8d27062c63243c7878e03b2145c28b0e591a266d584451e650ef630383bc8d0b39dc2418ec88cdb163c1f5466b817a044c25a845b07a60cd4223c4470d810c5e1758316877b057c25e82fb1e660ef454646698eee0e4a2f6c5470bd9199605384928293119c0c2811b0291195610f88368c930724676420b8416211231ccad517de07bc5ef4637954a33340ea8d768c3f2d046be81ef1a2d180e0f78a968ba30bdc2e845dd85020a1442c45d18b1e3fa207ac60101e9105620a8d090d3207ac65d45cf890a0b3a2e5c3fd0b9e3c722e0c601059d16c61878311077e03b210cc2191c290b1604d82c50aba18aa2c1c58f01da160a13ec4b104f902de00f8013016d165e0028c5082ff3d5c0bf457d88c615aa2bdc04106c22fd22b5c4ab1c02102c34445658956107a2a7c40b1c7114fe29e854e8a6f007c00980ae8a5f004480145198592220a1dcc3b91cd5139e27784f91fcd12ee24f85f505423b8222bc28d150910ee21d8457194607bc57c445783e207b4588443b968633440f58d18882b1a640f781f1193d0ef621d83bc87a31cb47fd435d99321db4531435188b61be472d8f3b06a109e6148828d10b1090e25683ac843b00145758c3103d6303210ac4a91d1906fe0df8a7e82ef05dc3d940f38e663e0205fc4550b8a1da47af4043817e03cc02186070922234c4618845042a18e410e8935110e1cbc73942158086230c07985c50c0e02fc42285fb05b2180c2418215214e03847bf421d8d2223aa10ac0431186181c46985fb05b2387a0bbc13b106d02fe05f8043118502fe0bb81230086180c2fd860709060b6447588d3053608540918109017e082e07588e882ef03cc021860711a61a4446140f38bf6010c47640bf8bba0b644ae8bf0808717ec02188cf041615f405f80f3092205dc31c8e73030a010c466420b8086181c46041778c0e17ec16c8043017e120c07980e302ee180c10e8d2f092217cc04682fd086a39cc6b082e304e21a942e18d430b7a14dc4ac417792b60bf41718d6081c7061480e40bf8c0e010c05f81770c72181c02185fb05b2230414680e282ef05dc0c586070bf60b643278d6082ef17ec30390b481e7010c4208607008603cc4608457119903ce30385fb05b20a34154827881c70b8c7208d6105fa220a05fc2e305d22492021c177008603cc2fd860705b2180c2f98483052e423c2e283010dbe1cdc743849f017e082c09d81431be6038a105c5fb0c0e0b640218297055202fa0dfc3d119e905de02185fb0c0e0b642738c5681c7223c0c286a5121d03862318df280870b842fd860705b2180c10e80e30086146410582810c0e180c10e80f30bf60b642448483097637cc0bb8e39061a06fc4b782a91fde15ac3d980e10a5e090c72641bf85020d7432786ce82ef120c2fd86030a32082c6f9804305d2181c10e82d909223dcc44282e102ee065e08d818502f905de14082a90ad605dc00d81c282ef041400781c28087146410582e90c0e180c10e82e10bf60b6424884830a7e05dc0c18daf02363fbc6f982a9050234940cb80e9082a)) (q (ReplayFast.packedGroup 6 0x1944327859b0b4216942d48697001204cc40f87d711620af40248b7f176a2dac0f684d3016a2e447d185370136250419183d3127904ce45882bd00b201246c88cd510ea07b40fa8d1a80b32dfc5da81c703da2e240fa8b908093034c1da878d10560134024893320a617b2004c6510c9e166c2d085a50b5222c434b82bd0a6a00243ec87d5128e04cc0188511081e06a45d6855103da159c5c781f5170e01640e081b103261abc5d38bb10d461c7c29591030b5a06920d4c51100620d342a4873f0d4606a4881440f816a018e40f87d70b623e8c4a080bd123615dc031836d08ca0dc4026844306760b6c29b8e1d056104ce328864f0b4216942d486970b3622c415e8009128e1f5c3ea87d90a6a16c425b813316fa2e044d7834d0aa2142c2b3893d0a922d7449f836d08ca0dc4190873d099e013419c833b09da0b6c70e85ad0c1104ce328864f0b4216942d486970b3622c415e8009103e294c60484d3016a3e8c16d8941017a246c2bb82f71e321bec03140098a6a07540e781d702662e045b88b770aa2142c0fa8b7316ba065400582db05be2d64157823f04ae2dd45c285af081e1b24363873b0d7600240f1413383ae07545298cd715aa32dc2a880951812002c16d82df17b60abc11f825703c632bc0998cda857b0af42bf88231052034c40f81d10346196a414cac903e22ed2411cd9103e22d1a32dc0d3076a20b44178823105619e449988290bda209c42e84a108b2040432d457f96fe335457f8cdf076a034c1c5882b0cf220a215ec53515ba207c5658ac103ea2af428882bd0afe2eb40f88ac68aff0d3406a8549157e1cf402c9088857b207c4a38a53019e2d2458485510ace15fc15e893f017a0d0c48d857700c52af65668b7d01aa2af2566ca53019e2bf2565cacd03d607b45658a5316912b760ea81cf159a2b545298b7303ea2dc256acca503ea21d2566cacd14a62af40f78b80959b2bf40f78cd694a7034c1da834d105624cc41346978b5216942cd864f0ca21a5c1b98f6b1bf6298c1b685ed159a1d141298ad501a62eec5ad8a531752101c4b94ad59b2636646a681d720952b3656a8acd01aa2eba2f6c81f105a20bc40b88270bea113424f85ec8d2f22c42d485a50b42166c34b8bb9176e2ebc5c18add03da07541a68b93127a026c755836c8d2f1944327859b0b4216942d488b115c216c456f80d318ee365466c8d9309a602d40f681d505b6405c29b8a851a3a07940148323009a1a5c49e4ae1903e20b44178a7b1e3607d43c0873315c2366c67081ed1a3d2b860eb81d50a8e3eec6728827102e159c1b6831f10512b7e56a881f14f607d456f8d21162e07c46544adf95be07b40ea81eb169d2b7e67281ef16012b765db8baf159a2e0c06a81d5103d2b5606980cf16952b0656a8b1301a62b0256ac0cf01aa2e3a544cb8d03d62de218dca89147900ce019831a959f02b469b41658a6e0592544ca8903d629ca559c06506d12abe56a8b37080e2cfa555c43d02991df6775877c9543330468681eb16692a5e49f8fa312811e363c6882b0bce3d4c7244a8d83e22d02542c00f003202ba541c09b1f5929c66879011167129b60698ac48ecb07dc6ad406180c21d92535c05b1729299e416807712e9072e5838b23039628f2532c4831c2129762418f38949f046c0c14a35831625923e1c18b0d35178e3e185e308823e62359c6b314250f1e28083110b0a0f1a502c0411b95280e6818d3d03da32ca15cca03057233b2501ca03038e307c6594a0394e6071454743499406281469d81c519890d1e1a38d65069a2a6a1a3c34706922a7a503ca071ae928b65398aa103da2a22502ca05140527de4fb8d6c944f289c6628a7303ae32ca513ca2703a2074c54f4a279a7607545474a05839a072465941bf940a06fa512cba1158a07c45bc4a09998235740f88b3489cf07f427381c2940f33140f68d10940b28140e481cf14e528166628a9f038e33d2501ccf51922074c6764a019ada330c0f88b38823b047404549f79a1e07b466140918122033c4fb49ff90a601d447d49f980323ec242cc97f11d91cd677e81828dfb27e445043e787ce10cc68045bf830a1bf228dc5510a710c665108a1b080e26fa031c95b10b100fe28d803f0632435403143c7861e0f1a2b4c51b007e071c02c8349210640ba0c9c1930a6a154481786af0e6a1c7c2df856893fb0d1c18c90d5206527ee0a0818e93f30a7c47240ad812203441a383890a1e02b24fbc50b071a31d24fac807107a01d444f49f3851a159c30a49f185fa163432349e7903a203440784df0ffd27364e682e305d623824e6c8d305e223ba321c48509060bf479e86428dfb046c37e49cb879e05c44a849bb900221a403b8858937319dc45449b18cee240a4cec90511f60f2c48649959116222418a888e931b0c5446a42f3920a0c5447d42e585ca234c17988ee930b203c05e88e69307045c3a8497f8b8623a24bec4a10c2521764ad880084c316f485e425f84c2097c42e497b9bea0e9c1d6804d065e13c400147f98bea1fe24b8c28f123525be233896b82363b924b2c00518bd258e5918cb303d6340a396cc5f0e5a300a4b0cb23196607c469e495fa0c206d402781468817118c700840b06c51ef63bb87bc92bb159c5a9465b8bea298c32d85bd1d31038623180e11c85256e4ad881f00f2) (ReplayFast.packedGroup 6 0x194447641318c1a0b7c0a888450c9e23bc458833b11d2117c251813111ca12842b389570c2504c609881510012211419c833b11d2128c22f876b02be1eec3dc825d13f2021c77e801b05610cee327852b11dd0ce63278151108a0cdc251845f11a62554477433791a623bc4bf8e7c82a3193c47785f5026218342bb88e50942054446182d90b8a3b8c7ba839a82a3193c47785f50262152447480d30ef21dd43738733104a03a44b7827f1f7504c6443864f11de04c43068845066e0cea098c60d05be193c47788870672128c5ec85bd02620d344724131910e193c47783390afe234c3dd87b90fda05444c28153026115fe3a780bb1ea626122adc185110a225482a88828ab323fc7c688b88a93046c0c284a30cf514d67be88868a570a44031450b9cc2218a276c72508291386471825d11c913662e185bd111623fc37b86b689a70b0c33244bf8b8a076a21fce4f112510ee48284259cae235a207c8fb0813395c46a43e3903a395c4064355866625341b841c1830a07021a6c4a10d4d0ce62fa833911d10cee2ad88e88673034c73c876e866f23b42fa85c3147e221a15fc5f5084a39c215ec2eb0dad04de09b8289909a1f6c42142718cba2142129c7371fa9092625088fe83af0c2c2da86df08de11ec39b86111f6616f45ec891283ab224c1768a5483a322540338918838f201440582ed211d058e44988cf028f0a5c7e1409f826e238415082e3013e3b5a09bc5f5139a13aa092c2a1060e34b4370409f8e663eec2ac891280cf43044684009826e16a4327865100ce00240e388ed11de0d5c474849f0b860e6c3ba873301463eea004c65100ce04dc00485a90b4a168432784d3099e027a066c8e50f22238a04fc1c7013e22c406581f901761dc40668125113a239c06c88e2824b207c4008353104d03361b6831f016a0aac20a80a3851e09e2033c137001216a42d2864f0ca2019c1ab820303f20b6c16f809f08ce1364241848505a2092411f8146813f23a447688ef093e170c22785f50ff2034c3bc87750dce1ccc2048fbb06260db4092827880cf04dc004859b0b5216942d0864f0ca2080c26984cf030e07e447782db05be046405d84b700ce2f6408082571e9a0dc4051809f1059019e05d80670bda027c051c7ed110d027e4a3892f12ea01dc2a382f51551019e45882db01760cdc1b6837102c60c4c6fd843900ce10ec06680a3013e124c2f982bf15e6074417a82710a2e24b20e8c695125d04460888a3a838f061416f81c188ce052412a8f48826f194416d864f03820a8422e83070dc2396c36288ab026e20720e0c6510c9e00240b082db1c9e069642883a510a5058605d8161112a0c2c2708f8282c30e944548893053e0bb479089508267214435b883a8223180c54340d3893e3eca02cc8530dae213202bc81d103604cc3ff400981a61944327859b0b4216942d4800902c2134c26780590092000416d81110cf2174414f8057060e1b743708ab50e66070448283d911f5044614f83070dba1b8455a87330df2396c0d281c703820bdc0c28f190556044454a8f0b0a8e211a0e3c90d06aa23ea0e0c29f0bfe23e42138888834b17fc408405982c212dc6e0804906e2110c1b682db1bf6373c16f82db00020dc419d8339030e04640b181a500ae07040e18058838303440d48a45076a22da0b0c00b00020b6c33a8a6914920ed4486890b10722232005c00b078904ce25d881680b3016452840d38b3616a40048133103e034c49e800107b20f4c54b41338b3616942d48009000204cc55c8a51076a05847d188e682c302d452080d1101d04ce069854711c504962a38133054621a2069c65105be0b6c00485a90002166c2d085a5096e370423283710886034c26781250232058421f8186824b0dc419c836d000216c4473880f0f720f3c09288e4835328dc52181ed147106961b88439033a07940f382c305820c8c7eb416386e20ce41b685b1016a405c092c3210c16058c19140d38e92030e473880f079e239202cca4d0392292a005c3c30866120426c40098b5216942d0859b0c9e1944004800b06e601247b58a631bf60db416f825301860a2402c40c383ae0c1c37087330a8e030a02ccd4b1aa62e646a880b31a91002e00485a90b4a168432786510016012416d82df055e089402c8bab1b22335443a803103a207d46a58d1b04aa08fc04a81ed17ee0494698405980b20e3c1d288be80b301640698193903a0e9440d4057903a206c41c88048017002432786510016012645583a51151002e2d485a50b360754005834d009229ec5c180d300ae2042005c1d503ae00242d485a50ca221d465b81fd199e064c00582df04ae0aac1748a6319b6052444785c31125064e0ea8c0880af11940358370809307540e780090b5216942cd864f0ca212fc1a6804900ae2dc40fe8b7b05d623ea061c8f51f7623e202bc05701a60ed4419883507c620e4061870e809337042328371009201ac5b8404981a60ed440a40098b521694327865100120dcc7b58dfb14c60db42f681930092251c4a48943127a116424f87f88093299c03b8973009225da0c9c193209624f41a6834b1b11064e03b81d7026725cc4bb897500c7127c2e1844f1d35012624f844f0ff1002634b88b10b5216942d0859b0c9e194415e80090266251c0248bab1b22018c2b3893e8093))))) (q (q (q (ReplayFast.packedGroup 6 0x236446a82ed06ee05c418a86ff0721058600d84e911ad0496306801b0012180416980b5071e04944478147119504962538125015605842d1862482c3113c2de8f6f0d1e2d1414b8315118904964458127118d027e06680830036027c0b081a5024a236c44782e704a1049609288f91126237c1ec834e834b0024041816105b2006c04f80cd032e16fc0e082e1034a0cec48841a580de02ec36b88f9076e032c48541618106040e7278103028b16bc4884103857a0752066ceaf019a244c22789190b86040c3a188e08207033400480831c9e39dc1fb848120e2002444a801b120a24341e780bd02c22eca066ceaf0106006c04f80cd02060e9448841038106040c2d68125893a170c83589991109040e00483f70c5d033604180cd1222393c2d740cd8036020c004809f1cee0fdc240862f016a040c0558b4d20e20f3c0664103917a259c44040cd9216259c446409f88ce240c47f81310b86018e2068063133203a413f896b1115020e04f8845003602d404f88b101060b540928009019a02ac0a2875d1dee175c3f3810319322d54599835b1f5d0516004801b016a22c405588e91d5e238c03a8315148e3c3c5a24125813e23bc041809f11da0a2422f84a312aa234a066c1db013f020c04f885309d2210a063cc9914c60c4c07480c71ba1027e15080830012006c04f80cd08760494757840f00ea0d9c1548a98824b0a840928eaf081e05144898e5711b504964688e571181033600d82a1087618341c780ab016a00241838b330dc2095c12a823f16aa2b6459085131d5e103c03a83d906a1027e0418253019a117c251809e819b094c15081a50699020e0418845010623bc00d80831162049400481db0ace25f43b78779156a1c143738f1b072615e447383ef07d61d7406688e883b7006c47241258106006c004812511ca230c14d88b1016a0bba092c08305a623b2041c083003600240ed860d0d6e0cdc121890d024a0fbc3ae89128487092412143378266215c42542498bea0a8427582e100ce22dc3f2888080cf019c18342439116215c47e41db8106076c146801b00120b7c05a838f060e1b8439982ef118e23f484686d511fd076e15782d303b5054621b8e5281070024121808305a60a3422c8601094e0f4c34785bd055218942d18d4e8107020c25182af0491020e121808306860abc0ed83a510a627fc25f88d08107006c121834307660abc00484b703b609241fe808304be1f9c0af84d3066e17d442989ff02a10cde05a828d132e32fc5998d0b03d622fa124c1db0492214c092891284930af4124424380360024121860d05a60e3c05a8ed311e2217c177c0ab13bd090e00d8009048639dc1fb84a305de0f3c17780b5169a1564055883f117e12ec45e42ef9206212448284bb11fd090e47888fb11f217d433488b2841712d408b8de51de906f619a8459096a045c223401b8012006c2338766826f116405e83b0824f0a5c1768ddf0da9042644383a51129036e495896c818f3acc09340c185c60bba00dc137094a0024215857507ea3efc21981bd00360e7c86b80c71bad006e0048fbf026e0fd40de842b08be13f42528dbb048610dc21788e3108a203c47383d300360a44407884511c601d42ba80db01820424461820b066d0306458897b0181036e03a857501b5006e40788e311ce0f4c42280750aea197c82f810911860df4105801a866f0ab45f4401b80362962121c0091f7e04dc1fa81bd085610d419b8243108613a471788528487002409b83370856117c21a82a104861e2440683e3102e157c7328109055243dc40580eb0db5090e00481371f7e0fd40de842b086a38bc1508009066e10ac22f8dbb081e090c72b843f11b5090e48683d300ea0024215845f07ea15d430684a51b760b541c7897b0182036e12183a701520c4c06d83510cfd0306246837d01822a4c09684ec887f36ec150840f07ea10fc4e68300887f01d415085750dba1b8455a87331cb6198c09385ef1b3e16f420385451d520d442d585f307a615e4319890c866f10ac22485750cbe180475385bd066e210419cc2970d1d0cde150868e803704b400d4137826e002485c87671ff2061a144c337108904de09b800907ea1d746dd88e3108a23b4407897f1d4506962fa828909d612ec17388da826f00243b384330ed20ce400483f50eba36ec21f84cf034a04da267c8fb10a6207436c890c834b00246dd83f5067210fc157800907ea1d7412484bb034910fe47c885110361b644854339801236ec04542719e6e1c22129c8df1232137c428401b94ca3cb4043801b0d150926360884c83b72464360885083af01946eb4131893e0922033c2530dbd0026098864f0ca209c448c8009112a003435b84cf03ae019a004c2710672002421f8e4f0c9e194448c88d10b8a01bc0ed8852887f04c4327865104e2246400488bf087e15dc2a4890513e6244a21fc06f02a2214a138c651026210fc2958270887f04c4328852b06720a347e1843e8b5f20e444743398262193c32883390b5b237c27489188aff0a8439c4339867204c4327828d0a56214c47087391006244a295c3a502610ce619c81310c9e273432882d90a920a3419d834d91c21ce4489433b9df61b5c3c386e51d42229219cc1310c9e0a341d288951c822382158c4a304c309845ec4151854224e418341318262) (q (ReplayFast.packedGroup 6 0xb52004c1a50182014c30b81271d5e059c00485f7003602d409584a70bf618341c789251cd9056e17c8ff28257261440788e311ce04ac0de412785b603ee78a8052818303ec00480c100a6129c1dc859d09b9045617e864302fa136a060c00901f63ff40d280530036185c7ec80c1111e224c4468889132a113c3c888650e261c5c3838dd90f1e374406788048183014c0048fd90c2e3ff40d28127018223b442288e912fe239c4718115021d049e029800913b5030602980090d12030400480530c86070207dc0fb0c1a0e3c00d81a500a600240938805030e17dc0558e69111e113c1e487a30f4a17ec25386171d5e22344ca8f030b7a18942c9877c824f3b4402940fb82b6071c0e8872f110e0694029800911a6211414880fb09461ce447440fb908a0454148880f108a1ee43dd86171cee239c4718075024e0c5407d88e883a3071c0ad81a503a222140c381d5094621ec44741d5910a0a3431e87390dbe223c39b826083a30614060c0c1090600247648052818303043cc879b034a014c0048e77051a074407d884c8183030440682a1034a002473b81d10ffa205a060c0530012185c06080ed08be1fec3da80fa81830a840d280091cee04540e888f50182236a0e8c5170e7226320e3c15b1036224c46f818511da21440e084a30996133448883fb05c6045447682a108ba0c0437087331cb616e43318f130a8a23e4037893306aa242c258842c8383014c0d280090f9e1f340e080fb12210706428881b0c2e39dc48588f913e201d405d83b682b7006c05a800900a606940e081c70e5e203c42288b1110e02ac0ad83bd05221c84251823f049625fc59841c7803602d40e08009034a071c44088050ace02ac146861516661f9c44741c7803602d4004805302b60ef439084a3047e092c1468b331ab2170c2ac41c18012014c0d2881b112622f4476815b01560a34390823f1665069600d81c11026006c0d28009094e3ef4478805320a221240e888e48383006c0d289030012014c0e0888b001a23920e0cffd11fe1a24472887b11ad06960e3801b11ca069416990bb11ad06960d2801b08b2071c0b388e5120613640e041c7834a006c40988e51116061442481c703a3006c16986cf11ad071e22d801b0f821efc0298009038e03ec47f41c78036071c48141a580a6006c0ea81d10349075600d8009094e39dc47841d18036240c22781c78b86070600d891f11c9069647f87f111e105c602b89f500ee211a0b1ca2b14620e344d640d7817a05c433e80ab01ad05860558a4682570f641e788f2824f116c3338dd0824b2a9c7878d82819b2ab4523838d15750176055895c80af048c03989f480a7015c029801b001203344098805103a203c40582ed038e0a5c40d84a70bee0f2409383e30ef60c0440b860108f611b423b86df02561c042de8c9900ba1892066c05700a6006c409881d101e202c06682d91036128435682bf05c2117477187fe819b203c40582970036204c00487190ffe1174779881707c6002422f86010ba6006c757835d0b7a1a3a02bc0cd00ae014c00d8009024a3ff42518813100a20744078187094214844cc4125819a015c0298805103a203c4b38816819b014c06681251cd2206a066c05700a6006c40d82d3101a204c402881d102e203c0ac85f9085209f44938814813f1b34445405780a6006c004805708be128c2a4825f0fce204c40787ff05420f8c65f82d3019a02d44048b330ace07ac6ab809f1a15015e0b080530012015c0cb82e10aa6207202bc1610c1a014c02b880e82c3014c09280090e32206a092c05313ce033602982d31035027e4c38f9481073d0438587831df5014e02988ef00a6020c04f8125019904fe09c83e0824b002400d88e5116202ac2338e6b0e5e1a0c1e48eaf211a238c4738985024a3d02066c09f00a6033447488c30b8e23a400d88e5001222c405a80ab16aa3abc7b888e2819b020c004809f00a60b4c38c853511a5027e02980090106006c04f875d1ffa033447288ed11861cbc25085c507361dbc38383f711c63d041f788e6819b020c004809f1ffa1d741e484a300a62f642de801b11622394476872f1fca376a04fc0530036002405a88b111ca23b4055897f0ace2d545a9909f027d014e0048083013e1d747fe83c9030a014c44a80cd1cd223440b082e51b5a1b740b8908d12190586004875d1cd223441fb88fb08b2006c300832d0b7a0ce2092c6810e1903360048083013e014c3ae83f7019a00240418053013e3ff40c281d0819b23ec22c84a317b216f448f40538106002404f8ffd030a1d741e480cd1cd2014c092855b124e0bb40e0829720aa0c0487388d8824b39a430680091ffa061425183fd08ce006c25b8601065a172c2b5838f0b7a188409280ab16062d4c0f68b190582423426941259116231c14b8dee819b020c04f8053074a00247fe818511f2224c22c82ed02c6128c5ec85bd10a9014e0048052813f020c004801b019a027c482891311f60bcc0928719112a058447082e500121c64128889482c30f6422782d3117e234405585c71e06249c48641258036241447d8913089e24642e187911b921d8204fc0cd0106119c004809f0e321a0c092816109d2236a0b0c08300121c6449380090e32119c0b08683079218340d2838e838323047a188c8834b127405584e9110a) (ReplayFast.packedGroup 6 0x43c08a88b282ab3cb419141158c9e1a12087c0c7071e170c75140ff81f222dc087847111620e3c32788bf018e03fc45a8f790aee10dc41f8e530afe22ba087c8b701f211c4458838f022a3ff445f88b91f7e22d407fc5c320d6043c71b88ae81f322c445b880911760f5407c88bf04f62b4207cc809116e22ec07c888107aa163407f88af1da222f42ed8dc681ff0bf445d87ab0dde2b4414680b90e5622e4399878b1f7622b40bf88bc81f30ba421040bf831e060205cc8bb0172063c73488bd1ff61cc43728727156a22c40178a810c7a22fc4578c9303f21ae205cc8bb101202e445a84c70e561ccc0c7811b115a11543d680bf1ebe22f42de8261083603e409d80ff0f3e092410d40b9915a22ec25488b1031e102c05c88af0492415434888bf151622f205cc15f08c6115440484bd07fa02fc45e860120be08544988375116e0f5426487270e561c1c3998f5f0b7a106c1778417027604e41ca88b3165202e40678e0e818f22e4404834d1102031c251811b030a42440aa87ab023d055606388b1030a11c422c83430946046c848838f08be15dc45f88b514ea128408082bf1159031e22f84a3071e031c458883f116605541a788be818f20fc22f88b1054201d41a88459069a0d5420886171242248c43080c686ab117c251864f08220ef43fd88ae86a322fc41f845f09460e3c458834f92a62a021a6c8b106730ce41a68f15117d0d3685d88ae867320e41c743378dba1b8c3838e33204d0cb65ca8b9f0bd62e8a192c1771f8108be1178c00862737ec20c43039c02153a180c44306d10bee0fd81f90f610be66be8a8d19990bce6098c8703e22bba177c4a906c5097643e825c84371ecc10d823485cb28cc51584071389094612a80e504a10b7e1f9879c85b70f5447e42d385a6229a16cc9b911550b56279821e85a740ec45542b5843e1eca154cbff0452300214dc4f5078d0866017821881f7088c07d421587fa0852148c6531dcd0a2e5a88b330bd62d52144cc231a8504fe231813e81af0f3c06b426f851a25c20b2c09902c909b60178c9c81e308c40784269805e41ba0b5c02f02d5099e004908484c700bc33042619cd215f212fc02f0ae10976004847884af00bc1364255805e09ba128c02f04d1092e01782de849300bc16a4243805e0b6211fc5050b05076e01782b483ab00bc2f041d1805e41820e3c02f0e890706146847280f700bc03d4107820e3ffa07dc0fb04cd05f6017904e82db03ec826414b819603b47ab402f801203ec01782d311ba23ac0a585fb0c963b2485d88908297002407d802f05a6237447584e9122d04ae2ba84ad1ea60fa41cf8f271de1049e1bc83e51b86027e7948ef0805f03ec017864b0bf6049c04f8e691d763b240958698813f03ec1698127005e3aec22a864b0bf62da424b84991d921a64704809e805f049c07d82d3139a00bc29988e0805f049c07d802f1cd2052c31e402f81f60b4c09389cd0c1a11540b6814b080a13a45b4802f10a505b6181830705ce0a84429414b8dba1b8c55a8e331b461aa2093c0fb05a60024469880f02fa39a4474814b110e062c0ac81c111de39b409382e111ca045c0b641c181f6052c443817d1cd223a424b82d31c16234a0a5c0fb02fa39a4474849708960b4c4698ed1029505f607d880f05a6234c3dc87bb108a05f432581c1110e386c2c68e6d1dd60b8477a83251bd223a43938f9308d613041e488e70bc623920e0ced101f505f607d82d311a623bc422880f0ea6397424b849911c623a479288e4829737f4477412781f6192c2fd8e651d02098c0a58e1a81f70024093891502fa049c07d891882fb1fd4476812781f6002409389170bea049c004899711d5049e07d81c1024e071c45f881d0182241422a817d123d049e0e080fb038e049c42941c7838203ec47741c1874a17d40e088b1038e118c080880f0d4a03042de8e4511c9071e45881c1101e21140608e5d09c107061fc88e8837b2c640f88caa82fb16f42e18929122502860ce80a10ead04ae1468dec81f704ac00480fb117504ae07d88bd037a03ec458402f88de11b401740fb825605f407d81c1038e134440d86a11215071e0e080fb02fa433444941c181f6002448a412b82560702017c2a1060e1b8472d86dd0da60b8c3468457123e3c4c159802f0a1a1d6a0e0c17d01f6002442889150b92224a0bec8ed01f705f407d81bd851a0f4207dc0fb05b606f40be880f1eca030422288e5038223a4254867a83833fec39587330dda3eec074827f029506f60be8ffb0e621b9486480fb034a0b6c00486b902fa3fec395873308aa203c06088e50f76181c0af82fb0cde04647ab889d0eee25fc75e41a58012062a0bec0fb001205f416d88eb1032046414683070dbe1b8438087331f76243c0af86070f96046c271868b12121ddc1c9890082fb03ec00488eb11220a3417486c3022e0c04237847b1cb21b7c480873701a6184449a890e81f7002416d861901f504ae16d82fb0c0e00240c786ef0d1218ec85b40fb81f600240c4800d112220ec093c28b1ff503067fd87290e02126c2b380ab07b63d7406040fb81f60b6c422880f1eca10d47fd8e5d1b661ca439588e311d21c0439b87331cb6097423088e50626159c1ed877281f7002447540c18d3a3fea029c005190d006e17e8591019638f2004c00901f6))) (q (q (ReplayFast.packedGroup 6 0x31c632435b86aa224a0c4c8951126048c0c484bb111e0d5622f84a3069d09c61e58d8a83af194c5ee405f80be09c4043405f80be075a1a6c8ff102e0f6c1e78988858721fc0a3889c845f314c1178c38858300bc153422d82fe3d8a059c01b000a026c0fd81c705de07e40fa8249049602d4057812d05820b0c15d84ad009a0d341a88493072e02cc0d18355045a2efc5e88b570a362f2a059cc0f180e2d7452d80b318110d560d1800503ea07e45b08c43182e154429c8c3d0b522f521a8c9c7136a08b44e7434d939226dc11689d086870d0c65381f116290d0e0f681ef15fd0ce66838d5103de2caa192c0ed08290c466d18715061f43ac1774147a19a092c0a3830d9d8209220a3c14705f7002448b4147828e0bbe1778009005e2332178cb97019e2c92177c0c7005e230a063c24b051a00bc00482ef05e2234472b88c105ee202c3d480bb01960c1c06388c885e300bc1788ec111810bc622a802f0c7a1b8437187331c66219c26285bd0932399446342ef851a1154257802f11050b3e0f4815f04850b26300815f0b82093c31442b382be0bdc7f042a989f20dec0e9429b91de211473e88d2852b12b46fd81b9038e009c849428384b2090474f42818a1e27f213dcf2303aa14bc254809c828b193c4748145122509ae253862c822b096412d841c814337ec7ff87450229005e00b80a084c3005c2734243802e1cd211fc0170f7908de00b87ea8467005c7774227802e3d6210ac0170bc9084e00b8ed480ab005c02a420d802e3bf20b5c01702d5082e00b88768103005c04041d3802e17f20dec0171c3906ee00b8e9082ff005c73d4177802e39320adc0170a0d00a600b802882af0e8486f81ed0379054e1bb90c7062a159c782414f868e2a7209bc67711f1049e217843d029d045e08b81d30c91045e64881cd1965045652e907a821f34e469f8d3719662a3c2b48cec81ff0a0c2ee40f581ea08cc15440f597862f141138bbc81db168465f40b9817203b469382311aa903b605c8237045234ca05ccbf917ca08ac5f540258f7200943d780b901ea03b422a80ff21ca1e8a07fc10502ce06740cf824301fe1f42082c49b08aa0afa07fc7210f4503d605c87cd01ea03fc3d740f581721ebc74582e1033a067c3e680f50fa21c8430387a3021e260a07ace8b05c209aa076c7cd017302e407680250fa20b243d140b9833a067c05c87b502be03d2076c0ed0173009405c87ae81db00940ce819f0f6a1c8486687a28163073c53740258f92005401280b1020a00240cc819f0f5e1ee43cc8295112d02c63d780090f7203b40ce8199033e02c432687cd215e05dc00687a3192603fe21187b48163002407680430f5e02c40c287a301fe043e0ce819f02a6056416787b481ff1ee417481170ea21eba058cffd016103b63dc87d10f9203b43d180ff210e1e6207fc7a30f5e00240cc819f052e37bc2de832481db1ebc14080090332009400a819f01da0614082889681db216c058c0090332009400a819f021a20dc28184f70bbd009e2418fe2804723044618453119500761368263188206e200bc2fb01fe00bc013810f002e008c3a680b101da007484684f5003606ec12484690316087207fc2fb01fe005c01180270e9a02c427a81b901f1009e3e78027047e062c3dd800d0f49009e00e80ed06220c3c375802707de0d5c1e080cb030d043e00e84ab01da12e4186801706220ffc01786210c360d8c879841e81ff16540934027803a41cc076401d81fe045407683110f96043c00e87e30fc21f7c2e183d720e21f7200ec01d01da163c3e5802708aa16c41e483cd0985009e08a849709361fca00ec115002e009c011801d0f9e170c3e241278b4616c208ac0ff047e04543e987a505921f2a07fc0ed07de03fa08ac1150a02141427a8585002e009c282814b0f61045608a87cb1d821e943db815901da14142c8829b0b6202ec1e48f6d15a1045630b80ec821f03b41f480ff8b1e16c207ccb0f003502e622a82e30c7a084c36e86e30da638cc05c84c4818f0f5419b40b988de11b4159401b818e02e40c5801a8173006c06388bb017222e424b80ff117e1d4c45780f90e22063a07fc0c7003603e4268818e803703fc08788bf01f2045400d8880822b043c45f80ff01f204540ad88ae822b03fc40480c71176278408788bf08aa03e477a820b1bd20ccc3938f91212a22d2087c0c71176043c1648880821f03fc06388bb08aa03e440480cb0cea22bc73082f10f0a38cc84a8c69192a22d410688b281ff22c407f80c71176202408788b507b611547fb8727156a37a432588bf15ae22bc08a8da11101045623a80f881ff031c45d8809021e22d41ed84551fee1cc437280f9117a194c07f800d11021bbc31e88ae821f031c45d80f91012043c45983dd07d204541258c5a822b04ac07c410f818e03e438e80ff095a15d409340ff8b16194a063c8b101f20ce444080c7117e436429d84d50035031e07f88af05ce031c1c740ff8672220442b80f8818f1b5c06340f9901222dc07c88b101fe220408781151b7604dc4594115822a22fc458880901fe220445b80f9071e22d40ab8f15115d045640480ff110222dc05e80f90fda0e3a087c0f9071e22c407f8881018e127c2e189990b0103fe07c838f116203fc0c2883f021e25a445f410f81f203fc0c2883f1012) (ReplayFast.packedGroup 6 0x228202bc0010ca20d54481400d88be128c3288001120623c402b835707de23f44098335001a0704424400d801a222c47884590236424453a8101118e0a5c7e382e105ce0d7c46b4057800223c422c86511206015c0c2888b05da109c8478781118e1ccc86186f680af000422f84a3069e212201fc58f03c5000601f8001101d00fe000809d04ba064a000c3f500020d5c12e809d013e15dc01f805710d621b443785f500b2034c3b78ab50a150166000809f02a23de202bc03f00021d241fa809f0aee238c3a4800900ea316c53083d300be239a01fc0011ef210dc3a483f506ae097404e809f0aee00247298253007e214c42182e700b100fe62d865903da12ec2bf88e080030fd401f80f300e6027c2bb808b02e2015c00040f387ea0de46eb83c308660422039c14f1b76119401f809f04ba15dc25283f5001212dc2d080f3021e01cc0aa837d201e0e9c1908dfb055605b20aac0af075a01441bd80f9033a07dc1674073802201ca0a7c5a51b75043e1fe82df063e0622039c0150026055201fc03f0035015e04f825d0aee015c1e9890b0432027403989691095015e04f825d013a15dc47c821900e625a4423403f813e15dc1fa8009007e3da4850805100ae36ec7b481f90531015e7b4817103f20c6a028cdfb200a0eaa01fc25d013e15dc07981f902e605e4008821707ea00240ff805106c23eb4791804d007e0aac166817d004d00fe08783f5070a002402b8a2d0b3e00fa087c3f5219636ea02bc09f013a15dc0a7807300ae27d4766884280a3027c0b98179040e07fc12e857701e607e410b83f500120aac028804501462c8c69c80d5151d0146155800f070a03e40be900900a20ae413c810e8433239c1e988e2842f027c2bb845f042e0c9c079421787ea1d7412e809f0aee12940048f69042e086414c8dfb10f10a662d080f884330ff425b8493001237d4064820b0596086471342179ed20fd43ae85a114c904262cd8766813f04241bc84a507ea3d4c2c783e70b42027a02fc379094a017a084c217013a042414c80bd042e027414d82e91f0637a434f86dd0f0e3a8454088aa85370a6405e8217013a1fb44774299813a243417a82171df61e1c37288e71d42228a10bc25d1126027412e891904ba39e436e830b11d9031e09986b7018d07b648383d311e90276208843507ea193c252808d022501b6036802880e70274429807311550276045885304ba246404e8dba80e7207403982a100120aac547409d8036193c04e83a51155027614e82ab094a0fd400484b7142616942d08d3b1a7a07b46fd83ab004e02747d641ed842e32ca079c00903da006c079884111320a8c1568cb31a8616942d08a271a7634f410bc11703e23e8459140f3803607b412e800905320ab465981a3107a22a444e80f31d4907b61fa81df9c021d147ff83aa829f256c4dd403f95362a7c53f814f007e29ca0ddc007143e07b44f5418986da0da4776844100c105a605a82f8827f25d44bc8217105a251c5338670826f2394471880f05ba2272089c4d70bb21372082c13711e9031e063889481c30b6445240878cee125435a400b87de163c0fc83c50786110c24783a1010e03841f7858f03f2078c32883c3070212041e2833f1f46002c1f68617022604fc0b4888f020a21fa0b4c58f03f23e8c30b83ed07de002c1e2833f078612041c081e30ca203840438113027e01bc1ba8333001205a448288ff05da0e5414f88a082d305a447d88f505da41a20b4c169103a244c1ec8459062a1bc43c8416985da05a41ec876482d305a440b413f83f20fb42c78fa301c2185c1f7800b078a0cfc1e184810702078c328808702263c3c004890311f2183c40d83d91ac5044e0ce813f03be06ec089889307622142089c1891092044c44541898942062414d83b1108d0a6e0c484590762214c15f8840810f03841f7858f03f2078c328800b07860dd424083c5066610cc7d183ed0c2e239447788e311da021c443816911d204fc28a884482d311642fa84b309420fec3c88713156a11f438d81691df5021e1f7858f03c619441e18481078a0cfc219800b07da185c2e88185010e0a6c3b588588313062441d43b18226421c48c411382260a84843890500360ba472c40e187de163c0fc8fa307da0384146839e81c30fbc2c781f91f460fb4070839e874307dc0c1439f901e2394471839f113903861f7858f03f2078c3288fa307da185c070840507420b843f2812500ce006a1d0c2d9073604dc1ca839f80ee1ac2178c893123222a46f088f880cf051403390631209019e17685f500ce0e52092c8931232240c454860f11f2206c17683d900ee0492070c3ef0b1e07e40f186511f46185c05a80e105c21f9400d82f111260bb448c42f185d2051644a888b0bea019a070c3ef0b1e07e40f186510786120400583ed0c2e00241cd81f71bea1f943558187028a03841788a9081c304ec531824501c10e6e4088807103a206c22c85470bea3b2a1cac9b1120904de09b88fa8727045c53b4391927a0f6449f438f9126041444743778446095a1b3cb251522351c3cb8d4483c70f141e184331f4d02562aa809503c50d8e508822913850d762178aaa86b7057c12441058b86113c14f88670e721d7c4428ab515023c5444a40c78c62062444980c706b612ec44740c78c62224c4488653020a)) (q (ReplayFast.packedGroup 6 0x24a077c40107fa3f32049c0711ffe0702038c27f005e0964120825b0382024c0388006812714a40dc8011091612242ab81f7059501c629481b900560ff40c38687032a286c18c89a3141626fc083830911ea229404980df00e201e407741c188fe0ff40c38687090e0ebc0e641879bf6061a0c4c02f1c01023e509808f1415061e0c4818704b2099412681c1005e069a0e0c52304c5061e0c4818704b610f40e08dcd085e10e41b5802f13a6063c26a8a228383061c29689e2830f07040c380b4838310bc21c81c106d6169c1b741c1a00e07020e6ca1f07fa073418c88fe838306240c3802f07fa070447f8a1f039b091c4d141c1831200bc18c41af933626ac118899e832f270c51782311421064e51489c1046228320c4c439085e418472f836e830f0fcc21c842f06d640941b4417d830e05f47e4802f13a5061e4e389d305de0754124824b06a226d415d8239000a277431089d882fb2a0c00289d882f307e46ea416f920202ac40c40838106240a0acc9ed13de124a072c15904a203943d9802282db0ddc0118221106d059e32a802282c3095c41b80228203040437a415984aa08d4011415580de0e2c06a83471061054669e81ef1645053e01e82808267001484d4131953e2a3c0e68a7e803b07a427884ff003901b621e8439080601b2094ca051b96011407c40f395122b1206bc5291d6d030605a8960810702ac40d405f9066159c4184057894e10c43414055836a06dc00982d48047230c02f8057110600941778083119a1b4446780551d82008a041c05f051a015c4418f151c82230202fc057110623441768129119a000402f88c70106249c3ca80d71191020e02f80f3118a000446383d900ae220c06082ed05de233c04188c907de35ca094c8d100ae1462060c00d21a5015e4058057119a0304463865911920f5409488cf16ce41b2094c80b00ae233406088c705de2a2c2ba84ad11a204a446082f71b7218043d481f91b39030600d84c701821cc446786e51da21d5446840579016000405a801b0002231c055889902623c5472788d100ae03cc03a413185de23041718ecd166a0bf446841299cc21e1471985f9004a14742638c951b46210446388c5047e232a087c8f7121e378c48a410989e20aa2081c2250435027e100809e81a70c4c18140cf801209aa063c19f0b66056a054cebb1399027e0cd826080eb05c4045801b016a058201fc0f300be00340008009013e0fbc005803f109a2124423831507b20cac6c580a90652040a01fc09f07de003400080c700ea00fc481407580be0fbc079800d00ea23e401fc03f0bed01d603a83d901162ada063c09f0c1a003431880c7007f0fbc065803e813f03cc02f80010212027c06787f7097623d2067c84d1092211c18a844d019e1e4204fc10900be000404f818701a604cc424810f1075034e079805f0002034c478866b1115034e079805f001a000406988f91112043e3ca82ed01ad034e1e78c7b2152104c0d7899518e5027e079800d0002002404f80d3021e2124423876d10a1043e1508f8f054203cc00680010012404c212805f05420034204831500ea022c55640d3909a137c46d409f82be027c488884d08ba0a84087409f821203cc0068001001204a4424884710a2129c8098601013e034a094c45100be057c07982a1021e1fdc47c410f801a000400484b7094e180431586290b7a3e5c17082cd014e09d4249410981e6017c47983171095040e7a580f881e70e9400683f71d5e017c0008009120603cc48583cf1ae503ce006866c819f1c5c3a587170e061c4c3838315093a3714067878e81a70c54138409d8a52148c2d54087872a23fa02fc05f001a00040048805010e027440d8eaf01a6205c8098009001a3abc40880010ce6204a069ceaf1022129c3ff845f06a6201a04ec00d010e1ffc150809d06aa205a04ec2eb0ced021e233871901c6065c08d81851036128c1708087102d017e84382ed02ce00043ff881300be20342fc81591dba10a482a876f1016027440d82b101e5027600088131cd2249c40b827d1029017e0008813210e1ffc0b3800d0012034c02f809d1035034e84387ff05da059c00680d31036109c3c0873301e6128c37b8e770b7a204422c886681e7154c40d40d38012027625385f70c02027204fc009013b168c31540738036168c17c400d874a003202cc53d1c69003602b8059001a16a41ab81850dee16f43288893051a37ba02cc05700b2194408140598ca2016446f8feb0f0e1b941738ea11151018e24185ce80b30bac19d400d85d601640068efb0d5a1e1c3728ea11131017e40584a10b8a1ab44cc82e7100a393c40640598ca2233c328829700ae003402f89111cfe1b5447c875f1bd22ad47f588df1c9e224c1768635103611ec02c816f1b7e242a02fc651052e015c02f890b07de0d5c0c28fc31125017e32880571036003402c905511bd01667278893052e0bb44e5405780ae01640048001001a006c2b38b1f016a168459d405992d2015e02b865110a20a8422f84a305d61fbc182405785d60034328805712223bec2fa877f0e6e3f5400d405785d6194415e828d1f1e1944428828d055e04a2006c6510002003447f89030262015c25d884880af240c2e1846700c5003600683f706ae1944000890300ae21240c2888b05da109c3c386e51d42) (ReplayFast.packedGroup 6 0x168c2d3801312c218ac313852d03721804008855c80130a34147889c800b0bbc143800505de00bc004801b006612f41ad802504960924306860105ee1ea40fc81ff040e0314168889d03460b0465e89e9193e03b42aa841519763da4096807b016a00ac3a08cb5070a3cbc25685a5063a1894202851f09f6031a012c01b006600140178e5f1ffe071c02a808f0176009401c8009049602844758e0311c9023e01781b709de06d400780090386023c0fb87a90731023e10782f70491015600d81fb054e004a01ecce31936073c53e403380660014012800900360b0401e80550316165c6138c010aea07ac05a8ae280ab0bbc0048653197e068c4a289491d26251a01ec2ef0012092c124818b03ca0aec07a822f1e46188401e4033858200ca01dc18b1eb500e601d882e806700bc00d81b709e6071c7ff83731ed641846fd8e5f05de002400981f5007202e4019818b12bd00ce0c68c4f189a30640d88a5e804b0c341254005804a001405582ef012a006c0d1800900aa00cc2cd85a90316087456d8c0d181e30240fc81f516ba016c5fd403380360254055800505de068c019405585de068c2d08033834a304a012c0050156006c1778095034600bc004824b0492062c05a8601139215d413d80b318190016055803305de0254149801b034600bc012800906b6092c124860105ee1ea40fc81ff040e032c06282d100aa0d8405a85371ed215d405880bd011e00140c781430eee02442d483110fd20c8c0f6881681230bbc0d185ab0122024c4c581cf13c902f62ba85a51d4e0ab42d9851f0eee177a058c2ef03461d042d28cbe80ab006c124800905ee1ea40fc80ab05de025414981a3064a006c004809505de068c14980ab04920bdc3d481f903fe032c02a824b06b6031401780b1054a18047398141011e16842ba856f0c460e0c0ac40b18b3e02c202ac563000a10540c7814100aa02c62d2815680ab158c02a834303de02c464640ab805e092c0508dfb06e63dac2b28033012a0c4440b88ff1d8e0c3a050c4ad014216a40ef40338012051c448803305de025414980ab017a048c01780090492063c17b82a505d6312a05ec2ef012a006c1ad81a30012092c124884f0c1a180417b87110f52242405d81f905a20844177829300120c3c06c86df0dc21b2c399823d04761b542de80e9021d02ae17d8ed10495025600488a705de025405d80ab0196201c45183d5066e3772055c14710fd025600482490f8e0b0a049ca0721a20bba048c009016a092c124818b072e417a047cc9719be073c53c405595fe2bc40e781a88027105419c8055002604440e88b2303de340a009c055011e1054049801303de33ac0ff80911715004e5828b0d164600bc17783731ed606dc0da8b3115a613cc009823106b207fc58d86e904022b0c1108e05165e0abc04a409380aa06c4047c415011e07bc68281891a05023e20a8b27161a06240a84055882a34f402a83731aa9015669e82ef005e16f47b58055017100b65f68cf3173a35c4661802d1add01fe0fd80f880e31494144406d9042247405e894a807b1874179403b901e00cc17782eb0b3100ce0048818800f061c03f82d700fe012c019803d000e0024017803b031d001e03f90450066001c038835c800f01fc82287a1000e00cc1fe81870d0e286c4c986b3143a0d2c439403d80fe006c025803d00660ff42018127011e0754085824d0126287c0368004811f00cc03f801b009600f4003812707fa21346e9813280ff00f400383fd030e1a1c1fe848708fe0ebc47f807f0b52058a03fc191134a26a41c389a6807b001c1fe81870d0e121c21c847f0036165413a85a3077e411c1d483fd11fe205c1a680ab134d001e1fe81870d0e001c01e808f03b601fa047c0070b42288a03fc5a105c900f606b800787fa100c003803d000e0ff40c3868700fe023c1278318811f100c200821f000d01fe0038401080600bc10f403d809e093408640078066001c50c8a11007a0bbc1b1822b1fa628ba01eca1f000f121c23f83fd030e1a1c01e83af091201fc0fa8007011e03747e9862d1346286c7e9838d1206170c51040dd83ea001c047848708fe0ff40c38687075e00cc06f80dd1345037e0fa8187025103761fe81870d0e0d7450d86b30689023e177801b1ed60dcc0f781ae80ff0ff4201807f009e023c017810c811f00cc047407f806601fc0e8808e80ff00f4243847f07fa061c34383af00660d741fe81870d0e023c01782ef1cbe01fc50a89a1132226f450b838d069603ac438407f850a01fc06e899e80ff08a403f40dd87fa061c3438a0d131e283c1c6834b10e1024e0ea8092807b4114019803d03aa01c67e981a6807b071c01e406d809606640fa809b000607e427889e300d900f61fe81870d0e427418c403380e2071c02590471ed2287c038801b009606e427881c70e8a09040498003000e1d8c84e904507fa061c34383191442282c4df8a1d1366037c50d80f10066048c045899280670c2401e803301ba1ba2049c48b0912275a038c3fd030e1a1c2458487080210f423f80711ffe0ebc04982ef00360dcc7f880ef020e06540f7800700720adc0fc819303060e34445814711c9065617784010806087c0d741078802100c10f819681df3fc41778401080608843798197035e07bc003409380e20ff420180ef2166)))) (q (q (ReplayFast.packedGroup 6 0x16c6ad4055812a119c26b848308fe082431784b7017607dc0ce8215004207ec2d581f503f2009c002801b027204ec0978d430a7e0a1c83c802301fa03dc0dc820b00a900be0108027000a006c17c801b000a02540108027017607e40fb819d042a01f40db825b005d01f609186270056278c03e40bb804e008404a8123000a03e46fd89e3018e02ec103807c81770084002802701f237ec06380bb0f2635cc1d580cb12020b6c40940bb818e006c0108005004e03e40db8009017609040cc80950c5e119c26b84810906018c041858d0181020e17f8082818f02540108005004e03e400d81b9009e278c06381490ca2193c6fd85a506da06dc00480bb04b617341d580dd026e019e328864f001a019c48940dd85e204fa063c01b0042001401380f9036e002405d824104b606e40278dfb012a048c0638d2b0c7203666b680d59ac603c46b840cb80360084002802701f206dc00480bb0482096c0cc806d0406032c16380d92015031e00d8021000a009c07c89e31bf616941b6859b036e002405d824104b60eac0cc8095018e0b1c80580d500da032c06cc0db01b212342c3817681b342dc2b0817e81ab001400d8021004e03e40db8009017637ec04a825b0b9a06e402789e3017d031e00d800501f2278c6fd85a506da166c0db80bb04b6173412081b9009e0eac0cc820300da02fe035834c80db3c241e2848d06fe110419e85bb02b501ae0538aae80b306fc1a3806c804f02fc00d80950b5202ac02c864b0b3640dc0108005202e02d429b8a8500d6031c001817f0f860bf408d8233216e013401340c78a6e02d427f837b04460d9404d8dd31e461ddc063406b8c1608b202cc0bf0b4a16a400d8021012a00143298015054e405c05a8a85095a01646dc82450162123c4a781bc80b302d42568a850a6e405c1538e6913aa40dc067811b00d603540dd89f701ae00a404c837d0d36074c1d389fb0286016419740d7808201341b681bf068e227a06ac0b51ba637d44a740cf816a405c3e1818b02ca000c0be8108818f427c0b040c186ca05fc32040bf803640dc01080950246001427281f903ea026c6e9812d009a00f42d3807d9afa35cc6b58ba500fa2a9205ec39d009a3e2a01ecd7d1aee35ac67c81b11549008600285a1004202ac01e9017046e1a4a01ec095004202ac81b80a1054e27542d185950b3e168400280b5070a15d41d18a850d26046c035803d028215ea035c11b03fe07f403581c30a82060c0c0848b026900f601e813b18c900f66bb803d0a9635cc6bf8d6b0c6e0a0201ec1d719d2334c66e803d029d02c67f081f70b81008605082a7044a168c2ca859f0b42001400d8d771ae635fc5a080371bf6278c1b690fd00422a9201bcb41196233340fc81f5006e14445d28c6f19f1028600485a10161025600280a30556005405080bd000a006c05d81f5012a25846fd89e3016733b469d8cfd151e0f7c69b40958036001405d81f903ee07ec05e80950176026c2d580ab0166194c05f8723088a157485b40bd800a16946a140bb940640dc05cc1511a0502c60028d4280eb00044508075100d02ae00080b481530014272801a814f029c6b58a9b0b4216940aa8d66814f1e5c1c48aa314ae101c47f40a18b42350a04ac5a91a85024e5838b3d0a362cea048c00505f2006a041c0db201501ee1468f0d0106431437e885911ce12740a940579bf60dac09b405581b6282201fc18b0e5900e60c7872c8057194c17c4025803a0d1c0e5813100430354408401d803a22a41d2899c803b0e4440f4015800a006c00e819f0336008400a8199033a009480b87a7163a03e408b82730b3e33d2012ca031f96258a00ec009004a007401580b50b461684002801b007207e40fb86010126057c2e887a9014e015a01cc9631ffe024c01c82c8805700742d1859f004a0024002801b016a02a40158dfb200e0db41b382031a762c8c69c8acf172900ce44d854711a900ae4b181f71a69007601280b50012009403d8091000a006c01586270b4a194400981f70732007400c8011003e0154050811b002d00ae0048033004a01ec29689e31942175c7e985bd0122001401580a11d5e00fc0b5881d13fe2a3a015c0a9000a006c0158055023605342248f968123001400d80b5012215b4159809500560152048c601000a006c31380cf0b4a01540508179002501ee00280c1003500960198009000a006c00084ad0aea009403d85a9011e280c0fb81f9015602c400d800500f62a2c000809105a502c600d8005004a15d403d85a9011e280c0fc8a8b1baa02444558e57113502ae501809b016602fc106804d074e1ea46fa40338012001400d8033016200042ba802500f616a42d2808f140607dc0fc81f5015602ce0c68c48815702fc0908eed0726227203dc0250aea12b455880ab0c4d00962ba84ad00f616a401240b180660024002801b016219442538eaf011602d4012839e8163001405040aba13a0b1450140a1831e312204ac00512b1024e2fb893a806700240198005113a350c048c575000a006c2d485a500f6023c50181f5013604b41c9408f80960a5203dc9611bf60eaa019c01b000a002401580b5006616842d28961002607dc0fc81f500aa046c0c18ed90ada09da02ac18b189100e617b8fec80670014017c0091a8500ae32884670002129c34180b5004b) (q (ReplayFast.packedGroup 6 0x34e45918d3f1a7a29ac67640338036001400784ef002a000400980271bf6001c294852d10f200b427985e9004a166c055802f03ea07e425b84f7050e028c011846703660a3403e81e5023202040148061073d00be05c828d10b235ec6b48b3f0cae3452016c01b001e14a40098025000a00ba013c013004a003c002801b005a14a4013802f813a02ac0fd81131fda020a013c00f005a148c2948007002612dc01284f309de001400d859b054e0aac2f482410156119c03480271d06020c0fc807c805b004c0128005003600b42d080ab05322804504800b018d00b60098025000a006c055802f005a167c17c402f82263fb406d8aa0805b003c00980ab005e149c292859500020054284800503f207d400582ab041204ec0a0803506da06fc00e802c805f001403f85aa8027000400a800f000a006c2d48013016a01cc00085a9055602d423384ef09e617a415383f70b4612dc00387630366047401740138b52168c000800f000a006c009852d02d1004e1f783f70b52169c2ce85a3079200040128015001e13cc2778005003617a400982870146008c37b80b500f60a2a009c4b709de004c0fa803312c237ec00380b3008a0224045846700c100ce05e8f9f0a61004e0098589205a1d62012c00f000a07dc101820505fe00940508033009e169c2d480510511013e007800500a6013c028c52d00a1014e2918051815603e2027c00f09ee001402782870146008c055811901f20a340d985e704de2614196404f803602ac0094033803600540fb8025014200ca012c2ab001e013c01285730169013e0128015000a006c0278dfb213a1d143b182410156048c329805c809f00940fb8015000a006c27280ab0ca500960fb800f000a00942cf852301f1009615382ff040a07dc00a800f000a006c01285290482018c01380338ca6062c0294027803637ec007852d0b9a1d8c294812304fe00540028001004e16a476f814106da017c06e8067068e01ac4b940278ec616ac0178141203900960fb800500360a646584015801e13dc27984ef000a006c00a8213004a1694328864b054e0aac2f489d50baa3b640138531006600fc0078015000a009415584ef09e6192c2f482a713aa13dc10985d51db2009c2d285310066194400d80b51ea2033a019c4ef09e613dc10980050066293c0fc80c51d5603e2019c11b09de13cc27b8213000a006c0fb820301f206ec0bd80b5150a04d409583210681009e002800f09de13cc27b8213002a009415385d51db20aac73489d50c9617a432885a50b52166c13f84f1003637ec00381b30ec6090405880e7004e046c113814b05c2179c0bd89fb026a0db41a08a8500a20e7c18286e10e6626042f880331cae241447d881d05ba22aa013c0071bf60bfc06d802703f207a42f38019009e0db402a404f93f6315a013c2ff0106023c2c48f3f0eb1009612f82a6801f001401080170b5200940db800f002a096c313400f804a06e400789e31bf6005c2d485a700420014013809f0079009e012801b0372013c4f181b7002e16a41e4802700420254002802f009e01dc02b889c80ef37ec091828d1a86096c120805d9afa34bc6c08d6b01e22fca02bc05d0eee23ac4768859051e150a017cdfb00020fdc43c8149005e015c02ec8ed11ca0174407405780020a3402b82e9071d015e0828087073601dc066402f90fe227414682e901c1009600b85a9004e00840484017804e008404a8005003602ec0fd81f703f200bc012864f014e015c00b81e9014a293c01f4017817607ec01280a700ae00bc327864b03ea07e40fb819d004e008404a80050036181485b84450882030406580fd01ee00fc00b811f027241f2065c023214a0a9c08140c1804a02ec0fb8605216e07e400d81fb014e015c017864f0c9616940fa80270042001406590a5088a2804512803f1b5e060413489fb037e030406888068197009405d81f709fe006c0fc8021000a009c0fd80a700ae00bc3278161044636bc01f40a7833a079c1164057812a02ec012801b0372013c008800f13c600bc2d28dfb06da008401381b70c9e07e40fb81d9000a37d40f4855d1e1213e485b8341086a11140a6827f04b6045402b406d81b22fb202bcdfb0756068402b83070dbe1b8c35f8e3303e6029c568816e804b006c00280950042009c05d81f703f200bc2d2806d0016032c0dc804f13c637ec1b68879036e43bc32884670002048c012805f1e9a015c14680670249017e6fd825b048234ac5f680d504cd009600d8005012a008401380bb03ee07e40fa802f0b4a01b400580cb0372013c4f18dfb06da21e40db86510002009412d80a7147a2cec1a38a6d00bd00966fd836d0049032e00090ef140228240638961051a030a063c27f0ca20004061800d05d2051448c40c1837e024a036c02f017607e40fb802700420254002801b0ca60054153806d1baa293c76c825b139a2822036c02f0ca6005415389d50b4a02ec0fc81f703f606740138021012a001400d803f1bf6001c4f181b904b609041b6800f00223b6403680b101b607a427c84ff0bd201561a0813518ad00be00d802f1bf60084013800505f100be05d81f7033a085401081fb03ea07e40138095000a006c1d5802f0c5e119c26b805505f206dc4f1807d1d0609047a68d43051a015a03ec0db19e22e6c6ae8d5f166a) (ReplayFast.packedGroup 5 0x7f410180f91a2603cc2cf85250a4e06ac02c802d03c209b2009c0070036000405a864f0b1a00142d1802f1bf6004c24184cd009e1912009c0070c9e40740098043001e0fdc78a801509e6040401381e1027216dc07d402f8b460242013c5a70b46001c3278005004e168c003801b000202d4327801d800a187a009c5a3000e006c00080b50c9e1634002864503ee187a003c013000e00740c2803d090a038c2d48ede803b001c00e801b1bf6003c291802310f214b42948001016a005400282ab005607d4017402b8556028c0594023808a022c04283f708ca2aca00ec007001e13cc002801d0b42168c2928023011611940d58fd90556019480482550049008e007801d0a4e168c2cf85a1000e00141b6804100e900760038001003602d400a800f000a03e40fa800b0046169c2a68a010556022c15c801c8047001c0008013016a001407c81f903ee003c27b84f10046022c31f83f708ca07a41678f19008e0c02011c0070002006c00980b5000a03e40fb8a09001607e400a800f09e2008c00881e91e3210dc2218037005601061558a26806f000400d80b5000a16a417c402b816a28041b8801c8047004c0fb81f91b5e07d40fd800f09ee01044e640078056001c00984bd001e142427780050036008c1128049144601440ee8437088a04840348cf9006e333417c84e51dda07ec0fc8aa51afe2e9401883f080a3001400784f10036014417c800309c9014600784f30a4a0aac1364049802a194a020c15f05ee052c6458242804700ac00a800500460a9407f89368057001c00a80050036012401580230346194c666402b802a004c02480050036046c003800f09e213bc112803700562a140e180410b4a13940fb81f90f52000a020ca85037e0d242bd80411d3900ae0078007002a001400d8225005600de002801b0b42167c2ca85731aee35fc05a8036800f006c0028015001e001c009404980922272027c1f712c900f608d817b040639ca003c52909e2194c00382910236394401e861f03ee0cc40f4403d80963eb47b48be2800f063c32984ef09e617a400380091a86148c2948dfb097a13bc0a1814100d200f2009c015000a004c3298692806731745728b6518b202b462d402d804a04f42db8166804f07d401e402581ca0ad40114013800202d40168027000a006c009800912c5004e016802700260004012800f000a006c0fd81f903ea002c01985a10b3e01c2019c961140228245128033009e2c1c57b81c50125013e06881f107161d1c66440339af233dc66383b5038a06b2016c027002600540078005003637ec294852d10f200b42cd80ab005e07e40fa8033006b))) (q (q (ReplayFast.packedGroup 4 0x3600289650035002e00784ef0016003454281c2801b009401b8005002e168400d80070b36003410782fd0f85009600b85a10b4a16a401b8005003627dc00581ff012e035c05740178076005c2d185950b3e002c002802d070a0e8c6bb8637154a33346bf8d6b1ae600c41404017807616540028017001e001c27985251b4a09b40124017802e04f401d859500160014007800709e615cc2928da5007100ee01b80a8807302dc0b64037806e002c04d81f903f6005c0068f23001e001c27880030e4600ec7b140378d7a002a016c0b50015005e0028017001a00b40c68c64805b005c00680071d920bf404684910775005e006800b000a006c2d485a10b4a00b400b403585fa001a016c06f031e1a6c0fa8dd3009a0db40b881bf100d005e006800b000a2a140c78eed14c10036055800b800a006c01685a90b420a640fb81f9001600e401f811b1baa060c0ae81e909e2005a005c01b000a00b42d082990b522804000800b0186193c000800d005f243440e83cf120900b604885a30b3e001400d8cb103f207d46bb8b41199a35cc5d28cf901a207244034025854e0092013c123054e050412080bf00da34aa00ac0b903ea00d2009c0070b1a003c27980050036000432789db0c2e3c5423380b50026044c104809d09061904322844103ee) (ReplayFast.packedGroup 3 0x26004858d000d002600580050036003400480b51f5a005c0008099007a28d2004c009003a006a006c0090036002c002800d0022187a00ccdfb204a008a008d037016a0fcc04e400d81162a940b887ff102201e44fa4009801a002432780068013006c00285a9002e29c40058dfb0756169451a818f00221214247849102ea05cc80583c3003200bc7a790b70012003c21a80b90a5a034c1b48763004d006617580c28023063c08d801100160664002801b001e001c17e8009030602e406482a7050606cc01440118016066400c8011003e00d411940178016001400d804b016a3eb47b48001013228d40c78035149d)) (q (ReplayFast.packedGroup 2 0x294527818b18ca2b9462f8b65183631842d4805b18b5000e000800903f2002c6fd80051baa003c00380130a4638ac0c585a9006500060058009000600047cf801903ea37ec002800f0a4600aa001c00903f207dc0fd80050036003c00384f1001a191c15587230b52028c0018014801b063415580a31891) (ReplayFast.packedGroup 1 0x2c00085290041000600580091506000c000800903ea07e40fb81fb000a003c00984f103d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24868 : (runProg 6 (evenMask 217) (s24868,get4 s24868 0) p24868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h27 h30 h60 h64 h78 h87 h88 h91 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s24868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4741 u72 72) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z6430,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7297 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z176,(R (R (R Z5058 u14 14) u78 78) u86 86),Z176,Z176⟩,⟨(R u27 Z1414 27),Z6800,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2315 109),(R (R Z7391 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3399⟩,⟨⟨Z501,(R (R Z5167 u14 14) u78 78),Z501,Z501⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6943,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z7584,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩,⟨⟨Z775,Z5802,Z775,Z775⟩,⟨(R u109 Z1931 109),Z7078,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2815 120),(R (R Z7796 u30 30) u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4790 u72 72) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1305,(R Z6594 u30 30),Z1305,Z1305⟩,⟨(R u43 Z2212 43),(R Z7318 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3202⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5080 u14 14) u78 78) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1432 60),(R Z6852 u30 30),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2337 45),(R Z7414 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3488⟩,⟨⟨(R u107 Z556 107),(R Z5214 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1769,(R Z6991 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2551 113),Z7627,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩,⟨⟨Z883,Z6062,Z883,Z883⟩,⟨Z1987,(R Z7141 u30 30),Z1987,Z1987⟩,(R u120 (R u88 Z2881 88) 120),Z4120⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4908 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1335,Z6726,Z1335,Z1335⟩,⟨(R u107 Z2238 107),(R Z7349 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3258⟩,⟨⟨(R Z323 u23 23),(R (R Z5116 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1500,Z6888,Z1500,Z1500⟩,⟨(R Z2456 u64 64),(R Z7453 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3553⟩,⟨⟨Z608,(R (R Z5375 u84 84) u96 96),Z608,Z608⟩,⟨Z1833,(R (R Z7008 u30 30) u64 64),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z7739 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3799⟩,⟨⟨(R Z959 u23 23),Z6206,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2044,(R Z7175 u16 16),Z2044,Z2044⟩,Z2952,(R (R Z4160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4985,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,(R (R Z6770 u16 16) u30 30),Z1351,Z1351⟩,⟨(R u107 Z2270 107),(R (R Z7367 u16 16) u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),(R (R Z5147 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1572,(R Z6921 u16 16),Z1572,Z1572⟩,⟨(R u49 Z2490 49),Z7480,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3616⟩,⟨⟨(R u109 Z663 109),Z5617,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1878,(R Z7057 u16 16),Z1878,Z1878⟩,⟨Z2731,(R (R Z7775 u30 30) u64 64),Z2731,Z2731⟩,Z3859⟩,⟨⟨Z1067,(R (R Z6289 u16 16) u64 64),Z1067,Z1067⟩,⟨(R Z2072 u56 56),Z7238,(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2997,(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4753 u14 14) u72 72) u78 78) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1190 87),(R Z6446 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2176,(R Z7301 u16 16),Z2176,Z2176⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5064 u14 14) u78 78),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u27 Z1418 27),(R Z6809 u30 30),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2323 109),(R Z7395 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3432⟩,⟨⟨(R Z508 u78 78),(R (R Z5173 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6953,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z7593,Z2522,Z2522⟩,Z3683⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z5838,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1956,Z7090,Z1956,Z1956⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7821,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,(R (R (R Z3978 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4860 u72 72) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1310,Z6646,Z1310,Z1310⟩,⟨(R u43 Z2221 43),(R (R Z7323 u16 16) u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3207⟩,⟨⟨Z247,(R (R (R Z5086 u14 14) u78 78) u84 84),Z247,Z247⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),Z6858,(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2360 109),Z7420,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R Z588 u16 16),Z5263,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1778,Z6995,Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R Z7697 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩,⟨⟨Z904,Z6086,Z904,Z904⟩,⟨Z1991,Z7155,Z1991,Z1991⟩,(R u120 (R u88 Z2886 88) 120),(R (R (R Z4128 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4913 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1339,(R Z6732 u16 16),Z1339,Z1339⟩,⟨Z2242,(R (R Z7353 u16 16) u30 30),Z2242,Z2242⟩,Z3263⟩,⟨⟨(R u87 Z343 87),(R (R Z5120 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1514,Z6896,Z1514,Z1514⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7458 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3561⟩,⟨⟨Z613,(R (R Z5381 u84 84) u96 96),Z613,Z613⟩,⟨Z1850,Z7023,Z1850,Z1850⟩,⟨(R Z2651 u56 56),Z7749,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3813⟩,⟨⟨Z993,(R Z6236 u16 16),Z993,Z993⟩,⟨Z2049,(R Z7181 u16 16),Z2049,Z2049⟩,Z2963,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5012 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R Z6776 u16 16),Z1355,Z1355⟩,⟨(R u107 Z2277 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3351⟩,⟨⟨Z459,(R (R (R Z5151 u14 14) u78 78) u96 96),Z459,Z459⟩,⟨(R u27 Z1578 27),(R Z6927 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2495 49),(R Z7487 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3632⟩,⟨⟨Z736,Z5636,Z736,Z736⟩,⟨Z1884,(R Z7061 u16 16),Z1884,Z1884⟩,⟨(R Z2755 u56 56),(R Z7780 u30 30),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3863⟩,⟨⟨(R Z1093 u86 86),Z6310,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u120 Z2078 120),Z7251,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R (R Z3047 u91 91) u124 124),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4759 u14 14) u72 72) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,Z6518,Z1254,Z1254⟩,⟨Z2199,(R Z7305 u16 16),Z2199,Z2199⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z5068 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 (R u27 Z1423 27) 60),Z6840,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u109 Z2327 109),(R Z7402 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3437⟩,⟨⟨Z512,(R (R Z5181 u14 14) u78 78),Z512,Z512⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6963,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7600 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5990,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1965,Z7102,Z1965,Z1965⟩,⟨(R u87 Z2833 87),Z7833,(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4868 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1317,(R Z6698 u64 64),Z1317,Z1317⟩,⟨(R u107 Z2227 107),(R Z7328 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3211⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R (R Z5092 u14 14) u78 78) u86 86) u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1477,Z6870,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7440,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3501⟩,⟨⟨Z593,(R Z5276 u96 96),Z593,Z593⟩,⟨Z1782,Z6999,Z1782,Z1782⟩,⟨Z2574,Z7718,Z2574,Z2574⟩,Z3764⟩,⟨⟨Z908,Z6118,Z908,Z908⟩,⟨Z1995,Z7161,Z1995,Z1995⟩,(R u113 Z2921 113),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4919 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1343,Z6743,Z1343,Z1343⟩,⟨(R u43 Z2246 43),(R Z7358 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u120 Z3304 120)⟩,⟨⟨Z357,(R (R Z5126 u14 14) u78 78),Z357,Z357⟩,⟨Z1518,Z6902,Z1518,Z1518⟩,⟨Z2479,Z7464,Z2479,Z2479⟩,Z3575⟩,⟨⟨Z617,(R (R Z5433 u86 86) u96 96),Z617,Z617⟩,⟨Z1859,(R Z7030 u64 64),Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z7759,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3821⟩,⟨⟨Z1003,(R Z6252 u16 16),Z1003,Z1003⟩,⟨Z2054,(R Z7185 u16 16),Z2054,Z2054⟩,Z2979,(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨Z151,Z5021,Z151,Z151⟩,⟨(R u27 Z1361 27),Z6783,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2306 45),(R Z7381 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3375⟩,⟨⟨Z483,(R (R Z5157 u14 14) u78 78),Z483,Z483⟩,⟨(R u27 Z1585 27),Z6932,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2507 113),(R Z7531 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨(R Z749 u16 16),Z5738,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1888,Z7068,Z1888,Z1888⟩,⟨(R u120 Z2771 120),(R Z7785 u30 30),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3874⟩,⟨⟨Z1114,Z6350,Z1114,Z1114⟩,⟨Z2086,(R Z7263 u30 30),Z2086,Z2086⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4763 u14 14) u72 72) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1286,Z6554,Z1286,Z1286⟩,⟨Z2203,(R Z7310 u16 16),Z2203,Z2203⟩,Z3191⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u60 Z1428 60),(R Z6847 u64 64),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2331 45),Z7408,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨(R u107 Z542 107),(R (R Z5192 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,(R Z6970 u64 64),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z7608,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3713⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6008,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1976,Z7132,Z1976,Z1976⟩,⟨(R u120 Z2874 120),Z7840,(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4881 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1327,Z6718,Z1327,Z1327⟩,⟨(R u107 Z2232 107),(R Z7343 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3241⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z5096 u14 14) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1496,Z6875,Z1496,Z1496⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7448,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3521⟩,⟨⟨Z602,(R Z5344 u84 84),Z602,Z602⟩,⟨(R u107 Z1818 107),(R Z7003 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R Z7735 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3773⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6178,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2020,Z7167,Z2020,Z2020⟩,(R u113 Z2937 113),(R (R (R Z4150 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4942 u84 84) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1347,Z6758,Z1347,Z1347⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7363 u16 16) u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3321⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5141 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z6916 u64 64),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨Z2483,Z7476,Z2483,Z2483⟩,Z3595⟩,⟨⟨(R u45 Z634 45),Z5602,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1873,Z7038,Z1873,Z1873⟩,⟨(R u113 Z2718 113),(R Z7768 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3847⟩,⟨⟨Z1042,(R Z6278 u16 16),Z1042,Z1042⟩,⟨Z2062,Z7195,Z2062,Z2062⟩,(R Z2993 u124 124),(R (R Z4275 u84 84) u96 96)⟩⟩,⟨⟨⟨Z161,Z5034,Z161,Z161⟩,⟨(R (R u27 Z1383 27) u59 59),Z6789,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 Z2310 45),(R Z7386 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3388⟩,⟨⟨Z489,(R (R Z5163 u14 14) u78 78),Z489,Z489⟩,⟨(R u87 Z1613 87),Z6938,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2511 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3654⟩,⟨⟨Z758,(R Z5766 u96 96),Z758,Z758⟩,⟨(R u109 Z1918 109),(R Z7073 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,(R Z7791 u30 30),Z2787,Z2787⟩,Z3878⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R Z6414 u30 30),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z2097 u72 72),Z7288,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u45 Z3121 45),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4749 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z6434,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7298 u16 16) u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z182,(R (R Z5060 u14 14) u78 78),Z182,Z182⟩,⟨(R u27 Z1415 27),Z6801,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2316 109),(R Z7392 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3412⟩,⟨⟨Z505,(R (R Z5170 u14 14) u78 78),Z505,Z505⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z6945 u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7588 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩,⟨⟨Z776,Z5821,Z776,Z776⟩,⟨Z1939,Z7079,Z1939,Z1939⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7797,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4828 u72 72) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1306 u91 91),(R (R Z6598 u30 30) u64 64),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2214 43),(R (R Z7319 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3204⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 Z1433 60),(R Z6854 u30 30),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2356 109),Z7415,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩,⟨⟨Z565,(R Z5215 u86 86),Z565,Z565⟩,⟨Z1770,(R Z6992 u30 30),Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z7629 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩,⟨⟨Z894,(R Z6066 u30 30),Z894,Z894⟩,⟨Z1988,(R Z7143 u30 30),Z1988,Z1988⟩,(R u120 (R u88 Z2882 88) 120),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4910 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1336,Z6727,Z1336,Z1336⟩,⟨(R u107 Z2239 107),(R Z7350 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3260⟩,⟨⟨(R Z325 u23 23),(R (R (R Z5117 u14 14) u78 78) u96 96),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1501,Z6891,Z1501,Z1501⟩,⟨(R Z2457 u16 16),(R Z7455 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3555⟩,⟨⟨Z610,(R (R Z5376 u84 84) u96 96),Z610,Z610⟩,⟨Z1837,Z7012,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7740 u30 30) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3800⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z6218,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2046,(R Z7177 u16 16),Z2046,Z2046⟩,(R u60 Z2958 60),(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5002 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1352,(R Z6773 u16 16),Z1352,Z1352⟩,⟨(R u107 Z2272 107),(R (R Z7368 u16 16) u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3326⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5148 u14 14) u78 78) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1573 27),(R Z6922 u16 16),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2491 49),(R Z7482 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3618⟩,⟨⟨(R u109 Z664 109),Z5619,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1879,(R Z7058 u16 16),Z1879,Z1879⟩,⟨Z2734,(R Z7776 u30 30),Z2734,Z2734⟩,Z3860⟩,⟨⟨(R Z1068 u23 23),(R (R Z6292 u16 16) u64 64),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2074 u56 56),(R Z7239 u30 30),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R Z2998 u124 124),(R Z4584 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4755 u14 14) u72 72) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1193 87),(R Z6498 u30 30),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,(R Z7302 u16 16),Z2177,Z2177⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5065 u14 14) u78 78),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u27 Z1419 27),Z6812,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2324 109),(R (R Z7397 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩,⟨⟨Z509,(R (R Z5176 u14 14) u78 78),Z509,Z509⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6960,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7596 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z5970,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1959,Z7097,Z1959,Z1959⟩,⟨(R u120 Z2821 120),(R Z7822 u64 64),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R (R (R Z3980 u14 14) u72 72) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4861 u72 72) u96 96),Z35,Z35⟩,⟨Z1311,(R Z6650 u64 64),Z1311,Z1311⟩,⟨(R u43 Z2223 43),(R Z7325 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3208⟩,⟨⟨Z263,(R (R (R Z5087 u14 14) u78 78) u84 84),Z263,Z263⟩,⟨(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),Z6863,(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2361 109),(R Z7422 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩,⟨⟨(R Z590 u16 16),Z5267,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1779,Z6996,Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R Z7699 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩,⟨⟨Z905,Z6094,Z905,Z905⟩,⟨Z1992,Z7158,Z1992,Z1992⟩,(R u120 Z2887 120),(R (R (R Z4130 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4914 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1340,Z6733,Z1340,Z1340⟩,⟨(R u43 Z2243 43),(R Z7354 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u87 Z346 87),(R (R Z5121 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1515,Z6897,Z1515,Z1515⟩,⟨Z2474,(R Z7459 u30 30),Z2474,Z2474⟩,Z3564⟩,⟨⟨Z614,(R Z5383 u84 84),Z614,Z614⟩,⟨Z1853,Z7024,Z1853,Z1853⟩,⟨(R u120 Z2660 120),Z7754,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3816⟩,⟨⟨Z997,(R Z6242 u16 16),Z997,Z997⟩,⟨Z2050,(R Z7182 u16 16),Z2050,Z2050⟩,Z2965,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5015 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,(R Z6777 u16 16),Z1356,Z1356⟩,⟨(R u45 Z2299 45),(R Z7378 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨Z475,(R (R (R Z5152 u14 14) u78 78) u96 96),Z475,Z475⟩,⟨(R u27 Z1579 27),(R Z6928 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2499 49),Z7491,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3633⟩,⟨⟨(R Z746 u16 16),Z5645,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1885,(R Z7063 u16 16),Z1885,Z1885⟩,⟨(R Z2757 u56 56),(R (R Z7781 u30 30) u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3866⟩,⟨⟨Z1101,(R Z6314 u30 30),Z1101,Z1101⟩,⟨Z2080,Z7253,Z2080,Z2080⟩,(R u60 Z3067 60),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4760 u14 14) u72 72) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1255 27),(R Z6534 u30 30),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2200,(R (R Z7306 u16 16) u64 64),Z2200,Z2200⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u1 Z200 1),(R (R Z5071 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1424,Z6842,Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z7405,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3439⟩,⟨⟨(R u43 Z519 43),(R (R Z5182 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1731,Z6965,Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z7601 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5994 u30 30),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1967,Z7104,Z1967,Z1967⟩,⟨(R u120 Z2869 120),Z7834,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4874 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,(R Z6710 u64 64),Z1321,Z1321⟩,⟨(R u107 Z2228 107),(R Z7329 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R Z5093 u14 14) u78 78) u86 86),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1489 u30 30),Z6871,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7444 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3506⟩,⟨⟨Z594,(R (R Z5314 u84 84) u86 86),Z594,Z594⟩,⟨Z1784,(R Z7000 u64 64),Z1784,Z1784⟩,⟨Z2575,Z7728,Z2575,Z2575⟩,Z3765⟩,⟨⟨Z929,(R Z6134 u30 30),Z929,Z929⟩,⟨Z1996,(R Z7162 u64 64),Z1996,Z1996⟩,(R u113 Z2928 113),(R (R Z4145 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4920 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1344,Z6745,Z1344,Z1344⟩,⟨(R u43 Z2247 43),(R Z7360 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z360,(R (R (R Z5138 u14 14) u78 78) u96 96),Z360,Z360⟩,⟨Z1552,Z6907,Z1552,Z1552⟩,⟨Z2480,(R Z7473 u64 64),Z2480,Z2480⟩,Z3589⟩,⟨⟨Z618,(R Z5435 u86 86),Z618,Z618⟩,⟨Z1861,(R Z7033 u64 64),Z1861,Z1861⟩,⟨(R u49 Z2688 49),Z7760,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3823⟩,⟨⟨Z1004,(R (R Z6258 u16 16) u30 30),Z1004,Z1004⟩,⟨Z2056,(R Z7186 u16 16),Z2056,Z2056⟩,Z2989,(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,Z5023,Z158,Z158⟩,⟨(R u27 Z1362 27),(R Z6784 u30 30),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2307 45),(R (R Z7382 u16 16) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3382⟩,⟨⟨(R Z484 u14 14),(R (R Z5158 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1588,Z6935,Z1588,Z1588⟩,⟨(R u113 Z2508 113),(R Z7533 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩,⟨⟨Z752,(R Z5755 u96 96),Z752,Z752⟩,⟨Z1889,Z7069,Z1889,Z1889⟩,⟨(R u120 Z2772 120),(R (R Z7786 u30 30) u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3875⟩,⟨⟨(R (R Z1116 u24 24) u30 30),(R Z6366 u30 30),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u120 Z2087 120),(R (R Z7264 u30 30) u64 64),(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3105,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4766 u14 14) u72 72) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1301 u91 91),(R Z6574 u30 30),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2204,(R (R Z7311 u16 16) u30 30),Z2204,Z2204⟩,Z3193⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u60 Z1429 60),(R Z6849 u30 30),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2332 45),(R Z7410 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3464⟩,⟨⟨(R u107 Z545 107),(R (R Z5198 u84 84) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1755,Z6982,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z7618,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6034,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1979,(R Z7137 u30 30),Z1979,Z1979⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7843,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4904 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1328 u30 30),Z6721,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2233 107),(R (R Z7344 u16 16) u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3242⟩,⟨⟨Z300,(R (R (R Z5097 u14 14) u78 78) u86 86),Z300,Z300⟩,⟨Z1497,(R Z6880 u64 64),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7449,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3522⟩,⟨⟨Z603,(R Z5346 u84 84),Z603,Z603⟩,⟨(R u107 Z1819 107),(R Z7005 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R Z7736 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3774⟩,⟨⟨(R Z933 u84 84),Z6182,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2021,Z7170,Z2021,Z2021⟩,Z2942,(R (R (R Z4152 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4946 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,(R Z6764 u16 16),Z1348,Z1348⟩,⟨(R u43 Z2251 43),(R (R Z7364 u16 16) u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3322⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5142 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R Z6917 u16 16),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨Z2484,Z7477,Z2484,Z2484⟩,Z3613⟩,⟨⟨(R u109 Z657 109),Z5603,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1875,Z7050,Z1875,Z1875⟩,⟨(R u113 Z2719 113),(R Z7770 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3848⟩,⟨⟨(R Z1063 u23 23),(R Z6280 u16 16),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2064,Z7196,Z2064,Z2064⟩,(R Z2994 u124 124),(R Z4296 u84 84)⟩⟩,⟨⟨⟨Z162,Z5040,Z162,Z162⟩,⟨(R (R u27 Z1384 27) u59 59),Z6790,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u45 Z2311 45),(R (R Z7387 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3390⟩,⟨⟨Z495,(R (R Z5164 u14 14) u78 78),Z495,Z495⟩,⟨Z1614,Z6939,Z1614,Z1614⟩,⟨(R u113 Z2512 113),Z7552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3656⟩,⟨⟨Z772,(R Z5777 u96 96),Z772,Z772⟩,⟨(R u109 Z1924 109),Z7074,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2808 u56 56),(R Z7792 u30 30),(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3880⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z6418,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7293 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3134 109),Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4751 u14 14) u72 72) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z6438,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2155,(R Z7299 u16 16),Z2155,Z2155⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5062 u14 14) u78 78),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u27 Z1416 27),Z6803,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2317 109),(R Z7393 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3417⟩,⟨⟨(R Z506 u78 78),(R (R Z5171 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6949,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2520 113),Z7590,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3677⟩,⟨⟨Z810,Z5826,Z810,Z810⟩,⟨Z1943,Z7080,Z1943,Z1943⟩,⟨(R u120 Z2818 120),(R Z7807 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4836 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,Z6630,Z1307,Z1307⟩,⟨(R u43 Z2216 43),(R Z7321 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3205⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R Z6855 u30 30) u64 64),(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u109 Z2357 109),Z7417,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩,⟨⟨Z579,Z5236,Z579,Z579⟩,⟨Z1774,Z6993,Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R Z7688 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩,⟨⟨Z898,Z6074,Z898,Z898⟩,⟨Z1989,(R (R Z7144 u30 30) u64 64),Z1989,Z1989⟩,(R u120 (R u88 Z2884 88) 120),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4911 u14 14) u78 78) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1337,Z6728,Z1337,Z1337⟩,⟨(R u107 Z2240 107),(R Z7351 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3261⟩,⟨⟨(R u87 Z340 87),(R (R Z5118 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1503,(R Z6892 u30 30),Z1503,Z1503⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7456 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3557⟩,⟨⟨Z611,(R (R Z5377 u84 84) u96 96),Z611,Z611⟩,⟨Z1841,(R Z7021 u64 64),Z1841,Z1841⟩,⟨Z2628,Z7741,Z2628,Z2628⟩,Z3810⟩,⟨⟨Z991,(R Z6230 u64 64),Z991,Z991⟩,⟨Z2047,(R Z7178 u16 16),Z2047,Z2047⟩,(R u60 Z2959 60),(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5004,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1353,(R Z6774 u16 16),Z1353,Z1353⟩,⟨(R u107 Z2273 107),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3328⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5149 u14 14) u78 78) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1575,(R (R Z6923 u16 16) u30 30),Z1575,Z1575⟩,⟨(R u49 Z2492 49),Z7483,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3619⟩,⟨⟨(R Z665 u78 78),Z5623,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1882,(R (R Z7059 u16 16) u30 30),Z1882,Z1882⟩,⟨Z2743,(R Z7777 u30 30),Z2743,Z2743⟩,Z3861⟩,⟨⟨(R u87 Z1082 87),Z6294,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2076,Z7244,Z2076,Z2076⟩,(R u107 Z3037 107),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4757 u14 14) u72 72) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1194 87),Z6506,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2178,(R Z7303 u16 16),Z2178,Z2178⟩,Z3158⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5066 u14 14) u78 78),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z6833,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 Z2325 109),Z7398,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨(R Z510 u78 78),(R (R Z5177 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6961,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7597 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3688⟩,⟨⟨(R (R Z828 u72 72) u96 96),Z5978,(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1962,(R Z7098 u30 30),Z1962,Z1962⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7829 u64 64),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,(R (R Z4010 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4866 u72 72) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1315,Z6658,Z1315,Z1315⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7326 u16 16),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3209⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5089 u14 14) u78 78) u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z6868 u64 64),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2363 109),(R Z7435 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨(R Z591 u16 16),(R Z5271 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1780,Z6997,Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R Z7703 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩,⟨⟨Z906,(R Z6098 u64 64),Z906,Z906⟩,⟨Z1993,Z7159,Z1993,Z1993⟩,Z2893,(R (R (R Z4132 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4915 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z6734,Z1341,Z1341⟩,⟨(R u43 Z2244 43),(R Z7355 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3293⟩,⟨⟨(R Z348 u72 72),(R (R Z5122 u14 14) u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1516,Z6898,Z1516,Z1516⟩,⟨Z2476,(R (R Z7460 u30 30) u64 64),Z2476,Z2476⟩,Z3572⟩,⟨⟨Z615,(R Z5391 u84 84),Z615,Z615⟩,⟨Z1856,(R Z7026 u64 64),Z1856,Z1856⟩,⟨(R u120 Z2666 120),Z7756,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3817⟩,⟨⟨Z998,(R Z6244 u16 16),Z998,Z998⟩,⟨Z2051,(R Z7183 u16 16),Z2051,Z2051⟩,Z2971,(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5019 u96 96),Z139,Z139⟩,⟨Z1358,(R (R Z6778 u16 16) u64 64),Z1358,Z1358⟩,⟨(R u45 Z2300 45),(R Z7379 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3357⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5155 u14 14) u78 78) u96 96),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1582,(R Z6930 u16 16),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(R Z7522 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩,⟨⟨(R Z747 u16 16),(R Z5716 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1886,(R Z7064 u16 16),Z1886,Z1886⟩,⟨Z2759,(R Z7783 u30 30),Z2759,Z2759⟩,Z3868⟩,⟨⟨Z1102,(R Z6346 u64 64),Z1102,Z1102⟩,⟨(R u120 Z2081 120),(R Z7259 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4761 u14 14) u72 72) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1257 27),Z6542,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2201,(R Z7307 u16 16),Z2201,Z2201⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u1 Z206 1),(R (R Z5072 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1425,Z6843,Z1425,Z1425⟩,⟨Z2329,Z7406,Z2329,Z2329⟩,Z3460⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z5185 u14 14) u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1742,Z6966,Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z7603 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5997,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1970,(R Z7128 u30 30),Z1970,Z1970⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7837,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4875 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,(R Z6715 u16 16),Z1322,Z1322⟩,⟨(R u107 Z2229 107),(R Z7330 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z5094 u14 14) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1493,Z6872,Z1493,Z1493⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7446,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3517⟩,⟨⟨Z597,(R (R (R Z5317 u84 84) u86 86) u96 96),Z597,Z597⟩,⟨(R u43 Z1789 43),(R Z7001 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z7733 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3767⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z6170 u16 16),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2006,Z7163,Z2006,Z2006⟩,(R u113 Z2930 113),(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z4926,Z88,Z88⟩,⟨Z1345,(R Z6748 u16 16),Z1345,Z1345⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7361 u16 16) u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3317⟩,⟨⟨Z366,(R (R Z5139 u14 14) u78 78),Z366,Z366⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R Z6908 u30 30),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨Z2481,Z7474,Z2481,Z2481⟩,Z3591⟩,⟨⟨(R u45 Z631 45),(R Z5473 u86 86),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1862,(R Z7036 u64 64),Z1862,Z1862⟩,⟨(R u49 Z2694 49),Z7764,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3825⟩,⟨⟨Z1005,(R (R Z6260 u16 16) u30 30),Z1005,Z1005⟩,⟨Z2058,(R (R Z7187 u16 16) u64 64),Z2058,Z2058⟩,Z2990,(R (R Z4273 u84 84) u96 96)⟩⟩,⟨⟨⟨Z159,Z5027,Z159,Z159⟩,⟨(R u27 Z1365 27),Z6787,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2308 45),(R Z7384 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3384⟩,⟨⟨(R Z485 u14 14),(R (R Z5159 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1591 27),Z6936,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2509 113),(R Z7534 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3652⟩,⟨⟨Z753,(R Z5759 u96 96),Z753,Z753⟩,⟨Z1890,Z7071,Z1890,Z1890⟩,⟨(R u120 Z2774 120),(R Z7787 u30 30),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3876⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z6406,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u120 Z2089 120),(R Z7277 u64 64),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u45 Z3108 45),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4767 u14 14) u72 72) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1302 u91 91),(R Z6582 u30 30),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2205,(R Z7313 u16 16),Z2205,Z2205⟩,Z3197⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5078 u14 14) u78 78) u84 84) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1430,(R Z6850 u30 30),Z1430,Z1430⟩,⟨(R u45 Z2334 45),Z7412,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨(R u107 Z547 107),(R Z5199 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,(R Z6983 u30 30),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z7620,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6050,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1982,(R Z7139 u30 30),Z1982,Z1982⟩,(R u120 (R u88 Z2876 88) 120),Z4104⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1329 u30 30),(R Z6722 u30 30),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2234 107),(R Z7347 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3244⟩,⟨⟨Z309,(R (R (R Z5100 u14 14) u78 78) u86 86),Z309,Z309⟩,⟨Z1498,Z6886,Z1498,Z1498⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7450,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3524⟩,⟨⟨Z605,(R (R Z5373 u84 84) u96 96),Z605,Z605⟩,⟨(R u107 Z1827 107),(R Z7006 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z7737 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩,⟨⟨(R Z934 u86 86),Z6194,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2038,(R Z7173 u16 16),Z2038,Z2038⟩,Z2946,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4981 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1349,(R Z6766 u16 16),Z1349,Z1349⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7365 u16 16) u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3323⟩,⟨⟨Z406,(R (R Z5143 u14 14) u78 78),Z406,Z406⟩,⟨(R (R Z1570 u78 78) u86 86),(R Z6918 u16 16),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨Z2485,(R Z7478 u64 64),Z2485,Z2485⟩,Z3614⟩,⟨⟨(R u109 Z659 109),(R Z5611 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1876,(R Z7053 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2725 113),(R Z7772 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩,⟨⟨(R Z1064 u23 23),(R Z6286 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2067,(R Z7201 u64 64),Z2067,Z2067⟩,(R Z2995 u124 124),(R Z4556 u96 96)⟩⟩,⟨⟨⟨Z163,Z5045,Z163,Z163⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z6792 u64 64),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 Z2312 45),(R Z7388 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3392⟩,⟨⟨Z499,(R (R Z5165 u14 14) u78 78),Z499,Z499⟩,⟨(R u87 Z1618 87),Z6940,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2513 113),Z7558,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3660⟩,⟨⟨Z773,Z5790,Z773,Z773⟩,⟨(R u109 Z1925 109),Z7076,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7793 u30 30) u64 64),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,Z3881⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z6422,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7294 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3137 109),Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z6442,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2175,(R Z7300 u16 16),Z2175,Z2175⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z189 u72 72),(R (R (R Z5063 u14 14) u78 78) u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z6808,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2322 109),(R (R Z7394 u16 16) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3418⟩,⟨⟨(R Z507 u78 78),(R (R Z5172 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6950 u30 30),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),Z7592,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z5837,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1955,Z7089,Z1955,Z1955⟩,⟨(R u120 Z2819 120),Z7820,(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4859 u72 72) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1309,Z6638,Z1309,Z1309⟩,⟨(R u43 Z2218 43),(R Z7322 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3206⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),Z6857,(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2358 109),Z7418,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3493⟩,⟨⟨(R Z586 u16 16),(R Z5258 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1775,Z6994,Z1775,Z1775⟩,⟨(R u113 Z2554 113),Z7693,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩,⟨⟨Z899,Z6078,Z899,Z899⟩,⟨Z1990,Z7152,Z1990,Z1990⟩,(R u120 (R u88 Z2885 88) 120),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4912 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1338,(R Z6730 u64 64),Z1338,Z1338⟩,⟨(R u107 Z2241 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3262⟩,⟨⟨Z341,(R (R Z5119 u14 14) u78 78),Z341,Z341⟩,⟨Z1513,Z6895,Z1513,Z1513⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7457 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3559⟩,⟨⟨Z612,(R (R Z5380 u84 84) u96 96),Z612,Z612⟩,⟨Z1849,Z7022,Z1849,Z1849⟩,⟨(R u60 Z2648 60),Z7742,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3811⟩,⟨⟨Z992,(R Z6234 u16 16),Z992,Z992⟩,⟨Z2048,(R (R Z7179 u16 16) u30 30),Z2048,Z2048⟩,(R u60 Z2962 60),(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5007,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1354,(R Z6775 u16 16),Z1354,Z1354⟩,⟨(R u107 Z2275 107),(R Z7375 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3339⟩,⟨⟨Z455,(R (R (R Z5150 u14 14) u78 78) u96 96),Z455,Z455⟩,⟨Z1576,(R Z6925 u16 16),Z1576,Z1576⟩,⟨(R u49 Z2493 49),(R Z7485 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3620⟩,⟨⟨Z724,Z5630,Z724,Z724⟩,⟨Z1883,(R Z7060 u16 16),Z1883,Z1883⟩,⟨Z2754,(R Z7778 u30 30),Z2754,Z2754⟩,Z3862⟩,⟨⟨(R u87 Z1083 87),Z6298,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2077,(R Z7248 u30 30),Z2077,Z2077⟩,(R u107 Z3042 107),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4758 u14 14) u72 72) u78 78) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1200 87),Z6514,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2196,(R Z7304 u16 16),Z2196,Z2196⟩,(R Z3179 u64 64)⟩,⟨⟨Z194,(R (R Z5067 u14 14) u78 78),Z194,Z194⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z6839 u30 30),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u109 Z2326 109),Z7401,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3436⟩,⟨⟨(R Z511 u78 78),(R (R Z5178 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6962 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7599 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3689⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),Z5986,(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1964,Z7101,Z1964,Z1964⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7832 u64 64),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,(R (R Z4012 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4867 u72 72) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1316,Z6694,Z1316,Z1316⟩,⟨(R u107 Z2226 107),(R Z7327 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3210⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z5091 u14 14) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1466,Z6869,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7438,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3500⟩,⟨⟨Z592,(R Z5275 u96 96),Z592,Z592⟩,⟨Z1781,Z6998,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R (R Z7704 u30 30) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩,⟨⟨Z907,Z6110,Z907,Z907⟩,⟨Z1994,Z7160,Z1994,Z1994⟩,(R u49 Z2902 49),(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4916 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1342,Z6742,Z1342,Z1342⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7357 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u120 Z3298 120)⟩,⟨⟨Z354,(R (R Z5125 u14 14) u78 78),Z354,Z354⟩,⟨Z1517,(R Z6901 u16 16),Z1517,Z1517⟩,⟨Z2477,Z7462,Z2477,Z2477⟩,Z3574⟩,⟨⟨Z616,(R Z5402 u84 84),Z616,Z616⟩,⟨Z1858,Z7027,Z1858,Z1858⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7758 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3818⟩,⟨⟨Z999,(R Z6250 u16 16),Z999,Z999⟩,⟨Z2053,(R Z7184 u16 16),Z2053,Z2053⟩,Z2978,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5020 u96 96),Z141,Z141⟩,⟨Z1359,Z6780,Z1359,Z1359⟩,⟨(R u45 Z2301 45),(R Z7380 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3359⟩,⟨⟨(R Z481 u14 14),(R (R (R Z5156 u14 14) u78 78) u96 96),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1584 27),(R (R Z6931 u16 16) u64 64),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2506 113),Z7526,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩,⟨⟨(R Z748 u16 16),Z5730,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1887,(R Z7066 u16 16),Z1887,Z1887⟩,⟨(R u120 Z2762 120),(R Z7784 u30 30),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3873⟩,⟨⟨Z1105,(R Z6348 u64 64),Z1105,Z1105⟩,⟨(R u120 Z2083 120),(R Z7261 u30 30),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64),Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4762 u14 14) u72 72) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1279,Z6550,Z1279,Z1279⟩,⟨Z2202,(R Z7309 u16 16),Z2202,Z2202⟩,Z3188⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5073 u14 14) u78 78) u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1426 60),Z6844,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z7407,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5186 u14 14) u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1752,Z6968,Z1752,Z1752⟩,⟨(R u49 Z2530 49),(R (R Z7604 u30 30) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3712⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6006,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1973,Z7129,Z1973,Z1973⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7839 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4876 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1323,Z6716,Z1323,Z1323⟩,⟨(R u107 Z2230 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3238⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z5095 u14 14) u78 78) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1494,(R Z6873 u64 64),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7447,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3519⟩,⟨⟨Z599,(R (R Z5342 u84 84) u96 96),Z599,Z599⟩,⟨(R u107 Z1815 107),(R Z7002 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z7734 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3769⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z6172 u16 16),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2018,Z7164,Z2018,Z2018⟩,(R u113 Z2934 113),(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4939 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1346,(R Z6755 u30 30),Z1346,Z1346⟩,⟨(R u43 Z2249 43),(R (R Z7362 u16 16) u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3318⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5140 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1567 u86 86) u96 96),Z6910,(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨Z2482,Z7475,Z2482,Z2482⟩,Z3593⟩,⟨⟨(R u45 Z633 45),(R Z5482 u86 86),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1866,(R Z7037 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R Z7765 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩,⟨⟨Z1009,(R Z6264 u16 16),Z1009,Z1009⟩,⟨Z2060,(R Z7193 u30 30),Z2060,Z2060⟩,Z2991,(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨Z160,Z5030,Z160,Z160⟩,⟨(R u27 Z1371 27),Z6788,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2309 45),(R Z7385 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3385⟩,⟨⟨Z488,(R (R Z5160 u14 14) u78 78),Z488,Z488⟩,⟨(R u87 Z1612 87),(R Z6937 u30 30),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2510 113),(R Z7535 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3653⟩,⟨⟨Z755,(R Z5760 u96 96),Z755,Z755⟩,⟨(R u45 Z1892 45),Z7072,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2785 u86 86),(R (R Z7790 u30 30) u64 64),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3877⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z6410,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u120 Z2092 120),Z7278,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u45 Z3115 45),Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4789 u72 72) u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1304 u91 91),(R Z6586 u30 30),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2206,(R Z7316 u16 16),Z2206,Z2206⟩,Z3199⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u60 Z1431 60),(R Z6851 u30 30),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2335 45),Z7413,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R u107 Z551 107),(R Z5201 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,Z6988,Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z7624,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6058,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1984,(R Z7140 u30 30),Z1984,Z1984⟩,(R u120 (R u88 Z2879 88) 120),Z4116⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4906 u14 14) u78 78) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1334,Z6725,Z1334,Z1334⟩,⟨(R u107 Z2236 107),(R Z7348 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3250⟩,⟨⟨(R Z321 u23 23),(R (R (R Z5101 u14 14) u78 78) u86 86),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1499,Z6887,Z1499,Z1499⟩,⟨Z2435,(R Z7452 u64 64),Z2435,Z2435⟩,Z3528⟩,⟨⟨Z607,(R (R Z5374 u84 84) u96 96),Z607,Z607⟩,⟨(R u107 Z1828 107),(R Z7007 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z7738 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩,⟨⟨Z936,(R Z6198 u30 30),Z936,Z936⟩,⟨Z2043,(R Z7174 u16 16),Z2043,Z2043⟩,(R u60 Z2947 60),(R (R Z4158 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4982,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,(R Z6769 u16 16),Z1350,Z1350⟩,⟨(R u107 Z2269 107),(R (R Z7366 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3324⟩,⟨⟨(R u1 Z414 1),(R (R Z5146 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R Z6919 u16 16),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨Z2486,Z7479,Z2486,Z2486⟩,Z3615⟩,⟨⟨(R u109 Z660 109),(R Z5615 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1877,(R Z7055 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2726 113),(R Z7773 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3858⟩,⟨⟨(R Z1065 u23 23),(R Z6288 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2070 u56 56),(R Z7218 u30 30),(R Z2070 u56 56),(R Z2070 u56 56)⟩,(R Z2996 u124 124),(R Z4560 u96 96)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5057 u14 14) u78 78) u84 84),Z164,Z164⟩,⟨Z1413,(R Z6797 u30 30),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z7390 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3394⟩,⟨⟨Z500,(R (R Z5166 u14 14) u78 78),Z500,Z500⟩,⟨(R (R Z1621 u91 91) u96 96),Z6941,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u113 Z2515 113),(R Z7579 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3671⟩,⟨⟨Z774,Z5794,Z774,Z774⟩,⟨(R u109 Z1930 109),Z7077,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7795 u30 30) u64 64),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,Z3882⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z6426,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7296 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3139 109),(R (R (R Z4733 u14 14) u72 72) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24868 ok24868)

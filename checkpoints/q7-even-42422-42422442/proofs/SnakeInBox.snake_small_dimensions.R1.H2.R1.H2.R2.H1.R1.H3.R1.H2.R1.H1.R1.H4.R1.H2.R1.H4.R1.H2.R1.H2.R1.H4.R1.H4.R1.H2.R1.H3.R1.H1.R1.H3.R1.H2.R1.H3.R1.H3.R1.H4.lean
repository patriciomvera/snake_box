import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s21641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113254932676636) (lf 57349) (lf 57349)) (node (lf 64325255864341) (lf 1144027563506122816) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832804045) (lf 1062952875682791438) (lf 14832804045) (lf 14832804045)) (lf 3506473)) (node (node (lf 11476770955) (lf 7379535385880762466334) (lf 11476770955) (lf 11476770955)) (node (lf 12819325087) (lf 950352989393338382) (lf 12819325087) (lf 12819325087)) (node (lf 7449927719) (lf 1062977066146562152) (lf 7449927719) (lf 7449927719)) (lf 3309929)) (node (node (lf 954862087049461892) (lf 1144026463994478632) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13758980235) (lf 127558314950712) (lf 13758980235) (lf 13758980235)) (node (lf 1126034063570387122) (lf 1098981674580869162) (lf 1126034063570387122) (lf 1126034063570387122)) (lf 1134996726899245086)) (node (node (lf 1892519) (lf 954862082686713908) (lf 1892519) (lf 1892519)) (node (lf 1744981) (lf 1062952875280138248) (lf 1744981) (lf 1744981)) (lf 14093884496544902398014) (lf 1144030866671910996))) (node (node (node (lf 1597587) (lf 112157702848540) (lf 1597587) (lf 1597587)) (node (lf 1098981675319574676) (lf 7822347340931912024140) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1585320401457315920) (lf 1098959680723943444) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277113)) (node (node (lf 112159649513604) (lf 7600959365160463040542) (lf 112159649513604) (lf 112159649513604)) (node (lf 1663171) (lf 14161510560) (lf 1663171) (lf 1663171)) (node (lf 128108541542600) (lf 1153014974101405732) (lf 128108541542600) (lf 128108541542600)) (lf 3195253)) (node (node (lf 12550627475) (lf 1008905279020367916) (lf 12550627475) (lf 12550627475)) (node (lf 130305886871749) (lf 17181597884) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547829) (lf 9003074055346641010738) (lf 16443547829) (lf 16443547829)) (lf 10939269164)) (node (node (lf 90068884532266470469812234) (lf 1135006070466281524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 778263) (lf 765699906978791436) (lf 778263) (lf 778263)) (lf 3195139) (lf 900806791724777500))) (node (node (node (lf 10000375941) (lf 86864371712030) (lf 10000375941) (lf 10000375941)) (node (lf 105016045559979) (lf 9371954912317672259668) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876163) (lf 140748495519780) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 9597722761) (lf 9298167906335885885470) (lf 9597722761) (lf 9597722761)) (node (lf 8412670170696942895236) (lf 1004417077119418404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727060930605) (lf 882808892064038948) (lf 68727060930605) (lf 68727060930605)) (lf 3408255)) (node (node (lf 999903581552459918) (lf 116553870213164) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 61028331806735) (lf 7674485120582419595272) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114833147) (lf 140750240579646) (lf 17114833147) (lf 17114833147)) (lf 954865386523361338)) (node (node (lf 1368207) (lf 9371864826031473524794) (lf 1368207) (lf 1368207)) (node (lf 614427) (lf 1153011673955860492) (lf 614427) (lf 614427)) (lf 3293453) (lf 138546786926620))) (node (node (node (lf 1188972292462395396) (lf 954849988058644510) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9224227823600260169882) (lf 1004417075240370184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 17181179960) (lf 7315693605) (lf 7315693605)) (lf 3359063)) (node (node (lf 1712289) (lf 98960341893160) (lf 1712289) (lf 1712289)) (node (lf 99135754527527676485861384) (lf 1044951123436044330) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114718439) (lf 1044926379994841126) (lf 17114718439) (lf 17114718439)) (lf 13087146012)) (node (node (lf 88255274378863047984037892) (lf 1008922871206674476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192777) (lf 747672308692598792) (lf 62128917192777) (lf 62128917192777)) (node (lf 141304224768189) (lf 8781713142954398154832) (lf 141304224768189) (lf 141304224768189)) (lf 138549404860480)) (node (node (lf 16308936883) (lf 927851479636181056) (lf 16308936883) (lf 16308936883)) (node (lf 2056347) (lf 882808890453426188) (lf 2056347) (lf 2056347)) (lf 3359007) (lf 918833285130780700)))) (node (node (node (node (lf 90119) (lf 138546787123228) (lf 90119) (lf 90119)) (node (lf 103915996995749) (lf 1144030862041055296) (lf 103915996995749) (lf 103915996995749)) (node (lf 778319) (lf 103364831641620) (lf 778319) (lf 778319)) (lf 3260715)) (node (node (lf 13624500363) (lf 8264979101420431556638) (lf 13624500363) (lf 13624500363)) (node (lf 2089151) (lf 1004407180038225934) (lf 2089151) (lf 2089151)) (node (lf 16040911047) (lf 6567788577942053109796) (lf 16040911047) (lf 16040911047)) (lf 3244397)) (node (node (lf 10738630792) (lf 1144030862041055272) (lf 10738630792) (lf 10738630792)) (node (lf 8634004080183119200394) (lf 17181597752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724904574675183108148) (lf 9003074050948594499626) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 13086588968)) (node (node (lf 31338833174537) (lf 9371846808334429126708) (lf 31338833174537) (lf 31338833174537)) (node (lf 102762974726248130400632852) (lf 7674701293364533772296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304358887615) (lf 1144037459110920227))) (node (node (node (lf 1409359877) (lf 113257214492700) (lf 1409359877) (lf 1409359877)) (node (lf 1556658) (lf 9298113888429124780108) (lf 1556658) (lf 1556658)) (node (lf 1153045214564941984) (lf 747687708834709540) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3350935)) (node (node (lf 1216014782356905994) (lf 7600977379558972555294) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 97926681115941660810297348) (lf 130856850292846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 8707664933691781955620) (lf 16040960235) (lf 16040960235)) (lf 3449251)) (node (node (lf 1279072873654468628) (lf 102258876825644) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 114912724033677) (lf 1099000917779185732) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664330421) (lf 114361826410552) (lf 139104664330421) (lf 139104664330421)) (lf 113262784528428)) (node (node (lf 1053944578863022218) (lf 927843783054721082) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038938879508502) (lf 1044923083876270092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3293443) (lf 86868935032860))) (node (node (node (lf 13221666949) (lf 918821190502776862) (lf 13221666949) (lf 13221666949)) (node (lf 138001394393267) (lf 1135030259722092640) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 801734202898137130) (lf 1892547) (lf 1892547)) (lf 3424585)) (node (node (lf 1171593) (lf 9372080983420424912926) (lf 1171593) (lf 1171593)) (node (lf 13893181639) (lf 1071979317867429924) (lf 13893181639) (lf 13893181639)) (node (lf 110016382146554406048989228) (lf 1071960076413943844) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539327)) (node (node (lf 1843361) (lf 139646432968748) (lf 1843361) (lf 1843361)) (node (lf 8781650092566125297806) (lf 765699906710355976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114816755) (lf 140750643232836) (lf 17114816755) (lf 17114816755)) (lf 1144016570873266234)) (node (node (lf 1958031) (lf 9371873833230728282170) (lf 1958031) (lf 1958031)) (node (lf 1810643) (lf 846770197829599244) (lf 1810643) (lf 1810643)) (lf 3244303) (lf 4295327772))) (node (node (node (lf 1188989886728839174) (lf 1144001175226777630) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 138551150198964) (lf 122606285062156) (lf 138551150198964) (lf 138551150198964)) (node (lf 15906709733) (lf 127555966599272) (lf 15906709733) (lf 15906709733)) (lf 3318163)) (node (node (lf 12013756563) (lf 1135009369000722472) (lf 12013756563) (lf 12013756563)) (node (lf 128106595147913) (lf 1071979318270083114) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946281) (lf 801734195918815274) (lf 62129856946281) (lf 62129856946281)) (lf 107212987236382)) (node (node (lf 98967120789636) (lf 123152819290156) (lf 98967120789636) (lf 98967120789636)) (node (lf 123709085573321) (lf 846770197561163784) (lf 123709085573321) (lf 123709085573321)) (lf 141304224653501) (lf 954875284275494988)) (node (node (lf 16308986035) (lf 1135017065582231616) (lf 16308986035) (lf 16308986035)) (node (lf 6510321741) (lf 1071960074803331084) (lf 6510321741) (lf 6510321741)) (lf 3178789) (lf 98963563118620)))) (node (node (node (node (lf 1204357) (lf 954873077803057180) (lf 1204357) (lf 1204357)) (node (lf 134702322573477) (lf 138546787516480) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827023) (lf 8707601874500905631764) (lf 1827023) (lf 1827023)) (lf 3162419)) (node (node (lf 42334217805837) (lf 900806791725056030) (lf 42334217805837) (lf 42334217805837)) (node (lf 175926223028280) (lf 116009483894820) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282160193960349040712) (lf 8707610890496253411364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3285391)) (node (node (lf 10738630792) (lf 138546787516456) (lf 10738630792) (lf 10738630792)) (node (lf 59928820162629) (lf 122608701374532) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662549) (lf 1098976173398360114) (lf 16443662549) (lf 16443662549)) (lf 123158389325864)) (node (node (lf 57728185999397) (lf 9371873829932193398836) (lf 57728185999397) (lf 57728185999397)) (node (lf 990909030104334484) (lf 8781587002582412951560) (lf 990909030104334484) (lf 990909030104334484)) (lf 1148555359906676926) (lf 139648916504688))) (node (node (node (lf 2483134469) (lf 1135023662652096540) (lf 2483134469) (lf 2483134469)) (node (lf 35737953542185) (lf 9371954907919625748556) (lf 35737953542185) (lf 35737953542185)) (node (lf 827459) (lf 103365100175396) (lf 827459) (lf 827459)) (lf 3473729)) (node (node (lf 13892706443) (lf 9371864810638310735902) (lf 13892706443) (lf 13892706443)) (node (lf 112713432342661) (lf 1004396186398179364) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846282987) (lf 103365099323428) (lf 16846282987) (lf 16846282987)) (lf 3391869)) (node (node (lf 1302559) (lf 954865381221548076) (lf 1302559) (lf 1302559)) (node (lf 130306960629901) (lf 1099008066416705644) (lf 130306960629901) (lf 130306960629901)) (node (lf 17181868264) (lf 936853181466918968) (lf 17181868264) (lf 17181868264)) (lf 138551552344108)) (node (node (lf 59926403915789) (lf 1135009369000771642) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510288981) (lf 6567779557548658819084) (lf 6510288981) (lf 6510288981)) (lf 3178761) (lf 102258474024988))) (node (node (node (lf 2617319431) (lf 86868935114782) (lf 2617319431) (lf 2617319431)) (node (lf 105015911211163) (lf 14966587475) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990851) (lf 1062942981286101034) (lf 1990851) (lf 1990851)) (lf 3408207)) (node (node (lf 1155209) (lf 109955994976296) (lf 1155209) (lf 1155209)) (node (lf 8486430125394151096454) (lf 950352991003951142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554371817700) (lf 8707800041680603316260) (lf 138554371817700) (lf 138554371817700)) (lf 13086752796)) (node (node (lf 417827) (lf 1144024264971190316) (lf 417827) (lf 417827)) (node (lf 53331750412365) (lf 6125057697579801018376) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250171) (lf 140751448539216) (lf 16846250171) (lf 16846250171)) (lf 112163272884288)) (node (node (lf 16040583311) (lf 9371900854828492554298) (lf 16040583311) (lf 16040583311)) (node (lf 1827019) (lf 1153014972490792972) (lf 1827019) (lf 1827019)) (lf 3293461) (lf 116553870049308))) (node (node (node (lf 1122437) (lf 7527082316872943042590) (lf 1122437) (lf 1122437)) (node (lf 1564735) (lf 116011094343692) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 17181409440) (lf 16443613413) (lf 16443613413)) (lf 3473761)) (node (node (lf 10182981059645083369476) (lf 113254932676648) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1044949476249747652) (lf 140752455024682) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13577312605488510992464) (lf 1062942977796014122) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 878304192522305566)) (node (node (lf 1026919682161262724) (lf 139646433361964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027432137) (lf 9002812823478508863496) (lf 14027432137) (lf 14027432137)) (lf 9445872513900345131196) (lf 954876383787122766)) (node (node (lf 31339638579237) (lf 1008918473160097856) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369941) (lf 8781713105571002810380) (lf 8389369941) (lf 8389369941)) (lf 3309861) (lf 900822184887795740)))) (node (node (node (node (lf 1597575) (lf 1144024264971190300) (lf 1597575) (lf 1597575)) (node (lf 134702859460757) (lf 7822338331533634011208) (lf 134702859460757) (lf 134702859460757)) (node (lf 12986944728738600517712) (lf 846774596413046804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391797)) (node (node (lf 81000834017453136196747268) (lf 1008893184392560670) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 21475369016) (lf 122606956314666) (lf 21475369016) (lf 21475369016)) (node (lf 13282160193960348811304) (lf 7674611236765148987428) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457393)) (node (node (lf 3959676955) (lf 98960341893164) (lf 3959676955) (lf 3959676955)) (node (lf 100344827939109294114947140) (lf 130856850522222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980549861) (lf 1098981675117740082) (lf 16980549861) (lf 16980549861)) (lf 98966985670700)) (node (node (lf 10920940888539839889416) (lf 9371900851529957670964) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 729159) (lf 720657313635139596) (lf 729159) (lf 729159)) (lf 17249050849) (lf 86864371630108))) (node (node (node (lf 4630814725) (lf 1144037459110920220) (lf 4630814725) (lf 4630814725)) (node (lf 11585104751532957909018) (lf 9371954909019137376334) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106994141370981130044981282) (lf 1044925284241702948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 1302671) (lf 954849989938020382) (lf 1302671) (lf 1302671)) (node (lf 117111747289221) (lf 116011094540324) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772246187) (lf 1062939679261130788) (lf 15772246187) (lf 15772246187)) (lf 3506557)) (node (node (lf 10551960982613777367054) (lf 1144016568389681196) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8707854109071898132620) (lf 846753704886501384) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056315) (lf 1099008059235991608) (lf 2056315) (lf 2056315)) (lf 107214464221236)) (node (node (lf 1564843) (lf 9371846811632964010042) (lf 1564843) (lf 1564843)) (node (lf 1007709) (lf 7674584201973245181964) (lf 1007709) (lf 1007709)) (lf 3326217) (lf 113254932480028))) (node (node (node (lf 13355786375) (lf 837756396002181150) (lf 13355786375) (lf 13355786375)) (node (lf 9224227824150620029098) (lf 122604673761288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 12617777208) (lf 7315726437) (lf 7315726437)) (lf 3244369)) (node (node (lf 1712269) (lf 123151745122344) (lf 1712269) (lf 1712269)) (node (lf 57729259970569) (lf 116009885696042) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1153051257985663012) (lf 1957999) (lf 1957999)) (lf 116561319460892)) (node (node (lf 1466531) (lf 1135019264605519916) (lf 1466531) (lf 1466531)) (node (lf 62128917192783) (lf 7231862342004387381256) (lf 62128917192783) (lf 62128917192783)) (node (lf 1711436586065690716) (lf 1071986466303623276) (lf 1711436586065690716) (lf 1711436586065690716)) (lf 123156241842240)) (node (node (lf 11289920812058490978322) (lf 1135009369001164858) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2056403) (lf 103363488710668) (lf 2056403) (lf 2056403)) (lf 3440925) (lf 139646432804892))) (node (node (node (lf 2885787659) (lf 810734801861902366) (lf 2885787659) (lf 2885787659)) (node (lf 69823216705567) (lf 1062965519932293132) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443547813) (lf 1062957274937262148) (lf 16443547813) (lf 16443547813)) (lf 3195235)) (node (node (lf 12147925125) (lf 138546787123240) (lf 12147925125) (lf 12147925125)) (node (lf 1663051) (lf 14966816824) (lf 1663051) (lf 1663051)) (node (lf 1657386792527921232) (lf 936852087995236394) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 927848736225869854)) (node (node (lf 10847144904496058220550) (lf 9371783757939645825076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1745107) (lf 855787292420718600) (lf 1745107) (lf 1745107)) (lf 9445872510601273245884) (lf 1008922875703066708)) (node (node (lf 64324987412517) (lf 954876376337989696) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369885) (lf 846766899428884494) (lf 8389369885) (lf 8389369885)) (lf 3227943) (lf 1135009369000722460))))) (node (node (node (node (node (lf 90117) (lf 116553870213148) (lf 90117) (lf 90117)) (node (lf 64324987297813) (lf 1008922871206674496) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353237) (lf 140750105985038) (lf 16980353237) (lf 16980353237)) (lf 3162411)) (node (node (lf 13624254603) (lf 7527109338470707314718) (lf 13624254603) (lf 13624254603)) (node (lf 17114325179) (lf 1004396184921784334) (lf 17114325179) (lf 17114325179)) (node (lf 16040927463) (lf 1071986464424575084) (lf 16040927463) (lf 16040927463)) (lf 3342697)) (node (node (lf 2080563219) (lf 1008922871206674472) (lf 2080563219) (lf 2080563219)) (node (lf 15772278987) (lf 129756532932664) (lf 15772278987) (lf 15772278987)) (node (lf 2007157) (lf 140750106214442) (lf 2007157) (lf 2007157)) (lf 1135014319085289502)) (node (node (lf 31338833174565) (lf 1008905279020466228) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135043605) (lf 1071960074534895624) (lf 64327135043605) (lf 64327135043605)) (lf 14093884496544365527102) (lf 123156241973344))) (node (node (node (lf 7158066364012550996100) (lf 1135019264605519900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098977826827436180) (lf 9298086866831360507980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 141302345375905) (lf 855787293226024980) (lf 141302345375905) (lf 141302345375905)) (lf 3359035)) (node (node (lf 1171471) (lf 7822320294045380313118) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 14966816928) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 801730897383931940) (lf 7449976939) (lf 7449976939)) (lf 3277173)) (node (node (lf 12550627467) (lf 98963563118636) (lf 12550627467) (lf 12550627467)) (node (lf 112713566560397) (lf 17181696188) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443416757) (lf 9003083062545895768114) (lf 16443416757) (lf 16443416757)) (lf 13086752812)) (node (node (lf 10994736881380117200906) (lf 1144013269855240244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 974919) (lf 801728703997820940) (lf 974919) (lf 974919)) (lf 3227907) (lf 918821190502694940))) (node (node (node (lf 11074117765) (lf 810734797835272222) (lf 11074117765) (lf 11074117765)) (node (lf 105016045559963) (lf 1135023662652325972) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876131) (lf 91270202982438) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 10805698701) (lf 9371954882630858309662) (lf 10805698701) (lf 10805698701)) (node (lf 8412670172895966150788) (lf 1044957720103157796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722466349) (lf 936852087592583204) (lf 62129722466349) (lf 62129722466349)) (lf 3441023)) (node (node (lf 1319071) (lf 123151745286188) (lf 1319071) (lf 1319071)) (node (lf 100949364644900102929465414) (lf 846758102933078024) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980599027) (lf 936856487249707076) (lf 16980599027) (lf 16980599027)) (lf 954870335869190202)) (node (node (lf 1958055) (lf 7822347331036307374138) (lf 1958055) (lf 1958055)) (node (lf 1007643) (lf 846767998806310924) (lf 1007643) (lf 1007643)) (lf 3326221) (lf 139646432772124))) (node (node (node (lf 1188989884648439812) (lf 1008893184392396830) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 139100906021045) (lf 1044957718224109576) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852564549) (lf 104466222415934) (lf 7852564549) (lf 7852564549)) (lf 3359067)) (node (node (lf 3422724115) (lf 1144013269854748712) (lf 3422724115) (lf 3422724115)) (node (lf 128106595147973) (lf 1062965521945559082) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911055) (lf 882808892198256678) (lf 16040911055) (lf 16040911055)) (lf 138549404860444)) (node (node (lf 88255274414891845003001860) (lf 116555749425196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12396716465226540220488) (lf 846767998537875464) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 141304224719085) (lf 138551552344128)) (node (node (lf 102816485367955) (lf 954873077803057216) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956932425629850) (lf 936852085981970444) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159) (lf 927840484519739420)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432968732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915996995733) (lf 123152819290176) (lf 103915996995733) (lf 103915996995733)) (node (lf 1040479) (lf 6567779561946705330196) (lf 1040479) (lf 1040479)) (lf 3309867)) (node (node (lf 7453250302387237781643) (lf 837756399626174494) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17114325151) (lf 140752454795278) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 747687701855387684) (lf 15503777959) (lf 15503777959)) (lf 3309933)) (node (node (lf 1310868) (lf 123152819290152) (lf 1310868) (lf 1310868)) (node (lf 1679437) (lf 17181696056) (lf 1679437) (lf 1679437)) (node (lf 112434676543674628493180980) (lf 1153051258388316202) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 102265520603176)) (node (node (lf 57728185999399) (lf 7822338320538517733428) (lf 57728185999399) (lf 57728185999399)) (node (lf 134705007206549) (lf 7674728314962298044424) (lf 134705007206549) (lf 134705007206549)) (lf 1153061709118554334) (lf 1144037459110920259))) (node (node (node (lf 2483101701) (lf 1135020364117164060) (lf 2483101701) (lf 2483101701)) (node (lf 1458342) (lf 9371900864724097204300) (lf 1458342) (lf 1458342)) (node (lf 9445746397716005126304) (lf 765702107344224292) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375425)) (node (node (lf 1216014782356905990) (lf 7822338308443889827870) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97926681115943859833552900) (lf 134155385176180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 8781451909986754379812) (lf 16846266603) (lf 16846266603)) (lf 3187075)) (node (node (lf 1279072873654468620) (lf 900822184887795756) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 130306155323533) (lf 1062965524495695952) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298262528114529304756) (lf 129754989428792) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 123156241842220)) (node (node (lf 24741897609229) (lf 954865381221597242) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728711) (lf 1062937482385784844) (lf 1728711) (lf 1728711)) (lf 3318163) (lf 1134993975837704220))) (node (node (node (lf 13221798021) (lf 927828389891735582) (lf 13221798021) (lf 13221798021)) (node (lf 103916399583387) (lf 1144037459111051360) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 93469226237994) (lf 1892515) (lf 1892515)) (lf 3391821)) (node (node (lf 1319055) (lf 98959536521256) (lf 1319055) (lf 1319055)) (node (lf 15503794375) (lf 1098994318561935396) (lf 15503794375) (lf 15503794375)) (node (lf 110016824868412175078228012) (lf 1098981674178215972) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 10939072540)) (node (node (lf 303139) (lf 918844280247222316) (lf 303139) (lf 303139)) (node (lf 8781650092566125265038) (lf 103364831543304) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114816747) (lf 1044949475376562256) (lf 17114816747) (lf 17114816747)) (lf 1144021520219095098)) (node (node (lf 11476983951) (lf 8265096210403906191418) (lf 11476983951) (lf 11476983951)) (node (lf 1810635) (lf 7674611223571009454092) (lf 1810635) (lf 1810635)) (lf 3293455) (lf 109955994976284))) (node (node (node (lf 1188989886728839172) (lf 6862999530218191224862) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 16912982202) (lf 1004392886252634124) (lf 16912982202) (lf 16912982202)) (node (lf 16443580645) (lf 129754989854828) (lf 16443580645) (lf 16443580645)) (lf 3375457)) (node (node (lf 945853788618653843) (lf 1144016568389681192) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 128107132035269) (lf 1098994318964588586) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856946257) (lf 8707664936990316838954) (lf 62129856946257) (lf 62129856946257)) (lf 89620801224734)) (node (node (lf 125356406513826) (lf 1135030259721961516) (lf 125356406513826) (lf 125356406513826)) (node (lf 14027448521) (lf 7674611221371986198536) (lf 14027448521) (lf 14027448521)) (lf 141304224522429) (lf 112163273179212)) (node (node (lf 16308920467) (lf 1144024264971190336) (lf 16308920467) (lf 16308920467)) (node (lf 8389402717) (lf 1098981672567603212) (lf 8389402717) (lf 8389402717)) (lf 3195173) (lf 1135006070465789980)))) (node (node (node (node (lf 1335429) (lf 1008916274136809500) (lf 1335429) (lf 1335429)) (node (lf 134702322573461) (lf 139646433361984) (lf 134702322573461) (lf 134702322573461)) (node (lf 2089183) (lf 9002749779680795328532) (lf 2089183) (lf 2089183)) (lf 3227955)) (node (node (lf 9887652997285959254020) (lf 918821190502973470) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 175926223028280) (lf 122606553661476) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282160193960349040680) (lf 6567806592340562624548) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342703)) (node (node (lf 1269787) (lf 139646433361960) (lf 1269787) (lf 1269787)) (node (lf 44535388872717) (lf 122609506680912) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662517) (lf 140749434191922) (lf 16443662517) (lf 16443662517)) (lf 13087146024)) (node (node (lf 57727112224777) (lf 8265096207105371308084) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653364884) (lf 9002947931467330224136) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249067261) (lf 139651063988336))) (node (node (node (lf 4630618117) (lf 1144030862041055260) (lf 4630618117) (lf 4630618117)) (node (lf 171527639564328) (lf 1144026463994773580) (lf 171527639564328) (lf 171527639564328)) (node (lf 876647) (lf 855774099891798052) (lf 876647) (lf 876647)) (lf 3506497)) (node (node (lf 10671480967) (lf 7822347315643144585246) (lf 10671480967) (lf 10671480967)) (node (lf 125908377215173) (lf 950357388916310052) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 855774093315080228) (lf 16040943819) (lf 16040943819)) (lf 3416479)) (node (node (lf 10551960965571011592206) (lf 1008908577555300396) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8707854109071898132676) (lf 140753327874156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2097396) (lf 140750239547448) (lf 2097396) (lf 2097396)) (lf 139651063988268)) (node (node (lf 1351139264859291684) (lf 1144016568389730362) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 5973385289) (lf 738667308461096972) (lf 5973385289) (lf 5973385289)) (lf 3211529) (lf 4295295004))) (node (node (node (lf 2617368583) (lf 1134993975837786142) (lf 2617368583) (lf 2617368583)) (node (lf 138001528610987) (lf 1004380791356112904) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990819) (lf 1098971778305130538) (lf 1990819) (lf 1990819)) (lf 3457359)) (node (node (lf 14026907785) (lf 112155286667304) (lf 14026907785) (lf 14026907785)) (node (lf 1646665) (lf 116011094556710) (lf 1646665) (lf 1646665)) (node (lf 130307833233612) (lf 9002947946860493013028) (lf 130307833233612) (lf 130307833233612)) (lf 109964249595932)) (node (node (lf 1351843) (lf 927853678659469356) (lf 1351843) (lf 1351843)) (node (lf 62127843434573) (lf 6567779555349635563528) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072701) (lf 1062977068025610344) (lf 2072701) (lf 2072701)) (lf 113260637044800)) (node (node (lf 1071961176328683662) (lf 1008908578629353530) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 2056415) (lf 801717703244398604) (lf 2056415) (lf 2056415)) (lf 3326229) (lf 123151745122332))) (node (node (node (lf 13490004101) (lf 7600869293167915466782) (lf 13490004101) (lf 13490004101)) (node (lf 35738356244511) (lf 122608164110348) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906676933) (lf 936853186835775550) (lf 15906676933) (lf 15906676933)) (lf 3490145)) (node (node (lf 83418980840616371454885892) (lf 116553870213160) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 936859236700815496) (lf 122607492333618) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657386792662171752) (lf 1098971775351849002) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 107212987432990)) (node (node (lf 1368103) (lf 1144052852273938476) (lf 1368103) (lf 1368103)) (node (lf 15101206733) (lf 103363220275208) (lf 15101206733) (lf 15101206733)) (lf 9445872513900345000124) (lf 1008919579315667022)) (node (node (lf 31339638579221) (lf 112157702848576) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820701) (lf 9003074034455920082956) (lf 6241820701) (lf 6241820701)) (lf 3326245) (lf 954865381221548060)))) (node (node (node (node (lf 1204363) (lf 927853678659469340) (lf 1204363) (lf 1204363)) (node (lf 134702322458773) (lf 954873079682203720) (lf 134702322458773) (lf 134702322458773)) (node (lf 12986944728738600517712) (lf 9002812830075578630164) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424565)) (node (node (lf 9887797121271134789636) (lf 86868935311390) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 565315) (lf 10738098232) (lf 565315) (lf 565315)) (node (lf 13282160193960214593576) (lf 8707628904894762926116) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3482023)) (node (node (lf 10671579283) (lf 900818886352863276) (lf 10671579283) (lf 10671579283)) (node (lf 100344827939109294114947084) (lf 134154580099188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980549845) (lf 140750106279986) (lf 16980549845) (lf 16980549845)) (lf 107214463729708)) (node (node (lf 1400875) (lf 1008905280094470196) (lf 1400875) (lf 1400875)) (node (lf 974937) (lf 846758103201513484) (lf 974937) (lf 974937)) (lf 141304291885280) (lf 810734797835190300))) (node (node (node (lf 10000343173) (lf 138546787516444) (lf 10000343173) (lf 10000343173)) (node (lf 11585104751532957843482) (lf 1144027563506401358) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892581) (lf 1062939682751217700) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 13892837519) (lf 9298113863140357341214) (lf 13892837519) (lf 13892837519)) (node (lf 8412670172896167502018) (lf 122608164306980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224444023324234301610) (lf 1098968476816965668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325)) (node (node (lf 999887088878043278) (lf 109955995140140) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8707854107422429315212) (lf 7231754255613330292744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523849851) (lf 140753863868472) (lf 8523849851) (lf 8523849851)) (lf 1144021519816441908)) (node (node (lf 1400975) (lf 7822338323837052616762) (lf 1400975) (lf 1400975)) (node (lf 761883) (lf 8707601870102859120652) (lf 761883) (lf 761883)) (lf 3178765) (lf 116553870016540))) (node (node (node (lf 13356032135) (lf 86865713922078) (lf 13356032135) (lf 13356032135)) (node (lf 9224227824150620029082) (lf 116011094310920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 104464342564920) (lf 7047258181) (lf 7047258181)) (lf 3391829)) (node (node (lf 1319049) (lf 7516553256) (lf 1319049) (lf 1319049)) (node (lf 57729796874249) (lf 116011094589482) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574799) (lf 1153055656032239652) (lf 69826572574799) (lf 69826572574799)) (lf 123156241842204)) (node (node (lf 29140078370853) (lf 1144026463994478636) (lf 29140078370853) (lf 29140078370853)) (node (lf 53331750395977) (lf 7674584199774221926408) (lf 53331750395977) (lf 53331750395977)) (node (lf 1711436585663037532) (lf 140753327587436) (lf 1711436585663037532) (lf 1711436585663037532)) (lf 123158389325888)) (node (node (lf 92487031319405306755432466) (lf 1144016568390123578) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728667) (lf 1062926485121597452) (lf 1728667) (lf 1728667)) (lf 3473693) (lf 837768490630152220))) (node (node (node (lf 2885804043) (lf 9297969747952281223198) (lf 2885804043) (lf 2885804043)) (node (lf 1564859) (lf 1062972117002059788) (lf 1564859) (lf 1564859)) (node (lf 15369543845) (lf 140750643003460) (lf 15369543845) (lf 15369543845)) (lf 3342691)) (node (node (lf 14295408773) (lf 139646432968744) (lf 14295408773) (lf 14295408773)) (node (lf 5302231115) (lf 116011227922488) (lf 5302231115) (lf 5302231115)) (node (lf 7852679219) (lf 1044938479052324906) (lf 7852679219) (lf 7852679219)) (lf 954870333990141982)) (node (node (lf 10847144904496058220550) (lf 900818886352961588) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728707) (lf 882808890184990728) (lf 1728707) (lf 1728707)) (lf 2089087) (lf 1008922877850550356)) (node (node (lf 64324987412501) (lf 1008919572671742016) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101305045) (lf 8707601871202370748430) (lf 15101305045) (lf 15101305045)) (lf 3309863) (lf 1144016568389681180))))) (node (node (node (node (node (lf 155653) (lf 123151745286172) (lf 155653) (lf 155653)) (node (lf 11363446580124630417428) (lf 116555749425216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16980353229) (lf 738678309751390228) (lf 16980353229) (lf 16980353229)) (lf 3195179)) (node (node (lf 10403045515) (lf 7600896314765679738910) (lf 10403045515) (lf 10403045515)) (node (lf 140200551866527) (lf 122605076414478) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257863) (lf 1099008062188847212) (lf 15638257863) (lf 15638257863)) (lf 3178861)) (node (node (lf 2080563207) (lf 116555749425192) (lf 2080563207) (lf 2080563207)) (node (lf 13893197963) (lf 129757338239032) (lf 13893197963) (lf 13893197963)) (node (lf 68727329169461) (lf 8707800044979138199594) (lf 68727329169461) (lf 68727329169461)) (lf 1144021518340046878)) (node (node (lf 22542605918217) (lf 98963563216948) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400632900) (lf 1098981672299167752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884494345342271550) (lf 123158389456992))) (node (node (node (lf 1089541) (lf 1144026463994478620) (lf 1089541) (lf 1089541)) (node (lf 1098981675319459988) (lf 8265096220299510841420) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1153045214564942032) (lf 1098981673104474132) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391803)) (node (node (lf 1215988393071165446) (lf 9298059819944828796958) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 46734412161093) (lf 122608298491966) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742763) (lf 846774597486788644) (lf 7315742763) (lf 7315742763)) (lf 3309941)) (node (node (lf 837756402512576650) (lf 1135006070465789996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 130305886871693) (lf 950373883738456132) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664461525) (lf 1153055656971763762) (lf 139104664461525) (lf 139104664461525)) (lf 109962102112300)) (node (node (lf 12550758539) (lf 9372080995515052818484) (lf 12550758539) (lf 12550758539)) (node (lf 581655) (lf 103364831576076) (lf 581655) (lf 581655)) (lf 3252619) (lf 954849988058529820))) (node (node (node (lf 13221601413) (lf 837756396002148382) (lf 13221601413) (lf 13221601413)) (node (lf 103916399648939) (lf 1144030862041284692) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 103365234393126) (lf 1925351) (lf 1925351)) (lf 3375433)) (node (node (lf 1171597) (lf 1134993975838375966) (lf 1171597) (lf 1171597)) (node (lf 1630279) (lf 1062965521542905892) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1044938478649671716) (lf 68726792233005) (lf 68726792233005)) (lf 3473791)) (node (node (lf 15100813471) (lf 7516717100) (lf 15100813471) (lf 15100813471)) (node (lf 8781650092566125297862) (lf 7674512142180183867400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980599019) (lf 1044942878306795588) (lf 16980599019) (lf 16980599019)) (lf 1008913531397734458)) (node (node (lf 1564815) (lf 8265069188806141919290) (lf 1564815) (lf 1564815)) (node (lf 104576584825608356753915930) (lf 6567806579146423091212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162383) (lf 98959536521244))) (node (node (node (lf 9740205152082650513412) (lf 86868935147550) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12685099188) (lf 140752454746120) (lf 12685099188) (lf 12685099188)) (node (lf 7852564517) (lf 107764757299268) (lf 7852564517) (lf 7852564517)) (lf 3391835)) (node (node (lf 10403094675) (lf 102258876825640) (lf 10403094675) (lf 10403094675)) (node (lf 128107132035271) (lf 1062972119015325738) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114718415) (lf 1062952877293404198) (lf 17114718415) (lf 17114718415)) (lf 138551552344092)) (node (node (lf 88255274414894044026257412) (lf 1135023662652096556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912858317001) (lf 7674593206973476683784) (lf 114912858317001) (lf 114912858317001)) (lf 141304224719037) (lf 139651063988288)) (node (node (lf 133603213615283) (lf 1008916274136809536) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810525) (lf 1044938477039058956) (lf 1810525) (lf 1810525)) (lf 3490079) (lf 954862082686615580)))) (node (node (node (node (lf 1106053) (lf 918844280247222300) (lf 1106053) (lf 1106053)) (node (lf 134702859460787) (lf 1135030259721961536) (lf 134702859460787) (lf 134702859460787)) (node (lf 778271) (lf 738671706507608084) (lf 778271) (lf 778271)) (lf 3391789)) (node (node (lf 1155085) (lf 9297996769550045495326) (lf 1155085) (lf 1155085)) (node (lf 17114325151) (lf 950352989795991572) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 846768000416923684) (lf 1908841) (lf 1908841)) (lf 3342701)) (node (node (lf 1212552) (lf 1135030259721961512) (lf 1212552) (lf 1212552)) (node (lf 44535388921869) (lf 122608298721342) (lf 44535388921869) (lf 44535388921869)) (node (lf 13724936101521842143284) (lf 103366038847538) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 10939269160)) (node (node (lf 57727112241161) (lf 9371864822732938641460) (lf 57727112241161) (lf 57727112241161)) (node (lf 134704470204565) (lf 8560226073697495678984) (lf 134704470204565) (lf 134704470204565)) (lf 1153061709118423230) (lf 1144037463741677664))) (node (node (node (lf 4630585349) (lf 1144027563506122780) (lf 4630585349) (lf 4630585349)) (node (lf 1556646) (lf 1008918474234003532) (lf 1556646) (lf 1556646)) (node (lf 1153045214564843680) (lf 801730904363253796) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408193)) (node (node (lf 10671480971) (lf 8265060166213724373022) (lf 10671480971) (lf 10671480971)) (node (lf 117111747322053) (lf 17181696160) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726091) (lf 9002812838871671652388) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 10478164980977407000588) (lf 918836583665713196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130306960629957) (lf 1071979320820219984) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248985321) (lf 134153036005432) (lf 17248985321) (lf 17248985321)) (lf 13087146028)) (node (node (lf 59926403964965) (lf 1008908577555349562) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827015) (lf 1071944681640542220) (lf 1827015) (lf 1827015)) (lf 3350935) (lf 1144001175226662940))) (node (node (node (lf 7231862348606289805445) (lf 954849988058611742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015911276715) (lf 9372081019704308629600) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925315) (lf 103365502828586) (lf 1925315) (lf 1925315)) (lf 3457357)) (node (node (lf 1712271) (lf 102258474057768) (lf 1712271) (lf 1712271)) (node (lf 13490512007) (lf 1099000915631702052) (lf 13490512007) (lf 13490512007)) (node (lf 139104127639757) (lf 140750106165284) (lf 139104127639757) (lf 139104127639757)) (lf 10939105308)) (node (node (lf 319523) (lf 109958679560236) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 936836692550746120) (lf 1712209) (lf 1712209)) (node (lf 17114816699) (lf 1062963873886077008) (lf 17114816699) (lf 17114816699)) (lf 109962102112320)) (node (node (lf 16040419471) (lf 954865383100809274) (lf 16040419471) (lf 16040419471)) (node (lf 2056413) (lf 8781415867995595816972) (lf 2056413) (lf 2056413)) (lf 3326223) (lf 112155286667292))) (node (node (node (lf 1122439) (lf 810734798640676894) (lf 1122439) (lf 1122439)) (node (lf 138551150198964) (lf 950352989259120652) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638241477) (lf 130854501482606) (lf 15638241477) (lf 15638241477)) (lf 3408225)) (node (node (lf 1220629) (lf 109955995140136) (lf 1220629) (lf 1220629)) (node (lf 128106595131529) (lf 1099000916034355242) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856913489) (lf 9002812842170206535722) (lf 62129856913489) (lf 62129856913489)) (lf 107212987269150)) (node (node (lf 125355399856260) (lf 1144037459110920236) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101206735) (lf 846774595607740424) (lf 15101206735) (lf 15101206735)) (lf 139104664527037) (lf 1135019269370642508)) (node (node (lf 8929061900174174208146) (lf 927853678659469376) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510321693) (lf 140750105968652) (lf 6510321693) (lf 6510321693)) (lf 3227941) (lf 1144013269854748700)))) (node (node (node (node (lf 1597573) (lf 109958679560220) (lf 1597573) (lf 1597573)) (node (lf 103915996881045) (lf 1144052852273938496) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826975) (lf 846770198366470164) (lf 1826975) (lf 1826975)) (lf 3277107)) (node (node (lf 9887797112474035109892) (lf 927828389891932190) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 21475369022) (lf 122606687879206) (lf 21475369022) (lf 21475369022)) (node (lf 108807456308923179341512744) (lf 765702100364902436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375473)) (node (node (lf 2080612379) (lf 1144052852273938472) (lf 2080612379) (lf 2080612379)) (node (lf 59928820162573) (lf 129756533588076) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664576213) (lf 855787295239290930) (lf 139104664576213) (lf 139104664576213)) (lf 138551552344104)) (node (node (lf 57728185999369) (lf 954862084565925940) (lf 57728185999369) (lf 57728185999369)) (node (lf 1098995421161226388) (lf 1153035862943596552) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304359002337) (lf 1144052856904466556))) (node (node (node (lf 2483200005) (lf 123152819290140) (lf 2483200005) (lf 2483200005)) (node (lf 1531963) (lf 9372081008709192351820) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 882795697656070180) (lf 942183) (lf 942183)) (lf 3522881)) (node (node (lf 1171591) (lf 8265069173412979130398) (lf 1171591) (lf 1171591)) (node (lf 117111478853765) (lf 1004400584444756004) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 936838887815708708) (lf 16040943787) (lf 16040943787)) (lf 3441021)) (node (node (lf 10551960982613777399830) (lf 102262098051116) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8117504253868195217548) (lf 140753864745076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1999080) (lf 1098992666072973368) (lf 1999080) (lf 1999080)) (lf 927848737702264884)) (node (node (lf 1351139264859242508) (lf 7822320309438543102010) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 6510288969) (lf 846766899294666764) (lf 6510288969) (lf 6510288969)) (lf 3227913) (lf 109955994943516))) (node (node (node (lf 9597689991) (lf 1144001175226744862) (lf 9597689991) (lf 9597689991)) (node (lf 102816351084699) (lf 1004392885984198664) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 97867272749106) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490127)) (node (node (lf 1319053) (lf 113254932512808) (lf 1319053) (lf 1319053)) (node (lf 57729796874309) (lf 122608164323366) (lf 57729796874309) (lf 57729796874309)) (node (lf 138554371817676) (lf 8781713118765142343716) (lf 138554371817676) (lf 138554371817676)) (lf 113262784528412)) (node (node (lf 1368227) (lf 954875276826345516) (lf 1368227) (lf 1368227)) (node (lf 53331750412361) (lf 738665109437841416) (lf 53331750412361) (lf 53331750412361)) (node (lf 1711436586065756268) (lf 1071984267280367720) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 113262784528448)) (node (node (lf 1466419) (lf 9298167921729048674362) (lf 1466419) (lf 1466419)) (node (lf 1826971) (lf 8707664920497642422284) (lf 1826971) (lf 1826971)) (lf 3375389) (lf 7516553244))) (node (node (node (lf 1646729) (lf 7822230222052832739358) (lf 1646729) (lf 1646729)) (node (lf 69823350956091) (lf 950367282910494732) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676901) (lf 1098982773421408318) (lf 15906676901) (lf 15906676901)) (lf 3514795)) (node (node (lf 12147925139) (lf 123151745286184) (lf 12147925139) (lf 12147925139)) (node (lf 1044945627757707400) (lf 1098994319501459506) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657386792662171728) (lf 855787294702420010) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 900827138461597726)) (node (node (lf 1324080283297005574) (lf 837768491032854580) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15101206729) (lf 936823494652919816) (lf 15101206729) (lf 15101206729)) (lf 9445872513899808129212) (lf 1135020368882270286)) (node (node (lf 64325255864371) (lf 1135019264605519936) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369933) (lf 1153051256375050252) (lf 8389369933) (lf 8389369933)) (lf 3162407) (lf 1008908577555300380)))) (node (node (node (node (lf 1597579) (lf 954875276826345500) (lf 1597579) (lf 1597579)) (node (lf 846776247694688404) (lf 9371954905720602493000) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1585320401457348696) (lf 103364025581588) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506485)) (node (node (lf 13758472331) (lf 1134993975837982750) (lf 13758472331) (lf 13758472331)) (node (lf 1614019) (lf 14161281080) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 8781415881189735350308) (lf 15638257865) (lf 15638257865)) (lf 3506545)) (node (node (lf 10671579275) (lf 918833285130780716) (lf 10671579275) (lf 10671579275)) (node (lf 100344827939107644646129676) (lf 134155385405556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980549813) (lf 9002893911361545863218) (lf 16980549813) (lf 16980549813)) (lf 102265520603180)) (node (node (lf 10994736881380184383522) (lf 9298167918430513791028) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 729111) (lf 738678309214519308) (lf 729111) (lf 729111)) (lf 3162371) (lf 837756396002066460))) (node (node (node (lf 11074084997) (lf 139646433361948) (lf 11074084997) (lf 11074084997)) (node (lf 11585104749883086422042) (lf 1008922872280514644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1925349) (lf 1071946882005975076) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 1695887) (lf 9371900839435329765406) (lf 1695887) (lf 1695887)) (node (lf 7822338331541218279556) (lf 1004407181514620964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 140748494667812) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 999903581619609754) (lf 112155286831148) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8707854109071898083468) (lf 7674476113383164837896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389615675) (lf 1062953978281427006) (lf 8389615675) (lf 8389615675)) (lf 107214866481210)) (node (node (lf 1958059) (lf 8265060181606887161914) (lf 1958059) (lf 1958059)) (node (lf 1007699) (lf 8781388846397831544844) (lf 1007699) (lf 1007699)) (lf 3195149) (lf 123151745089564))) (node (node (node (lf 891803995215036551) (lf 900806791724892190) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 9224227824150619963546) (lf 122608164077576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 127554087092280) (lf 7047258149) (lf 7047258149)) (lf 3424597)) (node (node (lf 14027071625) (lf 138546786959400) (lf 14027071625) (lf 14027071625)) (node (lf 99135754527527676485877828) (lf 122608164356138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503521126143666995278) (lf 846770199574429734) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 123158389325852)) (node (node (lf 88253503491431971867082756) (lf 954876376337989676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843418185) (lf 8560027915313891016712) (lf 62127843418185) (lf 62127843418185)) (node (lf 141304224768245) (lf 140753461805166) (lf 141304224768245) (lf 141304224768245)) (lf 10939662400)) (node (node (lf 12550840499) (lf 9372080998813587701818) (lf 12550840499) (lf 12550840499)) (node (lf 2056395) (lf 1098955282677432332) (lf 2056395) (lf 2056395)) (lf 3490077) (lf 98960341893148))) (node (node (node (lf 5033517067) (lf 9371756724247253647390) (lf 5033517067) (lf 5033517067)) (node (lf 12819325087) (lf 122606285078542) (lf 12819325087) (lf 12819325087)) (node (lf 7449944167) (lf 1044949473497514064) (lf 7449944167) (lf 7449944167)) (lf 3178857)) (node (node (lf 14295670933) (lf 1144024264971190312) (lf 14295670933) (lf 14295670933)) (node (lf 13893214411) (lf 122608297689144) (lf 13893214411) (lf 13893214411)) (node (lf 7986896947) (lf 1062952877561839658) (lf 7986896947) (lf 7986896947)) (lf 1008913529518686238)) (node (node (lf 1324114368157466630) (lf 918833285130879028) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1990867) (lf 936852085713534984) (lf 1990867) (lf 1990867)) (lf 69826975227967) (lf 116561319690324)) (node (node (lf 31339638464533) (lf 113257214492736) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305037) (lf 846770197963816974) (lf 15101305037) (lf 15101305037)) (lf 3326247) (lf 109955995140124))))) (node (node (node (node (node (lf 548869) (lf 7516717084) (lf 548869) (lf 548869)) (node (lf 11363716797751741530132) (lf 1135023662652096576) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 794719) (lf 765699907515662356) (lf 794719) (lf 794719)) (lf 3244331)) (node (node (lf 11476885643) (lf 7822257243650597011486) (lf 11476885643) (lf 11476885643)) (node (lf 1564831) (lf 122608164126734) (lf 1564831) (lf 1564831)) (node (lf 15638257831) (lf 140753327358060) (lf 15638257831) (lf 15638257831)) (lf 3195245)) (node (node (lf 10805747849) (lf 1135023662652096552) (lf 10805747849) (lf 10805747849)) (node (lf 15772246155) (lf 134155384815672) (lf 15772246155) (lf 15772246155)) (node (lf 13724936101522781798452) (lf 8781713122063677227050) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 10939105320)) (node (node (lf 57727112241189) (lf 1144013269854847028) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762089264516544363790356) (lf 140750105935880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304358985919) (lf 1135030264486920288))) (node (node (node (lf 872488965) (lf 1008919572671741980) (lf 872488965) (lf 872488965)) (node (lf 12752142502) (lf 954875278705459276) (lf 12752142502) (lf 12752142502)) (node (lf 1013431976714698912) (lf 140750106034196) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506491)) (node (node (lf 1216014781350232070) (lf 9371846796239801221150) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 97926681079912863791333380) (lf 129757338665068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 7674647265562168016932) (lf 7449960491) (lf 7449960491)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 1144013269854748716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306155323589) (lf 1062965523690389572) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664461493) (lf 104466221613112) (lf 139104664461493) (lf 139104664461493)) (lf 109964249595948)) (node (node (lf 15772115115) (lf 900822184887844922) (lf 15772115115) (lf 15772115115)) (node (lf 974871) (lf 882793497290637324) (lf 974871) (lf 974871)) (lf 3285391) (lf 1008893184392282140))) (node (node (node (lf 11074183301) (lf 86865713889310) (lf 11074183301) (lf 11074183301)) (node (lf 103916399648923) (lf 9372081013107238862932) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 1044926383753330726) (lf 1990887) (lf 1990887)) (lf 3408201)) (node (node (lf 10805698697) (lf 1144001175227334686) (lf 10805698697) (lf 10805698697)) (node (lf 5302198343) (lf 1062972118612672548) (lf 5302198343) (lf 5302198343)) (node (lf 110016824881924623630630988) (lf 1062952877159186468) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3506559)) (node (node (lf 15100813471) (lf 138546787123244) (lf 15100813471) (lf 15100813471)) (node (lf 8191291231262545068174) (lf 738678308946083848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980598971) (lf 1062957276816310340) (lf 16980598971) (lf 16980598971)) (lf 107214866874426)) (node (node (lf 1958079) (lf 9298086856935755857978) (lf 1958079) (lf 1958079)) (node (lf 1827037) (lf 765688906225369100) (lf 1827037) (lf 1827037)) (lf 3211535) (lf 102258474057756))) (node (node (node (lf 9740205152082650513412) (lf 1134993975837818910) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 138551150198964) (lf 1004380791624548364) (lf 138551150198964) (lf 138551150198964)) (node (lf 6778560549) (lf 114361827065936) (lf 6778560549) (lf 6778560549)) (lf 3490139)) (node (node (lf 12013707411) (lf 954865381221548072) (lf 12013707411) (lf 12013707411)) (node (lf 114912455614601) (lf 1071972721200316458) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144045712696983758) (lf 140750106181670) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 139651063988252)) (node (node (lf 125906229436549) (lf 1144030862041055276) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448525) (lf 8560036922513145774088) (lf 14027448525) (lf 14027448525)) (lf 141304224653533) (lf 954875282128011340)) (node (node (lf 12550824083) (lf 109958679560256) (lf 12550824083) (lf 12550824083)) (node (lf 6510321749) (lf 1062952875548573708) (lf 6510321749) (lf 6510321749)) (lf 3522847) (lf 1008905279020367900)))) (node (node (node (node (lf 1138821) (lf 927851479636181020) (lf 1138821) (lf 1138821)) (node (lf 99517816152213) (lf 1144037459110920256) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843423) (lf 846766899831537684) (lf 1843423) (lf 1843423)) (lf 3457325)) (node (node (lf 24740957888517) (lf 9371783745845017919518) (lf 24740957888517) (lf 24740957888517)) (node (lf 175926223028280) (lf 116011094409236) (lf 175926223028280) (lf 175926223028280)) (node (lf 62129453998121) (lf 8560036937906308562980) (lf 62129453998121) (lf 62129453998121)) (lf 3162479)) (node (node (lf 1310856) (lf 1144037459110920232) (lf 1310856) (lf 1310856)) (node (lf 59928551710733) (lf 116011631607876) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980549875) (lf 1062947375842525234) (lf 16980549875) (lf 16980549875)) (lf 13086752808)) (node (node (lf 31338833158153) (lf 8265069185507607035956) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098999269653364932) (lf 8707800026287440527368) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153061708313116862) (lf 138551552344176))) (node (node (node (lf 1409392645) (lf 116555749425180) (lf 1409392645) (lf 1409392645)) (node (lf 12752142502) (lf 9298167931624653324364) (lf 12752142502) (lf 12752142502)) (node (lf 843877) (lf 90170691354660) (lf 843877) (lf 843877)) (lf 3440961)) (node (node (lf 1171595) (lf 9298077834343338311710) (lf 1171595) (lf 1171595)) (node (lf 125907840344261) (lf 950352990869733412) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726059) (lf 1153019372147982372) (lf 15906726059) (lf 15906726059)) (lf 3375485)) (node (node (lf 1279072873654419468) (lf 927843783054671916) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 130305886822541) (lf 140752455336016) (lf 130305886822541) (lf 130305886822541)) (node (lf 17181868264) (lf 17181409336) (lf 17181868264) (lf 17181868264)) (lf 138549404860460)) (node (node (lf 59926403964941) (lf 102262098100282) (lf 59926403964941) (lf 59926403964941)) (node (lf 14899888326) (lf 1098966279404814348) (lf 14899888326) (lf 14899888326)) (lf 3514795) (lf 2953117724))) (node (node (node (lf 1006706695) (lf 1008893184392364062) (lf 1006706695) (lf 1006706695)) (node (lf 105015911276699) (lf 1144052852273938544) (lf 105015911276699) (lf 105015911276699)) (node (lf 1925283) (lf 882798996190953514) (lf 1925283) (lf 1925283)) (lf 3359055)) (node (node (lf 10805682313) (lf 4295327784) (lf 10805682313) (lf 10805682313)) (node (lf 13893165191) (lf 140752454975524) (lf 13893165191) (lf 13893165191)) (node (lf 139104127590605) (lf 8707745998485074772004) (lf 139104127590605) (lf 139104127590605)) (lf 107214866432028)) (node (node (lf 352291) (lf 1135017065582231596) (lf 352291) (lf 352291)) (node (lf 44535523156041) (lf 1044923083607834632) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315707) (lf 1071971073140834384) (lf 16846315707) (lf 16846315707)) (lf 109964249595968)) (node (node (lf 16040386703) (lf 9298113878533520130106) (lf 16040386703) (lf 16040386703)) (node (lf 1810587) (lf 9002776796880513089548) (lf 1810587) (lf 1810587)) (lf 3277077) (lf 113254932512796))) (node (node (node (lf 13490004103) (lf 7379508364282998194206) (lf 13490004103) (lf 13490004103)) (node (lf 16912982196) (lf 1004396184787566604) (lf 16912982196) (lf 16912982196)) (node (lf 15638241445) (lf 134153036365940) (lf 15638241445) (lf 15638241445)) (lf 3440993)) (node (node (lf 46732801187861) (lf 112155286831144) (lf 46732801187861) (lf 46732801187861)) (node (lf 128107132035209) (lf 140751649718314) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722695761) (lf 103365501976618) (lf 62129722695761) (lf 62129722695761)) (lf 878300893987373086)) (node (node (lf 1026919682161262724) (lf 138546787516460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 123709085556937) (lf 7674647250169005228040) (lf 123709085556937) (lf 123709085556937)) (lf 9445872513900345131228) (lf 1144026468625399884)) (node (node (lf 1482805) (lf 954875276826345536) (lf 1482805) (lf 1482805)) (node (lf 6241820749) (lf 8707800028486463782924) (lf 6241820749) (lf 6241820749)) (lf 3260709) (lf 102258876825628)))) (node (node (node (node (lf 1138823) (lf 1135017065582231580) (lf 1138823) (lf 1138823)) (node (lf 134702859460773) (lf 7600977402648716738632) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843297) (lf 801722101290909716) (lf 1843297) (lf 1843297)) (lf 3309875)) (node (node (lf 9887797121270128132100) (lf 954849988058808350) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 175926223028280) (lf 116009886548010) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282128667113555558440) (lf 846770199440212004) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408241)) (node (node (lf 3959660571) (lf 837768490630152236) (lf 3959660571) (lf 3959660571)) (node (lf 59928551661581) (lf 129757338894444) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576181) (lf 1062952878098710578) (lf 139104664576181) (lf 139104664576181)) (lf 139651063988264)) (node (node (lf 10920940896786378440740) (lf 9298113875234985246772) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 729171) (lf 846754804666581004) (lf 729171) (lf 729171)) (lf 17249067233) (lf 86864103194652))) (node (node (node (lf 4630683653) (lf 1135030259721961500) (lf 4630683653) (lf 4630683653)) (node (lf 34638576115755) (lf 954876378217087054) (lf 34638576115755) (lf 34638576115755)) (node (lf 942147) (lf 936838893184614436) (lf 942147) (lf 942147)) (lf 3547567)) (node (node (lf 13892706439) (lf 8265096195010743402526) (lf 13892706439) (lf 13892706439)) (node (lf 125908377247941) (lf 122606552809508) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846250155) (lf 1044925280483213348) (lf 16846250155) (lf 16846250155)) (lf 3473789)) (node (node (lf 10551960982613777399822) (lf 1135009369000722476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707800064226900869260) (lf 720652915320127496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2097384) (lf 140751447654456) (lf 2097384) (lf 2097384)) (lf 1008913530995081268)) (node (node (lf 1400999) (lf 9298059835337991585850) (lf 1400999) (lf 1400999)) (node (lf 761931) (lf 7231862344203410636812) (lf 761931) (lf 761931)) (lf 3293449) (lf 112155286634524))) (node (node (node (lf 11208302727) (lf 810734797835304990) (lf 11208302727) (lf 11208302727)) (node (lf 7010609527555859234970) (lf 950352988990685192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 103366039699506) (lf 1876069) (lf 1876069)) (lf 3539279)) (node (node (lf 14027071629) (lf 116553870049320) (lf 14027071629) (lf 14027071629)) (node (lf 44535120437257) (lf 950357389318963242) (lf 44535120437257) (lf 44535120437257)) (node (lf 138554371768524) (lf 9003074047650059616292) (lf 138554371768524) (lf 138554371768524)) (lf 116559171977244)) (node (node (lf 1400995) (lf 1008918473160097836) (lf 1400995) (lf 1400995)) (node (lf 62127843434569) (lf 846766899026231304) (lf 62127843434569) (lf 62127843434569)) (node (lf 1711436586065756252) (lf 140753059151976) (lf 1711436586065756252) (lf 1711436586065756252)) (lf 116561319460928)) (node (node (lf 11289668610479358230546) (lf 9371954898024021098554) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728715) (lf 9002812825677532119052) (lf 1728715) (lf 1728715)) (lf 3391773) (lf 138546786959388))) (node (node (node (lf 1006739467) (lf 8264952079822667284510) (lf 1006739467) (lf 1006739467)) (node (lf 69823350956063) (lf 950373879980359692) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443547845) (lf 936856485370658884) (lf 16443547845) (lf 16443547845)) (lf 3539297)) (node (node (lf 14295408787) (lf 7516717096) (lf 14295408787) (lf 14295408787)) (node (lf 1044949476249731208) (lf 1099000916571226162) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657386792662138960) (lf 882808892466692138) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 918841536971112478)) (node (node (lf 1324114368224616482) (lf 8264979113515059462196) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 696403) (lf 1044909887320424456) (lf 696403) (lf 696403)) (lf 9335178535360133824700) (lf 1144027568137027662)) (node (node (lf 29140480991253) (lf 1144026463994478656) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241755165) (lf 738678309348737038) (lf 6241755165) (lf 6241755165)) (lf 3211559) (lf 102262098051100)))) (node (node (node (node (lf 1335443) (lf 1008918473160097820) (lf 1335443) (lf 1335443)) (node (lf 1098981675319574692) (lf 9372081006510169096264) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1585320401457348688) (lf 1062930883168108564) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178809)) (node (node (lf 13758472325) (lf 1144001175226941470) (lf 13758472325) (lf 13758472325)) (node (lf 1630403) (lf 14966587448) (lf 1630403) (lf 1630403)) (node (lf 15638241481) (lf 9002776810074652622884) (lf 15638241481) (lf 15638241481)) (lf 3178869)) (node (node (lf 12550660251) (lf 954862082686615596) (lf 12550660251) (lf 12550660251)) (node (lf 114912724082829) (lf 17181409363) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547861) (lf 9002947954557074407474) (lf 16443547861) (lf 16443547861)) (lf 107214866432044)) (node (node (lf 10994736873683535806474) (lf 9371954894725486215220) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 679959) (lf 747685508469276684) (lf 679959) (lf 679959)) (lf 3187075) (lf 86865713807388))) (node (node (node (lf 13221568645) (lf 1144052852273938460) (lf 13221568645) (lf 13221568645)) (node (lf 105016045559987) (lf 9298167936022699835476) (lf 105016045559987) (lf 105016045559987)) (node (lf 1990885) (lf 1098968479770247204) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 13892837519) (lf 1008893185466564638) (lf 13892837519) (lf 13892837519)) (node (lf 8412634141899923931268) (lf 950373881590972452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930637) (lf 855787294299766820) (lf 68727060930637) (lf 68727060930637)) (lf 3383707)) (node (node (lf 999903581619609742) (lf 113254932676652) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1695823) (lf 846754804398145544) (lf 1695823) (lf 1695823)) (node (lf 8523833403) (lf 1098982775300456510) (lf 8523833403) (lf 8523833403)) (lf 900827140340645946)) (node (node (lf 1564839) (lf 9298077849736501100602) (lf 1564839) (lf 1564839)) (node (lf 1007691) (lf 9002749775282748817420) (lf 1007691) (lf 1007691)) (lf 3244301) (lf 7516520476))) (node (node (node (lf 1122313) (lf 918821190502809630) (lf 1122313) (lf 1122313)) (node (lf 9224218816401005428890) (lf 1004407179635572744) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7315693637) (lf 134151156957240) (lf 7315693637) (lf 7315693637)) (lf 3490133)) (node (node (lf 1712265) (lf 139646432804904) (lf 1712265) (lf 1712265)) (node (lf 99135754527527676485877768) (lf 950367284923760682) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114718443) (lf 103365233541158) (lf 17114718443) (lf 17114718443)) (lf 10939662364)) (node (node (lf 88255274414894044227608610) (lf 1135020364117164076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 62128917192781) (lf 8707601867903835865096) (lf 62128917192781) (lf 62128917192781)) (node (lf 141304224768237) (lf 140753864458356) (lf 141304224768237) (lf 141304224768237)) (lf 13087146048)) (node (node (lf 12148170899) (lf 918844280247222336) (lf 12148170899) (lf 12148170899)) (node (lf 1663131) (lf 855787292689154060) (lf 1663131) (lf 1663131)) (lf 3522845) (lf 900818886352863260))) (node (node (node (lf 10403029131) (lf 837756396404949022) (lf 10403029131) (lf 10403029131)) (node (lf 17114325179) (lf 1004392886386851854) (lf 17114325179) (lf 17114325179)) (node (lf 7047274535) (lf 1062963872007028816) (lf 7047274535) (lf 7047274535)) (lf 3211625)) (node (node (lf 117110136283269) (lf 954875276826345512) (lf 117110136283269) (lf 117110136283269)) (node (lf 15772262603) (lf 122609505796152) (lf 15772262603) (lf 15772262603)) (node (lf 16443662515) (lf 1071960076816597034) (lf 16443662515) (lf 16443662515)) (lf 107212987826206)) (node (node (lf 1368199) (lf 927840484519837748) (lf 1368199) (lf 1368199)) (node (lf 1728659) (lf 1044938476770623496) (lf 1728659) (lf 1728659)) (lf 14093884496544902529118) (lf 1144030864524427348)) (node (node (lf 64325255864357) (lf 1135020364117164096) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980386013) (lf 9002812826777043746830) (lf 16980386013) (lf 16980386013)) (lf 3424553) (lf 112155286831132))))))
set_option maxRecDepth 524288 in
private def p21641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a446f85d70b22139435988db075e136446a8651058a0d641a141a18aca318202bc0fd119603ec07b83790e0e1c240ff810f045208b402b802309162a8c6378177034213fc28f838b08aa1544091830707c5122e02b837904de099412384030a36151c1c78aab0a6a0f8c1d7817705da0c1416844399196316c6318c3303fe09bc28d8c7484cf103c26b424d8a4614ca0b0c03902c1092620082ad072108ce2cc859711b6237446f84db0a76160a0cec0650bea1aac2d8417789160eba0b3c54d0b19057e02080a0800f11a426940038006057c11440038bde09240b38b5b029606e45b58007171e118425281ad02ee1a9c303819f000600240b08da702e905de0a585ed0bf205840008174800f2df40dc8b6b02ce2d6c0a58007046a07140e38b41172201ec25384811b52068a003c1b916d6057c5b7816716b6052c0e281c716822e44253848102f217d42fb86ab0d5a17a433c8177033a2e4c23284fb02c6001c21c419d8ada09aa0bbc15f16de059c5ad81ef03f2099c2b68b9282cb12bc04081a882bf057c0b286211b9105960b38b5b1b262cf4018861f02be052c0b28235049a2e345b5819d02b905965be8dcb02ce2d6c6c98b3d02962d145ca8233171e06c40b285e90d5617d4301817696cb021c1f14621847e2df230fc15f0bdf2dd40b38b5b030609260df8b6482bf057c1248b8d1b262cf2124c15f17122dd40b38b5b14c207742f789191196060c5be8b650492091c0e081410386215c2c88277124d17be0af81dd16ea2df45ca816716b607fc5c9856504dd05de0b38b5b029605dc6d58b6a82bf2df40af8b8f172a08ce2b4826a82bf37240b38b5b029611846e682330c3e188435586910bea17bc0af81631b4a00040ba8b649b9b059c5ad8dc916ea052c0c18b6503822d046d281b716d6129403d819f0c0e1a9c2f68165168a372e10582649b4b059c5ad81ad1b4908ce6e4823316e905de0bb8b749b932dd40b38b5b03fa07fc5a28dc31725371e105810c9b8705646e14dc5894e37026e1c0e7042606826e0c07b033d36fe1fd839282ef059c5ad81b716ca060c0bb4dbd85360c5c1554dbb87c601fc19180a08c8319a43204b8d82ce2d6c0d58b8c9b4f36542f4419d8bd21aac301816716b6052c0e38da7033936e60508db7864a0cc41f14db5859a008a6d9c07901310aa614d8383055136c623584a0871b01241c681009b5f12a42684dad824604840114dab80f212940cf45bd8d5a16f26d4c6071b1605e26d3c4a7172116762ce800a9b47048412d45a18b42002a0e6c47509a105de0a6817702ea12040298b91039a2d02350c6a10d5a19fa161c29d065e0b0a6d0c29b08c60e0c155417182a6011c10a81708d4b0cb419083e28b5716ac35245798c261a9c30345718ae20f342bc4d9b853a0b0a351c63f0c231a44351459f81c613ec0a886390b3e18440ec45a580f2067c30385a50c2607626c4c153008605a2346c1531b1116b62d6868c9b2b1aac2fa4d9182a6012c23d816e892717d42cf867d0925362e2d285f88cf710e42d6867a971b362c5b5469f895612b41f141678d3e07bc0b34b8b8bee181635686048d3f2e346ca8b8d1b22059c5c5869e9b23053c6d24b8b82ce369411b8d9082cf363c5c5815302d6059c0b44d919b362dba34fcd911b1e2e2c6d08d9b168a2e4c1c1846316de13ec6d186110b3e1a7c2844da5836e2daa6d1c0e303ad18562b684d08b4f169c30a4b8d971a2e4c6d0c47902a62df410b816a9b3f36642dd4d97853a012c23d82be9b0f0a74025847b05812e365b28d91168a2dd46c78b8b0536118c01b83831b2e2e3423f818b1b0e14342a98d9f0bea167c31c867d0556124c18584bf09aa2e3a6cfcb75031611fc6cec14d02ed174607885ab8b5617426c3c18b08fe05346c3869e9b2f365c5b7815308de05ac6cdc20916f9366635586029b2f05346c88b4501c613ec0ec86110b3e1a7c6c78b8b08c60e0c2844d95837e2e226c9c0d5169936466c8821516f93646023868982a605c419ec46f08f214d219bc33d07960cda31ec68b0b8319a42e044cb8b7e09b6353863c834313fc0f64167808e2d140218b3d004a0a6c22b846f08ea11e40b38b8d171e2e4c18b8383055618e431e859f0b4a17d430186891b222dac0a784a500f206bc0d084cb046a154c1368b7c9b2306f40dd81b717222d045b2847d00a605f60a6817c9b1f054c025847b02d9363635385ec82cb118401a8164811312e404481a89b1709145be4d8988f213fc0f6801102e1361e2cf85f502ed361630186ab0d09135e1fd842689ab135421e84d682f3053c02981789b071afc2f044b380a212ca6c0c40f06ea109a6bfc40f1afb0de41d74d71882235c26bdc2e3075d12c625884e68aa315442a784549acf359c0a0811d004512ce23f817a896312cc25883e29af319b424dc6b30cb5126624d842f093135de2eb8d758d6619b232ac413075d16be2d7865487430e9c1d0858086cb104416482fd06ca0d1a6b9c40f06d235c6164834a9adf0b242078369068d35b6207836f07fa10926b5c5810bca19d43634259822e08e212bc25907c2095a6b4c47d094e13726b3c11b0281359626684cf08a9358e08f813c976f13b42758d528107101c1d883e7083901fe03f808307c52d660a5816096772d64018802b16752d665db802716b1) (q (ReplayFast.packedGroup 6 0xe4a694c3bd0b2e236446884070b2623741f5841f0cda1acc2eb87af0e0e045409480ed045204340ee807101ba232c13781691a5207f466148d5877a165c46c88db06b22352701c379072523461de859311ba165c46c83eb080e236c10e8e031c12020c20f88d706be0d841bc88d311a21004706c2ad071d38262098e09119a382e2a682830b21382633986750c6619b435986b111ba08d429e826b0ab231b4275829518ce09c413980cd027e2102703c36705fa0cd2702c46909a1380e1de84d90b2e236446d859311ba23541f58407043a0d6420f86730cea1a7429a848d09ed38061bc838e9bff19d43394dfd8952001a6fdc117025137e62a6854104d537de1398c611beb17846f9c6bf1be318ac14a4def890611a42504ded8b2614ca1dec533043b0ef410e88409bd30a246a04709873a10721dec1430779087610e88df0e12233c2a688cd0a7209cc08c8de90c5637ae35f86230472075414482289bd30a5446747098e121eba6f3c1c304591c266f38de911ae1c1c28f851106f2087446f87090512104c2c8822d02ee137c22a4de9843a237c2c988dd0b2e23641f5850306ee020c1d8866d0d66196c3588389171203bc46688cb0beb07742fa4de7843a237c209858d043a0a2446f4de58a22147c6f0c4df09c211526efc2890b192d06289852108a9235627288d48ca30ddc5a043bd8ca2087446f83bd11b2165c63843bd843a237c20986510a06101c1de82711bbe21044678273119a15340b385910b26136427288dd11b623541f58359083e19ac33686bf0d66193c3588de09bc7077412b4de18aae319c2ad83bf097e0d0c46982c706e223426efc3bd04e2087446f84131b4b043c064813e971314f42ab43bd919e140c6d283c307720ef46ef88dd0a36147446b88cb0f5e0ec45c44ddf9b4a14f4466821d11be194413f8c629b4b140c6d288d70a3623741f58ddd8aae376e35886b31bb318b414a4da5876236941bb8503010619b4359865b071236ae076810a971303bc5a04b7588162dd25b5c40b16d52dd620e866b0d7e2dae2f086bd16d508ce2058daa843b1ebc11988cd0a06087446588cf04ea376446b837707e603bc5ba8b931082236420a81450bf2237426b8b890d720e6c33a865f0711376611988cd04ea045c29f85030a3623741fc84d70d5e1afc311825903aa08a45b7828710812dbe1fc8b6e971f19d42ee8128823b0474056813a843b1ebc467852311ae0ddc11988cd0a3a23741f88521022e14fc32885030e0e09d426b8b890d5e1ae41cd86bf0cea188c32f823907120754076810d043a00f40b64233971e2104467823311ae2dd43d74dd781060a4c6eac6730cea18ca6e7c6bf0d792e3e6e68b8f0466235c2818dcf119609f46e9c1dd0451373e3d780ef1725373613e84151ac519e633580828467140c28d88dd0a7608cc1e383e507f61ebc46c85570d621acc2f1866d0d8219e442081431b9908ce28d88dd0a0608cc089811f10821ebc1fc8b6f119d12e60d384548467146c46e823311b20fac28f851106f2102c32885030e0e1c2446784d71b921ac442086b3082a09f433683af083a0ed446882cb0aa211541f184b904b908ce28d88dd0a06103c3d788cf1b9e08cc4208dd184fa358a6e7c3f9028a210408a8b6f84ee2dba33ccdc9119d194633c88d70a3619426e6c40b083e10741a6839d07360ed42c0857f11a209c426c8d631082045409980a3068235c446a4dcb8b021af435f862b052508ce4678dc911b2109c21482330d7a1afc35784d707ea0dcc4694233919e09dc206823306da23526e4c277081a36ae1f584d717121ac41cd86b30cda10726d2c3f107ce237446c8d93881e17e26bac287045131d635986b098c3103413981190269317e35a865d071131563368082972b197c33a86b90aad191e170865b0d66191a5c8c5571556020a32ec6a90cb919e633c88df0f5e233c5ba8841082a1ebc33c88df119e2dd44208b5b04fa358c5c8826f041a08a25c8c7af0cf2237c5ba88410a0614745c888ca96eb09dc5ba4b9387e62e325c8c0ef07e62e345c7c14511b12e361bb8b8c96b72d6c1354b8d87620e246bc80829713102c29d84d70b021ac435986c096eb102c1f983770a0604545b788dd0a3a232c07781290bae176435986a90bc6197409a839d07112dbe205853b09ae1ac435985e30d822dae09a83a70b0119e62098b6b0a9a19e446c859716dd19e65b5854d082619e45b7c27f0b1919e62b2867911b92dae5a288dd16b714741324b458aa609aa5a0c3890cba1aa42ec8128967b120c2c54aab9aea1ac233cc3eb0a06154c33c86b30d62135c2ab88df0a7a233413f822903ba09ba33cc66d0106235c328c52304dd1886287851908a9015e02b87ae8bcb19d42f24057881a04541f6810b01da04a42eb86b30bc619b4041841d11ae0e7402b82710269187e20a810b01da03f446b83f30bf223640418d770251180e35985d68bf30ffc2cc84288beb0a0c11445ef852617842f6c6bf0c55135e29d85568917088c29a8439807a11bc0b6438b8bc2068635f85d480af03f446780fb0e0e05a421c8057152630c413782651882358c2c9884104ee237a02bc0fd01f61c1c0b487af119e10e446583ed06f2101c076805718b22a7c13782650806151c0d08c5f03f2315412383e305f2358c420811504ee) (ReplayFast.packedGroup 6 0x1bac4b682771c7e17bc31683a70d66372c2eb8e348afb0fcc328438f8266072c02b866107620ed42be871b0c3e1c6448f891b0a6a0de420187071c1a03ec1c7891d02d20bac1768d7b12460d7c5608a61031e2bfa38dc51d0a36247a2bec2310afa1bac4a8896706f2146c2018e0d071e14d44ad82eb1af62bfc1af89708cc30fb40e58133081a015c37586610e36107433986750c66187c49382770529187e13181dd0c3e054c10f471b87da1034281851d0a36143c28c87190e36247c5c98377083a03b4336810b021a1acc06780dd00ea01c432d891b05820e14152891d080a0cdc19a85631aca0f5c1e88a9b8a6e237e24283ae8cc30fb420682311c4210722f0c2a505b915f61f683a9822a103413b87091c7d04ce39081330727098c30f4133839604544a1840d07261afc2f0872100ae0ea44a2857d073a0ec41da8133128224ec05183790a36100c38380fb153a14d41c7816905d635ec1768ac1031e29822bec943128a19840e58943081a0fb448c841d0cda1acc32d8c5b0a6a19bc35486490bae15f40e5811512860fb454d457d8396045449d857d058a0b1c49f8411075e0de44a0860181de04a21c9c3ed0baa19ac041894106f2146c1c943a99286251430083a90dd62522300c3b1076a250449d83790a36100c1c78e0d0a6a35ec175893d06be2bfa1d4c943123225141d483a50c0219861ac8a9d017a24fa300c94307da24640e5840d083a19b4359865b18b614d433786a90c92175c08a8a9b0afb12340e5811512760b7c02f88de8753250c1f681cb081a107433686b30cb6316c29a848d15f609c433986750d3a19ac35f85e1022a251409980a3153a0ea42be84f68753250c0e58115128a0fb4206841d0cd61afc2f0813301462a7433686b30cb6316c33986750c02175c33083a8953b0d7c1b08359127a24ec1b2893e8753072c20683a90a6a12341168173022a015c07081971a6a080c0944a9b80ea237e46f810c87532a6c54f8a9d1c1e0ea262dc51b1ac60ddc4a04afb8396250c1f6840d083a19ac35f86bd0bc204544a28135074e161426d893f04f6104462d8afb075e0b2449d836101c234c271cc21f1c720882720c0ef0ca116a600586690b51232e29488ca9c7f08c41494e3d84ee0a4a1c9c403025203b41c941678826059a71dc66d0d66175c0954e39808e05b20e5c1cb0bf3103c0a485f89c6f02f46b7465f8cea197a327c6bf0c9d15ce2a382630a3a15ca714c40f028a17e26e8c40f028a37420e5c1cb1c62218c131885700ae216c11883ed080e219471482989c6b0f0c1dc81289c6703b4077870712c138c613e8e2f9c2e07041164e2d83f604a2383c3790e0d38361bc8e0c84930de412446998d361a62715c4050add358e281851b1ac625020e5c1cb0dd7151c13f828085670acc1c742818826164c2c641cb8502072c43442818502072c02b886307da1bac20585470c3e215c1188e2b18b209c411682990c5a036c0db86b3021a09742eb80ed022604a230fc1dd0a3a088410f861f0a6938ae1f68865052e38a631986750ce6107c041841906be218442e885f1c4f0de428d84031c19389628e85328e0f146c38348cb86f2100c46540f5882a050c09d810f021602b407a428190b6072e08f85470502097470b81cb0459388e202857481eb03d44684e218ce619d431982989c3f233c14b4e1d880a15da2f7c40d0bdd386e1bc88ca9c3331d43164d6b881635aa6e5c40b1b95385e20a811f0281385617e83e29c2706dc1134df38bba19d435c4d6b9ad604d26b1c0ef0711059e13f816696d717b414a48df81da04a246ec3cf078e04f246cc075021d2346038806d004518963598624919f18dc31a46538d36194a142c415050a358a465c0fd072512e62a884b888330ed41b08418897309ec12d825d03d212e2420c48709411ebe237816a8343045429d8279025206845b5470788060e4a21cc0bd06c90ef66f98b6a843b07541144057877a233c3d788d111be0874383853500ae210413b811511b2237429d83f916de2dac35f862b0baa0a4c09480ed04020434465848b03ba09ac21c822491b3234446f840b04ee04542cc88d907da0a54384c62b0c661afc33a85e10ce61c2409a461f88de03e40b640578286233c3d788d111be015c46e853b07f2187c4208277022a2dac35f85d51b7f36ac09448cd86f236fa30fc8cf00ae234446f84151ba223341358275050e318a02bc3bd0b32236430f80571081179e31b85e69c230774705c27b045135d611c81d51ae9187e3d784151ba2233408b821d0e0e043c085861f0076232c13281691bd7316463781ff186134a61fe8373084d236e31586330d7e19d42f08673026a0eec20e45ef8bde04d22f6c5ed0d79234646888ce91af152c2a4845491a70df42a4850091a308741de85930b2e237446d88d9080e0fac3d788d111a612fc1af841f0cda1acc2eb864b0d6215642ad83c3077e04a418c80ed05460e0c46b88d586f20e52468c41311aa382c3d783bd0b262374468814310820454466853d04e637ac6f848d5877a165c46c88d1080e164c46e83eb11aa107c33686b30bae19ac35f86230f5e087469488cd04d6045c29e812901da382446b80ef1196050c110884103aa09cc11c4e0986f23822694c3bd11aa16242098d291082047c05c81409c1f0b141d74e098802))) (q (ReplayFast.packedGroup 6 0x1acc30c460d8d661832331c6bf0cc5188e35f86228c5318a434946678c521a0a321c6290c85172e33485ca8b6f19a42db45cf8d22173a2cec6ab0b391996355868e8b8b1aac2e243c58cce0f12331c6630789168e33283c48017168c005417b829a05ea20cc407083104d620681348837101c20d4927880238322c2c40b0b090ace20182b29243104c59e4919881e34a242dc0371b411c860a78dc48d630844346416f82a605ba15dc29d05750b0614e82c08a030df428040eb86fe03aa0b5c15302d505b60a9816c8857103c2154429881e10a2213c40f084d1096207842487230de41c8430985420c2215ec29d05790afe14e82be868f10441a3442d881e10b2168c29f05a106a60ab81a8869310441a4434588220d121a5c4110695164620985908b17104c2c541ed82b207b209fc415027d04ee20a813a827b105409e458d882616322c7c4130b1d19ce13e8e1685031504140416582ae0592044c157011119261438141882a0502292c2cb075d10762b1833685670de429282b282d305a414283790bae107449f45d788220b241d7441d928605a40998947080e0fe420e885b022a01d408680ed0252175c359866d083e0d644a2441d82d20e560a188d882d30a141bc813302d2246429180fd072a363c111822503ba09aa0b4c13303de09bc4a3894312760ed41fc8407083a19bc35486490cda1acc35885d7050a0de439080570ce6050c42d8115025203b4086805f00e205a439185570a76252420983af128a0b141b0848f05bd1c8e1008203196119ce09981ef04de251c142837907f21c843918aa30216043c1d780ed01ee03ec02c81290046045408e885a8c6b042c08780f711a1047620a811c850b0a140a486348c6f14143394635826618d41428945128e248449e84d5097e36041ba83cb0c6e31fa490c40f07fa0dbc21342858266250431a8285122f03b432dc07502190a164a183b1128e0fe4203841d0cda1acc32d85d706ee0e2436489290e3e1ebc42d814305091ebe1fc872a8d930fe46fd463592821b240a486348b4b14142d246359282015c49d8133128e1b244a2848f081e1c8c3d7830b097e0a9426a8c810c6a31e23d7cd29127919ce1bb83f90ce51b264a1893b076604cc4a383f900ae251424784fd06c219b433786b30d52175c35886490d9209ac49481170a7a04a42ac855701da03bc1c184bf0a06246416e893d058e089449f8d8f06ce350a364c133128e1b2428289190bea1c7a395c11502511c7e2cd86508d9304cc4a3893b12860fe41d984fd0cda1acc32d8377071203bc48c85f50d911c7623784a08d93251c1fc893b0766250c27e866d0d661ac426b89488d7b14ec1fc85568ce7155c0778c5e8ca3140c29940ad815a02cc01146379c6e0d4c49f463588da0aea2d2c3f91c8113f6203841c89e703f4085448b82a61eba099c91f09e61944099805709fa169411885f9022e25b439589210a7e09d428e88cb12c20fcc14a862b0c5a1afc35986230bae08e46fd81d501da122c08645a589e616942fc896c8b4b1944279813309fa17e413a853f022e0a446e5862b074e1afc2f786231aea218a27ec5f9126513ce1f686510266015c35e823109e618d446584fd12ce169404144fd880e13f231ac407124e13f629f827509fa0a541cd86350b0218dc36445a58cda19cc35986750bae18cc6fd829501da09cc085814310d113ce38e893512721c7c48b851d119614d4498848d010619cc33a86330d3a24ac24f849d0a8a13cc14a827104ee08a442c820b0b4915162a2854308a913ce27984d909b624bc20882c9075e0f241eb8577068a12f41a684f889e713dc279835f097a3874496492b926a232c49880830cde1aa432486730cea1a7431983b10a3a14d4246892b06c213dc27c84db097a24bc2088a611a6a15dc14a827104ee08a442c820b0286042a69ac41107b20f741d782c505ba0a8c152892d16b70d9c1994a61879210141d7892d058a178235ec3ed0ca204cc02b8b5b1a6a1af414c862d0c661acc33a85d70ce637ec04180ed14c134d61f68407126a0a6431986750ce6020c20f893106be146c2018e0d12592d6e1f68651080e04cc02b8d350d7a25c45ad89509a6b0fb4203893512562d6e710841895f71aa43244a618e0e259a35ec2750a7e13f41cd8dca851f0e4c14745df8c6e177a2d2c14300ea042227ec11707da101c29f8275083a19ac33686730d7e1acc33a86230d7a175c3198239047616042c18dfb025638fc0a880e309fa129c2d246138d4e184a48fc54105120a02328c1331252045c57d84130a82164c2c58a6112860ffc299850316b6147428d85190aea24644a084a909a6247c1f98d6d0ca20ecc49d4a6195f6164c0998929022e0fb429985030a3a146c48c8941123e298257dc94915f617e44a14afb826624a44a2805718b6216c1f6853f0286198457d88d91275316e1f6853f1727045c13c8b7596ea2bfe1ce839b1ad52bee20583b506c2123c20c866b0cde1afc35486bd0c9216041d182df153b017c0874a618762194248fc0ed01de1c1c4a0491d8a82246e2098dde8e37050c20a828b1b491c6604f8022870f0ddc1c34661828610541388da4826717e4099461f875e121425043938c0618b21c7c2c705bd072e0a48d808267072c0998057071e1cac30f83931241187e7198231022a) (q (ReplayFast.packedGroup 6 0x3a745674a1781b62a5450b4a5994b2064c5804a17954e036c57c8a169d4301942db85f095f32be452e8b1d831e015a50bc0e101b6285a588c4a1088a134a553c0e101b62a645538a17942e2c4455d821b02192c461e983c70aee3af250bceb10a6a3a8420883d1075a0f1c52e8b1315762c641a08d8f16220bcc19a831305ae285a553c07703de00c40d88af914ba2c4c58b818f009e3ac458e853508ca3a840b18b190bd20d042e280a69533036c54ac10d041608a2534ca69155a2a545538a9915452a9e5538aa2952b2a8c54a8a9f8452082c0854a95953e06fc02b8a950456060c7604ebf94d22a8c75f8a99845a06dc54c81ab152608241144ec184122a4a75fcaad154f3af42b48aa7035e06e454c4ebd8826103c2cd4ebb85f614ec3104ea19d423a6a75cc0cf02191cf620984150e7a1d9413c86f29d6f362c0be4d69894a067a561c0db1549132625184c894c70d046b44a5594aa06540c78ac294ab298c0c88a54965b013c0304aa989b60d6455480e116593ad61da89e29d6739bc0494eb18826103c2b1859a9d5f083c7534ead87ce3912755c68f05292e4e1fc853d17253aa60288e9e9d4f06fc1154e9b87a6104c20783c71d36166a752c47d09293a8e0298e9e9d43120c20884130952139a74fc48102f53a7610a810c96ef148c5bb4e518762394274dc51d0aed3a6633385fc82bb00c40ae4e9783fa332a265c033054e132c04a4e9580562d62749c03116b13a4632185b89d1f052448c4e8d817e19ca6b5c4031ad53a2e176846d007e0b025bbc0fd1c122ddc46a4ce1876a0d5420d408581ca021401146c7876a0762310c35909b61b1c2bf839b0746106c31083428d8f1b1436386531bfe0d0c1cc841a991f01c407d810896ef14d408682bf807e11b417682be96cf033c06e833496bb2d9c65b8c8f03122d725b3cb770306063c5b34b7796ee06146704d3d8d3219c2688c403080a366a67ac47308ee15c25eacbd5199933ae66181ab17c52f166758bc5179206b45da4bc5835e2f12675cbe7198e06ac67e4cad835e353264bc0c501b20d1a5efcd3d19ea06bc5ef4c1b88ea05b2498c3b112612f565f681ab1a0505ae23c816a978b06c464b4b8f971e2f140d681ab17a92f1665481af17612e3e6758c9303622f1230ec207171e187260bc01b0201302e60b8c1b195a08046054c1b83fe07f460d4c179a22305c1018ca29d1311d40b54e8780820402742c3f7012204b2097c3fb0851049e09383bb025d3a0e1f4841a9d03011c02583909cff010402283909cf739ec056813e9cfb02bc05a8022859f010c73040b7859e02dc1a34e7b823604f273cc5050d0524f649e82a684b7151c12d46ad86ba0bec16386ac9ceb0ff473a4e77817204fa216c375085939d61b9842a9ce712fc29e85589ce30f1435c4b95972a0e22737cd8d0b7d39b626285589cd7011c734c47902dd399e0248d9a9ccb0ee427e42e585ca0eba731c35d0c8d138e27183489cc311d40b74e5f817604ea72ec2a5070d396e08b83f902551cae1f6872a9cb3045c0954c558c063152729c3f31ca6020a72bc1e903ba14aa72ac53b0c6d073625781cc9ca719b4301872a9ca30f9c20d4e4f8906235a726c5370a961524241846b08a9391608c82790a7e2dd2721c04302dd251e13682a6928b12fc3e6493d8c8617ca142c473057d05a60b48e431b2625141428e4501fa251c1378e4d127a390c25f84d518d539360b48e431231392e08a81349c930b441d74e478a7a198a722c10b1c8705240b44e418b2e14ca71bc72b1aee13f2719cdff09f938762a685908f930b241a245578c0631d42ab416982d21f22707c6b91bfe107a706c2fb0cc5377e16388da92830f9c1d8835b054a25026e2c0b7004537061608473067124a62c989289b7b07a42804da588f6366a310c6530ce113861a888da850b0a143e444df89c2137c3104da18952134a6bcc6530d8a1612323c2a507de191c1c34d75808a0afa6b5c51b1c01359e14585909ac715342c64d35891a0bd2694c1e10a0132061e1858098f3069412e491d8b2a247262fc4e506912e461648346971b0c0419a4b3d807e0af2530c2ff07c525861ff85990849252605e8348883b249c156841c928735e41c24941870e126c336841a8b5f16bc34e493f81ca04ea49dc53b0b01155e71a8556926b11dc15f4931883635e41c4492f87f22e22496c4bf09e124ae2a0858c925315042c548db85f60d0a384c1dd044d0c6618c83bf0ab11afe02482be8d67165c0b346ad89b60d0a355c46d05751aa613882808d4f00ec01f8390856f0adc700469b81da2352349c3fb08491a461f58b9083430fe40d04407880e236a347c4070e11167e0fa859e8d0f10546b3468387ce2e320b0c46702c119d60a68dc08967117c6de4421831a12ca09bc40d026d05d60a6817483b3101c210415182a207620edc15103b5075e0a881d6833f053c0cf41a3829e068a153c29b054d0aae14d82aa87130ddc1c4438586ee0e1220fc407083d160620585808273103409c45838816160a2bfc40b0afd0d0e204834282c7052c0b1415d829605721e2c6750789177633a85dc80171a9c00545b58d4e16d22d0c6ad0b4118ee356863a8bd71ab42f546698d5a1a1a326c69b0c99183e34d860e8bff1aa42ff461b8d52186a2d1c6b30b45192e359864a8c33) (ReplayFast.packedGroup 6 0x33640d78bc081d7079c0754f13817a0d9c788c2fd06913c3e29e83eb1d962aac2ac45cf8b9e18fa786c53d1e1713042ac4f0980be043270ac4111c293c1e15c8390926303b4498467f8c7619fa782c4e5146d3be61b08ef89e070a245b7822c9e030d644f04eff860236d26bcc4db1af2236a77ec04905e538de1f68e369df72b0c5024ceb86be33aa63ccdad18f2008a4efc36106be277a77cc35513f9366e2398d9a9ddb06b46264dcb9b963bb41494ef786c207622fec6290bf93bd60768dfa9de70b1c363866b0c9e1382719ce330c653bc613982770ff53bbe6948d650aed37d607d8df4845f05640aa822e9ddb18b43018e349a7b34f427b4eeb8d1e0a4a28ac5151b790d2e6c18c60816b0b241a5406f80de02d212bc15902ae095a774c3cd0b193b9e07686c89dcb02dc6d64b1d963a27ea771c0ed0e553b861ab838e9dbf11cc2684edd87f213147678df30ab13b6e22284d09db30a541c9812a9daf00ac0b14ed59062205c152882298fb26dc63e89be9b83370419a4ed382523b461c982949d9f0fdc048812a8c4f04642f245d181c617421e2c3c50c4d393625f8e4c8ba3174430b4ddd84e6377273fc4c10aa937d615a86a71cfe3a040264ddf9bea04d21a7c34f1bbd3b366f08c768213017c0844ddd8a7a3772765c3eb09f93b262728c769d8f09a4638431987ea0c62762cdf30255394e13f8e529c3b09fc70e4ec387ea39b2760cd8b0b7d17861ae85e086d30da42124ebf8d2e13e275cceaf063936d614f8db4919b39fc4664eb18b7a16ca63ec2a5139d31de14485908d5731dc3558c7c9d5f0a8c281872c9d3b0db413343ef85f60fba6e3c3f51b8d3a6e210805103393a5e1b58d709d073a0c4d6827713ad3a0e1398279141d39ce1ed83ae9b4b012c6d24cf599ea0aea735c4c309f139860238e6094ab039c0f649358886113c26948cd919a24d452a4e67895e06a2731c17f045d397607382289ca7139470e4e4d898a25c2537c47914dd391e0118b3382fe08b2206c40d166537161a88e82816302c46e24d7d88220b246be4e3b95562e226e3c53d1cd933ae1a889fc984311cc733494386b60a944a1841a98371a9c0844b95972a31aa609c4bf0aa92e566ad84231a991c2613d8708957b04641398abc9723130c27a4b6f838606fc2c840b5816a05fc02e4b35837206dc11645af82b2055411545a386fa07b4115405d859a01721f7c37707de168a035c6d70db2008a034c5af09ed0006034800100d52cce08c8e468e031c043818022965302f458ec36b17212c6625f84c510c92c5e143813e869702f4272834a961b0db42134b0187de397257cc3f51ce52bc61d98e628c8f0ecc32346918a0a1a42574c4af09a524c61f3893095cb080474b4ad5822a2dba567c03d0d1105860a58160896700cc25948d3843639aa0f2c1e511a52b0e0778e52951714ec13b8b748bcb08e431386250bca1b045454abd9bea04da558c41906c219c434c84f88cc7360c206853d18c204641cf86628c6f16941e186369553050c087811d11a12a962828b948e5b0fec70047298e521ccc26d872c94ff0dc453f4aa3981630840f88c12953333ac67c4a8b82322a2613c8a878b022a161d3813484a309441f14a83882629aa53fc29d053e01d41794a7d87ce38ec7284a6b86f60a7c1d74a698a3a37b252fc081035129561fd8390936709ec116455b8b2e39042c78e4d0b1915562aa83b90ab505760ae89b3159e2a8a0aecaa3081e104c4d98b230b3605740e280d514aa087a4d9cb0d018626cc20984111402103c5078a1306b2297a4d9ca6904e2030c1ea83d314fa070c0db825d15d229ac4d94a7d84e208b2534c271045a030c1ea83d304e2066c12e81c303822a1c4d98b190822104c5358a69140129ae208841504f2225426d889a93671044209840f136626b44d48aa9135d29a61a08a5f954603845894a5994b229ca210c14d0841185652e8abb030a2b520aeceb11d35030e0618aa301aa0572161c0431835030e0ae81ef14d2299c10a821901fa29f457e8abd14d60b0c55280cf0186297c30a8a8894fb0574533820b1d4d185601586148587115c233846508c22ca45988045058529ee2378a6f808605b2535cabd031e2b0c52f4a6982ba09c4114820b14cf3ae40854a5394a629bc0d68a7a94a706ac0d88ae4927329ac55881af158d0576529815d1272032c533493994a6032c53f8a531272057454c8a6914f929fe529815d150529f65678a7e94a73afc49cc15d1272294c53e81c51549294e49c815d0196036c5448a8514a62b3c58e8a7e927305745788a8302ba24e4578826301963af45454af192722ab455182631d792a0e0658a869273104c20a8a8310d209cc49c4a8384ee09d442c4a69835606e45414a6589f6076a0aeca6914ca057230ac61502c52b3e06d8eaf021905765918e2502ba09ec1354a6594ca29a2553c46f152b00f40b64a6582ba028c75e8a551d4d296655d81b1162d295652a80e101b605641e983ad078e043410980e701f215dc29a81bf00ba11a41ea83d1075a06e4045802308920a7417984a094ab036c6e38ea6942f295452c8ab682bb057454c8a728c2b013c55385f082bb036c50b8b23152a2c2c01881ef14ca063c02780610b6617ac0ae8163036206ac22b846516662bc459a84af0c292a9e2db8060952b)))) (q (q (ReplayFast.packedGroup 6 0x2ea408482151b1103c621a802d0086117c23d81af08de05c453d8b99091607bc10b8209175e2e8c1c180f101c613141554435855211ec0d7843509222cdc53d8b4e89232a9c0688ba8886b2a742848b468553010c23d81af153a0aa416c82d50216124421a8b9c892308545678b37086b034406c8b4c8553010c28382a90843362410a810a855311ec021850708be06bc21a816b0d122b3c5d78047166e2e6415486390c8236543408421173e070c5d684e908fa124221ac1ef042a085c5cc8435175d141e23d81af153a2e7431f8c290a0e070c61e861106221a8606c8c368c23117c153847d09d21904308463f953a14245a38067831a019a284ca9d08f606bc0688b9c8a0f00b40688b46892f199c24b44b3838630f2033c47f05b200b422f8066808712f454e8c31180e010c3448a7b14de31a42598c0918de07bc2838435806e117c154850d0a12190426084350c231a0424844b394de31bc0218a7b18d21a240f7820f18b2315c259850785b2141a259c4fb0966141e0688b4a8967117c016819509660a9c26284c30a0e1a8424c44b38c7e190430886810a0e130424c42a9806e0aa223dca9d185611ec0238689042a313223dc111153a30ac25e8acf152a11e423d8c53189e03446038ba1041208542594a9d835a06c45d08a9d01a22d22624cc2f035a312a033c05100ce16cc2dc863b0cce0a9c2618494980f3d145d2459f9dda31aa0bdc47f02f512ce6038c4918960e0c2cf84b29e9331340d58c309e8f36542104f4598d606bc626417782fe05da0a3c1471e7902b605686869e870fb47554f4182863cf279fc5930a6d161613b85848d3b045c34e4f3d81722c5a6d8c5371b6214ca774c2771be30e846f84edf8a7e160a2c0c1151bbe0a541d3862b0c5a373c3018e350b013ae62a18d289cdb0fe47364d638b2e358a1dfc5db0bbe193435d85590aaa0efc75c4edb8a463822766c40307c52a2608a8a889be737cc35e4ec58a3614ca70dc5d50c06373c3368581073613f209ec14302792d9676284d69677148c70d492988d6187a26fc4df12512a961f883b315491d961ef83cf06e20ac404f83348ceb3ba4766449388b63b7a219cd951b3205e4219867485d30eb41d588df05d212820bdc49302f5142e0168b3a851b0a3405f850a878714dc299846b078506a65418764811302242578b6503513b5e0f88d209aab00c421dc4a500f202641becd9f033d07b61be81ec85cf10ec76d405985ce01641684d4f88ca3b5a2f7c3a70bdd2ede6a78bb71a9613a46a64d4f9a9e35542778d589a5b34bc666818319cd24fe0878aa9019224fa686c18f03123232391c7231839329668681f503fe3292686ccb103f23432391c7231a593cee086822d00da01d40bb4f39822a1694300834b873a0d2c2ea460187e6180246dc46103623a4a2bfc64f1b9e236c1d1857e9e170fe47854f3786be107a79ac10b021e00ec0804e57845214cc29b846b1cad179629f811904f2179212cc53d04b13cce771810a9c6738cc14a4a61822a3b3a09fca6108a901560a2813f00aa04f2640c2890ab5101e31584070d1e373c1cd8c80939327241d0866a9e6309dc2c28df09b5336a433a4df5981231bc1008c588a1b118c2864d1995fe1642351c31105ae0a9a286c38305521a8c286450987060aa4351850886c713ac1a08362888b111425040f1973203c45d14c199832303c66581fb1949306668c8c1903f2309268cc20303ee34626dac4eb0991054627d8150971b1194101803502c5173e05385cb0c1516ae0c181628a1716441f0814086eb0dd42124429829210a2059c143016604ea124c07508020ab412483711bea0bcc07b8db5013a2e32078c0e3070613ec07885ab0a150aae07885cf05553cbe5c382d91a9135e61a98d789e5b03940924f2b87ce0fa41f6881c9e53180c336841e9d2310d40a84d779d220a9a042cd770d910156087810b00aa00ec042403d807a11bc0b74f2786fe0de40804c1b81f6306a792c04f004e0192791c45908fe0b6c27784949c93116c2108c0d854e18ec2fb44b7896e06a2555cd19199607c4696469d8cd6188c10e8238877b14ec13b8115077914ae0418aab125d0e461c8852a876f30340fd8cba82ef05dc72443438d2a1a743278dff083e07641db83990685383620483e91c193c7e1bc8f1e9e43175c6be8f1f86fa14aa090c275052902ee05d8121028e0f3c09d413f828a04fa76fc2d9054d03d607a811b15513b362cb84289d170fb427e413784ee04da71dc5410b2613942c548d791ae3b3257fc49f093a235a4e4c1190a7e2bfc0ec41379b9e360c09b49a9935209e41398a00935326a413b89c8961b0fac20f4b0187d63c3215bc51f056d04860a38b0c81d704840754a8b87662c02544c3eb151513fe76f833488ef0fac71d8eca878713fc29543a18232373c6c1853f15110b0613b84db0b0904e6745803f058211dc29a4137826e04e41e183a09ccb08c414c42cb893a0b2c17845859b06373c2c1858507862a12203c2770c5618cc2038dcf1bfe39941d04ab1891e2ac273fc5051cfd3c7624e85369e3708fc1164f1983ce08a278bc53b0ab13c062728f1292ff0694045436586ca25fa77ccf011df2279a780c3611e013c562608f149ddf127c29a40b586d602d2293ceef0a2e11542938eee9e2b0d6427a4bc19942) (q (ReplayFast.packedGroup 6 0x2cbc2b4826e8cfb105c1cf829d002a0a8401086f314fe29ac37a83c701860d543638b67067619b408684bd18ea040478b8d6b0e0519ee1fc86c90bbe1aec5c44657828639da1c4c53d08120bec1c4465399b22fd40d58d0a876f0ec44a141f783ee302c0fa81f9076d0dee3358dc483533294555401d8c520dec0d4863e80330a7400a8021003a006437d8d6b0e010e7e1cf86dd07f20fcc32b439f87d6194a0d4c75b053a0e7c3b18d6b0eae0f9c30986f31c8a06a21cfc75b073e1d4453f874f076a0d54368867b07d6106c33686031dce042a33dc1430de62e4c0d4439f8eb60fac11a82fb0da2045c33e867b02863714379866b1b0610341cf8e4b0e7a29aa33ec53d0eb60e5c70686af15f21d7a33dc67b05f60fac6e2866b081a2944535467b8c261bca1bdc62906f519e629e83f91cb61b242ac802f00f2025c334cd9f1ad10dee33486130cf218fc1bd829f0f0a1954535878d01860b0439b862b1cca1c4233cc6690c521bf2334c63f0c2619ec14e837b053e19a43818d6b0df6020c3358dcf0dfe19e432a87048cf309d433a46698c2619ec33c8a830cd119e6139863f0c2619ec4e48e4506b20f9c33c466984e619a453580c30e761c5c1188dd68cf714f41f58a830cf609cc08c8b750d1e37dc149839d1d9619ac3368a6b0c4631d40618239171207d439d467b950614f414e870504ea08cc2818a6b078e030c70086ef0d221bea329c3ed07ce194a33cc29d0efa35ac3c746758a7e136c2c14669853a1e046b587948caf0a743c38d6b0ef5194e14e80150042007400c806b1ad61b9231fc63f0c521dca249c523092518fe36a8755053a0dec14f865514d6184c3bb80c30df21cd45448ac30eea35ac3b841f798162a8c0f981f7197518a62078a6a8b3f167c6184613882a29aa308c3c70792237a2f3cbb3178e06b45ed45cf880638022e6c3fd0849171e0488a7c8b5b37fc58645859d960e6c49d414d829a120433d45078086141c48e81330fb1141e28380428aff166471245078266141a28bc5171d71142629f86268a0f05a4283827700ae14243e3827b02d216647128d3304621f12284cee902d1141e0998e290f31131e1d085d51bf512ce29f82aa89330f7c199449381fa2352217cf191e690b1e2c28678808705a43eb8043058e25ac49283ed085e19dc4678e6500ad10be021896b0e5e020c27e841f12ca0ed44a7824912b20d7c4b742c78e621cbc07a8867008625ac21782c688f703f476d442f88f61f5c1f6811509261a3c13d842f0525124e13b89730923153478142c7926e1f5c154c11904e63d0a130c4fd073a3182021c149008504be1548ea880871f5c0b4832312de24644ac835d09aa0b4c021859712e61244097895f01760db4433826718fe259415286ab09d23cc2097c2c709b61ab46bc86570ca60e9c2f386c51c96160c433853f04c1010e48c895906460b4c0978965054a010c63d4491892209d449b40bf817e2c5a248c2711ac625cc0b4827708f738c4433443784de34ba21ac1c30e1110be6e9805704622492191c8d906450fc62cb867518e20a0c135438b86a612fc29d8f1709b615fc35743899ce22be2191c169129a1f2c6c9894f0e4a1c9c747894b09aa12fc6438c6b0b2e09bc4a880f5077a2172155cb6b0b050aa66d38e9484c3373449b404380862cf408842239d0239a210bc1150e560e2c09a40f187e203c210acc47032230a2105c21702d505c60d3826080c311ac0304109805a124a078c3b3071102966868b6280c3163c727858c8087012415e40059d1205ac2b84001800a2a7423d81af042a2e740218c35189230c425280c504ca2fdc06880d9046a2d1c61b804f084230f40b88000805301146dd400197ee08d4027807b0346181c6c585b502ea30a41548000800b2a7423d81af042a2e740218c35189230c406c8c3701a203145a38bf7000a30e422c82db09de03c461484350cfa199453184b2800b129406c8c3701a22d1c0628bf700f60114002823504d610bc5498a9108da344401480a1021201fa014c04508da34440688b47018a2fdc027823500f62a4c548830b0646027410585b90b9a029c052833f068204c461e848304463cb4602802900c1088e1f185410961082e2528553055630f411a807b15262a4462085610aca0f8c1118029180a082c6168237038e30ca111c04f044630147968131014a17242da80608447013c076822300c203a42d881250b8a04c405242ab8c5216b42758341055510be2a9804f008a0a745498a91032a06240b88c39185230f4236848702aa13ac1a08d110a8a029c03f85c70b9a0284334862906160aae26e842f098d076e2368d74800b01ec02784a503b630fc1558421187a05c400285b11b32068a0b8c18902e1001603081ef000a00a4602820b14ca30b221ac4ef05b6065424c442180f60d042e781a2855701ec25285a70c12068a154c2d305b630e4236884083b701ec02781ef029e083410c8c2d180a038c01481db0c0e068a0edc613001610dc0ed4215808611ec10a8d8f035e10845d3420984123c8a10ac0431b1e3192104cf470cf905c60e18c2881e311fc0c684951d3205e2021ca9d008611ec0d78b9d01e210d2084c561188103c60628bf7009e00b407886430b72036403182d7186d03c6016845f0d461a82021c4350552010c23d81af01e2) (ReplayFast.packedGroup 6 0x37d20b7c04714aa10fc0b746ed9a4e32fc37681ff03fa34fc6e18c228ddb349c65f81f11a291ba61d1858c8dcf077473146e588023802370c3eb15f20d7c70746d585fa2d6a369c35f12591b4614a862b0c66373c6ff85848d9f05dc11546c783e207d466d40978362025a35bc5e7035e06c464a46a380fe057a350c11904e63baa2abc3f90aad132627484c88cfb117c01982a68cf300fc15e465f88ba064c5ac464580a20614032462983562ae22f6c18d0ba1067e03c81850356067a19cc405067117460138e9a8b6700045d58c51035630ea2d5c4050669168e6828bef035633422cec3ed1e52049a2c3c36d129108de5bc8b69046e2db22a4c68f14aa06a21c8c8d3072114be580831a89ff0ec42d244658862147c297443188da11ac70043f189d6376c2ac402f81c600bc2e8815087470fc413883a287e315342a082691bd2161c1d1403d807a14d21d3c535021a00f601e868e874708a42a4854d07ba0f642098a550512042c08680dd018e317c79d43919b2211e41c8432389fe1352109c6251bb107b61bf81ec81e3141c2a9814907e210c410983a702920c8c28185070aa6051c08580ed05be135c35c86b70d76197c34c88cf01e211941de82770fa20e8c14844658a0e154c74784d510be218458c83a31a5510c60a483230a0e154c74784d512b625c4726835d05be2e521d1c14906463a3c10985070a46099c1a6836d00ae0e8c1188922874f3a3c28383f907ea1f321d1c48f09ee13e426d84bf12a50b7e13782bf9c2209aa109c057042605241918e8f028e042c087886510be14d4076805f091e0d7432382bf0e5a218202ac28700a9084e12980ed0a0e14d4720848d02920c8c087805f1d1e01b415f872d04261b0430187af0faa1f4457887cc84271234191843104ee141c29d82d31276160c1d3839b07461364232834d06da0b7c10986450c8e360c72587cc88cb103c21383c9079618441d7894905a110c64b8896715e2256a1c6ca851275094e0a4810a84330c144bf420b84161a8c595421392c6257426d8966841b0c5c587420b862617b201ac035155e08341058ada841b083401a8aaf008e05b42378534841b094c08641d188ba061c23f8494806b00d456c417585b219e20a5c05102e900d656d8a9701aa094c52b818f14da00c410981d1006a2b440e08a81009e01dc314814b0b6216cc2f581631a9e10c4575859d041a086456b80e31519094e06d8a9684272a5c10980db14ad084e78481d106f20dfc0208a6d0062040401d804914ae2b7c0c7846702c617c42db8629150200d40e08ad083a307bc0fe81ff03e22b6c5468aeb15ae16ac5708191008229b41bf838d04262b7c0e88a568083010479341d183a22b8c2d58ae105b206c412941d18ada1a8201ac1730cfa00d40f781f10b462b6c11f8ad6806b00d42f48d950cfa060c6ce81750902014c57381d11501084e1bc837f0076084c08042bd87ae0de41e48dc1057900d623280348cfb05cc116446588ca11745758ae10b5714b457740358b5600ac01a8a57151a041c54b45fd862219f226ec4811d4617f426e46c58682029c75b85c88b97014c1a08ea30bf6172c05346ab83fe3b5a351c31716491a862388f1e8bdb0c545934297852e17b42c1468f8e462b9460781ff18491a264f482a5140d094e18b83c6833f129c7548b8b033d094612982508cfb184c16b826d0cb20d8a286c59b0a5a15da203c277080d00de01b850c8cf300b4724463f84e627221e3c039078d18a60138b2c8c27117c35143b787d20eda2d1c37f0b45153e2548e048a17017c28545158a9e145215bc401056d149e202852689eb0ed477b44f187f62332226c4870a6d112608c83eb1d5511060c0822c8837153c6de43c788ce24f40b04097812e39bc46d409780620c5404b439f996e0634645438b88023c1a1bdc4611d290c6e57c8678851b139414640d786b20d0c78a401d8baa180200cc62900320074541878c803b00643ad80190c261bf413b801d0e8a09ec53580c315fa1c44118873680430fd41c540198c26008431f801901ae1dac541876f0ea2136c1ac829d05820b1c3358769161a35ac3b640d780422a0c00c801d01ae1d1c3c9875f04ee09ec53580c315fa1c4c118873881af113422484e70c7e006418d80d706a20fa420f83430cd60dec1608b910e650dee1a88ef3053a0a7c3a7837b098605a206bc4bd06a2035a18dc63f06a20fa420f866d0c96136c17d872909860c6c04886e686f735841a18c8309e2037469a4019889a112437f863f0dee0d4400e86f10032136427386eb073e035e1a184f480330d4470e870501ae136c00c8e510ce21a645c886ec869f0ed41a7864f06f50e7e37b84bf0e05035e1f48eba8043008420b801d0c7e29fc39f83b506aa1b3c1cf841b0cda180c30983c71dc61bc2010c4170c7e2a0c1cf80d714fe008437386d319c219ac36882c10dc1008606b8a8300410f1e53583c7053a0a840858b670219008653583c714fe105c14e801505420084220827b1ba608b40b7867d16ce04340808d6b0d12210450b46898e2e1c3c54487148cfb29ac14e8021155a3cd46b5859a81af105c718839f0c7e035c53f810f0dea017c37483b506aa33843378afb0dfe123c1c740d7950638c4382863f053a0a84379867d14fe29ac06b86f5078e030c19983551626))) (q (ReplayFast.packedGroup 6 0x454395812b01da14dc299808d0216196c086850301ba36c40388c130c22237c4e083d71b811da613a83f306351d9e13a8e328ec711b4250474f8e9e231a2bec3810eaa15f23afca4f146a24542258a1e8eaf23144578853089622923aac1490df910be6e9842e8e9f22c442a844b114d0e4e30083931cc91c2e13b8dab0b0115f6030857c8daf0f0c114457d8b360e0413d8e568a73245c395444b891e2bc2221c3b11c650966145822c80c31cd4030421389ca00646f0406180c2084c135871b0bea29a41d883f309fa19ac33686230c0631d4144822903aa1c54462888b10ca14f472d81170dad084e030871b117e110c4e9821313363ce448f8a4884271c6c45f844314d2292438d88bf13a609cc144822903aa084c12c4443822a059c1418593149217d44cd80ef0c0214142ec861b0452242c0ea8231040d07f60a180f50216043c221844b02aa054c07686d903fa37ec385434b822a0fcc094834b0af904f606f833680c301841f9813d076213f433686030e2a09ac1d883f309fa19dc467829504e219b463a86030cd6188c2c9871b045217d40ea8539111a1cfe3898dfa8a7317d438d873f10b23c2c29c8f028e7f045c297853d047904f61f9874f092204f4135c3a31e0504f6144822d0b2609ac39f804313aa09cc09e8c63011a2cd45b780e117be0f341ee854b06451cfe144822d0302104c53585af022a1d444998b6f03860f6429c854b1dba2d044de873f1e0205da3a8c27306351d3e2c9871b07e623043a7871b0b26230444488631e1a1ae42ee87130d910c6e29e8117052a18ac31686230c0631d411d8f0d06351d3e2fa8877109e03bc28287479cca155c3164061882614dc2d78a6b05120184299474581de39e239fcd190a691cf624784f68e7309cc08a8ed28e6b165c39a45cd86e6173239ac2890b1e139400c822f0ab51a1e1398294827b04541398ed880df04f405c806f0eca1a1a399c625005d1cc63b28dac86b70d7c1ad8a1a8e5f130c02141718aa205c422a421d843a08f2394c115022e221a2cec0910b391c9e08b8ece8e4b0f640bb406b9e8201aa2c4c4150b5e29ac07a42a99cf601c408741398b1231b2035c06b022e0fb402a82a90e4a1c6445c8861117614f478581390d711c961f68a07140a05a429e8f0b0d7237fc2ee84190d92245c4f142a980aa01ac48f82a88e470f341ee83348e3309cc75542618baa180c6c1866d04c10aa61f68719055222e445e8275052a04e43194719912e316c50446d78dae1562227c44f004504e66ff81388db301d4250469d8a7e09d434e46d7835e08f209ac66b0cda188c301802f98ea00ba035c41700aa04d43f9827b1ba608a40f38f3503d208b40c0817f0dae1b6409188d100d6043404f80490e320f0c2cd854d16dd1c6636b86d91aca1c0e0708336826b015409a89cd0e06274414483ed1e02195c4e1888706b21c5e20f866d0c061c56395871381da1c46085870f81b60432381c70313551c1632886bc8e071c0c7a088868e070fb4380c277080e0a5237fc6031e651bee24789b4826b04d402a8e310df51bf6708827b0216397479a46fb912e0fb47088875117204e40ccc677119e39944264123813a0c0409180af12fd04e620c841f11460d6421c88b2826b01540cc827b1ba608a40f38f35026a0f0c24884170b3504d613d822d030208a40f48dd30b5e04541f686eb027217543018d830c5a19b4745839d026a09dc4848e65133104e6202812b02520234076865b021a037403881391b820cdc1508d64833304540cc43a78c0631d41d3419984f608b40b98dd3130223cc1f6816902b628140cc841f08320d644f1843913f10666336866f0c0617fc09480ed0cb604344f1805f091e06621d3c12909ae03b428183a68df319b47454343813a1c6202ac05513de1be40a188aa80ab27bc37d89bb068628ac13a8055144a14fc40e8f2b022e386c6df46fb93de1be471888aa86871bec455834313dd1bee4f78a2700aa289437d8e2109ea0e5450c46fb8ed21d9c37d80f513151bee11888fe80ab01544f746f9903a0154512834314560fb42038c5b137609ec6e9898b1cca23fa1a1c343123e28a21a1c055144a289c37c89bb1c3a13642728a2106b20d0c78a89548df30154512844984e6112202ac14900aa364c514405580aa1da43b38c8080ab0154515402f822e09641fc892f0d92396c716802e80ab1be402a89ba8df31bec5128dd10df11bee37d88ab1512207237dc0551c6226ea02ac27500aa1b4451240558ed21d9c02a8ee911551be645583bd10391bde6a98cc503622f9237ac18716c119d613c86748d8f2e1c66681931aad1ade79584fc801b02dc17e800c8bcf1adc67885e7035632e2229c0111d0d005e00b8d13195e07fc69240178d8e32f40fc8d3a801b003400b80a084bf151c12f442185b217b21a2c29f05420d1400c41e383c6368a204c4a708410fbe20483ee8023006c00880a083d70de4766401f88a6008c0f585008027004c00f81008447100c6c882230b9d049607481248de700440748db88de3003c60b415f8102057a10ac1f5156507f60fe8215188507f60fe8c5d030630e20fec187031630ba0b7c6f102de37ac6e181fc82df05bc378cc5918ae07c40fa81f318de30c44698c088d1b240448984bf122907f662c8c3103fa30220b7c16f0d1a) (q (ReplayFast.packedGroup 6 0x1ac164838f026a273c4cb86a10462241a164c06b07da0b24521899706be107c33b88cf1cca241a164c06b07da0e545448397148a387413f8229085e079c1a780ed020e040439580490c0619b420f834d06a20d6c51b82c905e50d3e26c865b14360d3c782439787da0d7c20f866d0ce231d434c8c130a0614cc29a859b091a387426c86d2872b01ac1f68199917221d41af8199083d0e4e005828f116e28fc1fc83930922272c3898738872728fc2cd870514810986005828f1c221ca41c983ed00d60e3c09a8719139d04d609a8395139904d603583ed04c21b24139813501da107c32d835a872b01ac1f686e106be12fc473841f0cda19c430186990a721bec27c438f871e22ea1c9c00b1c220a3c45b8a3f139628f41fc8750871f22e43708886870f081c30d862e80e701cc086438181f6043209fc379056e10042a8813e86130ad446a428f828e0a3c0058308869709d41f6853f1c3637ea184c30905971054165430d8a760fb413a81351c36161439986c0861338c4186834b061201aa1a5c7410e860182186c77b0ef20182184c28707ee09d429f8e1b1cb20c2c08b840b0d3a08a435b841f03aa0e5c18683c5047102ce0a1811d082a047c2a38e8d01660f8c2278308851f1c6c20a800b051e0b2e0a1811d0b5e29ac31a428f8f021dfc030420586be107c33686030c9631d46098503097e08142ac4219868e0062102c3191c6a0a8c34d41fd8a3637b20efc0ed0a06382209dc371059504de49384a082371a7c268410581be043a063c0191cf9028e120839481170c1c045408f851e37ea030c41502862aa409b811b1cbd005624484b08017028c2fc800b00c200540478f4107e6031c1d880830cee233c2be88791cca2142063c8bf1336045413b86010c0618b471f890a811f0054708808f07e6031c1d8857d0ece222a063c8bf13a63a0c6f8408f811e0fcc041866d0c060412047c7850f0603d200aca4b010619b430183b107e600544d180ef158637ec4638e3113b500563c8879301ea231c708852b13b5002e05185f9018e002c0308015011e020c33b88cf00c204ec09086870b1104ee0418677119e018405c81fd02572114732886a817323ac7328978811f0e04009c143017204ec08d8012802b3d0400a81170b0209d46f888770726213a00ac97713ae0d2c44440138286004c08580150201002e05180c700c2002c04781fd025502b61438229045a077c0bf80ac83fb0ec41f9857c82570fcc041866d0c0604140618a6b0a2e16bc0418677119e19b424d860302660a541388275045a060438983b107e604a471a8127070e0f0404882a30c42220c44284051aca1b52082c0c314d607f2047c00b010619b430187150016020c336860307e6023c39f888e811f07f40a1810b1dea1d2a005c3f302563a0c08a800b02660a5476c8f310c56024426c84db0742271478989bc80170fcc0958e83022a14744eb878b0f1214d4246896d157a0a546ef8ed900ee18b4317839d020a040c047860315f6002c6fd85c901da029c32d810d143a017c770412b82562224461811704ea218c76c84b30122136426d88ad1e2622d2095c657028602e4138810b027603b40898ed2819f01b408740c7814601841f983811c6216bc13d8e11085e08a411681d503ce05fc063812b04ee110c1a58f31058e1cdc26d80ed131e033c086412b82560ec4041866d0cee180c24d88cf040a3994377838f10e6033c08680ed0c22215a067c0bd00e2033c4688dad043118461f98127070e023404882a3098e21c21c7c0830ce21a641ac84db09ee1234247853510de140c498865a840b0ec41f9884301de180471a8127070e0f0404682a30c4204cc4258091098e2122095c84f10ee08c40778e650c5a1864102815b10c5031e1f985810762020c336866f0cee180c57d88cf0b120454561872b02561cec47180ed011a043432d805f00e2031c46889891b5a06940458361091e0e3c18289908b1321f473288548b03230c4cf890f022a0e4a2bec2771c6514ae1398e32898f1014703444b9baa39921cac2451c250d2e13b80ef0b010b1e13b8580846706ec68140a380c20fcc1c0857d01463a3c0a482c70216043c11988d901da017c3af8757098e27644df88e9089626da009c10b002624fa119c149081e08ca163c0a3029215f41f9834b058e09d408580ed1da237ea163c2c702923a3c085810f11b203b402f8395077a222a1cac3bd110621142258880869701842be80a3058e052474783f30216043c46c80ed00be1d3c08a81290bb2197439c89c1151626e2163c149081e0e04119c0bb026f16240858f35072a0dfc07386ce814715f4030852b0466166c3a480a304ea04dc29b853308d6140c29f82750c4e0d2c0ea80ed0456196c22684a0826f0fcc22188c081471d241f9838113b2275444683b101060b1c335866d09b2136c09b849b0a66271c05185031e263a5c63e8384846714ac030859b0afa1d2430882750ed21c142cd88bf0ca208ca3b4c7690c231844382c65115a9184644480830cda31d4382452b80c2166c2be852b13ba293404187490cee232446786868a5701842cd857d0c221d243b58a4b0ca214aa3b5c06107e61d441f988c3010619b463a865117111d260a185891d8d18461f9838113ae1d2c3a489db0e8a020c4bc866d018603d43018c75111e) (ReplayFast.packedGroup 6 0x42c08781131afe08b4115805904f6111c52a404d9d5e304a005c08f001604fc28d8503051e013405c813515aa049c77489d8826b16bc2078a6b1902146c281804d149e0fe40938ddd13b5049e13d8113045902e6005808f051e013405c81490e15044e1fd8379081e072c01781768173023c00585af081e29ac09f8c810a22146c2818b77051e013408a80b9134a044c134814902dd044e5bb89a5081e29ac2d7827b045a08a448a818102fe07541188127146a0fdc089861c817316bc2078a6b190214442818b77009a045409a81130cf6155c31680b8826b103c53585af16ee09ec116818102fe049c0898134824f103c093413f811e14d400583fb08621cb46bf82e306f2103c30f413587f2154c09485570bbe18b435d855518261a34732898c825709ec1178134809b01345bb83fb02aa146c28881130b5e103c5358c81119221ec281812b04d2223413a8853072208c43768c1d1b863a9a095c27b0452214c0ea8231070e3992093c13f071636b2026c155009a044e0768252809b147c28885030b5e103c5358c8107f2154c5bb83fb0aae19ec31685890d7a1ae42ee812702520234089839102560de413d8229045a079c0c0817f08aa15441f183070606008c0bb80fb0d4e0ad40264155881e0fec1bc872d0a6a10c40cc4135883609ec38486e7030236b40aa41338b323b12017c1491d39002e04785f900160a3c0478133005e1d5439a89cf1dd2291a017c00b011e0a3c09981350eaa023c39a800b077a0a544e8862b0c5a3b44311802e826b103c53585af04e209cc13b855b0eaa2742099c8b911760fe40998135110e0fe418d413591761cd445e853b1c221bf413d88750dae213421182311a620fc415541338e6a22f413a8755110d023e09a828f0016081c0b8851b0e0e03b40fe808f0a6a123409981a504d61cac10b85d904e209dc2ff822d02e625c4489823102b6065a135c1fd0e0e03b418689a2834b1c1c07683ed034a1cac10b860304ee18b43368e65083e13d41af89011c4e23f20d2c3ed0e020fb438380ed0e56180c336841f09ea0d7c4c48e27131904ce201851b0a6a10c46b58379026621e4111886510a208c40ad8ab7033335ec30f41338a3614d438383ed03fa03b40cc81a5069604cc4228e650c6637fc20f84f506be09ac44041338e0e03b40fe84030a3614d42188133059209ac2508487136509ae24685af07290696434827f046221520ccc4030a3614d4218870701ee14cc2d781fd1ad6012414e80ed10fa0d2c43585470a2a09ec116817f0302008c63c8455034a0c1c2b481c30975023e103817103fa1c1c0768199011e292c4cd827704d608c4485408f82e2081c0cc81fd0e0e03b41c782c7033207f416e8e830806146c29a84310e0e045407689d7121e08c4732808f0c560ee41fb8623146208e471383a885bb07f438380ed04460b1c2a384030a3614d4218848d0b5e04543838d6b00920a8c1bc896d07260a546ef862d0c5e0e741d2860315f63b3c5188e27143a0e5c16e835714710e4e138822d0302243c250823102b62adc6bd438f8e0e03b4163899e83331c1c076887703fa230c28d84030a6a10c40cc8889022e09d429f838f1bf60fdc4568e27072618ac311823907530754420822a8727230c0908888871f180c316838e8333100c28d853508621c1c076827b109e08b473281810c5a12843018e27024e22b4048886282e306640b883ed040e247c1c98995148a09dc2038293046224121c9c171033201ac1f6835f0e2d06660b8806b07da081c0cc4171840e264c45b891f148205c445b82770dfa240c118826b06a303b4387430d84ee085a172c0b11d2d0b261af859c84ff1c1c07682990c5a18cc3018dff024e13d404888a71c4e22c2135c1150bde372a103cb77040e247c1f6851d0a6a12341358e110e0201ac1f68a4506be107c33b88cf0d0e2742135c06b07da22e41af841f0ce21a647358860840f2ddc48f88b714823ba470889ca82e33ba44e5415583ba1c2413d815502e1081600c841114d504d609a828f00160b241c9820704fe166c1f685af0a6614dc281851f040a09ac52789a107522442135c37915120f044d18913094208c46be8249161628ec51982e506a234da102c20507da0de41e086d9094204346be824901da1cac301866d083e0d7c1ac8a22840b0de4544820507821b64250810d049203b448087471319081e135859b07da0de41e28879118e231418685330a6e222c28183c104f6135c6d8885104521ad432d823103aa186c0768206878b0fb41bc85af0a6e12341e08db1072a0d7c102841f10f6112c42943c18302237c1168b2304f609a21cac2491afa22c443888491152399426d8394840b0fb4102438b81f60e2a1cbc37908020d9c17e86e51c2a02dc14e8dac872b18c431986991bfe13dc27a8359114209244544393851e0b2413f83930b360e54526899d04ee0e5c1348d2f046224321cbc27b121a08c4699439584fe166c164828f072614cc2818ad5133e243c11884368727166c43b88c111860fe4299850309ae1aec467838f9cca213a13fc2c904d5084e54185af04fe3874114822d03d2104c1bc84e51bca084c777817686b70a2463b822f04250d3e288851f04c10b265bb813483cb0794130c2131c39085e39582170c060e7437c413580160984147839307da))))) (q (q (q (ReplayFast.packedGroup 6 0x34c6018d510e4236146da419980ae06dc696412f999a11846ae81991a0604bc0e08c0303d21c820ccc461036e04be6738185025d02867518ec10129026e17782f88127009c03b8f251d620252040cf2f021219fc0da401d85560072022c1a50605007604d8b87003a0b0c5f6829d1aa2066418b8d8f1a9100de2a9871d091605b46c782d303de14740238d491abe00dc613401d970e026c666829d1aa200745f682330102355c02282d301263524233830c81032e1c14e8d51003a2fb404d8233199a0b2c1268d4908e609aa022c46910822ba46738d03033e37f46ae401d853a35445c38ccd0056026c0628c03009e076c169801d1aae1b1c17b8065008a11cc2d880a11b4219940408d5d034a340a00ecc031aa2026c00e8dfd1aba35c41a0881b06be20a20edc29d1aa22e1c00e81db101a0d7c40a424d80563acc0cb41999b2e352418982d71019026e155831501360b4c14e8d5103322fb46ad838b1a9236941268d908717117c119830c870f032c63843159ab606645f6829d1aa20c5400e880d06c220821b3cce70697062c697431d832a34ba0b8c1891a5d026e0cc8bed1ab60b4c04d81711a9106666ad80d9018a03446a88c03170e066453d8d5705b6363c6a482f7062220320cccb87199a06640d68d03010206f40508d5d008a00b46a442dd826a300a137c5b500c506d62748ea4833333345c3831d1a9206d42308b8700560dec2f885f30b6e199c137846d1aae0b6c2778199092a339c23e82dc84df2e1c6ba82d300ca013c028826e863b33342308b8705ae0c440b783c70c8206143458ce71b6a0b760e18d5c81272fb45c3847305a6024c135cccd03562ba4681409397da08cc6668027012616fc2dd85b51b3209ac60181c10c8a339a135cae91a0633345f68f250e4206140aa8d5c813733340d88b87004e026c6a882eb04d5026e66681b108c22e1c013831505ba026c6ae85bf1b1a04b45ac431b88ea2a5218bc23305460b4c6a882f7061a122c23184d50a3a357a135cd57032e17c42e0826b019a300a186c313099505c66668b8700660c5c0b881b1078e190c0c285c319ce09ac181c1c118050bee16a82a685f3120c38e42cb85aa0b2a16ec09b0c7a36d2165c3130593116c265423380f201dc11942c7853a35420edc2db05ae355c0ed8d488557036c638429d81c231c2119c233180503c6078816884df300c0e08ce683d3181c6c681e884d701dc04941e986f606d60c78d2e82ab070c673401d803a05541ff842882ab00744028e250fce34bc11887bc803b055426a801d1ab5055626a81551ab505fe1fa8f1682ab05543ea8821098a20ea0aac1550a0e130c411415589822512096c1c31a59007600e8a490e5e28ba00ec01d12d212fc4ab41238292236208ec53f07de1b0433a40f787f22d92059c0d518e101860008c6a803b13042628a2c802711346d84011802204b4147800b1306004c4f88061113200740058a0301de045474285db0c1e024450584c311ea056c0da401d801627c400e8a0d001627c408a870701da3a142ed864d01ee35ac02482a30a3602441fb875b0eb2282c2618535063a11b417c82fb1cfa2c7435f40618016260c4f8801d141a02443ad875911ea056c0308143023a0de464782230e0e100c05080f7176a02cc132401d801614ec73686b90bba3d045308898802700440058983051e09ac009801d02460994087810b1e6a23d403a8acf01ce282c0ad89e5194a0554666412380220a3c13580130dfa0076005898306f2088c28d82b7003a099408788f50a6a056c36c8abb11bd0076005870701ee0e2c13740138022002c009889904d6260c3ad8759025a0a74501801d135a048c13d8229045a079c0f4818102fe23446b28023068604340248702853b00440058013113209ac4c1812d04460e2c383851b01ee09bc4d68e8304ca14240ea81a884df1d643ad812304f6391a103c36705fa3b9470a4013802600440a1800b0eb61d64103426b8022002c4c1812d141a09ac44c8115053a00440058759071609ac44c8115141a0fe413789830eb604b415b83a70bc61b041558113071a09c4116818102fe154409f42ab80160aaa135c12d0022002c50689830596280c72a826b07361abc6e786611275004614785f900210ace2cc85cc8023002c1378e8f09aa0acc13f8149058e25f40488be700223cd2163c26f0292043c0858f351a562b3c0738cc703e2345a15ac0e71d0d0ace15984c1098627d2159ca11098a27ca129ccc917d206ac67f412d851e002c159812d141d05560ad848f199614b4662412d8bf20ad40058987022a285413783f902aa2824077812d0bbe1aec73f8a1282ab002c50a83f9056a04541fd8a1309823a3c0e589f709aa05545f3825302590ad600580911d1e27da159c00b141e002c0a3889e803b045400e429d853a280a155c9ad1d0606841d085090d5e07ec35e401d87420072121c243048e08a214ec5051be61802147c00b02d1081e14388dd040d09fe0a4805884d7141435e42079836081a129c0ed09e1081e1438e7a83fb1164264402d805a17f204bc077012d06962768a628333063479141978056197a0b8c3170cf905be016861282ab0fd41df413f84ae31e209ac34109b9049e20d8260822703dc075406989b601a435640b985661152047c5ad0c65016601784f304ce) (q (ReplayFast.packedGroup 6 0x60e0c186da832f352c5be82d91a85061e5b481ab16ad060e005875882f70a7c150821882eb002c4fd403f85da00fc25082bd11bd00d601a862914e105866628be5035633ea09acf491749034e2348f131d2e2c42002c0d3036e0012069c1351a0600740058d5b01a62fb40d78168826b340c666801d001604d46ad415599f232b45f1414b819631aa059c0e118d5025e06a8c6a80630f3c24c40058166339c5f6814b1ab600c4666801d001623dc0b48005098223e2018c01d001600c446d85f10b6e23dc47a8155170e032406f8c03012e35420aac05100ca0d84163414b99ce34b40b88b87152a2a9c23c8530800b15c428e8004826b06b40b4412f91ee002c3df412d9416002c41a4109838606fc2c740a596d22e040d78b38814302840528cde814302840c28d0d196102865ab818316e5026e06a859e813302646a282db16f5026616a82d716fd01160228d52806f00dc6a6408198022e5c0d88bf8808b33140d68cfa8073353466181b117c500de67c81ad1985009e58d8b0f07062a3a00ec039010212a4022831b08ea2e1c26880371aae00740c68154803b00e4040804508ea12a426880371aae0c6c5c3801d06160b0c5f68233004e070c673805101320c9c6a882db012a3ac40324099803a0c2c01c8081008a0c6c5c384750952134401b8d57038602646734037890600da022c039025a33340408039003a0c2c0228b870142340c0688bed006206ac09785bf1b1a2d640b0845d1a92355c1768dee808b3334040801d06160114673809b1aa20284681810917da06ac09785bf1b16052a084c05100560c2c1978d4908ce0b5c15386430b72019204dcccd010200741858327065635245f684670142340c0d5812f1cde3a52040c0390102355c084801d0072356c0408d5701362fb40e18ce708fe070c67381c9180606f468184a5035e36a204dc09b0213070c1b3409b82f6070c673809b0412354204dc30b065202660ba8d488103356c01c801d09060114673808117da042438e809b007206f468181af00f2007418580270131042600e8039008a339c0408bed1ab60c2c66681b10142355468140a1837a00e204dcb8701360bb419b40819ab629ec0968a7b199a06f468181ad0906072460184330bd20dec0b08b871a920bb43b14045838600e60228d57010200e418d801d06160b0c6c78bed1a923cbc11982c8808b020401c831b170e11d46ae801d061629ec5f6816d1b1e08cc01380471a92309c0228d03094e02846738051021217dc0b88ea88213053c14d86050c7616840d1885b01c608d46af86b11a35028601c808108ea0c6c5c38a7b17da009c119801d061607044208c0305a6013c04a826f0b7d011601c808108ea05b4007848b003a073473384050ae500e60408d5d003a333405081091aae01146738135180606ec68181ab17da0cac19780391aa2352432084ed05aa1a040e84135999a04246ab804519ce061c0408d5d003a0c2c75185f70b7a18ec01c8bed046600c404a403988ba0c2c195832f1aa2352401c82fa808b35740848d57199a11740508081003a0c2c0db8d0303562fb4195832f1aa2352401c82d5054e18e433280448213028466680811aba0074185810919ce04d468181ab17da0cac1978d511a9205940bdc0d1170d05962338039030a014416b8c0d1d3d04d600e8081199a02840848ce71aba0c2c25781bb1c0a300c09a8bed046600c404a85bf1b1634b47514135803a10140408b2116460c940b282510a8e36dc12a8226821311a46ae830b16422c8c0e0884118060b4c0db8d03035601ec5f6832b065e35446a483410072119c15386390b8a03045c382e9075d030602780a6814333340608d5702f6340c0408109170e3574253801d061603440504109803a0c2c0cb85f10b8219040978109026905ee66680c11aae11740408d5d003a06ec60181b719ce061c75185f70bd6058474981359a920cbc5f640c1999a06646818057018234b2050cbed04660282060c08108d2357400e830b0382210460182d30e42181c305826d0b8204bc5f6832f1a9200e423382a681430df409740819aba356c06080810142340c0d781ad17da3334069ca7b0a6d02866ad80a1154e2a540db8d5708ae339c0dd8c0300a60d2c274817a8143356c66681b101a502060608d5d1ab600741858b87026a028468181af17da29ec6ab84591b1e0c7404040a1970e356c251801d061606dc673819f1aae1164274818d010206945f680270376300c03b80a0833f06dc673801d061629ec5f680270376300c03b80950b7e362c0b88ea2826b2e1c666819f026a339a0d2c32903760b746a841359aba06146ad80c1035a340c0d88bed094600740dd8c03034a35241948d5109d604d20d2cd5b03622fb401680d91aa1067e6ad80c1199a06b40db8d0281032e1c0408d48818335746ad801d061603046ab81fd0d0a36640cf8ce70696015a0cfc1b71a061c84181412f806236ca069c0d117d903066ad80c108de034c54a8b8681a729ec5f6801d0616009c0cf81b719ce05c402b40c19ab6357400e830b199a04bc5c380c117da00c4069819f8876340a04cc6690131034e666801d1aba356c0978b8701822fb4018830b036e06ec6018077013216fc6c68d2d11b50306666846109460c2c0cc8d0301a6339c24080c1180634b46d440d38382) (ReplayFast.packedGroup 6 0x2afc56083e28587329c66981f5196900ee01d8efc802f15a400b4299930a002c3f4428f9306002c3f3427f8bf21f9c2fc800b130509365e2804283b306d4290827e82d309ec126413983d238f2095c1dd043e0cf409540f184f6110425c4057827231c2021c28f02d2010c3ec80f104ee09d43cc8e310f8d010e07881d900861c6c3cc816904e61f1c2fa81670faa394c3e280570f9e08c404785970fa5023e1ac808f0531076635480f183b203c43e941d983b20b1c16187ce858f1f541af83610f9a10e43e542c386b21f520ecc1d90fb20b0c48f8042858705a40ec87d905861f141638b0c85871c6c3cc8a69008617d422487c683b307647a0879883b305a431f87c71c2205a43e282c307360762161c16905861f140ecc1d9058f19dc4678e3f00ad0b0e366839907620ed416187cb04921f346be87cf1af21f52161c16900161f42135c26b057f0af41a9817582ea209a15ec9f10016207a135c35904d60d7c15bc00b10350aae3ae800b0dbd0a9e386800b0d950a86383844711960604115844104f62952117c09d06020ce20f5c84700161e5a05cc0fb0e0d016e11785150a8e0de45358243075e08b40f5805b00460c1418380b905a10a7e5298938853b13045584137856e04da063c0bd018d0066172801906d60d1214bc22501ce087a131c263125d0a5622088d683bf11dc0ef808483c7030c0f1429181de250213fc33d044902b620a8a6b015903f607e8523092611ec6cb822484d70d7c1ac8753049227b2134c28d02ed099e1bc851b1ad635ec29a415982b2054c10f40ad80e602b2132c41906c2123c69e41e183c208a2131c50303aa0882130c3b30bc10956061801084a3002c77842239196088a126c0c31bc508860618220844b030c112421f8186087a119c0c304c9089e06182688083030c020419f81862b3a0aec0c302b9006e00d86f2807b07bc01e4183818638e208bc0c30a4d01be143806e803f114400f40c3857e29a408b802b01860afc40282630fea20e47a08ee90f4d045e15f8a69001600ac06181831132002c061802b141e0afc00580c30056232c50183f304c626b408b83a10baa08ca0c1c02b0186060c11380f481870afc465819f0016098c53480c30ff61fcc1d883e71c6609c413b8a9f02861e72061c2bf1196067c005824d018620bc1d883e71c65030e15f819f119629a412685af018629ac00582950c6637fc04184f5106620447748073015a1e92126c19f057e29a41388657001609d413987ac833f0afc53482bf033e232c40183e704c61fbc4058e451e821e7a0cfc19f1e820afc131887f022a0fb446589ab010619b43018232833f093415f88cb02d2067c4f98a0518aa1c9a0cfc2bf02d23d0408b88cb049a067c62d8a6913ee0944504419f9136224c0cf825186be171a126c2bf11960c2c0358c55022e0fb4119c713025107a613b81e8844f1b74005875a84332f440d88ca0841309dc0fec29503d318ac2038d831b9e0eec1dc8a8683cb2854005883e83b720f40058a12810b021476541d198b6226a0e6c3b11d6906d6130851303c9063629a8289045e127c57f835b0a2634a207fc0ff061105ee1fa838880e703e4039402b805605c621483c9029210b42078537125214ca009c27b002608b208ec82b001627fa084ca11001620ea034c89d00161eaa02fca1513ea26c45088a0713fe047444e402b84fe00aa026c0df04cd00ae0a38755005601342cb800b0fee1ea4774883c809b00ac02685991421013601584170b2e201c0da8010805716640e682690056042402f80750b2e3a3c005804d0fd620fc41181710f82205c13b823106ba123c14880690c5e20ac57d802f10623b541d982e0809b3a3c0058dd1031a05ec3cb87a1009a1e8a0c6c00b104a1f0c40c804d897e0d74247804d1d7d05ee0a48e8f0a7609dc0bd836d005e109c1e583e503a205e43578dcf031a160a0e8c00b0fc21edc02a82310a0a0a4470c84d682f714ec005817b004205e43f187b90d7608c470f417b80161f8440d87b709b608c414b4171801605c2015c1cd082e05ec2a98595002200aa0bdc1491d1e042403a81cd02f620243ee87fd0ffe165c405853b02f2042c35780ed0c9e2a943568803005e20020e6c597028e073400581b50b3220fc3d58ee91c221fe20e6c1b50212017c0e680751d1e05242cc88f913d227d4247835d1b56191a0e6c599034a281a0dac1a502921bf45a241a587f62cea0cfc89700161e920cbc89100161e820c6c4d90b0d047608c811c82ff0d0c19b402b8b32202200ec01d005505ee20b85970021013663a804d001605e460987ed0a0a20ca026c4bf18ea01343258c75063105e625f817e82e337443d541098292043a069c0ed021901961a483cb084d007600e81ad03562fc2015cd07179a06c464e401d99aa06bc5de4005870e2e1c00e800b18060a746a880051aae0b6c0158d5d068213b4032402b838606f46738d03031a00aa002c29d1aa2300c0bc8d5d068200140bd8b87009e007400580d313fa1d4c4fd835f1df227b40b88ce7036e06fc0848d031402102462d806f112905c600e800b11e205c45c34179800a120c6f784a90a9e37f421c891f09cd01964f38d7113f900ae16d847f009e00140bc85d10bf62fb416185b7199a00ac03240998132065a0cccbfd03562fe20c3c1871671))) (q (ReplayFast.packedGroup 6 0x8243cd41a187d23cda0c1c1ef0a91042e0ab810a80370dfc00d415982b2060a0afc9e10016203a0adc817001627a20a8c20f1cc104c6253807b0345042e2418204820f042c351402d826200b408381f6826300b4021815102622e3c06a8c2c82a300b40a882c316a606f4098815b025e32ac2758ca882b706240db8c8882a300b40708c2c807f11b401f4107820e30b2016c043002f07fc0f881a903ee005c0628bff042a07bc16f82330a8e04c435581ad02a233b42b5824b02be06f401480d107c60c7c6918d1d16e200b468f41518ade38ac085c40308a5005e0f881ff0352042c0d880171a4104e609c81ff03e22bda09ccacd03ea2ad2085c2d5021504c60d48017802e0b7c0d44113960e07e455b410b976207d45df406d80b60a443cb806d0f6501ae005806b1405040e1af8359056e040a057c2dd001602ba081cceb06b227b2036c06d046a08ca07dc5931bf2246a036c0fb0922002c036802b01f620e413b802b0016016c3de823104f634cc021805b01860b7c0ad85651966122c29a408f9e3608aa036c0fb092201b400582090f8501b607d80a3048601b4005805b046204e441f80430a8e056c08186331bfe020c41983790806088c6b58ec505de2adc01485e680db154c07d800b00b6030c015810b00da044c24887c30b3608c429b808f16162c24235882d15363c8425041138aa600ac29984910b35042e2a9802b0af61c7c6e4406d8016030c015806d107903ee08580fb00161fec12881fc8207399402d40fb801600ac3fa40f5862e37b2077c48f09f1016e02d802b01860a3a02dc0f504f6030c07d81031e8204c4077805b1302020c336860306a21caa02dc13101ea044c051844105be010c1118ec5017215a402d80d5053d04c60818f4101de04541f680fb018600ac16f81310e0e0a6407681290c0619b427a841f12f6389c6be826a826303ec061898102063d0407780830dfe19b2081c0c301f61f7207ac0fb018603d4081810b130e316c3ee410b923e089a081c0c301f625d203ec53d023209cc1f583b101063c3c23b866b1b06188c3318c61047208ec03e810302a215e46b440fb81f604c407a40fb8186002c07780fb0fb6089c14c810b123e1fb2085c00b0c7e39141af836107ce1f843ef8e270fc903ee061800b01f61fb410480ee81f71bac16f40f78dd61faa07acf4101df030c436800b0f3503ae3ed800b12e9037613e825c815f02bc4138357102502be1b08359101d012e0a980230652012c19a408b83b60374403808b135e042c7a081d08117037407a88070022037407a8985100e03bc50881db0556105c7a087450b36226c5028115002614cc08985371e3a127c28185110cb603ac18180f701f6008c18c81a7011a02bc04540ef81ba03d44c28807034a140c28d8a0501de06820d2c0f5007a14ca0d0c0dd140a1a0c08540f583b603744038f411136042c62d81a081bb076c155800b0216069406e82170fee002c07a87a91c8a0f941f38b3b105d085e0ed81a51c2203720eec51d02570774110821f008e04aa0d2c00b04ea09dc3fb8e310f5103760ed810b01ba002c14981e90689037614c800b01b9068670889ae830306841d085e501da1abc131417183020c32091c82f00162812085c12d0bf2052474781090246284c40389f30a7600440d28a05021e042c03a80ed13ce2a2c32e86b51cda010a091c00b107a048c01e8170824717e40848e8f0016208429d8149034a20bc08580ed02462054545865d0d6a3b0c021417f84f604fc075c27b166500f614c82a9007a105c2cb8011100e20f413b802b025e08c46938ee904f61fda01ec2a90692164c036800b025a042414c811509fe28141bc83a30b5e1954162803d076a279c32d85d701da27f410b872b04e217542c8864f0492136427089f2807b002c0968109022a13fc5028e8b0cda180c39580ed021a084c4d7822708ee140c01e406d825a04241f58299100e01b441782130fee1a8406ec2310f7d01b609683eb053216bc3488e790762020c282853d01da19b43fb849b18ea042c32d80eb070a15540868815054612f406e806d076e05fc41043498552166c096829906961c1c1a4800b1df50d2e09680ed06920a6400583ed0e562b0c3018a050cda0a84201851b083e14d42188137094227cc6be8cea8693201c104883c85530aa47a0889a868b201c154c34500161ea400586df050e0aa21a2c00b02861ea21a1cb350b650b461688c93193e07d464a433983123aa20b1cea102c5081625a83028257081409540f1840a03c214ac20505290636102818c855308141544207840a081a199c2050e6101be102806e865308141a140b1840a02c207ac20501e90c761028d18827f081409f4117840a045a18cc2051b590c5e10284de862b08142a2430d840a2d02184c20511a10c1e1028550860b08146b24303840a1152011c205004508663298bc1035a086217dc0d1021d0be619d80d9066504f6068813c82ff08140bf42ef805615a42cd42ed83de0042174c1bd04990b9616984a085bb3be44f289fb06ae282a148c02b00160b7447a88f3052223b216ec02b001623d4005806b1586211a10ac2dd042a2b2a16ec1f103fe2bd216ac2d517ba07e45e942d583e207fc5eb42d185a233cc0f88cec85a307fc0fc8ce8859707fc1018c1e8593335c0d78bbe858f) (q (ReplayFast.packedGroup 6 0x40cc4037800202ca00dc0430002026a00ac2fd09c5001648f808b0bf2000400280430036005454c80e1026900560008005003609342b180eb0d1e06a407380150082131c0c18049088e040400fc1370a690056000804301d6006c12685630d1e06a4073834d006a247c20280af05a610740808075004a1d9401d8187021e0eb400a80cb04a606641a0804f00c616c42e280a700f601dc5e4401b800203ac00d85470a8615740c1401b8002006c02180d9006e247c202850d0182011200dc563064a0cac2af84cf01d616bc06880d5003e104405b8c9706520eac00d811a803f0cac2d7801f015e042a00fc32f0656157c2b1809d013e04ec1798305059a007a002c00100862f5406a8e750009042e0008c66806b000401a40eb8002010c08580c501aa167c000832b01d6319a085c001008604d406580e101d62a6200dc0010036039460c4005800200140688bd481d70a6413f80eb06c20d641b2897a820f00045ea409b8136093207dc00102690376472800b0f61031e0008d40818313bc04740b3823e037204bc3410181024e16b83131aee3c92047c001020e000407d8c01012e023c12681b719ca06f46ac8cc717ce01dc0c285cb0165023e00080b30002031c5c08001069a023c04b8be701f630046c78d47066e0c4c16b88ef0016024a063c001018d023e000808f020f031c5c0408f8002023c67e81b719ca0624695408f8002041c6a9819b012e023a083c001034902ce0598d4c812f000404b40fb8002052a078c00b1019031e06d8c6a8133000404c40c38a4a0c32055c0011aa102a60008c6880c3000403040a3800231c2047c001004e0932036c0010009009e036871d090a122c0ae8027075d01b6245846f00e605b202dc2ff05f1007600e8b5d00b61bd45aa405b83260e7a020c4050a8e16bc26380491e4e081a015c4af0056381429a402b88e200a625784d080030b7c014856d0a36030c0b58001005608cc0218245047e10bc06a8218805b2b0c479402b9c1608ca014c0010a6500260548009015500765ae81910315000616f8565000214d200bc3730d250006119852d014601b401580fb05de166c2b08001002e08fc6f340178086140408580170059000601580fb0b3615842b582ef0a5a028c0368001011e08a40458043020e08d4122824700b6007453380c3008200a200ec01d09d6067c0d7405b818616bc02d81131936335c5628cd50402129c60880e700522eec03c81a30c0e362c2da80f10092040406381d304ce2102078c5af1ad6333c378803306122d7c19c8c911082070416980f117f500a615a80291ad5044e02d81ff1a1206ac0fe80d503f1041e02d8139048a0a7c0838ac703fe2cc2083c3d507a2041c56484eb01b20b1a083c1ff035a2bb2047c0a30a5a03ec177802b0b360004021808f048a00b2047c0431c2600b610285e68003010c11f8241002e179c08380d50001005e02d82d1011e00b400b8205059103ee036852d0b5e049a051c0c30915023e09c811315e501b6105843f018601b41148a550e2101b6061803d093e082c236846b08d211bc04780a30382385c021805b00560b7c07d85cf0dfa038406a806d066e06bc2f3823113be0954402420b84f608ca102c0d505f507e664281ff187507d61d18ec8805b07fc0fa802c835f168c0fc81b1035d07f65e781ad17e507e65dc8bef035a2f2a0fbc8f500161ef2083c54700b6030c5828b03197215942b58d39059607e4687824501ce091c2f38029020e1b9474341f19a0206ac5f5415b823a0d5c0ad41b59c3a0a0c0618257036a148429a833d08d2035417441ed8a8e12da0dcc25b0372097a0cacd8f066d062e0c5819516a106be64c81af177103c6027806280ab1b8c0058760804f009c068802714f607c4086402786f205646c38027008e0f5c1e4833b00aa03c40cfc0df01c2043a078c20b14ea29e41888a76808f05e418d810c804f0de41bf81f7008e07dc1bc81591b0e067c0788211004d03c60fb81ed033e0de40ac8d8702a60f6c013847901e1011e023820f020107de115871111a6056429a84870e3907c64698534833f067c08641599b1e07f40f8821b041e14d4237815883e304340f88479152907c60f883ab14f6034417a41f183fa030c1d581f103ee0bca0f8c31b03fa07c40618379040a015458a820d14e108160fe80c3004d07f61d58acf09160bd20fbc0e1154107c61b883ab05e62a9c17841db982a06ac607402d99462ad401640e981d20394110411b83b61a7c08d84d30abe36da0edc567066213520e8c4ef09da35620d2c1951a5506660cc8b9682f7157c08d417988ea011c0b640f78fba03ae14c8179001603dc3f380eb123a1faa075c00b034a05e427287e301ee1f9c7a0879b00b6165c35985cd01d61f8408c8b1f02f503de0bc800b03a219dc46781db0fb603dc0058179034a1364272804301ae1f8a0edcf4100161a1c3cd41d18b5e020c27a81a10fca1f7c12487e0834b05e41d18c7682f3002c0d2800b0fce0a643f6817909b2136c3f180bd06da0524032417980161fb40e887eb0a761f9c14c8f410f3609dc2c186c118ea3a3c0bc87e083a3002c3f382990fda3d043cd81d10fc6136c16086950b3225842e6834d0fc22e4402141d180161f9c7a0879b0fda074477480ea83a30ffc2cc8369002506963f6800b1e82) (ReplayFast.packedGroup 6 0x22c1d1803d00de1cd42c5806d09b2036c02b406f807a031c04583a304e2163200dc08b0e6a006c4038f4111360214096830b055601d4124806b0762034c71b401b8016006c3d48085055601ba00dc00b00361fdc06b808a803704b400d808a810b0214045800b01721fdc06bc1670bea00f205cc08b0026021400587a9025a006e1558449021215046f68f3f0b26143c28c89210035021605c801101160a2440382810212021401e86e8810b04b41da8435135e1c4c04240b9900e022c70e89af011604b400883b5082631dc1448f0107b21504084808501da3cea04cc725045900de410800b13e500b66c8802d02ba1a92016c37902b2361a015c0750021008604c82f70021004e145841304b2004c2c883d904d1004e12c81cf0516104c0a083db04d10046009802b0021004e00980110016206439a8021005a205c01b8e531c3a035c0af4037805a004400588170fe2004c40c873500421c6c2248196805b004c008800b123e2062015c00b1029004e008802b002637340cb827704f6052a015c01100161fc400882750026052c1438036802700440098021001600b43f88e310412065a009c011001600b43f880130056065c13b80b904f6031a05cc599002500ae008800b005a00ac3f8401380260044005802d0fe209ec0058e11003e011407b40138022002c01687f10026008413b8147032d004e2bd84170b36004a016c011001609d405c8021005a1b4440b40b9828a00dc008402d802200b40a280379dd2065a016c011001600b440884030542146c29a8431094100b60108ead1e82065a015c547023e19240dd8036802300b439a84170ffa0044016857f005622440a3802c805727a401684170ffa1cd44f582ed12f6010c0c089e70056269a016c021005a27ac7a081970ffa316c4d38013005a27ac7a0819700421ff42cd8c5b134e382c0ee81e712f602e456189e2805b1d344f387fd1e82065c08a802101ea0a244f4822903aa00b44f181cd010618dc336897b1ba605fc4d3402d851208b4209837901fa07d40bb402193ca002c409401f803e19dc467802d001603e409480dd02421f0a00fc12f02520374016800b01f21f0c01081f71e8207ac0418e450f760fa4150851b003e1eda097c02d001603e43e1812901ba00840fb87c107d639147a08796825309ec016800b025238bc3cb4129805a002c07c87c3004208240fb40f9804204bc016800b03ee03e43dc891f0f8204a470e80d789b2035c0214129804207dc016800b123e1f0406e84490e361e5a07cc02d001600840fb828d1ca638ec0f580dd08921f02016c02d123e23e4153802103ee1ecc7a08847005a04bc0d0866d18ea180c3358623022a04a447983b10b4a238406780dd0a7a14bc144821c819f153414181d9036a078c07c80cf027d04a647c82a7004207dc016812f034219b463a812911de2be410988e4825323e4153802103ee1ecc7a08847005a04bc0d0866d0c0604541f6824911da0ed409481df01da23941a78e088343020c0d084f511e623bc12488ec82ff14f4301862518ea14bc11e402d80423d0442381f70f660fb447d8e4511ca0a9c70888e1005a01c670581e704f6110405c821502fe01c41c04215879a0c1c2cd84648173151c05c817e804317e47478020805705a4260802b011d008610a800b11f208c4477812f004223c405d8847042a0454118800b11f214ec76e804284630854005873511f5085611883ff0b3204cc3dd82390f6e08541ba87b484730acc118421585a60c2c1528239042908c61188e8f0f6d08c609787c1061612fc26a808e81f7038407d40f193be0d7c1b080f0815f0b74057800b102a20a41aa812c808b08c4022424b8ff23ab44184247887a1112052c6790d49000600080a4848b000412941db8002076a0aac00102a907c600081f0837300040dc416180020582040c0010101074600081d0830f00040c3417f800205fa11bc001046d090e00082e88073000401c40578002015a050c0010141090600086f6847f00047a4413f800204fa11dc001176d08e60008cf48467000430a422b80022962113c001153108960008bc284470004646422180022aea10fc00114e5086e0008ad2843300045f2421780022f8210ac0011a91083e0008b7a841b000467b420b80023192103c0011a8908060008ce283ff00042bb41fd800215d20fcc001170506be0008be8835b000455c41a9800233220d2c001176906660008cc083230004126418b800230c20c4c0011735060e0008adc82d700045a1414b8002318a09dc00116d904e60008a5a826f000452e413580022de2093c0011709046e0008cca822f00045f1411380022ce2082c001174904060008cc281d7000462240e780022d8a060c001169502de0008bf88167000466e40b18002340204fc00119dd02760008b688137000459f407b80022f62031c00116e501160008d2680471304047401b80020c541828e22800b001428e8533000a147414b80010b26022c2cc80050a3a05740218205006a16bc112801b098e03e401180e1153216ac1d78eff015d008e002851d044a03e42d780cf00460c0408285aa8037001428e82250092006c2af83270b5e133402280b1002a045a022c0010086081400d83271532001428e84cd0b5e164c04585990abe02bc29a849d022d01060008d4a8077)))) (q (q (ReplayFast.packedGroup 6 0x283400cc3ed09b2099400f40138012002c4fa8b770012002c39a8a0d002204241b083ed076a13f43378afb140e1a244a080ed003e123c78482e0801f052400740038e12000c0b4400f867e00240058f3d1232043c007804d00bd003e02c86fc8013003c0048f3d00d10026009811d021200240f284db001e20241608695003e2364008815b0e79004e08480130e6a20dc40480b5051a1394008806909ea19dc4678e1d0d0e1fe2009c1e50212003c40480bf00d209dc00980bd001e0db448c842700ca208c1e58b2900220d740e38c728027166c051400f829220dc007801100260d8441d4013803e052441b800903ca20240a1806903d209dc31f87f91c22004a007c00f00d200240f28149106e007c00c8b771c22092a00cc00903ca20240a4883703d209dc009ce3f01ed003e00481e51012003c07b8287045a0704339803d0ff1003e02a80ac80130154209800900d20a2c009800f1ace0c741ec854b0746030c29a400f83860962004c8090512007c39a883709221fe408c8273008a03dc5bb883107ce3aaa003c0db0001000e09581a702e1000610280190002000c285800f004a009c01a8199016e001c0048021044e11a4019824505ae01dc027809704de1722004c003000e00b40124007800600d4007803b006e12f40cd81b30c1a1a5c25781b7003e007400480068077003c25780250002009c0018035016e01dc00c81990a1600840808e0505ae0c4c0428011037a020c0d48563012e046c2e48463128d00d600f8035000606dc0504035804a06ac0008035031e027a01ac0250002009c001803b0356006410684670a16024c113802d81c208fa013c0cd000606ec0e482450382009400080190a16089c016819904460b5c0508051004d00b60d5802d041a0c4c0b240339b4200146d740258002000c0d2801f031e01ea007c0010032000c047800f006a00e40478191006605bc136865905ae0c441b18024806b000c01a403383760202013c19d1d51003e10b81b10331000e0018179021900261a6837101de0042001c00100060064013808f004200240078217040217b4103400f81c2003c054842101d5003e10c806704490026070806e800706dc001800901c20182004c019004e0082001c1790006038408840039d1211d40b68019004201cc42040018032044c0248001030e02740a9847500f2003c07381791d1205ac0f781c303f2129c0df81c1026a026c0198211024e014c2e48607026208d406080e10042000c4208341063a35c44d4800880a705ac00c820f04da216c18980568067027409d80e3046e068c30485a703ad003e024809d0002061c089800f0276014c019817902d500ce09384fb0032083c2318475053600cc07181fb00d60e0c185809101e636842e981f9094e0532029c00f0276044c024809d00f2053c0c38019041e0a6c01988d302d6018c07181f300ba014c04d80cb018101762d485fb0c2e3a440be400f8092061c00c800f0422122c02e400f8092061c000815102d605cc23a809d0032083c0898137027201ac18583131b42000c07080cd09aa134c042869f03a605b4127800f162e0492035c019041e049c1c1807908ea00cc42d86390c8617142e180950182038406580210006026c2458053014e00dc0b68357068200440fc80ff1b4236bc03585991ad901260dd809b036e039c02981bd03f21204089807700921b14001405d8092008202bc003009303840604019840a0062012c1bd0049005e0368d6d002e361a00ccd8f006e00640478243004a13ac01c803581c20d0a012c1af036206a200cc05d004a00640248706803300dc239808909a600941bc805d010a081402b8d8f006a1a7c6d08935050a020c2b18e0301ca0064099826b01f6089a044c05d00ae009423982b902da001202ec057004a081423984d509a20c9c15682b900ba05b40c3405d8022363c123822705b6058202bc1b71b1e0172012c20508e600946c382bb064e0cb41908057036e0176050801e80af00441138005030e0b6c191824702c100b605981ab044900961028473005a0c9c1758d9b18423694012805701c2062a02bc4d5010a2ba40c381611b420b4c22e819300ae062406680830076158c02781f10406058a02bc24502c211f40c384d505a6076c0d580570162158c0834057832611745c684970be500d610f818303560882016c20508e6031c19680b9019e0174016801f006a06dc11980570d4900d60168035000a3af202ec0d307aa0f6c23980c7065a02e406780d701ba00140ab8089066606dc02e40dd840a11cc0698037005236bc113824509da058417183d51ce5035e06781bb019600146c08daf0b3607142c840d388e6031c158816c819f0f641e983e102f500d601680350d49031e10284731b4213542698ae91b4a12b411387c9006e258404540b9884a01b2045c103057d02161ff856700d9020e1ba806c80fb10140f681fe80df030405482d90415015e0d68139030a086a01ec275050e011400f4037811600dc2c9808b006e015c4954037855200f4155808b019e01bc403808b0e6a04b401e801b006e04241fa89af16ee048c1bb8083076219ac3368f0f081a180c1878e5a80df00f4037800b01161cd4096803d03de042400d80370556020c3368c7500fa033c3fb407d9b8e01f2037cb770245015e144808a807b) (q (ReplayFast.packedGroup 4 0x941ef8027001600741a685ab005e00b4057402f9b0e14a46c8402d800a06f44a44027800e39d2006c00d004b000400e834d01a2036c0128d93015d009620880a5098d00361ef801d069a003400281bd12922584057400d804a0f7c00e834d0012009c06a82cf01d2012c0068919015d009e1ef834d1b1e16aa012c3df07aa0f6c004834d00fe021c2d58d8f0009007603a80008033054c0ab800480130f2c20283ff001200dc0458b2900270044078835d05790026004800f81be0002004c00f001202340aa803900022a9c01b81bd0475003e2b380aa8017034400040098012035406c810a80130414070811680070024005800f002607945068f4100d20fb472289b100aa000c70580710b360f0a007c013001e006400e81c91ade0f2c0e5401d803202f46b9400f801e047200cc019023a0524004800b005e007437e89b0803b006408e80bb00d20db4008810900260794004800b04f23a3c4fa802f0292281c21383cb017a25241a384d9058a3b7c361801f15f6123c1304019801e004e00983a30012002c39a8a0d18ee042400e80190021007639a8009001628341f6801307463b2408e810906b2107c33686031e8214e4034401380aa004c14481e1052a14840c640138512004c2098f01003a02642c8401d80220424004800b0e6a) (ReplayFast.packedGroup 3 0xa7200dc005005100660028dae802f00142684015800a1352009c00505cd0046002854e801f0abc008400d800a010a004c36f002100160008005001e036c0854005800a00741a6803712c2004a002c00d002a00140de8009001609040e8801a80130d34006822f000a01f400e8009005e11e419b805b0062390c52f82110371001600a834d001a00146c7813d004100561a6800d045e00540028a7b03290056004807d03da14b40fe400d899e006400e834d001200340678315002e0354062842b002a02ba00bc00d004a0d343918009099e033c1ee801d015e00b418d8016804b003400484cf019e009a006c00d0ac6))) (q (ReplayFast.packedGroup 2 0x406d80c9063624640158009800a000c247801d008205841ab81bd1e2205d2003c043004a11a400982e5001a0ff40038008801b00940088469002e12ac00d800d008e009c63b859a804f002c08340258086002c19b8d8f045600fc0004021806e11cc6c7801b048a0584276822680130024213401d87d6) (q (ReplayFast.packedGroup 1 0x140018001006e00540114001833e010c00580430002010c0068d8f006e007c00380db01922464004800f06860064010400d803e00dc0218007066e) (ReplayFast.packedGroup 0 0x86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21641 : (runProg 6 (evenMask 217) (s21641,get4 s21641 0) p21641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h30 h64 h72 h76 h78 h87 h88 h91 h92 h96 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u72 Z1230 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 Z1233 72) 87) 88)
  have u120 := (R u88 (R u87 (R u72 Z1237 72) 87) 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s21641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5150 u78 78) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1323,(R Z5773 u96 96),Z1323,Z1323⟩,⟨(R u109 Z2360 109),(R Z7141 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3514⟩,⟨⟨(R u65 Z226 65),Z5259,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1612 87),Z6118,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2588 49),(R Z7388 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3799⟩,⟨⟨(R Z510 u78 78),(R Z5396 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u109 Z1925 109),(R Z6552 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2942 u123 123),(R Z7603 u30 30),(R Z2942 u123 123),(R Z2942 u123 123)⟩,Z4246⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z5611 u96 96),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2155,(R Z6852 u30 30),Z2155,Z2155⟩,(R Z3234 u64 64),Z4692⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5168 u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1356 u92 92),Z5817,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7255 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3585⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5278,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6258 u16 16) u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7422 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3843⟩,⟨⟨(R u109 Z663 109),(R Z5438 u86 86),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1975,(R (R Z6598 u30 30) u64 64),Z1975,Z1975⟩,⟨(R u124 Z2987 124),Z7728,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R (R Z4330 u86 86) u96 96)⟩,⟨⟨Z1067,(R Z5648 u120 120),Z1067,Z1067⟩,⟨(R u43 Z2221 43),(R Z6919 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3319,(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5193 u84 84) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1494,Z5856,Z1494,Z1494⟩,⟨(R u113 Z2509 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩,⟨⟨(R u72 Z380 72),Z5305,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1781,Z6328,Z1781,Z1781⟩,⟨Z2749,(R Z7454 u30 30),Z2749,Z2749⟩,Z3882⟩,⟨⟨(R Z776 u75 75),(R (R Z5467 u86 86) u96 96),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z2006,Z6742,Z2006,Z2006⟩,⟨(R u109 Z3134 109),(R (R Z7775 u30 30) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩,Z4530⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z5731,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u45 Z2310 45),(R Z6945 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3378,(R (R Z5086 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5216 u86 86),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1518,Z6008,Z1518,Z1518⟩,⟨(R u49 Z2529 49),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3716⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R Z5342 u84 84) u96 96),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1863,Z6430,Z1863,Z1863⟩,⟨(R u87 Z2831 87),(R Z7526 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R (R Z4176 u78 78) u120 120)⟩,⟨⟨Z906,(R Z5494 u86 86),Z906,Z906⟩,⟨Z2066,(R Z6796 u92 92),Z2066,Z2066⟩,⟨Z3188,Z7837,Z3188,Z3188⟩,(R Z4582 u96 96)⟩,⟨⟨(R u91 Z1284 91),(R Z5754 u96 96),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u109 Z2327 109),(R Z7002 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3460,(R Z5119 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5155 u78 78) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1338,(R Z5778 u96 96),Z1338,Z1338⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7179 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3522⟩,⟨⟨(R u65 Z239 65),Z5263,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6140,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2613 113),Z7400,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3813⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R Z5407 u84 84),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1939,(R (R Z6566 u64 64) u92 92),Z1939,Z1939⟩,⟨(R Z2970 u60 60),Z7628,(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4256 u84 84) u86 86)⟩,⟨⟨Z997,Z5624,Z997,Z997⟩,⟨Z2178,Z6857,Z2178,Z2178⟩,Z3246,Z4705⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5174 u78 78) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),Z5826,(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨(R Z2484 u108 108),(R Z7293 u16 16),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3613⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z5285,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1755,(R Z6284 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2708 113),Z7440,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3861⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5454 u86 86) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1982,Z6648,Z1982,Z1982⟩,⟨Z2991,(R (R Z7735 u30 30) u92 92),Z2991,Z2991⟩,(R Z4344 u86 86)⟩,⟨⟨(R Z1093 u86 86),(R Z5710 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z2225 43),(R Z6927 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3325,(R (R Z5069 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5200 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1499,(R Z5864 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2513 113),(R Z7321 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3654⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5312,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u107 Z1815 107),Z6340,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2757,(R Z7458 u30 30),Z2757,Z2757⟩,Z3886⟩,⟨⟨(R u76 (R u72 Z821 72) 76),(R (R Z5472 u86 86) u96 96),(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z2046,(R Z6766 u16 16),Z2046,Z2046⟩,⟨(R u109 Z3143 109),(R (R Z7781 u30 30) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩,Z4550⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z5737,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 Z2314 109),(R Z6962 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385,(R (R (R Z5092 u78 78) u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z5221 u86 86),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z6040 u16 16),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2549 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩,⟨⟨(R u65 Z449 65),(R Z5371 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1873,Z6440,Z1873,Z1873⟩,⟨Z2841,(R Z7578 u92 92),Z2841,Z2841⟩,(R Z4192 u84 84)⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z5499 u86 86) u120 120),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2080,(R Z6809 u30 30),Z2080,Z2080⟩,Z3199,Z4628⟩,⟨⟨(R u91 Z1293 91),(R Z5759 u96 96),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 Z2331 45),(R Z7006 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3488,(R (R Z5123 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5159 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1342,(R (R Z5784 u96 96) u120 120),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7198,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3553⟩,⟨⟨Z267,(R Z5268 u96 96),Z267,Z267⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z6234 u16 16),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R Z2649 u60 60),Z7407,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3823⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R Z5413 u84 84) u120 120),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1955,(R Z6576 u30 30),Z1955,Z1955⟩,⟨(R u124 Z2975 124),(R Z7695 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4296 u84 84)⟩,⟨⟨Z1004,Z5637,Z1004,Z1004⟩,⟨(R Z2203 u108 108),Z6871,(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R Z3263 u123 123),(R Z4718 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5181 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1424,Z5831,Z1424,Z1424⟩,⟨(R u49 Z2493 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3617⟩,⟨⟨(R u72 Z330 72),Z5291,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1770,Z6300,Z1770,Z1770⟩,⟨(R u113 Z2718 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3874⟩,⟨⟨Z724,(R Z5458 u86 86),Z724,Z724⟩,⟨Z1989,Z6696,Z1989,Z1989⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R Z7742 u92 92),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,(R Z4364 u86 86)⟩,⟨⟨Z1114,(R Z5715 u96 96),Z1114,Z1114⟩,⟨(R u43 Z2243 43),Z6935,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3351,(R (R Z5077 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5204 u84 84) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1506,(R Z5890 u16 16),Z1506,Z1506⟩,⟨(R u113 Z2518 113),(R Z7328 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3682⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5318 u84 84) u86 86),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1833,Z6350,Z1833,Z1833⟩,⟨(R (R Z2782 u86 86) u120 120),Z7475,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5480 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2051,Z6779,Z2051,Z2051⟩,⟨(R u109 Z3151 109),(R (R Z7786 u30 30) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩,(R Z4560 u96 96)⟩,⟨⟨(R u87 Z1194 87),Z5742,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z2319 109),(R Z6970 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3418,(R (R Z5096 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z5239,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1572,(R Z6066 u30 30),Z1572,Z1572⟩,⟨(R u113 Z2553 113),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3761⟩,⟨⟨(R Z483 u12 12),(R (R Z5375 u84 84) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1884 u108 108),(R Z6448 u64 64),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R Z2861 u64 64),(R Z7593 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4212⟩,⟨⟨(R Z934 u86 86),(R (R Z5505 u86 86) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u72 Z2088 72),Z6837,(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z3206,Z4652⟩,⟨⟨Z1309,(R Z5763 u96 96),Z1309,Z1309⟩,⟨(R u45 Z2335 45),Z7031,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3495,(R Z5139 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5164 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1352,Z5790,Z1352,Z1352⟩,⟨(R Z2456 u64 64),(R Z7239 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3564⟩,⟨⟨Z272,(R Z5272 u96 96),Z272,Z272⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6244 u16 16),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2653 u60 60),Z7417,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3829⟩,⟨⟨(R u45 Z634 45),(R (R Z5433 u86 86) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1964,(R Z6592 u30 30),Z1964,Z1964⟩,⟨(R u124 Z2983 124),(R Z7703 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4318 u86 86)⟩,⟨⟨(R Z1012 u24 24),Z5642,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u43 Z2212 43),(R Z6901 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z3302 124),(R (R Z5058 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5186 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1489 u30 30),Z5846,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2505 49),(R Z7302 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R Z5299 u120 120),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1775,(R Z6314 u30 30),Z1775,Z1775⟩,⟨(R u113 Z2726 113),(R Z7449 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3878⟩,⟨⟨(R Z749 u16 16),(R Z5463 u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1993,(R Z6722 u30 30),Z1993,Z1993⟩,⟨Z3105,(R Z7764 u92 92),Z3105,Z3105⟩,(R Z4456 u120 120)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z5724,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u45 Z2300 45),Z6940,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3359,(R (R Z5081 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5211 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1514,(R Z5992 u92 92),Z1514,Z1514⟩,⟨(R u49 Z2523 49),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3691⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5322 u84 84) u86 86),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1853,(R Z6410 u92 92),Z1853,Z1853⟩,⟨Z2787,(R Z7485 u64 64),Z2787,Z2787⟩,(R Z4168 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5486 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2057,Z6786,Z2057,Z2057⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7791 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩,(R Z4570 u96 96)⟩,⟨⟨(R Z1278 u27 27),(R Z5748 u120 120),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2323 109),(R (R Z6992 u30 30) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3454,(R (R Z5101 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5243 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1588,Z6086,Z1588,Z1588⟩,⟨(R u113 Z2557 113),(R Z7379 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3767⟩,⟨⟨(R u76 Z499 76),(R (R Z5380 u84 84) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1890,(R (R Z6536 u30 30) u92 92),Z1890,Z1890⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7599 u30 30),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4228⟩,⟨⟨(R Z959 u23 23),Z5607,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6848 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3210,Z4674⟩,⟨⟨Z1316,(R Z5768 u96 96),Z1316,Z1316⟩,⟨(R u45 Z2339 45),(R Z7073 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3501,(R Z5146 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5151 u78 78) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1327,(R Z5774 u96 96),Z1327,Z1327⟩,⟨(R u109 Z2361 109),(R (R Z7144 u30 30) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3517⟩,⟨⟨(R u65 Z227 65),Z5260,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1613 87),Z6120,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2602 113),(R Z7392 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3800⟩,⟨⟨(R u43 Z525 43),(R Z5403 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u109 Z1930 109),(R Z6554 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2946,(R (R Z7604 u30 30) u64 64),Z2946,Z2946⟩,Z4248⟩,⟨⟨Z991,(R Z5612 u96 96),Z991,Z991⟩,⟨Z2175,(R Z6853 u30 30),Z2175,Z2175⟩,(R Z3235 u64 64),(R Z4694 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5170 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1357 u92 92),Z5821,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2481,(R Z7257 u30 30),Z2481,Z2481⟩,Z3589⟩,⟨⟨Z300,Z5279,Z300,Z300⟩,⟨Z1731,(R (R Z6260 u16 16) u30 30),Z1731,Z1731⟩,⟨(R u49 Z2682 49),(R Z7434 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3847⟩,⟨⟨(R u109 Z664 109),(R (R Z5439 u86 86) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1976,(R (R Z6600 u30 30) u64 64),Z1976,Z1976⟩,⟨(R u124 Z2988 124),Z7730,(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R (R Z4332 u86 86) u96 96)⟩,⟨⟨(R Z1068 u23 23),(R Z5649 u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z2222 43),(R Z6921 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3321,(R Z5065 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5195 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1495,(R Z5858 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2510 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩,⟨⟨(R u72 Z381 72),Z5306,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1782,Z6332,Z1782,Z1782⟩,⟨Z2750,(R Z7455 u30 30),Z2750,Z2750⟩,Z3883⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R (R Z5468 u86 86) u96 96),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z2017,(R Z6755 u30 30),Z2017,Z2017⟩,⟨(R u109 Z3137 109),(R Z7776 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩,Z4532⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z5732,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u45 Z2311 45),(R Z6950 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3380,(R (R Z5087 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5217 u86 86),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1552,Z6012,Z1552,Z1552⟩,⟨(R u49 Z2530 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩,⟨⟨(R u1 Z414 1),(R Z5351 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1866,Z6434,Z1866,Z1866⟩,⟨(R u87 Z2832 87),(R Z7532 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩,(R Z4182 u78 78)⟩,⟨⟨Z907,(R (R Z5495 u86 86) u120 120),Z907,Z907⟩,⟨(R Z2072 u8 8),(R Z6797 u30 30),(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z3195,(R Z4584 u96 96)⟩,⟨⟨Z1286,(R Z5755 u96 96),Z1286,Z1286⟩,⟨(R u109 Z2328 109),(R Z7003 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462,(R Z5120 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5156 u78 78) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1339,(R (R Z5779 u96 96) u120 120),Z1339,Z1339⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7191,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3524⟩,⟨⟨Z244,(R Z5264 u120 120),Z244,Z244⟩,⟨(R u91 Z1617 91),(R Z6168 u64 64),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2617 113),(R Z7401 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3816⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R Z5408 u84 84) u120 120),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z1943,(R (R Z6568 u64 64) u92 92),Z1943,Z1943⟩,⟨Z2971,(R Z7629 u64 64),Z2971,Z2971⟩,(R Z4270 u84 84)⟩,⟨⟨Z998,Z5626,Z998,Z998⟩,⟨Z2200,Z6863,Z2200,Z2200⟩,(R Z3258 u123 123),Z4707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5176 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),Z5827,(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨Z2485,(R Z7294 u16 16),Z2485,Z2485⟩,Z3614⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z5286,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1756,(R Z6288 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2712 113),Z7441,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3866⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5455 u86 86),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1985,Z6658,Z1985,Z1985⟩,⟨Z2997,(R (R Z7737 u30 30) u92 92),Z2997,Z2997⟩,(R Z4350 u86 86)⟩,⟨⟨Z1101,(R Z5711 u96 96),Z1101,Z1101⟩,⟨(R u107 Z2232 107),(R Z6928 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3326,(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5201 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1500,(R Z5865 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R Z5314 u84 84) u86 86),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u107 Z1818 107),Z6342,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2759,(R Z7459 u30 30),Z2759,Z2759⟩,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5473 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2047,(R (R Z6770 u16 16) u30 30),Z2047,Z2047⟩,⟨(R u109 Z3145 109),(R Z7782 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩,Z4552⟩,⟨⟨(R u87 Z1186 87),Z5738,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z2315 109),Z6965,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3388,(R (R Z5093 u78 78) u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z5236,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),Z6044,(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2550 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩,⟨⟨(R Z455 u75 75),(R Z5372 u84 84),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1875,Z6442,Z1875,Z1875⟩,⟨Z2843,Z7584,Z2843,Z2843⟩,(R Z4194 u86 86)⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5501 u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u72 Z2082 72),Z6812,(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z3200,(R Z4636 u120 120)⟩,⟨⟨(R u91 Z1296 91),(R Z5760 u96 96),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 Z2332 45),(R Z7007 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3489,(R Z5125 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5160 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1343,(R (R Z5785 u96 96) u120 120),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7200,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3557⟩,⟨⟨(R Z268 u8 8),(R Z5269 u96 96),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6236 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2650 u60 60),Z7412,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3825⟩,⟨⟨Z618,(R (R Z5414 u84 84) u120 120),Z618,Z618⟩,⟨Z1956,(R Z6580 u30 30),Z1956,Z1956⟩,⟨(R u124 Z2976 124),(R (R Z7696 u64 64) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R (R Z4300 u84 84) u120 120)⟩,⟨⟨Z1005,Z5638,Z1005,Z1005⟩,⟨(R Z2204 u108 108),Z6872,(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R u124 Z3291 124),(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5182 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R Z5834 u120 120),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u49 Z2495 49),(R Z7299 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩,⟨⟨(R u72 Z331 72),Z5292,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1771,Z6306,Z1771,Z1771⟩,⟨(R u113 Z2719 113),(R Z7445 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩,⟨⟨(R Z746 u16 16),(R Z5459 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1990,(R Z6700 u64 64),Z1990,Z1990⟩,⟨(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R (R Z7747 u64 64) u92 92),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124)⟩,(R Z4368 u86 86)⟩,⟨⟨(R (R Z1117 u24 24) u30 30),(R Z5716 u96 96),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u43 Z2244 43),(R Z6936 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3352,(R (R (R Z5078 u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5206 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1507,Z5960,Z1507,Z1507⟩,⟨(R u113 Z2519 113),(R Z7330 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩,⟨⟨(R u72 Z392 72),(R (R Z5319 u84 84) u86 86),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1837,(R Z6366 u30 30),Z1837,Z1837⟩,⟨(R (R Z2783 u86 86) u120 120),Z7477,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(R Z4156 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5481 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2052,Z6782,Z2052,Z2052⟩,⟨Z3158,(R Z7787 u30 30),Z3158,Z3158⟩,(R Z4562 u96 96)⟩,⟨⟨(R u87 Z1200 87),(R Z5743 u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z2320 109),(R Z6982 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3420,(R (R Z5097 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5240,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1575,(R Z6068 u30 30),Z1575,Z1575⟩,⟨(R u113 Z2554 113),(R Z7371 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩,⟨⟨Z484,(R (R Z5376 u84 84) u96 96),Z484,Z484⟩,⟨(R Z1885 u108 108),(R Z6496 u92 92),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7595 u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,(R Z4216 u96 96)⟩,⟨⟨Z936,(R Z5508 u86 86),Z936,Z936⟩,⟨(R u72 Z2090 72),(R (R Z6839 u30 30) u92 92),(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z3207,Z4656⟩,⟨⟨Z1310,(R (R Z5764 u96 96) u120 120),Z1310,Z1310⟩,⟨(R u45 Z2336 45),Z7032,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3496,(R Z5142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5165 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,(R Z5803 u120 120),Z1353,Z1353⟩,⟨(R Z2457 u16 16),Z7246,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3566⟩,⟨⟨(R Z273 u8 8),(R (R Z5273 u96 96) u120 120),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6253 u16 16) u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2654 u60 60),Z7419,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3830⟩,⟨⟨(R u109 Z657 109),(R Z5434 u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1967,(R Z6594 u30 30),Z1967,Z1967⟩,⟨(R u124 Z2984 124),(R (R Z7704 u30 30) u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4320 u86 86)⟩,⟨⟨Z1042,(R Z5643 u120 120),Z1042,Z1042⟩,⟨(R u43 Z2213 43),(R Z6908 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3314 u96 96) u120 120),(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5188 u78 78) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1490 u30 30),(R Z5849 u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2506 113),(R Z7303 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨(R u72 Z335 72),Z5301,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1778,(R Z6316 u30 30),Z1778,Z1778⟩,⟨Z2731,(R Z7451 u92 92),Z2731,Z2731⟩,Z3879⟩,⟨⟨(R Z772 u75 75),(R (R Z5464 u86 86) u96 96),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1994,Z6724,Z1994,Z1994⟩,⟨(R u45 Z3108 45),(R (R Z7768 u64 64) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩,Z4468⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z5726,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u45 Z2301 45),Z6942,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3372,(R (R Z5082 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5212 u86 86) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1515,(R Z5994 u30 30),Z1515,Z1515⟩,⟨(R u49 Z2525 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R (R Z5323 u84 84) u86 86) u120 120),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1856,(R Z6414 u30 30),Z1856,Z1856⟩,⟨Z2795,(R Z7488 u64 64),Z2795,Z2795⟩,(R Z4170 u78 78)⟩,⟨⟨Z894,(R Z5487 u86 86),Z894,Z894⟩,⟨Z2060,Z6787,Z2060,Z2060⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7793 u30 30) u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩,(R Z4572 u96 96)⟩,⟨⟨Z1279,(R Z5749 u120 120),Z1279,Z1279⟩,⟨(R u109 Z2324 109),(R Z6997 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3455,(R Z5116 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5245,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6088,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2558 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3774⟩,⟨⟨(R u76 Z500 76),(R (R Z5381 u84 84) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u45 Z1892 45),(R Z6538 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2902 49),(R Z7600 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4232⟩,⟨⟨(R Z960 u27 27),(R Z5608 u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6849 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3211,Z4676⟩,⟨⟨Z1317,(R Z5769 u96 96),Z1317,Z1317⟩,⟨(R u109 Z2356 109),Z7078,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3505,(R Z5147 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5152 u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1328 u30 30),(R (R Z5775 u96 96) u120 120),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2363 109),(R Z7173 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3519⟩,⟨⟨(R u65 Z231 65),Z5261,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1614,(R Z6132 u92 92),Z1614,Z1614⟩,⟨(R u113 Z2604 113),(R Z7393 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3810⟩,⟨⟨(R u43 Z530 43),(R (R Z5404 u84 84) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u109 Z1931 109),(R Z6556 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2965,Z7619,Z2965,Z2965⟩,Z4252⟩,⟨⟨Z992,(R (R Z5613 u96 96) u120 120),Z992,Z992⟩,⟨Z2176,(R Z6854 u30 30),Z2176,Z2176⟩,(R Z3236 u64 64),(R Z4696 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5171 u78 78),Z35,Z35⟩,⟨(R Z1359 u92 92),Z5823,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2482 u108 108),(R Z7263 u30 30),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3591⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z5283,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1742,(R Z6264 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2688 49),(R Z7435 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3848⟩,⟨⟨(R Z665 u78 78),(R Z5441 u86 86),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1979,Z6630,Z1979,Z1979⟩,⟨Z2989,(R Z7732 u64 64),Z2989,Z2989⟩,(R Z4334 u86 86)⟩,⟨⟨(R u87 Z1082 87),Z5652,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u43 Z2223 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3322,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5197 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1497,(R Z5859 u120 120),Z1497,Z1497⟩,⟨(R u113 Z2511 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3652⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5308 u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1784,Z6334,Z1784,Z1784⟩,⟨Z2754,(R Z7456 u30 30),Z2754,Z2754⟩,Z3884⟩,⟨⟨(R u76 Z810 76),(R (R (R Z5469 u86 86) u96 96) u120 120),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2043,Z6758,Z2043,Z2043⟩,⟨(R u109 Z3139 109),(R Z7777 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩,Z4536⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z5733,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u45 Z2312 45),Z6960,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3382,(R (R Z5089 u78 78) u86 86)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5218 u86 86) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R Z6028 u64 64),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2531 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩,⟨⟨(R u65 Z437 65),(R (R Z5363 u84 84) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1869,Z6436,Z1869,Z1869⟩,⟨(R u87 Z2833 87),(R Z7535 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4184 u78 78)⟩,⟨⟨Z908,(R Z5497 u86 86),Z908,Z908⟩,⟨Z2076,Z6800,Z2076,Z2076⟩,Z3197,(R Z4588 u96 96)⟩,⟨⟨Z1287,(R Z5756 u96 96),Z1287,Z1287⟩,⟨Z2329,(R Z7004 u30 30),Z2329,Z2329⟩,Z3465,(R Z5121 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5157 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1340,(R Z5781 u96 96),Z1340,Z1340⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7192 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3528⟩,⟨⟨Z247,Z5266,Z247,Z247⟩,⟨(R u87 Z1618 87),Z6182,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2628,(R Z7402 u30 30),Z2628,Z2628⟩,Z3817⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R Z5410 u84 84),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z1947,(R Z6572 u30 30),Z1947,Z1947⟩,⟨(R Z2972 u60 60),(R (R Z7688 u30 30) u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩,(R (R Z4274 u84 84) u96 96)⟩,⟨⟨Z999,Z5631,Z999,Z999⟩,⟨Z2201,Z6869,Z2201,Z2201⟩,(R Z3260 u123 123),Z4708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5177 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R Z5828 u120 120),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨(R Z2486 u108 108),(R Z7296 u16 16),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3615⟩,⟨⟨(R u72 Z328 72),Z5287,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1768,(R (R Z6292 u16 16) u64 64),Z1768,Z1768⟩,⟨(R u113 Z2713 113),Z7442,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩,⟨⟨(R Z696 u30 30),(R Z5456 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1986,Z6664,Z1986,Z1986⟩,⟨(R u124 Z3089 124),(R (R Z7739 u30 30) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩,(R (R Z4356 u86 86) u120 120)⟩,⟨⟨Z1102,(R Z5712 u96 96),Z1102,Z1102⟩,⟨(R u107 Z2235 107),(R Z6929 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3328,(R Z5072 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5202 u84 84),Z87,Z87⟩,⟨Z1503,Z5868,Z1503,Z1503⟩,⟨(R u113 Z2516 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5316 u84 84) u86 86),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u107 Z1819 107),Z6344,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2768,(R (R Z7460 u30 30) u64 64),Z2768,Z2768⟩,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5477 u86 86) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2049,(R Z6773 u16 16),Z2049,Z2049⟩,⟨(R u109 Z3147 109),(R Z7783 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩,(R Z4554 u96 96)⟩,⟨⟨(R u87 Z1190 87),(R Z5739 u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2316 109),Z6968,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3390,(R (R Z5094 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5237 u96 96),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R (R Z1570 u78 78) u86 86),Z6050,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u113 Z2551 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩,⟨⟨Z459,(R (R Z5373 u84 84) u96 96),Z459,Z459⟩,⟨Z1879,Z6444,Z1879,Z1879⟩,⟨Z2846,Z7586,Z2846,Z2846⟩,(R Z4196 u86 86)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5502 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u72 Z2084 72),(R Z6830 u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z3202,Z4644⟩,⟨⟨Z1305,(R Z5761 u96 96),Z1305,Z1305⟩,⟨(R u45 Z2333 45),(R (R Z7008 u30 30) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3491,(R Z5126 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5161 u78 78) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1350,(R Z5788 u96 96),Z1350,Z1350⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7218 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3559⟩,⟨⟨(R Z269 u8 8),(R Z5270 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z6240 u16 16),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2651,(R Z7413 u92 92),Z2651,Z2651⟩,Z3826⟩,⟨⟨(R u45 Z622 45),(R Z5417 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1959,(R Z6586 u30 30),Z1959,Z1959⟩,⟨Z2978,(R Z7697 u30 30),Z2978,Z2978⟩,(R Z4308 u84 84)⟩,⟨⟨Z1009,(R Z5639 u120 120),Z1009,Z1009⟩,⟨(R Z2205 u108 108),(R Z6873 u64 64),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3293,Z4732⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5183 u78 78) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1466,Z5837,Z1466,Z1466⟩,⟨(R u49 Z2496 49),(R Z7300 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3619⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z5293,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1772,Z6308,Z1772,Z1772⟩,⟨(R u113 Z2720 113),(R Z7447 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3876⟩,⟨⟨(R Z747 u16 16),(R (R Z5460 u86 86) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1991,(R Z6712 u64 64),Z1991,Z1991⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R Z7757 u92 92),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩,Z4444⟩,⟨⟨(R (R Z1121 u24 24) u30 30),Z5719,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u43 Z2247 43),(R Z6937 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3353,(R (R Z5079 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5207 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1509,Z5972,Z1509,Z1509⟩,⟨(R u113 Z2521 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3686⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z5320 u84 84) u86 86),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1849,(R Z6368 u30 30),Z1849,Z1849⟩,⟨(R (R Z2784 u86 86) u120 120),Z7483,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,(R Z4164 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5482 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2054,(R Z6783 u92 92),Z2054,Z2054⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7788 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,(R Z4564 u96 96)⟩,⟨⟨Z1254,Z5745,Z1254,Z1254⟩,⟨(R u109 Z2321 109),Z6988,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3451,(R (R (R Z5098 u78 78) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),Z5241,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1576,Z6074,Z1576,Z1576⟩,⟨(R u113 Z2555 113),(R Z7375 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩,⟨⟨(R u76 Z488 76),(R (R Z5377 u84 84) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1887 u108 108),Z6526,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7597 u30 30),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4220⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5598 u96 96),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u72 Z2093 72),(R Z6842 u92 92),(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z3208,Z4668⟩,⟨⟨Z1311,(R Z5766 u96 96),Z1311,Z1311⟩,⟨(R u45 Z2337 45),(R Z7033 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3498,(R Z5143 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5166 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1354 u92 92),Z5810,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7248 u30 30) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3569⟩,⟨⟨(R u72 Z277 72),(R Z5275 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6254 u16 16) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u124 Z2662 124),Z7420,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3831⟩,⟨⟨(R u109 Z659 109),(R Z5435 u86 86),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1968,(R Z6596 u30 30),Z1968,Z1968⟩,⟨(R u124 Z2985 124),Z7716,(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4326 u86 86)⟩,⟨⟨(R Z1064 u23 23),Z5645,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z2214 43),(R Z6917 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3317,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5189 u78 78) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1491 u30 30),(R Z5853 u120 120),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2507 113),(R Z7304 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z5302,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1779,Z6320,Z1779,Z1779⟩,⟨Z2734,(R (R Z7452 u64 64) u92 92),Z2734,Z2734⟩,Z3880⟩,⟨⟨(R Z773 u75 75),(R (R Z5465 u86 86) u96 96),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1995,Z6725,Z1995,Z1995⟩,⟨(R u45 Z3115 45),(R Z7772 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩,(R Z4516 u96 96)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z5727,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u45 Z2307 45),Z6943,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3373,(R (R Z5083 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z5213 u86 86),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1516,(R Z5996 u30 30),Z1516,Z1516⟩,⟨(R u49 Z2526 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩,⟨⟨(R u72 Z397 72),(R (R Z5325 u84 84) u86 86),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1858,(R Z6416 u30 30),Z1858,Z1858⟩,⟨(R Z2810 u23 23),(R Z7492 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R Z4172 u78 78)⟩,⟨⟨Z904,(R Z5488 u86 86),Z904,Z904⟩,⟨Z2061,Z6788,Z2061,Z2061⟩,⟨Z3185,(R (R Z7795 u30 30) u64 64),Z3185,Z3185⟩,(R (R Z4574 u96 96) u120 120)⟩,⟨⟨(R u91 Z1281 91),Z5752,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u109 Z2325 109),(R Z6999 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456,(R (R Z5117 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5246,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u91 Z1610 91),(R Z6108 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2576 49),(R Z7383 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3793⟩,⟨⟨(R u76 Z501 76),(R Z5389 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u109 Z1918 109),(R Z6540 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2908 49),(R Z7601 u30 30),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z4236⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5609 u96 96),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6850 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3229,(R Z4680 u120 120)⟩,⟨⟨Z1321,(R (R Z5770 u96 96) u120 120),Z1321,Z1321⟩,⟨(R u109 Z2357 109),(R Z7098 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3506,(R (R Z5148 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1330 u30 30),(R Z5777 u96 96),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3521⟩,⟨⟨(R u65 Z237 65),Z5262,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6136 u30 30),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2605 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3811⟩,⟨⟨(R u76 Z602 76),(R Z5406 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u109 Z1936 109),(R Z6564 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2968 u60 60),Z7627,(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R (R Z4254 u84 84) u86 86)⟩,⟨⟨Z993,(R Z5616 u96 96),Z993,Z993⟩,⟨Z2177,(R (R Z6855 u30 30) u64 64),Z2177,Z2177⟩,Z3241,Z4704⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5173 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5824 u120 120),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R Z2483 u108 108),(R (R Z7264 u30 30) u64 64),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3595⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z5284,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1754,(R Z6280 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2694 49),Z7438,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3854⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5442 u86 86),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1981,Z6638,Z1981,Z1981⟩,⟨Z2990,(R (R Z7733 u30 30) u92 92),Z2990,Z2990⟩,(R Z4336 u86 86)⟩,⟨⟨(R u87 Z1083 87),(R Z5708 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z2224 43),(R Z6925 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3324,(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5198 u84 84) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1498,Z5862,Z1498,Z1498⟩,⟨(R u113 Z2512 113),(R Z7315 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3653⟩,⟨⟨(R u72 Z384 72),(R Z5309 u120 120),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u43 Z1789 43),Z6336,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2755,(R Z7457 u30 30),Z2755,Z2755⟩,Z3885⟩,⟨⟨(R u72 Z812 72),(R (R Z5471 u86 86) u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z2044,(R Z6764 u16 16),Z2044,Z2044⟩,⟨(R u109 Z3141 109),(R Z7778 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩,(R Z4540 u120 120)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z5736,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u109 Z2313 109),(R Z6961 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3384,(R (R Z5091 u78 78) u86 86)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5220 u86 86),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1567 u86 86) u96 96),Z6032,(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨(R u49 Z2532 49),(R (R Z7364 u16 16) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩,⟨⟨(R u65 Z440 65),(R Z5367 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1870,Z6438,Z1870,Z1870⟩,⟨(R Z2834 u120 120),(R (R Z7538 u30 30) u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R Z4188 u78 78)⟩,⟨⟨Z929,(R Z5498 u86 86),Z929,Z929⟩,⟨(R u72 Z2079 72),Z6801,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z3198,Z4626⟩,⟨⟨(R u91 Z1292 91),(R (R Z5757 u96 96) u120 120),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 Z2330 45),(R Z7005 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3467,(R Z5122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5158 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,(R Z5782 u96 96),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7193 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3531⟩,⟨⟨Z264,Z5267,Z264,Z264⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z6198 u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨Z2647,Z7406,Z2647,Z2647⟩,Z3818⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R Z5411 u84 84),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨Z1953,(R Z6574 u30 30),Z1953,Z1953⟩,⟨(R u124 Z2973 124),(R Z7693 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R (R Z4276 u84 84) u96 96)⟩,⟨⟨Z1003,Z5633,Z1003,Z1003⟩,⟨(R Z2202 u108 108),Z6870,(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R Z3262 u123 123),(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5179 u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),Z5830,(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨(R u49 Z2490 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3616⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z5290,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1769,Z6298,Z1769,Z1769⟩,⟨(R u113 Z2714 113),(R Z7443 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5457 u86 86),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1988,(R Z6672 u64 64),Z1988,Z1988⟩,⟨(R u124 (R (R Z3099 u108 108) u123 123) 124),(R (R (R Z7740 u30 30) u64 64) u92 92),(R u124 (R (R Z3099 u108 108) u123 123) 124),(R u124 (R (R Z3099 u108 108) u123 123) 124)⟩,(R Z4362 u86 86)⟩,⟨⟨Z1105,(R (R Z5713 u96 96) u120 120),Z1105,Z1105⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R Z6930 u16 16),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,Z3337,(R (R (R Z5073 u78 78) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5203 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1504,(R Z5871 u120 120),Z1504,Z1504⟩,⟨(R u113 Z2517 113),(R Z7325 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3680⟩,⟨⟨(R u72 Z390 72),(R (R (R Z5317 u84 84) u86 86) u96 96),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u107 Z1828 107),(R Z6348 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2777,Z7470,Z2777,Z2777⟩,(R Z4148 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5479 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2050,(R Z6774 u16 16),Z2050,Z2050⟩,⟨(R u109 Z3150 109),(R Z7784 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩,(R Z4556 u96 96)⟩,⟨⟨(R u87 Z1193 87),Z5741,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2317 109),Z6969,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3417,(R (R Z5095 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5238,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),Z6052,(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2552 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩,⟨⟨Z478,(R (R Z5374 u84 84) u96 96),Z478,Z478⟩,⟨Z1882,(R Z6446 u64 64),Z1882,Z1882⟩,⟨Z2852,(R (R Z7588 u30 30) u92 92),Z2852,Z2852⟩,Z4204⟩,⟨⟨(R Z933 u84 84),(R (R Z5504 u86 86) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2086,Z6833,Z2086,Z2086⟩,Z3205,Z4648⟩,⟨⟨Z1307,(R Z5762 u96 96),Z1307,Z1307⟩,⟨(R u45 Z2334 45),Z7023,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3493,(R (R Z5138 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5163 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1351,Z5789,Z1351,Z1351⟩,⟨Z2435,(R Z7238 u92 92),Z2435,Z2435⟩,Z3560⟩,⟨⟨(R Z270 u8 8),(R Z5271 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6242 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2652 u60 60),(R Z7414 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3827⟩,⟨⟨(R u45 Z628 45),(R Z5432 u86 86),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1962,(R Z6588 u30 30),Z1962,Z1962⟩,⟨Z2979,(R Z7701 u30 30),Z2979,Z2979⟩,(R Z4312 u84 84)⟩,⟨⟨(R Z1011 u24 24),Z5641,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u43 Z2210 43),(R Z6892 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 Z3296 124),(R (R Z5057 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5185 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1477,(R Z5839 u120 120),Z1477,Z1477⟩,⟨(R u49 Z2502 49),(R Z7301 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3620⟩,⟨⟨(R u72 Z333 72),Z5298,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1774,(R Z6312 u92 92),Z1774,Z1774⟩,⟨(R u113 Z2725 113),(R Z7448 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3877⟩,⟨⟨(R Z748 u16 16),(R Z5462 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1992,(R Z6715 u16 16),Z1992,Z1992⟩,⟨(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R (R Z7758 u64 64) u92 92),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩,Z4452⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z5723,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u45 Z2299 45),Z6939,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3357,(R (R Z5080 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5209 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1513,Z5978,Z1513,Z1513⟩,⟨Z2522,(R (R Z7344 u16 16) u30 30),Z2522,Z2522⟩,Z3688⟩,⟨⟨(R u72 Z394 72),(R (R Z5321 u84 84) u86 86),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1850,Z6406,Z1850,Z1850⟩,⟨(R (R Z2786 u86 86) u120 120),Z7484,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,(R Z4166 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5483 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2055,(R Z6784 u30 30),Z2055,Z2055⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7790 u30 30) u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩,(R Z4568 u96 96)⟩,⟨⟨(R Z1275 u27 27),Z5746,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 Z2322 109),Z6990,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452,(R (R Z5100 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5242,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1582,Z6078,Z1582,Z1582⟩,⟨(R u113 Z2556 113),(R Z7377 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5378 u84 84) u96 96) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1889 u108 108),Z6528,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7598 u30 30),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4224⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5603,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6843 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3209,Z4672⟩,⟨⟨Z1315,(R Z5767 u96 96),Z1315,Z1315⟩,⟨(R u45 Z2338 45),(R Z7053 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3500,(R (R Z5144 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5167 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1355 u92 92),Z5816,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7253 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3581⟩,⟨⟨(R u72 Z286 72),(R Z5276 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6256 u16 16) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 Z2668 124),Z7421,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3842⟩,⟨⟨(R u109 Z660 109),(R Z5437 u86 86),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1973,(R (R Z6597 u30 30) u64 64),Z1973,Z1973⟩,⟨(R u124 Z2986 124),Z7721,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4328 u86 86)⟩,⟨⟨(R Z1065 u23 23),Z5646,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2218 43),(R Z6918 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3318,(R (R Z5063 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5192 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1493,Z5855,Z1493,Z1493⟩,⟨(R u113 Z2508 113),(R Z7305 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩,⟨⟨(R u87 Z346 87),(R Z5303 u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1780,Z6326,Z1780,Z1780⟩,⟨Z2748,(R Z7453 u30 30),Z2748,Z2748⟩,Z3881⟩,⟨⟨(R Z775 u75 75),(R (R Z5466 u86 86) u96 96),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1996,(R Z6739 u30 30),Z1996,Z1996⟩,⟨(R u45 Z3121 45),(R Z7774 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩,Z4520⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z5730,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u45 Z2309 45),Z6944,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3375,(R (R (R Z5084 u78 78) u84 84) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5214 u86 86),Z141,Z141⟩,⟨Z1517,Z6000,Z1517,Z1517⟩,⟨(R u49 Z2528 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3713⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5326 u84 84) u86 86),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1862,Z6422,Z1862,Z1862⟩,⟨(R u87 Z2828 87),(R (R Z7522 u30 30) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R (R Z4174 u78 78) u120 120)⟩,⟨⟨Z905,(R Z5492 u86 86),Z905,Z905⟩,⟨Z2063,Z6789,Z2063,Z2063⟩,⟨Z3186,(R (R Z7796 u30 30) u64 64),Z3186,Z3186⟩,(R (R Z4576 u96 96) u120 120)⟩,⟨⟨(R u91 Z1283 91),(R Z5753 u96 96),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u109 Z2326 109),(R Z7001 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458,(R Z5118 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5258 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u91 Z1611 91),Z6112,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2579 49),(R Z7384 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3794⟩,⟨⟨Z505,(R Z5391 u84 84),Z505,Z505⟩,⟨(R u109 Z1924 109),(R Z6548 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2928 113),(R Z7602 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4240 u120 120)⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5610 u96 96),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6851 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3232 u64 64),Z4690⟩,⟨⟨Z1322,(R Z5772 u96 96),Z1322,Z1322⟩,⟨(R u109 Z2358 109),Z7126,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3510,(R (R Z5149 u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21641 ok21641)

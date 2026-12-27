import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228021) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 12214255656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 1099000917376532542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 9445831947411052724284) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122371432583) (lf 1335354) (lf 84122371432583) (lf 84122371432583)) (node (lf 1089970077883973778) (lf 113254932627502) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023575) (lf 6936777489418304241676) (lf 2023575) (lf 2023575)) (lf 141303956283625)) (node (node (lf 1140973577) (lf 139647641436176) (lf 1140973577) (lf 1140973577)) (node (lf 66524279119913) (lf 138552290541646) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892515) (lf 6936723459416915230756) (lf 1892515) (lf 1892515)) (lf 3162371)) (node (node (lf 3825410069) (lf 13422362652) (lf 3825410069) (lf 3825410069)) (node (lf 8412670170696942895236) (lf 950362886474530852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181262891) (lf 9002857878166480322602) (lf 7181262891) (lf 7181262891)) (lf 3309881))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378440712) (lf 16643981352) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62127843418129) (lf 6936615357632695353352) (lf 62127843418129) (lf 62127843418129)) (lf 136905641320661)) (node (node (lf 13624254603) (lf 16913031292) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 138546787516462) (lf 31339638464533) (lf 31339638464533)) (node (lf 680011) (lf 6567788565847425204238) (lf 680011) (lf 680011)) (lf 17114816747)) (node (node (lf 14026940553) (lf 810742501127651352) (lf 14026940553) (lf 14026940553)) (node (lf 68723570860061) (lf 1004396184519131144) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 7674692301558441803812) (lf 7852564517) (lf 7852564517)) (lf 3244301)) (node (node (lf 10671579275) (lf 86865311236126) (lf 10671579275) (lf 10671579275)) (node (lf 128107132035271) (lf 1153044111294464038) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429734148749317144652) (lf 7674701316454277955634) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 10939121692) (lf 10000343173) (lf 10000343173)) (node (lf 12684992653) (lf 139649520484398) (lf 12684992653) (lf 12684992653)) (node (lf 1990867) (lf 936823494652919816) (lf 1990867) (lf 1990867)) (lf 9298262528114529304756)) (node (node (lf 112709673787531) (lf 9150296708473952649232) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702859460773) (lf 12214288438) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056347) (lf 9445579720543152078862) (lf 2056347) (lf 2056347)) (lf 9445872513900345131196)) (node (node (lf 83417800140907063963435012) (lf 10201022488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216705583) (lf 1004396184787566604) (lf 69823216705583) (lf 69823216705583)) (node (lf 7986798631) (lf 7010564480006927826982) (lf 7986798631) (lf 7986798631)) (lf 3473695)) (node (node (lf 2080612377) (lf 98966650126366) (lf 2080612377) (lf 2080612377)) (node (lf 5302231115) (lf 1098994318964588586) (lf 5302231115) (lf 5302231115)) (node (lf 69826572574823) (lf 1044939574134423608) (lf 69826572574823) (lf 69826572574823)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 138551552344104) (lf 13355786375) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 13825835086) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 974919) (lf 9002947931467330224136) (lf 974919) (lf 974919)) (lf 2039929)) (node (node (lf 87420906365067) (lf 1143993478645399568) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730988573316399126) (lf 16643981370) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826975) (lf 9002812830075578630164) (lf 1826975) (lf 1826975)) (lf 140204310388927)) (node (node (lf 1237015) (lf 138546786926620) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 1004396184921784334) (lf 565315) (lf 565315)) (node (lf 66527500509225) (lf 7674701309857208188966) (lf 66527500509225) (lf 66527500509225)) (lf 3244331)) (node (node (lf 88255274414891845003001860) (lf 136350985551912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323595) (lf 950367286131720252) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946257) (lf 9445588753031174275132) (lf 62129856946257) (lf 62129856946257)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 139646432919592) (lf 126455045701766) (lf 126455045701766)) (node (lf 8781650092566125297806) (lf 1044957723055947856) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159701) (lf 9445831948510564352062) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 110511187435657) (lf 13423370312) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339638579237) (lf 13690830894) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901717) (lf 7231970430594467725324) (lf 8120901717) (lf 8120901717)) (lf 1153058410315284696)) (node (node (lf 44531361882121) (lf 810731499300290584) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511308765289750364200) (lf 138552693194836) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990851) (lf 9445498667844487168036) (lf 1990851) (lf 1990851)) (lf 3227907)) (node (node (lf 119307280490633) (lf 13825064988) (lf 119307280490633) (lf 119307280490633)) (node (lf 6912811079) (lf 1004417077119418404) (lf 6912811079) (lf 6912811079)) (node (lf 15906726059) (lf 855781789896474674) (lf 15906726059) (lf 15906726059)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 128654404575394) (lf 138546787516456) (lf 128654404575394) (lf 128654404575394)) (node (lf 12396716465226405969936) (lf 7010429355525432049672) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 139104933028069)) (node (node (lf 11476885643) (lf 6641512492847125954576) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299813) (lf 9150404814656219037748) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810643) (lf 9445480641351349747726) (lf 1810643) (lf 1810643)) (lf 70926889492541)) (node (node (lf 3422773267) (lf 1116987275789402136) (lf 3422773267) (lf 3422773267)) (node (lf 11658900734477227950108) (lf 1004407179635572744) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638241477) (lf 9002857874867945439268) (lf 15638241477) (lf 15638241477)) (lf 3293455)) (node (node (lf 4093878285) (lf 94568603566110) (lf 4093878285) (lf 4093878285)) (node (lf 128106595131529) (lf 950362886877184042) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 8707908135768241799218) (lf 139104127639725) (lf 139104127639725)) (lf 3424585))) (node (node (node (lf 11074117765) (lf 1335324) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 98967590142004) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135043605) (lf 7231970428395444469768) (lf 64327135043605) (lf 64327135043605)) (lf 8121147447)) (node (node (lf 112711552835717) (lf 900799095143464976) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 9298077847537477845046) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820701) (lf 6567779561946705330196) (lf 6241820701) (lf 6241820701)) (lf 9445872510601273245884)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823216672799) (lf 1004406080392364044) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577798375) (lf 855775192826708006) (lf 16577798375) (lf 16577798375)) (lf 3227941)) (node (node (lf 303139) (lf 86868935262238) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 1044957721042681906) (lf 13893197963) (lf 13893197963)) (node (lf 69826438094895) (lf 1153025966801928248) (lf 69826438094895) (lf 69826438094895)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 1597612) (lf 13356032135) (lf 13356032135)) (node (lf 1409168) (lf 1409136) (lf 1409168) (lf 1409168)) (node (lf 1827033) (lf 6936642381429482881036) (lf 1827033) (lf 1827033)) (lf 66528306077753)) (node (node (lf 113810124972175) (lf 7527172381168909221904) (lf 113810124972175) (lf 113810124972175)) (node (lf 855784546461073558) (lf 918844282663174216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 876647) (lf 936830091722686484) (lf 876647) (lf 876647)) (lf 9445881518900173848766)) (node (node (lf 10671562903) (lf 100059182383132) (lf 10671562903) (lf 10671562903)) (node (lf 1663171) (lf 1004407180038225934) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 9445588740936546369574) (lf 136904835915977) (lf 136904835915977)) (lf 3457327)) (node (node (lf 125906229436549) (lf 113254932529192) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301325) (lf 1062965523153518652) (lf 121510062301325) (lf 121510062301325)) (node (lf 70926084186217) (lf 9445615774628938547260) (lf 70926084186217) (lf 70926084186217)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 1135017065582231592) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523156041) (lf 1071984269629177960) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528305913909) (lf 9445804936808404729936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 900803498022609028) (lf 14228414548) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538661834773) (lf 113257214492718) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901657) (lf 8781496932788888633356) (lf 8120901657) (lf 8120901657)) (lf 2056315)) (node (node (lf 9731956877) (lf 86871619387416) (lf 9731956877) (lf 9731956877)) (node (lf 34638710399019) (lf 17046683760) (lf 34638710399019) (lf 34638710399019)) (node (lf 7315726437) (lf 8781451909986754379812) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 972861642219094152) (lf 917532) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503843527) (lf 1153044111160246308) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 1071954575231483954) (lf 16846250155) (lf 16846250155)) (lf 3244349))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 11611234469) (lf 1144052852273938472) (lf 11611234469) (lf 11611234469)) (node (lf 114912724066449) (lf 6936723444023752441864) (lf 114912724066449) (lf 114912724066449)) (lf 136905641205941)) (node (node (lf 42333143965709) (lf 79167521783824) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025196665124454420) (lf 112162266251316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827019) (lf 846754799298215950) (lf 1827019) (lf 1827019)) (lf 114852675792889672658288700)) (node (node (lf 12013723795) (lf 954846689523777560) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 1062972116733624328) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 8781505953182282924068) (lf 15906676901) (lf 15906676901)) (lf 3293461)) (node (node (lf 4228112399) (lf 1135001674701570078) (lf 4228112399) (lf 4228112399)) (node (lf 128107668906121) (lf 950367284923760682) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307497500845) (lf 882808885621522488) (lf 130307497500845) (lf 130307497500845)) (lf 3440973))) (node (node (node (lf 13221798021) (lf 10939121704) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 1409082) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002018649834406084) (lf 8781496930589865377800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130791)) (node (node (lf 918828891447050372) (lf 1134986279256391696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930803) (lf 136351656640566) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832804045) (lf 9002749779680795328532) (lf 14832804045) (lf 14832804045)) (lf 115457138711704186097745982)) (node (node (lf 117108257235077) (lf 139648178307096) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325151) (lf 1044957718492545036) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 7010609516003201613862) (lf 16040911015) (lf 16040911015)) (lf 3162407)) (node (node (lf 1351843) (lf 113260301500446) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 122608163455032) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983758) (lf 1153035862406725688) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3490139))) (node (node (node (lf 40134926016521) (lf 138549404860462) (lf 40134926016521) (lf 40134926016521)) (node (lf 92484965266054652776169490) (lf 136350985551984) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728711) (lf 747674507715854348) (lf 1728711) (lf 1728711)) (lf 113643749955258445950943288)) (node (node (lf 927820697673220230) (lf 7600977371862391160848) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1107989974220062870) (lf 138551887888456) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892581) (lf 7231970434992514236436) (lf 1892581) (lf 1892581)) (lf 70927023841393)) (node (node (lf 12282159251) (lf 7516569628) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 1099000914155307022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542600) (lf 6936777505910978658346) (lf 128108541542600) (lf 128108541542600)) (lf 3506485)) (node (node (lf 1026919682161262724) (lf 98959939239976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8117504253868195217548) (lf 1099000917242314812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279995991999184976) (lf 9445669817824467091516) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 1144027563506122792) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523123217) (lf 1153052361456877678) (lf 44535523123217) (lf 44535523123217)) (lf 112434528969722038816768052)) (node (node (lf 2885804043) (lf 1597552) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 917550) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885001) (lf 9445804899425009385484) (lf 16711885001) (lf 16711885001)) (lf 17114833147)) (node (node (lf 14026940559) (lf 927825091356852248) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550600218) (lf 116009886015530) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 936838887815708708) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 2080612379) (lf 138546787516444) (lf 2080612379) (lf 2080612379)) (node (lf 57729259970569) (lf 1004406082137194534) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 8560136024794692288562) (lf 68727060930667) (lf 68727060930667)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 113261241024558) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 7674611221371986198536) (lf 1728595) (lf 1728595)) (lf 139104664330421)) (node (node (lf 9887797112474236461066) (lf 711647908646338576) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 99517816152213) (lf 136351522422836) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 7674692289463813898254) (lf 2056403) (lf 2056403)) (lf 139105067180221)) (node (node (lf 29139004497941) (lf 810731503327019032) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576148527) (lf 1004384090159480844) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 7010528451209908797478) (lf 1892455) (lf 1892455)) (lf 3522845)) (node (node (lf 999886538786652302) (lf 10603577374) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262138234951729288) (lf 1062965521945559082) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1067481769849749676) (lf 1071960072789655608) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 107214597963816) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 13423181896) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002017000365523092) (lf 7674728314962298044424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783975)) (node (node (lf 43432789811215) (lf 819734300642885648) (lf 43432789811215) (lf 43432789811215)) (node (lf 93694038668630720082395158) (lf 13422362682) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1040479) (lf 6936741465019331723284) (lf 1040479) (lf 1040479)) (lf 141304358985967)) (node (node (lf 954846693886673028) (lf 100059182333980) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17248542909) (lf 1153044109549633548) (lf 17248542909) (lf 17248542909)) (node (lf 62129454243881) (lf 8707709970787567370278) (lf 62129454243881) (lf 62129454243881)) (lf 3326247)) (node (node (lf 1351717) (lf 138549069316126) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 130856849883192) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017630414) (lf 1153055653616320568) (lf 139654017630414) (lf 139654017630414)) (lf 3228003))) (node (node (node (lf 79791760605864921497911300) (lf 12215148598) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133602945179827) (lf 12080021550) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023647) (lf 9445480640251838119948) (lf 2023647) (lf 2023647)) (lf 113643749955257345633878072)) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 13691125836) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 9445579723841686962196) (lf 1876131) (lf 1876131)) (lf 17249067261)) (node (node (lf 6715326495144419672198) (lf 12214255644) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111478853765) (lf 1004393987374891044) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 7674692304856976687146) (lf 7449976939) (lf 7449976939)) (lf 3522871)) (node (node (lf 56628540153895) (lf 1135006070465789992) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898083468) (lf 1044951124778221630) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577380161132323209296) (lf 9445777904215524180028) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 1116992771199516712) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967695) (lf 1153037515835310142) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 8560226103384309628990) (lf 16846315699) (lf 16846315699))) (node (node (lf 110511187370119) (lf 1597498) (lf 110511187370119) (lf 110511187370119)) (node (lf 1089971177395601554) (lf 475182) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002143725928598) (lf 7010564465713276665868) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905641238745)) (node (node (lf 44531361898505) (lf 1143993478645940240) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279119897) (lf 139651802185806) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990891) (lf 7010510435711887654948) (lf 1990891) (lf 1990891)) (lf 3187075)) (node (node (lf 31337759285257) (lf 109958679560220) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172895966150788) (lf 1004406082002976804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 9445579735936314867754) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 16912449576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843385361) (lf 7674485120582419595272) (lf 62127843385361) (lf 62127843385361)) (lf 136905641320629)) (node (node (lf 10403045515) (lf 17046986878) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864357) (lf 139646433361966) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007691) (lf 6936723447322287325198) (lf 1007691) (lf 1007691)) (lf 2072701)) (node (node (lf 936828446616682632) (lf 94568201011224) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 68723570810909) (lf 1004400582565707784) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 8560136017098110894116) (lf 6778560549) (lf 6778560549)) (lf 3260685)) (node (node (lf 86871821664394) (lf 927828389891735582) (lf 86871821664394) (lf 86871821664394)) (node (lf 128106595147913) (lf 950357389318963242) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314408012) (lf 8707718984583891894322) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 100066497314844) (lf 11074084997) (lf 11074084997)) (node (lf 15906349229) (lf 900818893063913524) (lf 15906349229) (lf 15906349229)) (node (lf 1728659) (lf 1098953083654176776) (lf 1728659) (lf 1728659)) (lf 9298276040562678857908)) (node (node (lf 112711552835723) (lf 79167924535312) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460757) (lf 1116992771199549494) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956932425629850) (lf 9445669792535699652622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345000124)) (node (node (lf 83418980840614172431630340) (lf 109961363914776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823216705567) (lf 1004400582834143244) (lf 69823216705567) (lf 69823216705567)) (node (lf 6912794663) (lf 8707664934791293583398) (lf 6912794663) (lf 6912794663)) (lf 3490079)) (node (node (lf 2080612369) (lf 100066161770526) (lf 2080612369) (lf 2080612369)) (node (lf 99740291179273090748661770) (lf 1153037514493132842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574799) (lf 1062953972912341048) (lf 69826572574799) (lf 69826572574799)) (lf 3424597))) (node (node (node (lf 10134610055) (lf 112161730093132) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594852390) (lf 1117005968829251662) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 974871) (lf 9445669789237164769288) (lf 974871) (lf 974871)) (lf 66528440393785)) (node (node (lf 113809185431691) (lf 98965710602256) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015642841255) (lf 16912449594) (lf 105015642841255) (lf 105015642841255)) (node (lf 843877) (lf 9445534687845413175316) (lf 843877) (lf 843877)) (lf 9445881521099734106334)) (node (node (lf 3691192343) (lf 11543101468) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 122605076414478) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 8560145025396877279270) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260715)) (node (node (lf 10773348927598900822020) (lf 98959536537640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121510062301381) (lf 950373883201585212) (lf 121510062301381) (lf 121510062301381)) (node (lf 70926084202601) (lf 7674728343549600366652) (lf 70926084202601) (lf 70926084202601)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 918844280247222312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125265038) (lf 1153037517043269712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415253) (lf 8781695128555888640080) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 684626317392527492) (lf 13691805772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339638579221) (lf 1117004865827602478) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385241) (lf 7674692288364302270476) (lf 5973385241) (lf 5973385241)) (lf 1121531563521933528)) (node (node (lf 5435957261) (lf 10200776728) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289750364184) (lf 139652204838996) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1597603) (lf 801730897383931940) (lf 1597603) (lf 1597603)) (lf 3252619)) (node (node (lf 84122707067016) (lf 113257214492700) (lf 84122707067016) (lf 84122707067016)) (node (lf 6912860231) (lf 1044957720103157796) (lf 6912860231) (lf 6912860231)) (node (lf 16846282987) (lf 882803388063350834) (lf 16846282987) (lf 16846282987)) (lf 3522875))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 139646433361960) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858317001) (lf 7674512142180183867400) (lf 114912858317001) (lf 114912858317001)) (lf 139104933028053)) (node (node (lf 13624500363) (lf 83572547584016) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299797) (lf 9297978767246163886132) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810635) (lf 6936741461720796839950) (lf 1810635) (lf 1810635)) (lf 70926889361469)) (node (node (lf 10134659219) (lf 1144008873553674264) (lf 10134659219) (lf 10134659219)) (node (lf 1423205656064065564) (lf 950373879711924232) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 15638241445) (lf 9445579732637779984420) (lf 15638241445) (lf 15638241445)) (lf 3326223)) (node (node (lf 33537050976269) (lf 94568603664414) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107668971721) (lf 1004406082405629994) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307900154029) (lf 9445777898717966041138) (lf 130307900154029) (lf 130307900154029)) (lf 3490121))) (node (node (node (lf 13221601413) (lf 1597468) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1116991675178090548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 7674692286165279014920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523800631)) (node (node (lf 774698310208405636) (lf 927820693310341136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675319574676) (lf 113261912113206) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389369933) (lf 738671706507608084) (lf 8389369933) (lf 8389369933)) (lf 2089087)) (node (node (lf 117108257235091) (lf 10201464856) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216607263) (lf 950363984375562252) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257863) (lf 1044926379994841126) (lf 15638257863) (lf 15638257863)) (lf 3260709)) (node (node (lf 319523) (lf 1144001175226892318) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 1062972119552196658) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1153029265336860728) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359067))) (node (node (node (lf 1122313) (lf 1335342) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 16644407416) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 9445399575458545303564) (lf 1777863) (lf 1777863)) (lf 66528305946681)) (node (node (lf 113810124955787) (lf 7600959357463881646096) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974220161190) (lf 927851481917931592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942183) (lf 1098959680723943444) (lf 942183) (lf 942183)) (lf 9408965512754617893054)) (node (node (lf 10268893319) (lf 3892690972) (lf 10268893319) (lf 10268893319)) (node (lf 1613893) (lf 1044957718626762766) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 9445777892120896274470) (lf 136904835899593) (lf 136904835899593)) (lf 3162419)) (node (node (lf 810742502000967812) (lf 376872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323533) (lf 1062972120223285308) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722695761) (lf 8560226102284798001212) (lf 62129722695761) (lf 62129722695761)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 13690830888) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434573) (lf 1071986468652433516) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727329300565) (lf 9445795942803289505896) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1138699) (lf 14227767363) (lf 1138699) (lf 1138699)) (node (lf 64325524299827) (lf 1144027563506122798) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368585) (lf 9445579719443640451084) (lf 14564368585) (lf 14564368585)) (lf 8523849851)) (node (node (lf 114908697059469) (lf 83565971046424) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064487979) (lf 138555109113976) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 9002812838871671652388) (lf 7852597349) (lf 7852597349)) (lf 3178761)) (node (node (lf 118757524684936) (lf 16643981340) (lf 118757524684936) (lf 118757524684936)) (node (lf 13893165191) (lf 950352991003951142) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 1098976173398360114) (lf 15772246187) (lf 15772246187)) (lf 3277117))) (node (node (node (lf 1409392645) (lf 9663963152) (lf 1409392645) (lf 1409392645)) (node (lf 12684992683) (lf 100067101294638) (lf 12684992683) (lf 12684992683)) (node (lf 114912791199888) (lf 7010510420318724866056) (lf 114912791199888) (lf 114912791199888)) (lf 136905641074869)) (node (node (lf 9887580933094851559428) (lf 79167924437008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915996995749) (lf 9298077846437966217268) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056415) (lf 1071934784022183950) (lf 2056415) (lf 2056415)) (lf 114852675792889672121417788)) (node (node (lf 12013756563) (lf 10200924184) (lf 12013756563) (lf 12013756563)) (node (lf 139100905971885) (lf 1071979315988381704) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547845) (lf 9445588739837034741796) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 86441664369572064459407374) (lf 1144008873956327454) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769540) (lf 950373881993625642) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127393965) (lf 936852081955274808) (lf 139104127393965) (lf 139104127393965)) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 98966985670696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637770743823) (lf 11543642170) (lf 34637770743823) (lf 34637770743823)) (node (lf 8117540287063797563540) (lf 9445579717244617195528) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712130743)) (node (node (lf 918828891648401540) (lf 1143993478645350416) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772796967) (lf 138550679928886) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353237) (lf 6936723450620822208532) (lf 16980353237) (lf 16980353237)) (lf 115457138711701987074490430)) (node (node (lf 117110136316053) (lf 10603446300) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200551833759) (lf 1062972117002059788) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577781927) (lf 7231970444888118886438) (lf 16577781927) (lf 16577781927)) (lf 3211559)) (node (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 122608297689144) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663206) (lf 1153049056546455608) (lf 139654017663206) (lf 139654017663206)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 138551552344110) (lf 40134926082057) (lf 40134926082057)) (node (lf 92487031319406406334308386) (lf 1144050656337707128) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2023635) (lf 6936723446222775697420) (lf 2023635) (lf 2023635)) (lf 113643749955258445950812216)) (node (node (lf 927828394321764490) (lf 112159850332176) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339772813353) (lf 139651399532616) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925349) (lf 8560136008302017871892) (lf 1925349) (lf 1925349)) (lf 70927023808625)) (node (node (lf 10671546503) (lf 139646432821276) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115943859833552900) (lf 1153044109683851278) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355080093896) (lf 846770192461004842) (lf 136355080093896) (lf 136355080093896)) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 12080021544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707800064226900869260) (lf 1153024867290472508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577380161132323242088) (lf 8707908141265799938108) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 14227767336) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434513) (lf 1153055659991761012) (lf 62127843434513) (lf 62127843434513)) (lf 112434676543674628493180980)) (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286629) (lf 16643981358) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564270233) (lf 6936714440123032567822) (lf 14564270233) (lf 14564270233)) (lf 16980599027)) (node (node (lf 9731940489) (lf 954846689523728408) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 1004379691844468744) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1071946878650089508) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 3959660571) (lf 1135043453861691420) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874249) (lf 1004407181648838694) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930661) (lf 8781496953679609561138) (lf 68727060930661) (lf 68727060930661)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 107213927677976) (lf 4630683653) (lf 4630683653)) (node (lf 12684992677) (lf 1409070) (lf 12684992677) (lf 12684992677)) (node (lf 696403) (lf 801715504221143048) (lf 696403) (lf 696403)) (lf 9298276040563618513108)) (node (node (lf 9887797112474035109892) (lf 711647909048991760) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322573477) (lf 138550545711156) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 8560136005003482988558) (lf 1728667) (lf 1728667)) (lf 141304224719085)) (node (node (lf 46731190542357) (lf 9150395792063801491480) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576148511) (lf 1004392886252634124) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449944167) (lf 9445498668943998795814) (lf 7449944167) (lf 7449944167)) (lf 3359007)) (node (node (lf 999903581552459926) (lf 86868935163934) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8560262142083443769480) (lf 1062972119015325738) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135037413930401964) (lf 1098981670956531768) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3244369))) (node (node (node (lf 2617368583) (lf 1335336) (lf 2617368583) (lf 2617368583)) (node (lf 61027123585063) (lf 109962706419784) (lf 61027123585063) (lf 61027123585063)) (node (lf 974937) (lf 8560226073697495678984) (lf 974937) (lf 974937)) (lf 17114783927)) (node (node (lf 43433863553039) (lf 79168729890832) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855654) (lf 13690830906) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778271) (lf 801722101290909716) (lf 778271) (lf 778271)) (lf 141304358985919)) (node (node (lf 954862087250813074) (lf 109955994943516) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2105535) (lf 1004392886386851854) (lf 2105535) (lf 2105535)) (node (lf 66528037642313) (lf 8781496947082539794470) (lf 66528037642313) (lf 66528037642313)) (lf 3457321)) (node (node (lf 10773132748219717271556) (lf 139648580960286) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100344827939109294114947084) (lf 140751649374264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983758) (lf 7674701321951836094524) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3457383))) (node (node (node (lf 79791760605869319544422404) (lf 13087719478) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 819754100241744018) (lf 100059450884142) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1826967) (lf 6936741460621285212172) (lf 1826967) (lf 1826967)) (lf 141303956300021)) (node (node (lf 9346855575561) (lf 9664593936) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136297) (lf 136353133035596) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 8781505944386189901844) (lf 1925351) (lf 1925351)) (lf 17249067257)) (node (node (lf 1253401) (lf 1144014369366392860) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 950352990869733412) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742795) (lf 8560136020396645777450) (lf 7315742795) (lf 7315742795)) (lf 3211577)) (node (node (lf 88858040197222780681601030) (lf 1144013269854748712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028331806735) (lf 1044957721847988286) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380161132188991568) (lf 8781713131959281877052) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 100066766635142) (lf 1144014369366392872) (lf 100066766635142) (lf 100066766635142)) (node (lf 8781650092566125297862) (lf 1153044112905076798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 8781695118660283990078) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122371432581) (lf 138549404860474) (lf 84122371432581) (lf 84122371432581)) (node (lf 1482805) (lf 136347495383086) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 846753699786588172) (lf 1777753) (lf 1777753)) (lf 9445854497302812360920)) (node (node (lf 5435957263) (lf 83565568294936) (lf 5435957263) (lf 5435957263)) (node (lf 66524279021593) (lf 14227996756) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 9445480653445977653284) (lf 1925315) (lf 1925315)) (lf 3195139)) (node (node (lf 3825410057) (lf 13690830876) (lf 3825410057) (lf 3825410057)) (node (lf 1630279) (lf 1004407181514620964) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 9445777894319919530026) (lf 16846266603) (lf 16846266603)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 17046683688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716465226540220432) (lf 666607515399782408) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 139104664576213)) (node (node (lf 11476787339) (lf 17047249022) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 819754092120686644) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608356753915930) (lf 7010510423617259749390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70926889558125)) (node (node (lf 3422724115) (lf 11543969816) (lf 3422724115) (lf 3422724115)) (node (lf 1423171021246464028) (lf 950362884595482632) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 15906709733) (lf 8707709969688055742500) (lf 15906709733) (lf 15906709733)) (lf 3293453)) (node (node (lf 1946329101) (lf 10603528222) (lf 1946329101) (lf 1946329101)) (node (lf 128107132035269) (lf 116009885696042) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845590604) (lf 8781505960878864318514) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 100060054863900) (lf 13221568645) (lf 13221568645)) (node (lf 15906218125) (lf 918833291573428276) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 1152996279987929096) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 112709673787525) (lf 810727101253877776) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322458773) (lf 109963377180726) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 9445777878926756741134) (lf 6241820749) (lf 6241820749)) (lf 9445872513899808129212)) (node (node (lf 83418980840616371454885892) (lf 112160387203096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638307647519) (lf 122604942196748) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563847118569510) (lf 9445534697741017825318) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3178789)) (node (node (lf 2080579601) (lf 9371765731446508404766) (lf 2080579601) (lf 2080579601)) (node (lf 13893214411) (lf 1153044111562899498) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574767) (lf 1071961172301299768) (lf 69826572574767) (lf 69826572574767)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 1409059) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1135020367338766414) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038938879508502) (lf 8781695088973470040072) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 70926621122665)) (node (node (lf 87420906365063) (lf 100065222246416) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015642841239) (lf 17046683706) (lf 105015642841239) (lf 105015642841239)) (node (lf 876645) (lf 846758097833099284) (lf 876645) (lf 876645)) (lf 9445881521099733975230)) (node (node (lf 3691241495) (lf 112161729380380) (lf 3691241495) (lf 3691241495)) (node (lf 1614019) (lf 950362884998135822) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 8707718977986822127654) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309867)) (node (node (lf 99517413499013) (lf 100059182383144) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323589) (lf 1004417078730031164) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 8560172059089269456956) (lf 62129856913489) (lf 62129856913489)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 13422362664) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 1062977070374420584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 9445777915210640457808) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 900799099506311300) (lf 13826023502) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 1144026463994478638) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901705) (lf 8560136003903971360780) (lf 8120901705) (lf 8120901705)) (lf 1153058410315186392)) (node (node (lf 5435957257) (lf 711652306692849688) (lf 5435957257) (lf 5435957257)) (node (lf 11511308765289616048152) (lf 16643981424) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8929278100447367282850) (lf 6936777502612443775012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 972861642219094152) (lf 14227767324) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893181639) (lf 1062972118612672548) (lf 13893181639) (lf 13893181639)) (node (lf 16040943819) (lf 936846584397103154) (lf 16040943819) (lf 16040943819)) (lf 3178813))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 1053936882281627786) (lf 1135043453861691432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858316945) (lf 6936714436824497684488) (lf 114912858316945) (lf 114912858316945)) (lf 139104933028021)) (node (node (lf 7453250302387237781643) (lf 9150269686876188377104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 12080070708) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 801718802756026382) (lf 2056413) (lf 2056413)) (lf 68727329366077)) (node (node (lf 10403094675) (lf 810731499300438040) (lf 10403094675) (lf 10403094675)) (node (lf 12685058221) (lf 1004417075240370184) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 8560145024297365651492) (lf 16443613413) (lf 16443613413)) (lf 3178773)) (node (node (lf 85837127663780156267462668) (lf 11544018974) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119311039013001) (lf 950363986388828202) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127590605) (lf 9445831941913494585394) (lf 139104127590605) (lf 139104127590605)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 10940039198) (lf 11074183301) (lf 11074183301)) (node (lf 34637770743847) (lf 12215222326) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400632852) (lf 8560136001704948105224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130803)) (node (node (lf 918813498284261508) (lf 9664004112) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675319459988) (lf 116560447045686) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241755165) (lf 6936714443421567451156) (lf 6241755165) (lf 6241755165)) (lf 115457138711704186634747998)) (node (node (lf 117110136283283) (lf 136349643374616) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292319) (lf 1004407179904008204) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 1098969576328593446) (lf 15638257831) (lf 15638257831)) (lf 3309861)) (node (node (lf 352291) (lf 109961766567966) (lf 352291) (lf 352291)) (node (lf 59928820162635) (lf 1153044112099770418) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203773485263) (lf 1044949469739221048) (lf 140203773485263) (lf 140203773485263)) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 1597486) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284441139) (lf 16912842876) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023641) (lf 6936714439023520940044) (lf 2023641) (lf 2023641)) (lf 70926621024313)) (node (node (lf 113810124955783) (lf 109960827043856) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974220161174) (lf 116561655005256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942187) (lf 1153002877057695764) (lf 942187) (lf 942187)) (lf 2105473)) (node (node (lf 12282175639) (lf 112155286683676) (lf 12282175639) (lf 12282175639)) (node (lf 46734412161093) (lf 1062972117136277518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425608) (lf 9445804913718660546598) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227955)) (node (node (lf 1026919682631049378) (lf 139646432821288) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130305886822541) (lf 1071972722408276028) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084186193) (lf 8707800054874742849596) (lf 70926084186193) (lf 70926084186193)) (lf 3260781)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 112157702848552) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523155985) (lf 1099008066416705644) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329169461) (lf 9445804950002544263272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 14228676692) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 14227767342) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 8781587004781436207116) (lf 16711885013) (lf 16711885013)) (lf 8389615675)) (node (node (lf 9731956873) (lf 810731499300388888) (lf 9731956873) (lf 9731956873)) (node (lf 34638576115755) (lf 139654620758136) (lf 34638576115755) (lf 34638576115755)) (node (lf 7047258181) (lf 9445534696641506197540) (lf 7047258181) (lf 7047258181)) (lf 3211529)) (node (node (lf 118757524668552) (lf 16912449564) (lf 118757524668552) (lf 118757524668552)) (node (lf 1646665) (lf 1004396186532397094) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1153019369732112434) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309885))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 2483134469) (lf 2483134469)) (node (lf 11611234445) (lf 11543199790) (lf 11611234445) (lf 11611234445)) (node (lf 114912791167120) (lf 7674593206973476683784) (lf 114912791167120) (lf 114912791167120)) (lf 139104664461525)) (node (node (lf 81000833945388945089052676) (lf 9663905808) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915996995733) (lf 116560312827956) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826971) (lf 1152999578522812430) (lf 1826971) (lf 1826971)) (lf 114852565098911132447113276)) (node (node (lf 7748434236364146507923) (lf 6715425574329711493144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150149804) (lf 1153044109281198088) (lf 138551150149804) (lf 138551150149804)) (node (lf 16443547813) (lf 9445831934216913190948) (lf 16443547813) (lf 16443547813)) (lf 3473693)) (node (node (lf 105014032031887) (lf 86865311285278) (lf 105014032031887) (lf 105014032031887)) (node (lf 7969930299079227113608) (lf 1044951123436044330) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1135037413930598604) (lf 1044938474622779448) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3490125))) (node (node (node (lf 1105927) (lf 107214463729704) (lf 1105927) (lf 1105927)) (node (lf 61027123585067) (lf 136350985551930) (lf 61027123585067) (lf 61027123585067)) (node (lf 9003002018649834406036) (lf 7674701293364533772296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783987)) (node (node (lf 1171471) (lf 11543904272) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 139650191573046) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353229) (lf 7010510426915794632724) (lf 16980353229) (lf 16980353229)) (lf 115457101795695841518534718)) (node (node (lf 117110136283269) (lf 3087335452) (lf 117110136283269) (lf 117110136283269)) (node (lf 139650796011678) (lf 1071979316256817164) (lf 139650796011678) (lf 139650796011678)) (node (lf 15503777959) (lf 7674692302657953431590) (lf 15503777959) (lf 15503777959)) (lf 3227943)) (node (node (lf 1400995) (lf 10604118046) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 122609505796152) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877774) (lf 1099008059235991608) (lf 131407344877774) (lf 131407344877774)) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 12080930868) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92487031301390908245950482) (lf 819754091852234798) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728663) (lf 7010510422517748121612) (lf 1728663) (lf 1728663)) (lf 113643491687329514818043960)) (node (node (lf 927828394321764486) (lf 918813496337596432) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339772813337) (lf 927853680941187148) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 8707709960891962720276) (lf 1990885) (lf 1990885)) (lf 70926889590897)) (node (node (lf 12282224791) (lf 12080021532) (lf 12282224791) (lf 12282224791)) (node (lf 117111747322053) (lf 950352989795991572) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355080077512) (lf 1153014971685601322) (lf 136355080077512) (lf 136355080077512)) (lf 3424567)) (node (node (lf 1368103) (lf 98963563118632) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1153037515701092412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992464) (lf 8781695117560772362300) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3342703)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 1117009263874179112) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 6936606350433440595976) (lf 62127843418185) (lf 62127843418185)) (lf 112434676557187076642734132)) (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 16912449582) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711884953) (lf 9445471634152094990350) (lf 16711884953) (lf 16711884953)) (lf 16980599019)) (node (node (lf 114908697043081) (lf 10200875032) (lf 114908697043081) (lf 114908697043081)) (node (lf 33539064504349) (lf 1004380791356112904) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 1098968476816965668) (lf 7315693605) (lf 7315693605)) (lf 3178765)) (node (node (lf 3959676955) (lf 86864505929758) (lf 3959676955) (lf 3959676955)) (node (lf 99135754527527676485877768) (lf 1062972118746890278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930637) (lf 9002857882564526833714) (lf 68727060930637) (lf 68727060930637)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 10939990040) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 11543642158) (lf 11611185293) (lf 11611185293)) (node (lf 1745107) (lf 7674647250169005228040) (lf 1745107) (lf 1745107)) (lf 9298276040563618513076)) (node (node (lf 9887797112474236461060) (lf 6715326490739862650896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 134702322573461) (lf 139650057355316) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 8707709957593427836942) (lf 2056395) (lf 2056395)) (lf 141304224719037)) (node (node (lf 46732801155093) (lf 7822239225953552613400) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705591) (lf 1004393985764278284) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047274535) (lf 801731996895559718) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 999903581552459918) (lf 1116979577059917854) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8560262142083443753096) (lf 1071972721200316458) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1135037413527748780) (lf 1153024867290284088) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342673))) (node (node (node (lf 9597689991) (lf 1597480) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 1117002670294368328) (lf 61026049777679) (lf 61026049777679)) (node (lf 729111) (lf 8707800026287440527368) (lf 729111) (lf 729111)) (lf 16577781943)) (node (node (lf 43433863667727) (lf 9664053264) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 14227767354) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 6936777493816350752788) (lf 1827023) (lf 1827023)) (lf 141304358887615)) (node (node (lf 954862087049461892) (lf 327708) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2105533) (lf 1004393985898496014) (lf 2105533) (lf 2105533)) (node (lf 66528037642281) (lf 9002857875967457067046) (lf 66528037642281) (lf 66528037642281)) (lf 3162411)) (node (node (lf 10773348927599102173218) (lf 112161729380392) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 100344827939109294114897932) (lf 140752454680632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946281) (lf 8781505966376422457404) (lf 62129856946281) (lf 62129856946281)) (lf 3178857))) (node (node (node (lf 79791760605869320014209030) (lf 1135007172595253302) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1089971177462849698) (lf 12214255662) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023623) (lf 9445498654650347634700) (lf 2023623) (lf 2023623)) (lf 136905775554793)) (node (node (lf 1140973581) (lf 136349106503696) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136281) (lf 139651667968076) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 9445588731040941719572) (lf 1990887) (lf 1990887)) (lf 17249050873)) (node (node (lf 31337759301641) (lf 475164) (lf 31337759301641) (lf 31337759301641)) (node (lf 7822338331541218279556) (lf 1004396186398179364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742763) (lf 8707709972986590625834) (lf 7315742763) (lf 7315742763)) (lf 3227961)) (node (node (lf 88859811120685952419553314) (lf 100059450884136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929465414) (lf 1062972120357503038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 9445795918614033694780) (lf 7852679219) (lf 7852679219)) (lf 3178869))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 126456052375714) (lf 475176) (lf 126456052375714) (lf 126456052375714)) (node (lf 8191291231262545068174) (lf 1062972120760156228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 9003056047545201262654) (lf 2007157) (lf 2007157))) (node (node (lf 110511187370117) (lf 138551552344122) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538930286643) (lf 13422362670) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973385289) (lf 1152998479011184652) (lf 5973385289) (lf 5973385289)) (lf 1153058410315284712)) (node (node (lf 1140957193) (lf 94568200765464) (lf 1140957193) (lf 1140957193)) (node (lf 11511025036863824265240) (lf 136353669906516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925283) (lf 6936741473815424745508) (lf 1925283) (lf 1925283)) (lf 3219847)) (node (node (lf 84122774184073) (lf 1117004865827602460) (lf 84122774184073) (lf 84122774184073)) (node (lf 5302198343) (lf 1004410480049553444) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 846774590507515954) (lf 15906726091) (lf 15906726091)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 136347495825448) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396716465226540187664) (lf 6936642379230459625480) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 139104664576181)) (node (node (lf 13624270987) (lf 684626310076760080) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 100067638165556) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827037) (lf 8781397854696597929998) (lf 1827037) (lf 1827037)) (lf 70926889558077)) (node (node (lf 3422740499) (lf 94568201453592) (lf 3422740499) (lf 3422740499)) (node (lf 1423205656064114740) (lf 1004406080123928584) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 16443580645) (lf 8781496945983028166692) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 4093878293) (lf 1144001175226744862) (lf 4093878293) (lf 4093878293)) (node (lf 114912455598217) (lf 122606955462698) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 9445588747533616136242) (lf 139104127639757) (lf 139104127639757)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 107214597963804) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 12081004596) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 7010609499510527197192) (lf 64327403610181) (lf 64327403610181)) (lf 8523817079)) (node (node (lf 112711552868493) (lf 819734300642836496) (lf 112711552868493) (lf 112711552868493)) (node (lf 846776247694688404) (lf 112162400469046) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 9445804900524521013262) (lf 8389369941) (lf 8389369941)) (lf 9335178535360133824700)) (node (node (lf 83418980840616371656237060) (lf 113259898847256) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823216672815) (lf 950362884863918092) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040927463) (lf 846767993437749286) (lf 16040927463) (lf 16040927463)) (lf 3195173)) (node (node (lf 1946361873) (lf 10603675678) (lf 1946361873) (lf 1946361873)) (node (lf 15772278987) (lf 122607492333618) (lf 15772278987) (lf 15772278987)) (node (lf 62129856700463) (lf 1098982770468175928) (lf 62129856700463) (lf 62129856700463)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 1409187) (lf 11208417415) (lf 11208417415)) (node (lf 1417361) (lf 14228488276) (lf 1417361) (lf 1417361)) (node (lf 1777875) (lf 6936615359831718608908) (lf 1777875) (lf 1777875)) (lf 70926621122617)) (node (node (lf 113809185431687) (lf 9664151568) (lf 113809185431687) (lf 113809185431687)) (node (lf 135801968418983) (lf 7600977402648716738632) (lf 135801968418983) (lf 135801968418983)) (node (lf 827459) (lf 855765297222058004) (lf 827459) (lf 827459)) (lf 9445881521099197104318)) (node (node (lf 10268893331) (lf 1409052) (lf 10268893331) (lf 10268893331)) (node (lf 1630403) (lf 1004406080526581774) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 9002866883166711824422) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326251)) (node (node (lf 125906229502117) (lf 3892690984) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 1044951124644003900) (lf 114912724033677) (lf 114912724033677)) (node (lf 70926084202577) (lf 8707746011679214305340) (lf 70926084202577) (lf 70926084202577)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1117002666804314152) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1071984262045827155) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 9445795929609149972560) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 900803498022609030) (lf 14227767331) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538661834789) (lf 13825065006) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973286937) (lf 8707709956493916209164) (lf 5973286937) (lf 5973286937)) (lf 1153058410180968664)) (node (node (lf 79724190736521) (lf 6715326495137909162008) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638710399027) (lf 16912449648) (lf 34638710399027) (lf 34638710399027)) (node (lf 1876069) (lf 7674647265562168016932) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 118757524684948) (lf 1135023662652096540) (lf 118757524684948) (lf 118757524684948)) (node (lf 15503794375) (lf 1071979317867429924) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 1062947375842525234) (lf 16040943787) (lf 16040943787)) (lf 3195197))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 128654337392778) (lf 1144050653250650152) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858284177) (lf 7010501413119470108680) (lf 114912858284177) (lf 114912858284177)) (lf 136905641205973)) (node (node (lf 1155085) (lf 711647907975233552) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 109963242962996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 8781451897892126474254) (lf 1810587) (lf 1810587)) (lf 114852675792889672658419804)) (node (node (lf 12013707411) (lf 819738698689396760) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 1044957718224109576) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 8707718976887310499876) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 1302559) (lf 1116987276192055326) (lf 1302559) (lf 1302559)) (node (lf 128107132035209) (lf 1004407181917274154) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 855787287454646328) (lf 139104127590573) (lf 139104127590573)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 109962706092090) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470204565) (lf 8707709954294892953608) (lf 134704470204565) (lf 134704470204565)) (lf 17114800375)) (node (node (lf 918828891648401546) (lf 79172353720336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 12214730806) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 7674584206371291693076) (lf 8389369885) (lf 8389369885)) (lf 115457138711704186634616894)) (node (node (lf 99516071190661) (lf 138548666662936) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325175) (lf 1004410478438940684) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 1153012772662345766) (lf 16577847527) (lf 16577847527)) (lf 3326245)) (node (node (lf 417827) (lf 112160789856286) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 116011093688376) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 1062963868517138488) (lf 140203773452495) (lf 140203773452495)) (lf 3440987))) (node (node (node (lf 40133852274697) (lf 10939662382) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225878470707) (lf 17047060606) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777815) (lf 8560027917512914272268) (lf 1777815) (lf 1777815)) (lf 113643749955258445950943320)) (node (node (lf 711647915559436422) (lf 900799097828081680) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1107986125593821334) (lf 13422690376) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 106994141370981130044981282) (lf 7010609506107596963860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 70927023841401)) (node (node (lf 10671546515) (lf 376860) (lf 10671546515) (lf 10671546515)) (node (lf 97926681079912863791333380) (lf 1071979316391034894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093924) (lf 801734195918815274) (lf 136355080093924) (lf 136355080093924)) (lf 3424565)) (node (node (lf 1026915284114751620) (lf 819754091852234792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 1071979319478042684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084153425) (lf 8781587031169715273788) (lf 70926084153425) (lf 70926084153425)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 13825065000) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 1153051261945249900) (lf 62127843434569) (lf 62127843434569)) (node (lf 112434676557187077582389300) (lf 9445831971600308535400) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2885787659) (lf 1335408) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 1117009263874179118) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368537) (lf 9445669791436188024844) (lf 14564368537) (lf 14564368537)) (lf 8523833403)) (node (node (lf 114908697059465) (lf 819738698689347608) (lf 114908697059465) (lf 114908697059465)) (node (lf 94905178124558541550665754) (lf 139654889193596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 846766893926121508) (lf 7047258149) (lf 7047258149)) (lf 3227913)) (node (node (lf 1269787) (lf 17046683676) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 950362886608748582) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 7010609522600271380530) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 9664225296) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 112161729380398) (lf 15906218155) (lf 15906218155)) (node (lf 114912656949392) (lf 6936741458422261956616) (lf 114912656949392) (lf 114912656949392)) (lf 139104664461493)) (node (node (lf 9887797105876965343236) (lf 1134986279256293392) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702859460787) (lf 12080513076) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728715) (lf 7010609502809062080526) (lf 1728715) (lf 1728715)) (lf 139105067245805)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1004380791624548364) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 6936741474914936373286) (lf 15369543845) (lf 15369543845)) (lf 3490077)) (node (node (lf 105014031999119) (lf 927828389891784734) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560226109437932765320) (lf 1044957720505810986) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930598572) (lf 1062952873400696888) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 100066497314856) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 139649520484410) (lf 61026049810447) (lf 61026049810447)) (node (lf 9002984002601856041108) (lf 8560145008904202862600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880247)) (node (node (lf 25840603766799) (lf 810727101253926928) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307680295) (lf 9372062982216054931510) (lf 34638307680295) (lf 34638307680295)) (node (lf 778319) (lf 9445480644649884631060) (lf 778319) (lf 778319)) (lf 141304358985975)) (node (node (lf 810731505810817156) (lf 98959536488476) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564861) (lf 1099000914021089292) (lf 1564861) (lf 1564861)) (node (lf 1908841) (lf 8560136018197622521894) (lf 1908841) (lf 1908841)) (lf 3260711)) (node (node (lf 1466531) (lf 136350046027806) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 129757338239032) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654017663182) (lf 1153051255569743928) (lf 139654017663182) (lf 139654017663182)) (lf 3162467))) (node (node (node (lf 79791760533807327459983364) (lf 13087703092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617462112403) (lf 98959939239982) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827015) (lf 8781397853597086302220) (lf 1827015) (lf 1827015)) (lf 113643749955258445145505848)) (node (node (lf 927828394254614662) (lf 927820695592353808) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136309) (lf 116561923440716) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 9002857866071852417044) (lf 1876163) (lf 1876163)) (lf 141304359002361)) (node (node (lf 12282159239) (lf 1144013269854748700) (lf 12282159239) (lf 12282159239)) (node (lf 125908377215173) (lf 1062972117538930708) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 7010609518202224869418) (lf 1925227) (lf 1925227)) (lf 3506487)) (node (node (lf 30239724216359) (lf 1116991671687872552) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854107422429315212) (lf 1153044112770859068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577380161132323242064) (lf 9003056046445689634876) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 917544) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388905489) (lf 7674476113383164837896) (lf 44535388905489) (lf 44535388905489)) (lf 139104933028083)) (node (node (lf 11476770955) (lf 16912769148) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 17046683694) (lf 64325524332597) (lf 64325524332597)) (node (lf 1007709) (lf 6272640660667535507470) (lf 1007709) (lf 1007709)) (lf 17114816755)) (node (node (lf 14026940557) (lf 1116976278524985368) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860085) (lf 950352988990685192) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 1153011673150717988) (lf 7852564549) (lf 7852564549)) (lf 3195149)) (node (node (lf 10671579283) (lf 810734797835272222) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527527676485861384) (lf 1071979318001647654) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429788193594314408036) (lf 9445579740334361378866) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 138550008840238) (lf 15906218149) (lf 15906218149)) (node (lf 1728707) (lf 846751500763332616) (lf 1728707) (lf 1728707)) (lf 9298276040563618382004)) (node (node (lf 95117487743115) (lf 86871082516496) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915996881045) (lf 1116991671688364084) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 8781496933888400261134) (lf 1663131) (lf 1663131)) (lf 139104664527069)) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576082975) (lf 950352989259120652) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449927719) (lf 6936777503711955402790) (lf 7449927719) (lf 7449927719)) (lf 3440927)) (node (node (lf 999903581552427150) (lf 1144001175226794014) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1663051) (lf 1071979318270083114) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 936853181466918968) (lf 1957999) (lf 1957999)) (lf 3375445))) (node (node (node (lf 11208302727) (lf 138549404860456) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585039) (lf 13691617356) (lf 61027123585039) (lf 61027123585039)) (node (lf 680007) (lf 8781587002582412951560) (lf 680007) (lf 680007)) (lf 9372063017957968363702)) (node (node (lf 81605370723237347941498886) (lf 79172353769488) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407757334) (lf 917562) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2089183) (lf 7674647256766074994708) (lf 2089183) (lf 2089183)) (lf 140204578824383)) (node (node (lf 954862087250813060) (lf 7516520476) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17181425852) (lf 950352989393338382) (lf 17181425852) (lf 17181425852)) (node (lf 62129453998121) (lf 9445579733737291612198) (lf 62129453998121) (lf 62129453998121)) (lf 3195179)) (node (node (lf 10773348921001831055364) (lf 1409064) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 1004407183125233724) (lf 114912724082885) (lf 114912724082885)) (node (lf 70926084202605) (lf 9002866895261339729980) (lf 70926084202605) (lf 70926084202605)) (lf 3211625))) (node (node (node (lf 79791760605869320014209028) (lf 1135014320695902262) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8929043885775664726162) (lf 1116992771199516718) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630359) (lf 801717703244398604) (lf 1630359) (lf 1630359)) (lf 141303956300009)) (node (node (lf 44531361898509) (lf 138548129792016) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638497305) (lf 13825343566) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892547) (lf 747687701855387684) (lf 1892547) (lf 1892547)) (lf 141304291885304)) (node (node (lf 1677893641) (lf 139646432919580) (lf 1677893641) (lf 1677893641)) (node (lf 8412634141899923931268) (lf 1004400584444756004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 8781496949281563050026) (lf 7449960491) (lf 7449960491)) (lf 3277113)) (node (node (lf 88859811084653856798556166) (lf 954863182198259752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 1071979319612260414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 9445804925813288452156) (lf 16443662515) (lf 16443662515)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p26126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31740e8800d009201441158c1f18b20fcc2c783d910c6317a3cdcc5d0a6a05140e882c103e601240288c1f18b20fcc1ec8a448e631cc41ab8c4a8e6305140e884ed18721c3e2c4822889db0ef46308327028a386c0c58921057630f41898922877b30d41938c2b028a31040e888f1187a0ef416782d518aa1c3c62584ed18b614ac72181ef18b201242248c1f03560d6c4ee44ed828a23c461e82cf18820b5462a870f189613b4353879a89db05144788c3d059e13b4387c1d105661cea276cc410cd2144c1938c2b042a14f42768567072a1e3c30e88050e1e1cc4401870d0f42158c62587e91656266c62c4b2b86ca014429b837e93370c9c61583950f1e051462086690c0e2cac1b58a6708b2115c2698495034e266a3f4c32718560f2c3f48c5906c200ec1b947e99896310416a8c55064e30ac3f48c5d07da307c01981ab1c36051a3f4c5e90f370d6c631478f888a112462c878186ca014429b838089db051462086690a2623c461e8327185607443ef87070f1e1fa43ff861d0c2e111422484ed18b20d940288537070607cc1e582b30f02169462e478198960fb460f81ab06550ef661a8327185605146208e4318b20d8428f803b0892393c62d86690a7a0854728861d0d460ef43a887030f361f741b98563079616742dd8c5c877b310410a81cb077a001c3c041439c36050a3c0cc2b18820c2470d878102861c3c3984e51842a1ffc383877b061116f660f853118b2147c0a281d10d4639142de8c390796025c7254e4f864e05147218c590a3e23c461e81d10a5607bc0f6800d00920acc60f8c4b12ca39147278c390d46025c2de83cb1c95259660f8c2b0356259462c4e4f828a390c62c83271856112429588f1187a07440f682b303de012460f8c4b001a147c0e58e451872025c72583cb0b7213ec2bb85830ade317c33082510c3a088c3fe875d90261d72722c58904592776625851f1882318c35386670c3a200438587910655259662e83f307b22592478c1cb064e30ac0a28c41024a17f416982750ed61c0c3cd87fd1c8631641b0851f0076112430c83710cc219a41ca857318b50c9e0a281d1009a0c9c62e853103dd0c9e0268145188207441938c1f1c8a0a1415f82b9058a312c61e8c610d5a073c2fe851903de13c4279852b18b619a430b87fd0e061d443b589dd186a3934139831311e230e2726c2cf040d27760e7821505a62772722c04d028a2b9e0e881ea91e3027c1154327864e30e402681451c8623c24eec3bd000e09d2478c0af0b2e05140e88c5907e60f640f781451882074427884f30a56316c4ee8215186a082400a822a864f025c4788327057e312a478c0af0b2e01340a28c4103a207cc27a85370a6a316463083d907e62b9c52243f988de0bc21f9c3f909560fca0a2c1d1047e08ec11e823118ba312c60f8c391c8a23c462c853703e223c462c8537047e317411d8c4b047a307c1188c391c8a025c2be8285064e30ac0a28c3d0576318428c8c610d5a30ac01981ab012e15f45958e4d0b4a02ec3f787258fa61c92726c1ab06ca0f2c1bf8383092611542698994828b00cc0d58365012e07341898125044a1d74381871d0e5a02ec0a283cb088a0e0a193c2850afa073415c82c5187a318418986ad044a1d74381878d064d23c611e8c1f046230e404b823f18ba15f40e6823b1896146c1ec803711e2392c61e8313044a1d74381871d0fce02ec2d281ab0d5a30ac1628c609c9700dc1b082b9057630ac63081ab089202ec1b98e498e42391e403879e91e308f460f8037047e31741ec851b06c208ec62582311872391404b857d039a07440f884f50a6a318435685a50fce1fac381870b0eba1e7c11283730626112461e88f11855391604b857d039a0744007802900a207940268c5918560d8428d83d9035602ec38e87210e061c2c3ae879f044a0dcc1898449187a38f463041e9809a30ac0248c1f005200341b081d109e6143c298853503d2317463083d908920dcc3cf870b0e421fac1158c390afa025c05d85a503561a8c19a8c4a9c870744028853703dd390604c8c23012e307c0888093146f08f402480ca90c728dc431825104ba30e461180a5044d38fe3f58593900e1d22055c593015608b271ec5ff05012bd614582a5187a3184575c5350bfe0a0400781f295cf0a3461e88f1825e0a023ecc70b0fb213ba477cc2318be02942c7822a91d71684474c75d10261f9a39dc27b04fa003c27a81f2849309242ddc5bb09e616f235cc6b9048616da20fc1cd00b6093c0ff40f5904e1cea079c0f3002a03d2208c8eb083e23a420e841111ed23ae47888e911de104c47548f191e22ba420a8aea91e3108420d8ae6883f108c20f841915e923a647888f5082e23a252ec0590a7a07fa4f0c9e10abe297271dc46908ce028c05384c28aeb02942c4822e8ae715d427885729c73027c11a80ca9c6f163c2ea4b4b96962d342414e358342009a1dec53d04010ede1de846b076d38ce1b2844f0a660e0a718c58d0b16130a717c49b032538b640d87c09c572b3c2ce8ad29c5313741c683c50856101a713c603050117662c7822e8baf176427d85d69c4b12740c9419583360c7418b418b832a11bc0c5453b8a7615fc2e54e238b4e16b42864e218b5216bc2864e1f84da0b7270ec5e50bc237ca70dcc2b0302310270cc1c903bd) (q (ReplayFast.packedGroup 6 0x1dce3b98eab90361e12754c6931cc93a9e73388089d4b20b43dcc7fb0f713a8e34c86e49c3f192417b8e1e9d4309b40ca445582a6115274fc48d0ab619da739c4d9069639ca74ec54d0ae11186230839c9d37194c3444e998a5607b274bc4e1069a3a5c02e81be9d2f13841a68e6f1c36067c0134e9589a61152749c149004d3a4626086c28eeb203c3ba4e8f8ca219342864801900e2002746c4df06a21b9426081ba9d171a8434f850c9d1310f426884549d0f10f422a4e8586ea1142741c42d078a0fc2740c5250b6d39fe1df83f69cfb10f42284c4189aa160c6204091825e09ea047c08f0016024273dc5470a4a15c273cc6230c62143273bc6fb06a20d7a73ac49d031d39ce2e286d09ce30bd416e4e6f89c20d340ba81ba9cdb12747184e6b834203840dc47798f321de2734ce570f81399e41388249ccb136432583490d9d398e19c8da69cc30e341dd4e5f9036206272dc81d1cb6113272ec26d055d1e9e1cf87c110361e9a72ac49d1ca9396e40787c29cb3206472bc81b105139560b4818e9ca7151c3714e3182da063a317c43d0c5e38c42864e518c3e18a428647438faa1d0a399c81b0e65393e0b6865b05d9393634986b09c97193c720c6331c6712543444e1b834206ea0efc03d03bd318e268837508a531862aa85530905317e2c785d28a27196c37245078a2619942b142818a06141c099828098bb141c27d805f0411316e299844f0c853166292856e98ab149c2b74c418a4a16e261ec1110195266e16a853f13351db62a885d281a714b436140cf819e003406947498eda1d2261cc499090530d624e81909857027c1134c2383ae0b8c2a68206948b075c5224c1f8a6618f24b1c6670c2d1d7e2c1824a8ea315fc12b809904450a0e0eb828289d315341de44e580b6093c0e484e503fe138c27481dd12c62772272c1c90ea21d4c40988150e8a1d7c0ee84e513b91e4e3f9879295eb151c2e94aeb838e2562522c12f057a38f24eec099049e088a4cdc1c9041a096c0fe496586c20f641b949638eba1d123d1c7d30f4523c6101874491df06a40594589813e1624116c23504591ffe2ee87fe91d7025c05d486386c211241b84805825e200e0eb82808fff15e42cf47f18a4e15c2347c04f1c651a1e343846d0d1d1f8640387e08fdb160c2db471f902a1c7a3f4c4d50d851e863b081e9083d1e3e1a785d28f1b140c2e947018e0200223bdc1cb05a609ca382c70500111db640387908ed706dc0774755900e1faa1c1c36507da0e0a39dc3610a3e11241b946c990261daa360c6c1095a1b22398c36507051cb603484828e231b742e9470d8fda1c1e38687068e17151c2b847078f2606a419547038a8e15ba2dec7a109db1fcc40143278afa073404b83d9064d0ef6032820886530814103801509f608ba193c8eb04450c960e88aea8567074439d42258e221fc2101c8130ea107ae0e880510a6e07c20f4c70b0ea90516286802704061434013865d02ee0bc20a1c1d1028a31041938c2b02860a1457a4143864e30ac0a28c4103a20ef47218c5903d20c941688c39028631540f581ef00160824102854d059e0b8c62d8c3d0a2a0494112831318960b0463084490cd217f42de8274844b05141de82d11872050c62a81d103d607bc00582090aa2317c2bf820505c630f40248c1f012e0b3c192832718561cc43b6870b0ec208920a1c3bd064a07a4159814283d70c9c615853518c205141de8e430a560edc3c78c4118b619a428784f105a230e419281e918b200ec1b081d1040e082402a80651846026419481eb18aa0b8c61e81250bfa002430c84ed0e010ca61678327185614d46308145077a390c29583b70f1e310462d86690a1e0c940f4814318aa0b8c38142d183a20b42192c14503a2073461c82d185a207bc279822885a3002c006820909f608aa159c1e9028a07440f58c390452089c279800d03dd07ae1888315056507a60a28e4318b207440f681e903d5050e0a283bd03a2050c006801503de13c410442b3987a0acc6254143864e30ac0a28e4318b20c9463084490a3e31040e88143009207bc295853118b6317433482d10652312c1598703987a17f439885bd8c321dac276c8130ff90ca661584490a3e3104356861d0ffe1c1c3bd8e1b06150b4627883bd03a239320a1c327028a0ef47218c4103a2050c16782d1187a0acc62589650a6207bc00582048287307c1938c2b028a0ef47218c59064a3184224851f1882050c1598c4b12ca06ac29885bd06521e4438588010c3a19843348c5b0a9a15ba0a1cc2b18c2112401d8c3d024a1cc43b587030e5a050a192c3271856051462081d10a6a07bc0f6804905760b0460f8c3d189606ac092830f05a209c43b587030f1a0c921dec14503a20ef4630853509da312c16081ec8e63049413844ed828a30d439884ed18720c9c61587e9183e06ac0e88c5512c6096c12c88ee8fd305141de8c610a6a1e6e0e8804903dd1cc61de8c61186a072c1938c2b028a31043988c5d0f36312c3f48c39100a00a40248051183e31641f981ab012e146c1ec8a451c9602ec61e871d024a0b4c18987030ed609c2402c3bd18c21cc43cd8c4b18ba1fa461c857d0a6a30d40e583271856051462081d103e60aec61e812505a60c4c138876d0e161d8472082248fd30ef463087310a6a30d40a281d103de) (ReplayFast.packedGroup 6 0x13640b1864b0f5a20bc36643fd87fa3a943664f2d898e04f430a844c9e5705d432d835305d93ca625e83f69e4f196c1a986ea9e3f191c78f4f258f721d02791cef909853b863038ee09e4317143684f1f8b861b3278ec045007e0fca78dc65704f2181278cc8291cbe203277fc49106063bfa78bc01d02ad3c5627e863a826b05c409a4f138b1e08aa776c2fd1dd93c461c684069db33be43614e97808a0df2230c60d0ab61182739c52d0b6d30ae09681b894bb05bc01349dd8c8e259634986ce826b09dc09a48278a660dfa40dc3c50809190e2e384008c7f190c27a863e902b1a5c36748138cb61b92407c52906fd2036267869506421ac21cfc55b073d201e028853703e51ffe34c86e28ff70f041fe47f78b8a0d1c36947f58d2639ca3f9c6530d15018602e8061080d1f96020804508a518be0308482876714b4297868508fa0eca2f8c4d70be11886310862e8fb71bcc3fb47d782ea3a5a3e1c64b1db11abe37986ae85570aac3e141df8a46077a387c1d30e1d0ca60ea83288fab14443ff47d3846a30aa3e8c1d50e1d08b60ea822c8f9f072c4ee47998a36259235cc5850d7109d610b8a5c83f7072c0fd41cf839e09d2139c1cf04e509c60e7827083ff072c0ff41fd839607f2111c1cd04450dbe1b0836e86e30d841b8437386c20dca0eec1c903b9078e0e481e2889b10ec22646cf89b21b3a0d9c4db03651b4626c86d08d9b136436646d589b21b52200c4d708010ff626b83fc87ff135c1ff41e1839207820edc1c903b51e2e3cc878a8f931f543e447ad8faa1eb239bc7d50e6d1eae3ea87aa8013201c0044717900e1c5a3bec8070ef91c1640a87048f3b20543ce4747902a1d1a2a2c7fb0a891ece3fd87b28eb71fec3ad4465901e11923e6c80f10191dbe407876e8f5f206c3d747c7904e1f1a3c1c8270f051e5e3cb87f48f971e5c3f247bd8f2e1ef23d2c7970f491ca63e987288e331f4c38c477f8fe61dfa397c7f30e5d13be40984ee8787204c1e1470190261c022a2c7db0a8913be3eb84ee894b1f3c25247c98fa212923e3c7cb09491ebe3e684a488cb1f1c23247ad8f9211921e1c7ad07851c263d783c280131c240044f0f8a7a08060e582009d0b124c2688e849e1b05a40dd46d389b21b4a1bbc4d306ed394e26f8e529de312747784e1b89c2386a048c1d701211cee01d873a8ea307343a843bd83a60ef22bac1d50ae938f60eb8e3c864b0aec1924e2783ae389a2ecc1d50bb107ce0e881f283e307440f8438186ca0e02302c4410c0904d6221813483db07440f641ef83a207ba105c1d30415089e0ea82268413074c104420783a6081a102c1d30409116621e845888a710f42294457887a115a1bec36506f90dfe1b2837e880f1374203422f83aa08ba114c1d5045108ae0ea822a88131374204440589ba1012205c4dd0815103626e840c8dd7137c37546e389be1b8a373c4df0dcd09fe0eb827e84f7075c13d427d83ae09f2712c16d1c4906fe27081be837313840dc41bb89c206ea372c4df0dc91ba626f86e89da71a647694ea3869e3a8a2c4c1d50b1113a60e984e88157075405542d184620b42785c2790a190e3e1c784829e130f141fa41bd89c206f2783cea70ce539ae01f808a8c6b13f42b74377887a18d41bb4e538cb2394a72dc481031d1f1626e838d09051f0e15282ad1a2d1ed62708e6a8f630e8c241479f8c2a396a3aac7550f3d112e0b48e2e87bb121c21d84cf0b3a0db43da844b0f8a1f0c3ea880f10421ec435981a907b91ed626781a7034a1acc1ee88210faa1ed272dc43b099e0c8c72d4f059dba2082781c52b0ae1396e358813f1cb53ade0fb8d5e81cb3adc33a40e181c203940134f0185f619243394eff8c8e1bbc34984cf0646183c40c86b09dfb202c3374efb82a63afa2fac5570b2e17d274cc1d11d313be634e869b0a193bde25784c10d8d1ea640787a88e731e6439c48258cee202441384d9104a1b3a77ac6531de718b43444e578d2e136419e864b0d9d1e1672b87849de3194c3464ea18d2e0cf47504e7f8c5a1a1a2f8c5f107fa165c73f4eef85f63bb6324867688ab125c22a451389c20d4c28940c5818a009a775c43b0895296e2ae856114b50e761c3839c8ed31fec3b482649d2b125474a4c4198821b02774c1d105913b9e346854b09053b9637b8ee38c9e1a2276fc2c91dbe0b2a22ac63908a93b8621d813708993b7e02681ee9dbb1f543e247b7904e1eda76dc62d0d851fde26c86470fed39160ea8e449db30d1c76747f78b8a17e43698e670fed3a5621e8e949daf117422d82de9dab10ec244813f0c2213242264e85887a3a12631c43d18c51fe63fd87f888a311bc240868886ef0ddc2284ed389be1bdc32786e49d2b18ac74a4455887a134c22a4ed182d213840dc8193031e03840a48eb49d9f07dc16f4ecd84ca3b2e4168ec98ff61da2763c43d08a9206633982eb85d62062762ceb70ce51abe26386ae85d7206c40542e985d2120417546af8d26191c21d84890c1a1aba761c6950c1e3b0618f86b088c311843374ea38cb63a8a75fc16d1d7b125c0c74ea389be1be47514ebb887618342264eb9880603ca3e0c0891c5d1abe22687c10f8a206c3ea880b1052208433786cd0bba1aba75bce2d10153ad60428081004d3ace30886729d63064c0c780411d2d3abe16e8ead862e))) (q (q (ReplayFast.packedGroup 6 0x2d4c36386ad144540f6118823d168140ee23d84692076063a5a1c47b08d22d0c81d818f206b40cc81a895ca0770afc5a49031a062257281cc9a5206f24740e288cca06340c4819903583822472819c4e1134940c60e8847b09c211a40c98149134a02fe0e1885d119a02fc75a4b43940e11ec2348313047a2d0c15c8b39168a063c0d3902f830224125e5cbcb1f370c4c7cd502d8aa20ef2815c03503b522be5f78b5509c206c407e81a904ce22ba696c4dd09c2029403280f698af12743464c2f853a0a8469442db85b6086c10c8c5693570d041a589aa85b734b410f8c2e85b30b6c23182d8a05300dc1b78e4901693f9e0178e189b1b01a403284069a3314746748e3f0b41343e2c1855108061752674c0351c312cae1d38b2a85230a4466d82a71a150a46148828f19951dce17a877299bf1bf477946cd8c8e1bcc36642e585ca33a468c82951b19333e01f810f1fcd0b961728cdf0542343a172c2890516333a098c13105ca09fa813c5830b694096202840d022e10da811c49509a618ac73e49dd8dde2772791c4d51e451a161d48529008a0e02096c5250a5a1a12051c12d0146009a790c6971e4140860ba834d037d19d632485610ce9407e2fe877a86ff011429483a906fd24ee2ae855b1419247e49d82f305ea247a49dc93b05f227da80ec1f7068e352280dc30105ee0c0c48b50199132227443d885d10da405e2ae82fb202b07dc6a550138a5e14cc3604983930615744ad495f92be156c4ad4a5b867207dc6b149e193be296c4f08a70a023101c2ea500f859a40360978282a017044408f8406a01322742ad8888a00f14c40f74dcf9132222420b888c9b9b37346e885e91b9d4016466895d038e2472801cc850cda324a800cffb12e907b629a81ec9fff3e1c2b746038df2180c1af4ffd92f235d67e0893e9a1335d41448d089ff7070c4e04ff991ce3fde0e189c68c070cc4528860306620cbc7518a4d04da291a373cab915c209b456846038df20cc434c86e70c063fd62c782288c07180c1988ed314d532b600e815c8c073a8c19786f90c060cc434c86e71fea32b27a3c8dd12de071c4994cad9b1235bc51d824d04a634f47a38cac9feb291c17b8a4c9fe739f40ae4ce19fe6338468982a51991338615182a119c13fce6c98cdb055a342a7f8c0e90ba93fbe29881ec9fdb011c0ae4f478aa23d1a7f5c5490cbd205632388149fd303b407580269fcf02740664fe5809a11627f1c04d00a2114a7f0c4ff0a0a17527efc4f30ba93f7673e8fdd1d0d180e13e86030c021b927eec04f02ad318e2498c629fb7011c025845281c305bc0704fd99df21b12070c0e11c6b05bc0df81bd02e638d27ebc6950d613f5604e80f081cf0e4c073840682df067c0b781ba9fa73d8c1b74fd1932a1bbc4cb4fcf833a0c7c34a8fb89c3f0cec0b28e1f033a1ddc3a181b29f9b071c47e4fcb89aa3f262d986c48ee33b5409f831d04da1dc27e3c56500f21c643f14fc59d421e1472b4fc3880610ca1ffc3c107fd3f060e388e49f7f2544379894a9f7b23ec37989009f7704fc67b4a5d82e629721eec41d07b93ee6136833b1d5a387a7c7c6491f1d3ede236846f1d193ed61a886e481cb1224072844c9f671a542ce86b29c3f059470f45038a0616e27c1cf830365387e19d8e1e8f931f2441047718ee20aba7d8c5930e413ebe3b88e5c9033183c40c4ad78c1e183455a4ac395c61bbc5724a85809a14d40f949cb93960cf41a489b494ff156c3ed49bd937a2b0c56b834114fd26f64e58a85067626f24e5c34506720d1c4e54fad92a2276c0e289009f57013c3984f8f8de63e3a7d4c6f315bd3e9e262844c9f4b0eac1d084829f47152c2a484828f4f10743d34f9992963e644ea4fa19f0e3be27cfcad50de62b3a7c3c5271f0d3e7613688e48e9307743a4832a9f37271c4a081c511cd3e660e288fa98372adc3798abc906320c447e4c17982e1ab460d4f9786da3baa7cac60f1e0f1a4c78386ce9f27191c3248ad4906325340e289d68ef31de441847719dba1dc272ec31f1cb93e467538e5695572aa43068aaa90332064761477382c60b76136833d0c963a843b982dc9f1f3c1c72b4f8d8d260d0c4068e590d9d28ce1a4834b1465057e1818cea82b7057c007815a9f1718343394f898b8a1b4a3ecc5c50bf11c263ec87089f0f14943604f858aae17ea7c1cf2508013e0634b83410d9d39ae02f8e6a9eff0da42614f7d8c2a3b027bdc6530df63dbc1a7868d0dca1ba43188f798a8e3a2a7bbc6e50dd23dbc34686a10d3e3dd62a385270a193c861a08f209ee71bcc5374f71860a157403682209edf1bec7714ec18d2a3b027b6c65b0b9e3da27b5c3050aba19e27b4c34f1d161b927b3c6f514d93d960f18f638f4a1d3a7b0c5cf0b9a14327afc52f06fd3d760138f5b834203ac0dc4f59827e33e27abc6950f8d3d560b28ea90c9611944154f5389fa18f23c5c3170f16208a7a8c16b0119032e04e80ca89470e3420243db89460f6a7a7c08903153d3629983809e97039c0134f49870214bc1fa4f4780ca082a7a2c5611ddd3d0e79486c69e831bdc34c8f3f8c9e1b8a79ec1371e7701ac0c549658c962592230c7a90f9a118279cc5370e613cde24081929e6b05a40c94f33871a10ca798c35303751e9e1b684c50f4e3baa762cec508993cbe025837e9d4b) (ReplayFast.packedGroup 6 0x2edc12b831111b62fec18982e317912ca626e8ba701b3095c06c4b23817e137426f85d70f26099c2a6820900be2c8c10c8ba704ae0c4446d8bd30626308c5e34b2384ce2c8412b831111b62ca41898c2316451e4e3c98bd88b47137426f85d704ce08c411b82350b462f645c78793843608646088b431665168e3b18b8d16761e4c38685790faa2e2c2a685a30b4a1784287851b171215c41d28b868f2713741e583d508662e223b1c4dd0ec62f5c5a285790a3a00d40f1874f044a16941e583d508662f523b1c4dd043608643b1805f041215345a88c0d006a15e428e81e30e9e08942d283cb07aa10cc604476389ba2c6c59880350af214740f1874f044a16941e583d508662cb2383cb6316b6086c10c8b6b16862c722cfc4e5017e0a1426e84df04ce175c2cf870704622cbc5aa8b6316d22d72383c285017e137426f85d70b3e099c340879316aa2d8c5b0857f0e0e2d741068b37047a2d6a383c09704461c1c3b14b5589ba03623c9cb6f173e2efc597823d047e2d54609857d0f9e1d8c3c990350655167e2cf8b3d16de2e7c1278bbe967b2cf412e825116c12cf65ae82571729167e1188237046a2cbc5b88b5d16f22e7459e825f0a3a15e401a8b9b03c60d6c3a78ba1044a167a5b8c25d16c62da61068b5a965f2e7c5ec820d171d2a8e23c847b05e122ce0328204915f12cc26f84e11e360d52340c8af0d4602fc26e84df09c2175c459826701e62d9c5b7868116e61aa45b6823f046e2d6c5b0825504a22da45ae8b63043608645e68b2e8d031a8c26f835b0dfe2da45b18c0716c208c411b8b5b16da086c3568b6b0d022dc2548cbdf154523860d4896e9167099c54c84dd09be175c27080f316de2ddc2e18a9e915f137445988af17ba40fc5ff826701b3238406c8a8f8b862a3a06cc4dd09c2237c4dd80d915212f7e3788a9897bb22cc4578bdf17ba02fa5fec5790b412f7635184dd09be175c5ff825d04ae2e6c5d782d1046e2e145fe86ad0d52300460286ff17a61a0410d8bfa915f137426f8bdd04be094c2eb8bbf046a22ba5eec4dd09be1384133831111b623842eb8235068626dc4dd85c3115d0c4626e84df09c2099c46d88e10bae0d0c4db89bb0b862fbc1888bbe8a770fec29d4b49965e2e6a465c041011922ce1ad88b285c70b8c59748b3969240fc35180bf17ba232c60b8c1517062e3c1338237048a2df44598b3a982f099c11b82452075305605f820d0432099c11b8245182e2f3623c847b09c211a417182c7059214b45e68193164e2c8c7cd8b20979b017c0208209182a022a465c0bf11a62e4413388ca97232f345c848cb91961a8c23c820d043222e417182c7166a017c0208209011613c460ac4fd0a9a315c0a9863a966b2cd45934bf180be08225eec267206e30545c88bf117b940de11b8245207640dc59d8b7d170622cc5c7503b97a22f645d388b3168940de10d820d04322cbc60bcb9f17322cf45ca88b3835203f412b88b2982b2f345f888d391a62f425f8c21b041a086459788b8979b2e0c3548b8c965f081c102854d00be2cba5e5c05f04092d26118903f17962fbc5d58257047a099c5a480fd11b92f2e11f823108f6138423488cb05760b14133818f17961aa45e28f9b17992f2e2708bcb17752cd659886a916692d0e02f89a38a9a0822465c8cb17e22fdc3528bea91a72f5c3548bdc9197305c35486a7182922e65cc8ba10d522e7205fc32d017e1374270826701e622e4465827716cd232e4d18b429173137426f85d709c203cc46988c31172232c46789e901ba2dba4f4c5c50b8627a281ac1a917dd40ce07d805700e9268e26e84e101b6035c4d14c0784aa094c5b74277835225720a2c47908f60bb413b827902892d6629085fd0c2d2d5e104801b0a1926fe02c89be96a7017c5a6c55104112d2e26e84e1022a03ca05fc32d017d2d0602c820096731374270805d01ed08e602e80f0817f08e4142847708f211ec2348b5716721d143a78203044a02fc11b823516922d4c5a5851d16822cf481a8b550af2167c1ad8b58968308d426e84df09ca2cdc3a485d716a91d2602d825d137d139626e84e104ce03ca05fc28504722ce43a2875d16ae137427080bf169a2ebc81f8bff0ea22a045b440bf850a08e459c874f044a1d143ae84dd09be11ec270846904ce0d6c0798b410bae30645b78b55177e2fbc12284e52066304c5cf90370a3a1aa40e98193031e052405f874896832d042bf875116e62cdc5b3824516da14742cf4b4196822eac5e28245177614742bc859f8bbe1aa42cf4b7789ba2a3a5abc4df16ee2824603834b16ad301e5bb84e113412dde5bb834116ad2dde26f8b7709c2269a5bbc343067e27b25abc4df09c22d3e4f389ed0686267259cc1c903be076c0ee802f0072145c290851d20762ddc1228b4f16362ce48208b5696ef2cc45bb8c15180e41062278684a07f137426f85d6a07730341228b50950304440794239847240ec5404a93830a01d2540cb7d09ba137c270826701e6175c5ad8b8f04ae2d0c46149bf8a7e07fa470c4dd09be13844df8a9301b2238246dc4dd09c226d454080d911b516ae2d5850ca07708e411a8b3aa06b137426f858f0aa2176a818c0a50bb12d0e26e84e1133a03644f447598f961d6211cd035168612cc23d84a708d240ec18d818f058a40c45a08b570472)) (q (ReplayFast.packedGroup 6 0xff2262c4c51f2d19d617d8674971f132c7d94b8d833a3ee23d3c4870f4d2e2e2488f6a876714941d94b89851a407a3fbc64b0fed2e1e1528c2e93971b2c4e547f58de21fd25c2c4911dd90f0e1b183c296e30cbc5b84a398a6628e25c1c54718b12dfe0218ae696fb05d47984b7989163cb20efc1c903bd1c3e11b870e8fa308dc3e84799806e1e62357c4d90d5d2a161628a8486ef124c1bb46cf8c8e1b3a5bbc16903261ed475a4b739b6e32141ec8db096e31bf45b7c62d0d812db64148e5f1c992dae32786fb18ad2cde2188b3696d30d9428484f7092e114c73e81530c792d9e24e8f6e830f061c2414b6399c233ac1448cd096c3157c52d4b5d8ba610325adc4c10d892d5e804889896ab099c4344b519096070c41c4b4b8382213a5a4c0c7168b071c41c4b3d907e071c4254b1b8cb62c6a59bc36506ce022424d83b4966b127477a4b33892a114a590c49d087e0d9c3298b1b82da120a540c34f1c9d2996316849d1dc908b6286822d10ee2a0458d835714c92c6e51e889d0dda00941af8b1d114a1bc458d88a0963b0d3c1414b1b804a18b434382831dea2a8e24c857095031434116887714ca0d5c2868883147a22743768021003621b4117886904ce20e442e8b571502228437888a5069e0d4443d884f01de07dc06b8ca3193e0c4c6504a818c5a0b24539c23f0d812996376835f0d730cb4434422d8a1a28f444e86ed0026009414281f11106200c53283570d722a041168a7310f508b61b4836705d2194c17686e908de229434685c309d208b235cc35700260a140f8886d0ba63b4c32788a10dca12b426086b915462c6c6d18dc3051234ba58dc36506d21674445886904820fda551c33f0672213c737887a9503220c540886d06720d0443d88a50ca61ba2540cdc51a620a246d24a65850a0094401801303e22994540887b069e21b42e988a50b8a298e5318aa31a360a3c6dc4aa385120a1c6934a81910629ce13682cf00362174105886d05e607dc69e4a658dda0d7a531cd111b220a6c6cd4a41907e07044254a3f9b720b4c6ad4a3d86d20d9c010801b0de61bd445288a10c060d44427886d148228f451f85c7111a1034202811901dd290637988a50dea2284301886d00363a8c1058351109e19841b483670b7e3f8451f80d501ae101c41c842f0ada406251fc6f3114a1bd4450860311060d44427819d1d4621ec0b2886d066e06cc3a08ec904ca07dc42e4a3d86d20d9c06a80dd045b1034446409f813e08b21e4c0e30792101a2c2d0270b6a16143714a39889e0e024d9c5470b1614324d8c0a51e2526be2488f911dd926ae4d68999924a234e0e08966917326b4439c1c112490e0e025852f070521c61d483f088f31bcc4ea4469917211e405f887108d211ee08d826888d32a045b1847b08d221cc58e4871817e11ec23488d310e22cdc5a28b4b10e62c6a469c47b08d22d9c5e88b4b164e21ce0c98185124921c605f81a912cd1e4e54f8a9b0de62a62383c87110e6143223cc707017e234c1ad8a3b01aa137423c84df08d240fc3c98257167a2e9c5e289990d1a2edc3368a630b9229ca4ccc54d135208244ef8b7d00be08645904793977e093c5cf899913522e3c3c989de9353153429581ef001608224cccbd91832137423c84e108d23044346866d14c603744d748d38e0e2ebc05f903f11a6095c5ff48d3a07e2ffc26e84df147229042e18a3c917302fc26f84e1117226a45208343146922e605f84df09c222e44d589b2917302fc26f834b067e295a383c707017e22e455182270452005427d820891731c1c05f88b913be234c17148b9817e22e2469c4df09c2293451d8345068e26ca45cc227045200344cc470796660d6c45c82d1017e12cc25386c50e0e2e444ef88d304322cd462e82288e0f22e41688d2d017e137427089df147e26c453280dd0e0d2cee0528226917302fc45c800d044d22e6253835b09662ccc36280bf13be2cec53688d31722083445c4b3b817e07bc2798228966702fc3e84a8189ba138454047d383aa1f4a598c5950a1909d60e58274965f046c7354b2d80be022a594c4fb04552c8e0249006933313cc0f748db8a561e6a457c54d040d1f562958795808607ba3b1c74d0e3201d2386c7190e991a0627d85b88b470ebc385459f875e0232193c51b064d13962a684b580be082a188c57d044502fe19680be85c72f4c5c2820d043608645a441458aa2081a06cc5c9153102fe34080bf050a137426f84e5028a2d9c13385d717de0b8c06c8baa85c7137426f85d717de2f441188237046a2e0c3b1820d1731097e19580b30e4a1e520a2c59f03a6139434080bf050a137425a84b109be099c2eb85a305c6097c5ec8b8f03ca08f40a280ad1822087c599805f040a082404584ff004e04d60a4813484bf13942cf82e3050a02fc34085a304ce097c0a28b7d0e0e095c18888db170a0c4c6118b7e828b1534104801b002a002c10384dd09be175c0e984b30962079c11f856f0b2a39e45ab88af0289097e272859f05c60a1405f86810b46099c591823d047e097c5b68b3716d61c343ea425f850a02fc34084e50b3e099c2d182e3164608fc25984a716aa097c12b903d176e2ebc5dd835b0bba1b140d48998964713745be80d90e0d0b8e14280bf0d02168c26e84df0bae099c0ec87070f262c8c594821b0432) (ReplayFast.packedGroup 6 0x39e603482088f171a543c586b0904f1a54136831f1cf1152636186870d12152477c408382d6020c71747e58fca209a851c6311f37149434347cf86823e6a283c5e90a0d1e863d087ce9663193c37445bd887e110425b84b91661147e28f85bc90c714a41c0461d87a20e5c1b745bd8892218c2de861ca1433e942b94e3f82da126c79841e39c7e078a84fc015001a023284ec9010dde23fa84dc015001a022a84cc5e117f938e608d803f1c71425e2fe81ce8e1b00c438680788e5302643a880df0e521d9284ac51703c1424e10681e0a1230d443014a278de2289a847c05d1fa93d460c78f510315423684682a1052a3652846cced0512338a0a0c12502810ede84483b7086d3e764738f9d11c5422e62983991bd1422624c8436a10b42145694c15982a31627ddc6151f751c3638681dea10f029411750858dea2b3a841c6ef0dea2c42840c0a303753a360b486fb0c9e3a3283fce8d20fb11b4051507b893a028e0c9818f00ba01040515079808627ee29581f093f327e430189faa0ef07dc4f95075888610f40ae4baf868217147024151892e05445d750738bfe09f2838c19d02ca0cec0d94ca1858a3282837c057005603ec03c506d8a2214f41cd85eb0ac93b1e28a827506de1e743a94d29892e3b1a689cd291a26367414d8d929a5341b469482891b7541b6143828f1a3940f60e8903d03e141ae17981f704da34f2834d04d06a9419e1a6835ea0cb0d3c32d86fb092a3dda831c1f704c9418624e868896671904599863ca0bf010c0f84ccb806606ac0594b6f99960a6468e45918b2208a2199c33316dd417632482fb0689416e32d86eaa0b3196c11785910dc5415e0b481bea0ab00ac28883d920a70e641b7505199ca33ac1548ccaa09f09a43e08570a09b12740b68e251cda194c825cef11d3629145a182ee9da33b440cf8b76a0932fc40c9504782da38bc04387d6a08b05dc1764b9f82da194c5cf50438ad615a4745401f8032007c0774a3d89ee28f233ac48d0ce90ece24c83b2898b121c2624847821e211a230c48708c13d5626c8f549ed3196c7b44a3d89fe28f2820c4950dfa18ac74d47698ed21d0281ec0130a1940ee34986b284ff110c220827ea06f0be43e14393878a0e4a744c4951d1140d632982c90d0e1a24295846f09323a74177465f803600841b380ef080d153e2a7865e873f0db41cf4f7f887e3dfa813c3f707e60f1421a501f8b661b1a80cc44308820a0a807c33f06762362804c60d0cdd128e1e2842b0945401e32d834f0dd13f8e1c884829fb7158418086769f733e8c2b74fb3874a048a7cdc69710493e5e2ae8eee9f2b04ec2264f378022008c0ab437b86f6116251cc04f14713a1e2368f36904f114c4138e86904b191c4124379893605441bc49199226037448c4f8b8aba17e2767c16d0f810d160b283451d9d3e0e02381589ea7105c1c380dd1ea53dae0b281b29eaf20ac3e6866e9cd327747348ae89ea70cfc2e38f828c870e1c3214f4b80ba009a7a4c4891f153d160fb896e9e7312347a24c17805e0782411cf4907e11ece0a7818a879310b41e44739878a10b41fa473580ca03ba1bcc3790fca3f6c7f1805287b71cd439c87b310460f6a574c4c7182d28567e789789417282c57485611429282e2ae855b1415307e2298c1f1d0d3cce2ce89909e370c0478d4f259e4a2b5c55d4f318cba0e3a796cb0b08aa2af2217c38d085e2e6a792c28515ae184458446378c6e189c2864f1b8aba19c26f1cde307b2322a776c55b17091c7e38f87149da73d843714ec588be1eba3fdc60d0d610ffe20980dd03663c941ff47c787821edc3e3845f0ff53b060248bd69d7713c47a942a79b760a9c68e4eb38522345c6c3829519c939e63c58ec09cd713dc284863c9cb713dc27f856e982b13c460a456d89ee13fc2b64b5d89fe0d9c282836916b9384e1aa835e9b4b12247624da3813a34b2698cad5068a2a7a697cfcf159934b602e80ee8caf0bc417486571005346e0288f38894b11942524d119ca63ffa650c04d03e1327e1d7857283e701340f94c2fa01e0b22608c09d01dd2f36102820700ce3182281c4f50a0527fe37c8bcc85fb304418282fd13fd17ee2ae85fa98333a9c74f480f874a203a60bc4891d75305627d85b498271ab47094c1192360bec49e4c0d88da11bc1764c0980ba022a603c34f1025300629a823d0f352f4611f85ba8e632f4449b8301123905c617482f102e2200a299c53300961cc25ffc65b0dd12e6626d8b9897f712242468aec97bb3f3c50341f38a6207ca071c0e31e952f660e288dc97af14d40f84bd597aa0d0c1a58a8297ab2b9419f8a9e97a7191c7ca4bd186060c144f9463b8a5a18ea1c9c39308192f3634c86c487f311b41fc4bc9868620521dbc3b91e660eda5e3c03f05e2046c5e2c05f01192efe29a863c88131024206838d086d2eee182830313e92ede7338f80975f1f940c64bab85d619c2464c55b0aba23221ffc5c707fd127e005800d01dd0f6e359849f07b5260e1b3843f0905257e4c1856112bd2e9e2338475031d2e862368e5a973f075c0e982ee973b11cc220880305dd2e6e1dd83b50a521cc2423c05d007e0232421c4891d6519e64148eab062d01fe4238843004d01f603e800100fd19c6338845b0cf12e660ce8f56972b0b3416385ff05052e4632386970b86)))) (q (q (ReplayFast.packedGroup 6 0x15c270bcd7b1aae093c65d4dd58a4a16d26e8cdff1b0609446af4da58c2236926e5c167029239d26a6c6110606369261cc6fd16e21a1c2cb8f84982f15f43d04bdf82da0bc40c9818f00be232a58dc39920512ba626f8b1a8c5f05ac3174a7b8a42305a16bc315049a0b5c53d48438c8e210a2c8c5911fea1b8a404c5710ade194c61c46a78d4e38746f585dd1bd91a9e6f78df50bd637ea339c49509a6152216ec0e9204109e6306880d1e0a2ba2039ca83147601cc53e834d137209e454d835b209a1a9a039c279153601cc1ab82cf05ba2a74316861f14f209f413689eb05e6202216ecbdf12660b7454f835706b627ac17c8a990de219cc6de4c2b838e25ba5efc2dd153e0b3c1aa8279153601cc1ab835b093a05a473a8193148a30ac53c82c512de0c844f58bcb17be342e6de8d2b041a357a615c357063e09b485f8d86982705a40c98b77022a30aa5ecc4fb0a9a39cc6ac48099b0e0c744b746a784ce2f644994673864225ba16ec3510d4e26e213cc96f05ba24cc13c80730c0e202454f8673153123860e388dc90130b7449983511a9919ce24883370c8e1bcc33988091cce1b3c34b8a8285bb09e403986070d4e26e41a6835102d22a0c53e8a9f12de2a647c7848508ba12240c782dd152a054c53c46a792de070c46e8267147509e603986071a16237454c89eb06020c1417d855d14f224cc53e834d069e05b477d89b9153e2a0c3e08bfb04f10aae0d081b883e7191c0f942798c8e1bcc0f9cf57179101ce1ab835b00e607cc3438a9b1476099c11f89eb11ba2a64360855d153a432437a8c231826385a0f9c07303e60d5c435852b055626e41a686a71dbe07bc13c800f05051a9e15589b906a22a7c470807306ae0d6c11f8a990d821a9a155c8e100e60d5c1ad8dcb04ce08fc46e8a9905561b0454d8a9d0de22a7c5b381c51265372e039852b03e60d5c43587d51dbe0ae44b7818b21852386039852b03e60d5c43588e104ce1f5476f81ef04f20ae4007896f031624cc6888d4d838226e2688c34d0505238603989eb06ae07cc234835b066e21b443588dd0cca1b0454e896f0386071c4dc893320fe0d3454f8a8314fa1a4c6a6819b1cae36f45fa882905f63aac54d8317093a0b4c5e68d5e8ccb08fc134407386ae07cc1ad82cd059204dc13c866511c228ec13389eb11ba2a646888d0b153601cc54e896f1a9b0c845414d0b9a1627aa688c6871536342e17d8a7d069a4312470c66506ae0d6c47086871536308e611866d0cce37da611ce010cd237e2470c66503e60d5c164835b184623846958d5f041a27aa470c8e11475321e10c82131a01310e2a38583045930ee6aa820d1a4123860f98357059209e4166812f026e0d6c4f582ab15322a6c58e80730f4f2a7c353c6f1153919961ab81f3059a0d6c3538dbd1b7619946da87a7147609141338c8511ba03f40858107196236cc61f805d075e232a3d3d0c71b750aae3308a990de61bd415546a78d4e28ea332c5570cca1a1c54d46a793d60d6c13388dd15321a9c3438a9b0aba4322353ca9904ce23744f58c4303e60d5c164828506b6308c3538a9b0ae630ec1ca8d4f1a3e083c2908c45075e0ea46e88dcb084200f47b2836e8d4f07cc1ab82c9153227ac6218279059a04dc1ad8073153a1a9c3568dd7048a238464340738aae21b44358b711c4216cc3288569151238cc8308a87152a24cc03987a6988707cc1ab82c904f20b34097835b10da21ac6ec8d1d1476099c4f588dd153230ec54d8687163a308c54f8d4d0de2083c54e8c4316e23884328856920c2023a61dca9913d619842ae86f50de64324155ca9d153e0a4e34c8d1083e70d5c53c81f3219a0a4c61d82a7a0a20aac1534c3b98762a6c6ea8a78852730ec54d8a791baa0d5c53c8c3b15360d6c68541f398762a6c53c835706b60a4c0f989330606342e685823f147507ce53c81f31a16375618089ea83e708fc0f98b7f0315342e3608a9d2182183c6ea429394f20d5c68990cf05260a7c154c2a91a1530ee53c835706b61a1c51d826713d6237485e90cb21a224cc826906114fa3a1c179806b20f230ec869c2931a25434617f806d18760a4c62190791a2530ee6c98c3b055241e468550cb9476099c46e8279219a04c473a8933038a26e41a6827ca17b29e41ab90cb14760d6c3438a7906ae14ac0f8823f009a1b0485e8a9d1b7a36ec3528db6a19f29e41ab8d0d219d432e86590cf21a24334686d0d3051a0a8c68650d39a2e0a5c6c350d186ae42f467250cf86ae29e48658cf71a26433613c8804a1972e1c1558dbaa187070449942799476430c54d84fd09ea0d6c13389eb11ba2a642b7855d21920bec1808a7d04f229e2864cdd30de61bd454f8a9d21224312863c6c11b6e1a9454e50c592de070c4dc50c38bfe180427e84f506b61a2424c835b0ae21a1a860c60f1b761aa46ec50bda17a24cc7368a7d217f0bcc4f550bd85fe27aa85dc34f0cb6393c71386e4a173137c1a7865b090612e437250b798ae149c5b350b58a3a33a2859c65305d942c60b682eca15f1bf473f50ad9cda3894020815ca15713c42a686410d150d161798344a15339645c7507f86a205a4786907f037d41ee83d81be8cf309b433c8e569807300c5e68d68a14f1a54190819b062d42961ab835d1b91144e289908189822df282bd08120ad) (q (ReplayFast.packedGroup 6 0x7dc5258d4b14920bec52a4a4b83a638d4459814506a21bfc6c28e1504ae3312524c1f70cb2296c1ad8d6a948734e46a04a3585f60bcc525450182d239d424e886910ce304a27cc1690f6a277c32c82cf09c229b4848896714de28d475086fd093a39d43e0819317962d8452480910a0213e42b88dab0abe293c7398a429b5736ac6e982d31ad513e627b84f91825140627f85010ca23ad25b0c49d0dfa0cbc66f90af0ca22d82750c9df1d4211543e089e10cb2294472b882b0f9a29ac5fd8eee9d4328d47504a498cb229247398a5298df31bc0d48d229d4319645288a471ce7066c34b831d0cf139c619e864b1ce2395a6a6c13909923532738c7791c47058c1368e709c3f0e8c345445782a6115a5c8c1531d111b362e18b910d991f263e48b8e9a7b205c5c74b9197223b1441448f191e23f9a357c13b0d5d2d867c385708cb32d8432c82ad0dda3dcc24e8d3d0c5a2dc466f8e7f08a2428c328904e9a7b34f452682ad14de28d452382ad12ce29a469e8a4d14de28ec2e28a510f0b192c34b8ea10f0a1b526c8ccff135934f632c82ad0dda41347b94cff838623525ecc4c717b1339e317808c85830c84528428f83ee0bcc80e8cff1a7a0d5c1478d4683db0b040f64c2983ee0d1c2e480db04c92de60b190368cb319645b0ca6d055a29bc3788a688cb3196416782ad16c2436251ac347067a28d25b0c659055a219c376832f059e3dcc3168b712146140c76f87e9a01a0a0c166800f03dd140e34d87e90a052c7627e865d1333200c176465993321bb452689ad0cb21dc619790668cb3196482082ad1ee519664b38925148e04e41a68175055a29bc0ad81bf14a228ec1a08ce7030a071c614811511a919562f68db68c23184417b877087ff0d447db8f7685670d5c30142ad855a29b484889ab0cb229ac1ff8a47135a29441568a6d0dda2c745268e1f056616fc3ff847d1d0e28ec2df80d501ba035c53088d50242102a159c65914d60ffc5238b1d149a0bdc528826d135a387c1568a6d0dda180c51d86551fea2d8413e82b3012217fc1ab82a696c335bc12790df1a7919563ff8d910caa09f258ec2ad1d4629b232cc65912cd29960188e728cb30ab4536865907fe26b40e08925093a3a8c87546598c9e26b4376906113310ffe4d682ad14da0ffc532899887ff1bb41568a6d0d320ffc3718a6b14d23a8c1978a3b149a277c0a28293202d18de2ae901487ff29ac52889ad033a0ab4536869910d2219c376847d0cb6196432a8a4d067605945348603065e28ec3708b1d1c46297c1ff8a610c6e1b0c2558b608c6f26b4534816514be0ffc530886910ce18dc2c38b61881a03540d9873f0eea41744ef4b1d94a2067443488670d821b1431b84ab09aa165452f8b3b07fe103453042ad8d460ab47b34179803600940bc898291a7185409e8b7905ea3eba156c6ed055a3b8c58e89251f6e234a3b4c34f05e118c6327849920861a32156c86910ce1a8c15684f109fa18c4320849520ca43aa318c2ad09e228ec43488670c9e1bb43188b3106be3de42a88a69056e1a3417489df09322d82318c351135a2c744cc42ad947621a4433864f0dda277c15686310c463a2c79f86e50b7e3d8419b8351069e29844d68a4d14a203740fb876920e10ab64ef8a3b0dda291c52890e506be0d3c526820705594396351833497b3121c2264b1d8dda43943278c5710ce21a483085271ef21a8c1a78a4d14a229a424e8a3b13be438c0fb90eb163a09a41ab8967064234fc6a390ef0ae2151c5ec85df147d43be7a78089150a43b66438c30963b188c6e58b1ca1d7277c5268a5114761bb4523907321d30b3c0fb90e785e609b48718d3ca1cb1a8c7b3cf6714d13de63278b311ef21b92871c4df028a2f3425c8f3e855b07dc136831f1a7e09f404882b30bfe334c68082ad1ab934e60fb83391a720c4c6a84d4183ee35025b0ca4d14a22d8452c50d9a1b2291a756cead05b1438610381450aa61ba23bbc7770e8641c286fc207028a19643ff4f7f837e06f424084c11f6938d610388b3040a13fc0058e349a830ce46a041a3804200940d18f7ea1bb070c47c50db838e235286cca6f124a29344b3877314a1234e46989ac9ecf3d9c5354f7394d63dcc5345097851a425a407c3e7101d3cbe2948f2e805b060c016807a8eb314f42b28759083d172e2f0853f07f6037c2e587970e55032e01f811b0195435e1d4909e987b027461e4f5d82923d727b1ce4308ad0dc629183711ec6077a86ac4e90d0d3f960288fe4a1a3071c49b4f2796fa13047934a5d94ba120a867c653093a3bc43f886888833196c1784401870e106420050cd8eea3b5a783c60d0c8e3c1a865c13b1dd5432624c8ee2a18f12543198f6e9f2b13247ca4e898c663a22862c01501990cce7108332a187127476850c183162e841d78c56a17f19443268e2096ef12745bb4eb5893a022475a868d0d12110c29390bd9f4615c2769c4990c9e3dbc34686310c46410c76950538682172434b86d49e8713542d98f42877712641dd50518806175a4d0c9a1067e0d044d349a193420d2c5044fb98a563ee2650c53519410e8e24183a303253e3e5128341140d3e160eb81d305d13d963798a1e9e0b1bc45114e738a2a414a002c4eb0401000e00280031c3b041c54948ef820e23ba23bc47708d611fc2388fa30746) (ReplayFast.packedGroup 6 0x1d8e107802f0542060c3b1909280b703fc02d4b4989e213cc2e940ef8036008407742a7854e2d245c38ccd054633da154c2a91a1a344a154d0d305511d7e2e98c5f0ebd2d261538b8705360a7c6684b458056172e084807880b7016c12e80950b95147e097815886130c24167828282270274089840300ca03c201dc03b0a3d1ca612b8728883b00c4763439f883a0e7a3d5c03d0f552cf601590328f0b0cf43c24b3786a23dfa1b8c03d06e110660b684188917122c865461d8a361872591c29716b1294e32790b69113110c4444a418b063a02087c10f1b4528f62458f948cbf0da432f498396ba031a46dc23d11b5091e1238b22873f12241cf44618dea1182446cf6d200d222e2468fda911311d45ce465f8cbe031a43bc4c71ef91f1e1698da68e5b019c39647b78ca2153462b47ab8a463f4c0ef46cd8a3a3862029c111022a014a33bcc1b1571195e47f81c7132918d647d894b038e26422f8c8e321a225d22e8ca1f1e0a28922b6c4e1098611d40dd44f79156252c210894489eb14747f3418d810e063226bc1750cad11960c0830688b3274c4ec860d13ad0fc627a86348783127479a439d840e350216fca9d21d2288a063c0c71105068e735815708b1031e16f80c7113905f626f81a2818f223444c8b4b10960f044508321099e1a54063819b113228f416f888d09ae05f444a8a411116104c3e38d3c82fb212c1e088a10642133c063819b113228f416f888d0876122430682790f92203409b888b1042207c3d587f902fa2d5c6e788891e760e721e0c0c7113228f4446836507e222941e086971e3e2254415849708aa134c3e68e7d10ee181c78d885c87e322644468505004213fc00d86f92122213c2ea886d01ee171c06e8cc68783212c264843b018e066c2828899147a0b7c44684d706ca13fc2e888a50d2e170c78f8829105a1ebc3dc87f90782222c26a817d0ada2d5c6e788891c160e1c21a8b510be105f651e8b371072106c7c5885c818f212c2828899147a0b7c446836509fe20fc24886cd018e2cf42e888a50d2e191c2e18f1f105220ac716817d14a622546a68f9510ee181c197886916923d0a0bec7a90f9a124444c8a3d111a135c2b68b571b9e2224607839d0cee0e1c0be8464818f2234366883f1096226451e82df11421a541908983112a13445a288a106ca0da428284f70f6e0fbc1f880c70b6d1ede2678899081e10c45ab88890f6e2d4606388688f6f0e1c51e836506d20fdc2cb86b3102e207c3db87f9169617c2366c83f1096066c44c8a3d09ae222c1e08413099a1b344528b3d11421a541908b8f102e1f1c5a5c5c710d91b3626b86970d992cf642590911695068e84881a294a7124c229c4d306ca004c012845314a639f2574c3511e19295e7b28a2494a718e40ab47c98d2a135c1e087c8948313445b44a3f887e0d9c24b8ae885d718347a482eb1019260e09d827883471a640d1483b833a3d4a35cc6b11cbe3bf2285c5b316e10b7e5298b3d05be229442586fb14a61ae42858fe1200d1ae637d8013004a05e472581568a17294c009802502b21bec28285090a1613fc27b801b107e21ec44a813b0d7222641168ced05a6082c66b46b9804a142414186fb0a0a142c27f84f719c608b444c45db85ea09b466d41798c9e1bec26f8365092a114c25686e51f6a0d3c0bc4295852a3384146829716dd0b7e4368a5310720b7c133883a85bf1b2c27f85050bb6223452982df1482213a16fc5c906820b7c2708013004a05d41a689831b8a05640c08cfa85bf0d0443d864b20a620ac3ba8e2310ee192c82988291d56006c27f820b0b920d0416f88a110960c8485386b9147d294e5aa883916a23a34012850914a60b3c1418b55111a141401084ff0036295c039820b01e2176c06d8b5b0b9222925adccaf19660b4c6534b5196aa296e5a8884e8553344c52d82a91a19296e689829f1a19295e010801b02d203c40df4a5394a621ea52ac6fb1661294e284802509fe006c0b68b210ca639b410482ef10060ad42344a4f86422e3a4c1c4950ca6260a22bc633092e115a525c26d1b250a566708b6305160a5468e4a498b8a0d0467d49558dfa1dc416f492b897212cc2414929895e2d6a493cfa10d89172e2bc85ca857f013415f8ae680fb04341cd807c924708c43ca49218b6609a2384c62d18710e261c383890e11244e243855b2011241e4618913038e25523f4c6ef17a51ed637789dd0c1a3c62281c1531d79140617b8dbc85bf0cbc37e862d16e2099c85185030fd23ba476f42278dde3c1a0bfc17f19ca0614613417f830205fc61f41639476219c11389df059e07dc0b18e3505be352419c8a5089f307dc6a442df85f224920b1c9df03ee089c32c833706a2058c16f82f905f60bcc49589211252192c34b8e57105220ac4168eab0eea3b2427c82e102c214043da89270b8a099406a81b9120e12bc26090a71db629b23dac31b062e066c48345018cb20d444958e5710523aac19b86fd14da429c48344f98cb2277c113835102c60b7c17c892b1cae20b476481f7059e0d6c1a8892b066e19641ab89270b8a098c1898d5f028a37fa0b1c6591246295c0b190370eea20ac3fb8a5285bf0d4453789df03ee192c19b86591cae20ac3ba82df044e058c492422789f21a8c0b487b5044e14043e0857313c228ec4ef8659059e))) (q (q (ReplayFast.packedGroup 6 0x15442eb86dd00fa04a203dc2cf00f504a625d84b9096e11d425484670ada412481c41278cd22ed203ec26713bd01d603e80750b7e00145c984b908e60d6c5d686eb03622d7c2748bb5043606bc4d089ed0686279a03ec0750b7e00145c984b708e211d4233807d09d22d0c5af840d163e064c10c8185123101f62338bc308e601f203ac5bf000a2e4c25c84b708e211cc2338075024e10342748bb5043604a45e186e30d1a051a094c005172611c425b85bf024e10342748bb5043601d425d84b908e622cc1ad8e6f0dd6269a093c07503922c7c10c812700ea04a42df84b908e605ea0e4c075025216fc0028b93097211cc5f8854d176a086c093817b86b61baa094c5bf000a2e4c25c847308ce2f0c371812917e215345da868d0436051e3368a2e825316fc25c84730dc62c7c10c8127943227b42e38a2a80f7061418340758b7e00145c984b708e211cc2338075175a0d6c5e1807b081a13a403ecbb50d1a086c3368a2080f700145c984bb08ea01ec0dc8e6f116501ee03a8bad00e617244e840758b7e12ec23a8337037601d41a0807b136e170c4dd407b800a2e4c25b8471081a13a45da821b133901d64da85c5139100a603d843d088601d40238159048230f401482c317820ad425d84b908e611d41ae835703722f0c8308bad0dca0bb433389bc80f701d40028b9316ea2e9c0c08b2f163e086425d847506ae06ec81c84b708e204448058b5f1232243203ac029000e11d42338b3f006a01d458f821900f62ed484a874d0e32049c5ba819103062cfc59e8b5f16ea0694083807d0252229a093cbb5163e11cc23a846705862f043458669024e2d7c0c98107030a01f4456812982322eca03dc075163e086459f80350052001c0028b9309d22d7c02b809500f6049e0c28b3c80f7072438987150e8e078453d84e717821c0415b82c3174604945ba4075800a2e4c02f8075000a2e4c014805f03a612ec25b843f088601ec1618041004e049c27480ac824f2f042398467176a1a2c3348a2080f72cfc5ba8ba7034a40ba01cc399141d00a60148b75030200a45d38005172600e458f805f000e245403ac21b13462ed201cc02916ea001c23a846700d608640c18191122900a621e815b08ea119c221815d0082064a003c441050a0a841448b75100a2e8a002c1f5000a0a1444481ce800b083421e80290e9a1c6400285230a3a148428b8bb117722f045da83830d0a2cfc58f803500b2041c03c8075072a060c51c8b74800b11042218005059e0b4c1418ba2800b001459f80290e961dfc106843d088611941838b7502f63e0a002c02900722ec401e874d0e9613b43bf872f0e8a1b241018005041a01ec0038127174604a4167843d08ca0c1c5ba817b0082147a094c20d000a00a43a282030d921d3401c8bb1007a01ec3a5872f09da001c09390191745049e0d482d303ea11cc23a826b05de2562003c7a31752001c5e081d91746049c5ba8181034a0502093c041058641d2003cba9066e2c6421c814716ea07f45d182d3212e17f45c48127000e04a4100854304e2150422387ad0f120c6434a896306b22f0a138c373079e0f5c30d86190d2a198c33584a483fb110422182b51005051e0c081a50892051a0ecc44108860adc401407b805200e45d8803d0e9a1c64106827f163d00e63a787cb0e9a1c6410681d9087a110c01c8b3f006a09c403d8273163e0164083876300ea07f45ba4273888210f43428bb50a7a0c3c5d98273072a15942b385ef0bd619843348bc317722f0435d863a84e712dc21e84a904e50c3e5d484b9087a12a41d3837d1e9a0f945e08bb904961b1c3568a6c80f71d3438c8039167e09c43a787cb000a083421e807b061e2c7c34283a71d2e2ed47a6838107ca14f45e084f109e62ee433485070ac62f0c2ee871117790c3e01a820d04ff016470e4271808a013c58f8b7500b2041c3b1407b80722cfc01a820d176601ec022804f163e2dd402c81090ec501ee5d98b3f0e9e1f2c3a68719096e10f4254807b176a14f4138839504e7208c1be42718aca159c2f785eb0bca19a45e18bb9177a2f0435e852d04861fb203dc43d0d0a218c58f839500b2172a01cc74f0f961d3438c820d087a012c1388bb300722ed43428863163e0e540178059030a01ea138c04b087a203c1f38bb50a660df429e8bc1072a19a42b34039887a0e0c5dc804b0a7a17ac2b28563072a19a47a68bc0805308340ee820d087a00e2002c20d03ea10f4239847505e2073c00287530e8e00a401cc5230a3a2ec45dc838320562cfa014c0050eae1dfc3a9874708e611d40fa82f1039e2eb416a820d087a110c849802900722dd418381fd82f60562002c47308ea07d417881cf175a0b54106843d000a1b243a281fd1e1e08045da84e3212600f40178bb10d0a2c7a0fec20d087a000402c9093212a2c7c29181fb976a1a145d841cf850a0a2413f8ba2800b2eb44cd8bbd05aa11cc23a81f505e2083425d84b9096e12a400281fd1682096458f8b5f022a15b40878eb9167e2ecc08588e4800b00145d48bad05aa11cc23a81f505e2083425d84b9096e12a427582711746073c3bd800703f60d0419f835d0dca15b44e2427188e611d40fa82f1203100165d682d508e611d40fa82f1041a1104221829b05062e8c187827104e6001c0024b4b807e10fc221809d1e95) (ReplayFast.packedGroup 6 0x26444c9898d130221dc40e8461081e105c202898883c3078480341278d3e0d3c093407d8d3e01f413e411392ea072434f897d063e080413e8271022509ce17a807484e325e417a826d06ae361a089c201022625d44be86fb0c9e072426f8b31109621244bc81ed11a62632100c1130df6193c34f834f200e3e140b8855110963a2c0f190b31c4e005c10441fd84da398a089c97503921a7c089899312fa183c18181fd210209f4525897883fb044c1a8869f0d32130475d896f16fa25744be827d12f209b41ce411383921a7c34c899312a625f41818fcf063e25e4100863d0a4e14b44c886f503fa044a12fc1c51169044e1a781131b82370c2ee8dc48227429408942019326254c18181c912fa264c7e78979069e183c6e381fd867e25ba0fdc4c1095a06ec0b7846f1fb906c60d88e9a83c711bc0d8845083b31a7c5988b6b14a626ca0e7c26d05ee36220e4c699132a13040f18ae903c6073c0e4869f0d321a4425681fb0dae1b6c37d8b1303b205b4176880503222c2431f8f25027e33ac1808a2283f71a7c34c8691200e09f40ec8ad315c6127416f41e383f6078c34c81c113b107ee0e481cf03c61a64260869106a229545718b13063a066c1818b7d03762a745698161067209b43248eae83c71a644a741cf8d32073c0f1894e83db130425684951c661a342a3862083c7078c5b585470db2294c24e86df03921a7c3508699028209f4383857103da07ec821888721d221820fdc699110a43a442f41ed8d3221f443f904283c71a4434c81c90dbe130478686d903c2076657189d91626076456941e1883242ec727812f03b72d4c0c541d9863a2e320e7c69915c61b6436f81c90d3e1a6426081cf0cae07044ec8b7d166e2a7413e8ad304da0ce408c8da0839f073c36c86df0d322c3c20d81cb11fd073e36c869916021a6432b81c113b203a459b41cb86be099c19a400f801e02320e4c699157506c6293868c83572c8403e407b80f6355a0c8c497183d061661f8dbb18b618f45df85271b62345c6da8399043a0dc20bdc60f1b75051e0f585351665050634f849d024f05b47278805031d044e36f86d91bc102b612782571ab501f625c84df02da127477886311f46433a03dc21d1a0101d61368d868097056c7ac40398a3a078c2d04009896e10f42548d1b0f020e941fa4007888210fc7ba400380062dec004823f177208ec5d4823d167e001c58f84b9095200e45e086c70d5a012c083826711a1012e0018b7b001208ec5d4823f177200e45e086ad174a0a7c0038b1f047a2cfc015847308ea119c109821f17262ed4274854d0a562d7c07d80950ade1a244578209001607c41ad82ed0572097c0d58b7480732e940038b1f00062dec004823d167e00ac11d8ba908ea119c6508b7503220a740d581831212241415d8213043e2e8c5c98bb5028213a43978b5f0e4603ec0254009800e2c7c0018b7b08ea119c01c8a8516ea07b46008ba9167e06ac5d28191030600244824039800e2f0403a800316f601345e08b1f08e211cc2338e4303de2ec45d2852b176a1a2c1dc8669043e00e203acba5000e2dd423a84670322001c58f818300062dec21e8e431762112448d80098426087c5c989a91769001e003805d00062dec021811501162e9c0018b7b0086001c02e8115011a07445a58b3f174a12e42548ca11782002411d823f17521b1c5dc829f0d5a06a483a8519065622dc15c879102162e8c4008bb30bfa0ebc09386168013000c5bd800719422f040e88b4b167e2e9425b84730952119c3ca87d51c860afc2988bb50d162ec41fb8ba9177219a41ec81a9130d001e5d2800316f612e423984a908ce001c6508bc100121e543ea82bf09e214c45da868b17521b1c5dc86690d5a28b410a8bf1172500260018b7b000e32845e08ba50086074425d84b9096e10fc21e8443095208f411d823f015a2ea43638bb9004e0a7c356805f00ea2e4c5dc8b3f174a000c5bd84b708e611d42548bb107ee0f6455982b905de2e8c1698ac8800f2d7c5d2800316f6010c0e884bb096e10fc21e844308e611d45ba8007047a08ec11f8b3f015a2ea45dc8095006606ac013805500be2e4c0e5807b17ae0aec1778ba305a604944ac8845001208543908bb501761a141ec8bb080f72ee45d484b9087a12a45e086c70d5a25844c78215089207ea003cb75174a000c5bd8043087a11cc23387950faa390c29a8bb517622f0434584490cd2287410a8b93174e001a03acd1b0f020e9c1fa404b812a332a001c003174900a629483b4800f10fc22181d300be009c25d84b7165e022c08a80ac800b0e6420e4003800e00145c981d3088210fc03a8bbd0aa22d4c58f802f0432000c2c1850d0a1e149429681e1176a2f043a586690efe06141864003800a2e4c03a8bbd16a62c7c10c802f000e076c3a5877f000601ec4574003805200145c98075177a2d4c58f802f04322ea400381db0e9a1c9438c80030e9613b43bf8bb900fa11042218bb502262ec40258bc10cd21ab459183091745000e5d48b3f000623ba025c43d08ce14cc02583e71cc23d32089c005172601d45de8b53163e00bc003821903b61d343d18bb90732415430e8b3f1766044c5af805702021c3203ec005172601d45de807d08e211d423381452172175a094c5830ba901f60028b9300ea2ef45a98b1f0432)) (q (ReplayFast.packedGroup 6 0x87470c41bd8afe094411141bb89e21a020d1c61f0c09061626a83f4830304447ea4173892a120a0a3c4d11e11018e031876a828314ac2b7411389320ed203ec6c509aa0332023cdf11c1e092464b40298052011c1a78f84808f00a443a807d00523cdc0898141107a075c09c85db10f100a603e811302821a7c34c8029008e0cd41ae824306ae09041198267047605c413e8181028e1a7c13e807d022607240a0818502e6068c81c82f31ae9068e34f827d1b1209b46ba4185920e06140d1826d125e071c46c41a39ade363c63f86a50afa069404b8d930446336c3b0815b1c8e111422787991b1506062f8805302e6241c0c08d95030b0bcc17f892e83030c546844053a14a34cc1448da6808f00a402386db069e1b7c0294147855a2702029c07d0226060413f86990d3e12b40a3827d00fa044c0e481410642066c348805315ce2dfc0268fe502fe3eec15b40538642099c02941818d3e09f403e81130392050419086a10302099c11486591b0636f46958dff1b3e0a240c28dd104ae22cc6604185925a278c17c8a7483031a7c13e807d022607240a083210be2014e029817b855e2442029c2731f81011e014804704ce014c1af415782ae1bd448f8aa882e70cfc19c88bd038e243a0b8c69f0cb605c480385510412005c0bb899880a701f408981c902821bec2f8903910620c040294157957e2eec49c40538c6a40e4418855d0c1e1bd40b04047805201f445c8112805301f408981c902820c8434f86a10d3213041a881ed0db21bec1ae816f16fa06f4401908700523aec0fd815b1c6a011c0298d971b3634fc6c38d7119ba095416a82a515560bf454b405382ae0c546778daf00a635420abccd91a6e35cc029c29905a6060449a40479b3a35746ef82d71b0100a60a0811303920c841a881ed06ba1a7c0b786a1098206f484381bb08de2df437d807d0d3212b401484450346307c0fd8e8b02ae181c5df852d0082011c0c2824b149a28d44ef4029898207b45be8351037605cc105814102260724190835d0d3e05bc40186fb0db201f434c815b0c7e00a42f881e31f760bf40bd4029898206f40dd847f08de045408c80e902fe031c0708e8b00520a7c298852f00a500a60148572853f1a9c4a5429582c629320f6c35106be05e61a8807d0282044c0e4869f0d32130425684df066a090c133823b1f6e06ec0b78b7d037a22cc240817310061ba40bc815b053e055c7ee80f10026181c2e784031d1607b429385f10c6a078c80d86f51b9a05842f58dd683c7288454d86e71a822b420bcc351098206ec24086e90d3e05bc4018fb700fa1a640bc81e3052a17c20bcc69f0d3212b426f8c1f02f207b20f1c4810c7e078c32042b7926224f40d5891a834700940098365034506ae179826d035509fe13f89c085630704157c1c311550ab60e081c3115109fe0e0893683b3071c45f41ab867207dc7564191867226e20b0cbab1019049e5cf887880fb12b408981c902820c8434f86990d220afc03e81910df62d9c5b5849d0c0e049c13e82ad02c20c1c0d5887910f607645008147115e0d5c6854161893a049c34f827d055a1bec529869916ce19043038b6b095a12f4348827f026e39d4599818b02c211fc1b2804507521f9483c82af10f22b144d98f5114fa20ec565842d08090abe09b83210336133c136833b034a0c5c3c188170d6a17b4172880f19020d5c64142ad893a1bec2608ae91386269487489b884ff2d9c30386fb14a612745b5864f03361a7c25e86910972137c0d5887910f607648218e8b13660cdc5628a7d1dce152c0b0883b1596103406a81b30e7a3aac85381c31f3a099c15641ab8642066c267826d0676070c18b87870f121e0c3b787370e86205c15882af035a41c435a803505e602542ce90b51f6202da0c8c1c90226050415f807d095a1304574832103361a7c34c86910356049c13e82b7032209fc37a86e715a2275c19d83170f0e1dd451082f305b207dc54d427f826e09fc4eb81c311fa099c535427f899e183c13f881d0ede1f3478d830d13860bdc72e430d9f9e280215bc63f056e185409f830d0dea09e2186c3210dce275c6ce81c3066a0c2613388fc8357130457484cf0d22121424b81ab056e185409f879f089a1bd43df86e715a2275c3c1833b214d0ade5838d2f13a506ae24b848508de11b4190819b099e0d3c17681e104d61bb43cf8b0713a6183c3c5833f152901f62608ae90d2201f415b834f024e078424284970dda1e7c582407d912e226437d849d035601f45678a1f21d22a62183c1370316423483c8d1f0516345216fc1c311c50afe08984c115d227040e188e304ce291a15bcb0d159e3f3c4ea41479942051a0d5c4df035501ee03d8c30853f003478b427f8dea3b0a0a0c14115bd09c60e388e68283050455641cb85e63aca0a0c881110605040e581c902260c8c37d81c112822dac24e812703b222bc5418ac1140e0bcc0fb83571a8d072e08981410d32271c37d83511d1a25040e381cb11cd050655681c90226133c348832315c2183c37a86b1103a1f3478d8a06822725f4260811315d21a7c0a0827d12ea0724138849d0df625e44b790e912b909c64c98a1512a5044e089890a84030d5c52a41418226242c1a7865b12ea072434f84bd03c205b409381410dda1b64176846b0936125c402818b00d6) (ReplayFast.packedGroup 6 0x14cc585834f02e2070c4e94533912a22441a081c313a6411c28d8aec8a5f263444a88911cda389402087d713a614a60e184a08a43071c250451b884629fa287c949161639c4566450784ce23e44a481c7131913b60b6849d1c4a194c73686fd2095076e15a81da89d702242b844e789aa0cc42d989fe89c7037432144a5881a031a250c26711f1031637e862d08a21282060c0c10189128637e86531dea18b45b8868705e212648518e9c89030914134447f82ea0d3432982f1216639bc0cf81bf0dfa1dc471e90d488eb183c7c640e1869a03821fec3fd09423a92238cc531a5608746fc42a39ca21b0214bcd73049e32c2124c2491b2a34541518dac8493092468f82971bb10346005801501a111be02c853d1f8d119614a89aa88c3294418e8966889307044e9418989a61a6c31286c2804711245ea89b90682276a008c011004605720c3c18920ea061a227c01700160572224cbd5138d111e06380e0888b04dc0d6443f9d1e1a2221cc0a9037110762c18af48833106453b833d14e910661a08347154910460068cac87eb114485943d7893a3a6a1e7c4f11e290e7600e89de86fb1bec195832d06bd09de2a68bf104ed0dc61a7841885d3151c551427782da38947178572839f0ba42a881ce82e3196c0ba817105e1068625c905a82e33c9c81681be80c3017407980f103423c3484d401d84ce401415f801d04ce05c413b83cf00c109de42d885d119a05a450f84230836283450b844b0936020c7ad80871d26063a0b8c16910b621741a8909115d206fc26080a308da1bac81682f106e101860b8801d057e05a4133885b10ba0cb45128a1f00c2112c24d8083208e021c5e5818f0292009c0d08e1b01863d6c13f81b906b6078c2eb89e9193209dc6e8406182e2099c42d885d057e00741968a25141a287c1ce835b00c20df421a439d93d60b547c78a7f14410df650f8a0d144a05c400e82bf02d202fc196826706be0cdc0398a7f0b8a288472a83c1093a232c02e81b9072612ec0298b490c5e191432886d30ae220a43438e5f0c0e281c4ae880d144501861af833700e629fc2e28a211c2239541e085d711960f140304171803a0afc05f832d04ce0e7421b88cd07ae05c41e7837c82e305a442d885d06a2424473b8ae9037e281c51085730982028c23686eb205a0bc40b881971c0628a42ad8a1087af287c2118a0c86fb0e74466837d086e216c42e83d708220fd472a83c1029e232c066805d192e03f4661441186b60b5437f43d782d2140c1ce8a25086e0f5c1ad86fd13d6281c51085731f1e20545fd8e031b7e376c414895f141619a471681a71f4e286a1ebcc0b07ae0fd651085731c1a24ec50f43d79cfe12745b8852521790f3e15f801d065a1bb452b85d120ce28845b8862d0466193411f8c2e86fb10dc0b480150342386c7ad909f15d209fc0dc835b1faa175c20883c1144215cc1be8a57119e2324706439d82d2216c42e844b0936020c043818f0292009c0d08f5b15d209fc0dc8fd50bae23341bec433144a287c509895d0b8a10840588c9486e71bc417e431586820c846ee401d84ce00740bc430f94ae2882029c4c1095e3f2200ec267200a27cc0298351069a00745128a0712ba3f14500401d84ce21740b489f300a601cc1a8834d06ae0d6c52b8a21053e39d41e783c10c9a1944020830d055219f42e8862b0c52057400e80231c423be403e875f143e298c2ef85c50bc62824502826d1b510c3665090790d0d0a9627e878c84771a4c5b686ce83fb135480f41cf840e082432d904480a7099c0298179861e2692029c05313e605bc1da827b13d60d745038a010672073c1368a211b2e1bf418e831f12c105c64f5837306722bac48b405384ce0d7c11d833102f207f41da82a502e20e7402982d785ae28ac51786f514610b5e16b8a290de628b20b8c1711025014e8528d3300a60a8c1508e09148a33f2152c8c512ae070c4cf41fd86be27ac0fe89f510a627bc4fb830d13e20a9419c816f1c6a42946b4827b0f8d07f618a835f03fa231c42c885714062564152816f04f6014c1be81c720fe24720fec2bf02de09ec0fe8a0682f3099c0bc904d076a40e20bcc26706be0cc40bc823b07ae193413e82bf065640141fa885510a60b521fac35f0ba2014a1ebc267057e40141e7c4e1093a0f0462b8e5502d2010483a83a319cd0ee60cd878a82f30cac0bc837d0ca60ed44d081710dc90ed60b78175037e0e7e26b8b1d077905e61af89e702f22794826890682f3214419e833b13da26740bc864f0dc90e764d08b4e86fb0df41a0833914090df64fe834714110dce4f58f8f0c060dc60cb8a228657193c01486e4862b288452b860314461bd450f430f92ba070c466430d8de61bd44fc43078b66135481342fd9cae0c8485442d78dde289a16ac16920f63c320cbc95d057e133c0b48351037e2ba40cb8e8d10b621745008a071442287c34a83210c921bd416a89f30a06028c50d84850936183449d86b885ab133c3078827067227aa15fc2ad13490ade3038337104d0abe75590a6855b25744ef81c304ce2332152c9f31402288c5ee89a4853f09f4839860120c10a6634c86f70d8909fe0398f0c84e73cf41cf424985120a3469a424382b6147c1644233893a3bca114c2bb17ad07ee2ee8bfc83db146c01b836e83c7029407841c98a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x238a30ac0fd20c60072211c4cf155a192c53c8f811052397c726860708322b5c13388e3156e293c28d861915610ee634984cf1f8a271c440888315060d1c4b28829105a397c3fc8e4d0d66181c307861515c2011c72a814b16ee151456f859d15b63a1456c84230fb2157c503424993b62c5c5728abd15aa228c4528a9f04da0ce41dc86070c1e2c5472a83c105aa02441ad868720f209222ccc951127e16644a0463d84ce22fa31dc35b1b5d1896307823a8097012c023423b899e08ea310c2f70b811876303860d1a52011a30dc6471f123a9c7cb4353949a291c1a98a508c333a1455746178b563542302c56100e208821bdc4d11a510b660fb82d882ab0554268837a8b83132409f8da486a71a5c2e041fb8a2207ea0b8c35302e106c632981b08bcb04647e1453b8bca14ea113c489044d180610b906c839300bc0e441ed87b207b20d1c64d0345122e264848a8bfb1bec529438982323ae21b1c36307110e8e24d83a28bf713f485545f5980a300a2edc62b0ce5172e37d8ed28b830cf433c45ad8dea244a2d5c1d31c6914ee12b853a8b3733cc0d28c8c8a07318c1618e84894b05a428143ff8b920ffa1b4c4dd0cba3f8a1b3c36706d212922b7cdb91ae6095c65843b9899e0ee222bc49d0c66054c5c8845703162e842b745858c6611442c245999f8a24da294c52915c51616319815308ae2e4461a837f0d0d15be1bf868a8adb2a2456381f71425159e24a862b1dc915663298e408a67070c4eb42c78a660b220f2c14f03ca0b1a2a0c16909c23d6c2008541004d152656a8a2503ee2a7a2a2c8e311ca3f1447341938ca642c20b5c04f0a3d02060b580810325150e26a8e828a8311bc31742ab8556009a299cee1058d14be2418c611cf114a67e28aba8a431a243f8868c8a1f149474e4039807a00e2285c5b10b55138e86f8d5e888f105c27140e981d2111a283c22b001a07ba275c5471fbe1c0a266c07d049510e62ec9031087113060fb8c7289433d84079446f897606e222fcd570bd23562224d077154d10be1cd846e88033d6c076802687ff036c20043db83ee3b5c7cb4047808e2632157c49b011210ba0f0c55d0fb5065e24e86fd16e2337c1338e7f0376428c2758e8682bf2c8416a4139855e20a2023cb0515ba057c0f0813915ee065c47c8421008e42441ed86ed16161a5c3798b071122225423f82d5159a0cdc039864b0b8a1b543c2882d156a1fe45b885f51cfd0f6e210844907b611fc5668fc51cae2ad441687f90e110f6e2248421160e0f6c5668e57105a1fe454a85c51f16286a1edc5331529011e09c8af7032e23e40af81e107fe117c09c815f15ee23e421080b1008e395409b8b0903361334190859d07b606b2023c6cb15ee23e421080b10dfe2c2444888950642167417e8047159a411c21b43ff87fe10845858b091d1a16745278b07103e1fe42fd8a1a88bf1bc45844449a1222c2a1ffc3ff160e1bd458443ff9d1a2c2a042c0850f6507e672c8bc883c3065c0fc41db82da196c1a787691c9e2ffc0f081db06bd0f0e00590c4856f193c096c12d0b090a662048432818b0d3406242818052301a0afc949131a148453341398272057c4c68281056e2c2458286ed09da2b3456e8891112a127417a8ab5053e0a6458587850b8a2a521c5c07305a90a6626a86ed11221a643278f4116d6294c0d18c4305660a6217ac32f09aa18b45b885ad0a910ade09c815f131a0a0458286f116163a344e985290cb10a0609c8b0705022c2415b8b0b0de62c1215bc4e70cb10a0658381390dea2c120afc15f1292263458282811612112456e847f21222b345858773156a25544908b708503263444a889102721bb43788b0b0892193c1ff415f931a04e44a48b07160a1bd43798b0902be2c2a09cc13915b909be00e86071e35065e1338a6682732c140cb831b131a066c09c826f159a299c198832d16122ad42678fc516160a04583837d056e2d9a140cacd131a2ad47e28b0b04da2c24267819b112a22443248f251f9e0bdc3c589d310320cdc0b48ae9037e1214051426f8272065c0b68a67065a09bc3298e6d1c4a42b4097827fa1660bbc1ac8b431de109be4c6819714ce0cc458484cf065a2ad45838f251d8620743e68f1b143504e60cb813914cd057e8488448827325244c6832d02b62ad409c815f159a143c17a826d0382274c1a8816f04f6336a0afc98d065a2ad409c833104de2c2c32d834f00521b9437d8b070c7e3c940af426f86620cb455a813916123bfc0e08b0713a6194c0ba834d1cde05bc0df82ed05022c740e388f91fe2292454a4197832e299a0fcd0dd13a5065e4c685070a5e07e413784e7131a2c2419084df160e2b340cb82fb0aba05845e78db50c0e3c942b983f10936099c61788f91f72070c0b489d284df2b345838b0b1cae20ac3e6877504de13542d984a116162b340e189d3003a0bec7cb855d0ce2117430387c30d8e130413f426f960e2c2437f83211b7a0bec50d41f98a5e2b344c68507093a07e458584e70df62c2454a90e306423adc0cb41f98cc2066c449888f0796136434b8e570c963f1419e8829105a2ad43998eab1cbe142c5848321099e429c40686b3063209ac13786070b3616641658619026e1ff450d81ad09de025c2e081f90ab2151422f838b07861eba297c98d0a0e14bc58384a1152a) (q (ReplayFast.packedGroup 6 0x360a23ac21b1b7901be458890500de256a231cd0b003910663b08593083102ce04a80fb0165106627a8413843236f2194c575198107e610789de81b307e44c28419132203646f884130652262206cc32901b2046459b432985ba0ca220cc991130a22d42108df112fa07e44b784191f8637fc2e2899706a2144c6f0833912f11066424884b1982040407e8c53192600fc3eb832881b303642eb8dff082f105c2e28a8e882f2c0c2e38a9e81b32bfc58885d701b237fa204cae515aa0ce454f432992f225bc4ae81f71abe051445983291bfe330412b8d8286ef22ac038894286db093c6af41f983f2254c48581c506ee259a184cb531abd07e60fc830912a60db44be899706863784276835486db254c18489851322264c4b3899712fa2f2441687f9132e25bc2e28267116a00742108f8a861307e44b38ea312f225bc751801d03ee138a0fcc953082e2fcc0fc836d132a26144be89910612132c0ce8b8f1bfa1f2440b898901ea2e641df81db12f241c406a8267081200745e8834483f3105c0ca8995130a25f44c88997132607e45c742b7893a0ada20bc95306da242c0e2837784ce22d21b6c5bb03b237f2096c64f211204b21a9c4cb20750d166de8d2b1a1608645a98c5283b307645364309932a3ccc4c2427f8b3a2bf20ecca690b3a297a0bdc1d902f504e672b833d027107660e081d884df0d6c82642498f6e433a0f8c1c311fd06c60e189d8832b41a41af415182d23ac2025c04b0382012c0a8819514de24940d88a3b148e294453484ed066a29b41a186970ca612740cc82490fea181c414868b1d563a6418b826b1a1906c61a9819582a2012c0f8836d032a13b413781c3036109be13f830904ce070c24e88dd0492181c74d835b04dd0c260e1826711cd09fe0b68653061239b47128a4504fd0c260b6849d0ca63a6c345835904ee0bc2124c3430d2e06641248f8d102e118c07a87831cce06cc18c82570da10b7e650818a84df194c0b682f10386389446e88fb16a60d2c2e28ddc83e3012c0f8804b032a099c0e1826f11c90546025815114de291c4928a6b0c8e29441a98bc910561f340e188d51d9e296444589de84e709cc262415180960c24133804b02a2011c16f8ed5038638b4480880b003a0c0442142ef838623f2146c1c311c90546025834502a207c60e1861882a30c2420b819505de06bc011826709a605b40a881c30c8e0cc40cc81af11ce1a5c5e4882910563aac3e6831704d623ec14688ed06ee07c430a8178882f105c184c1c30611105e0ca81c304ce191c47f847511cd0bbe0ca81c305dd0ff637f835e84df06bc47d88dd04de05e21d0cdaf070f0d6c6de4379838624020cac1c303290db6025834584ce0ac2137c64b0fee1de41a2404b809609bc4d681c70c7909be13783ff06a509be13781c707fe0bbe133854484df29bc0e381948363099c47f419584ce24020a5c417091e192c2e1838707f9012e0a58195009606c44d6815f06a506c637e849d06622fd45fb826f109a270442782ef02da194c8208ef107ae06c42418ee713a6187c77c813f1c423f2c67c8dfd139e1a3c6f4836d07a227341d08df085df270437e83311b7a270c17989a484df2fdc5fa849d1caa057c1e0801d179a0c34685404b926e249437e8331009641042cc4195829609bc17789ad1382276c4eb8647032a274c2e083011349065626989db13ae191c19889c11372271c01186971f0220a44158eab0f9a065413589d5051a27341bb83790c4a2692177c3ff0926011c29482ef1f26011c24484d714f210645538ab70c3627ca26bced50c421efc5608bb714f9124e0b4849709260d340b78b1d2092135a249c52909260d4e5378a5103360d4a294cb1515c22ae47e28ad08927124c55b8abd14f22ab420c8aa71e4220ac3e6877513e60f6e17d83da89273e4c198816909a6054424985290c221a5c7e28acf158a29f47908377068220a44158eab0f9a06541358a010c4b07c430acd0d1e3518465418ac115be0d1c17b87f710561f343ba83db140d14a629486971f8a2b3c53e8f21068220a44158eab0f9a0a340ca452995062b0456f82f718321fda249c33115ca2a7c56a833905ee09b431d827d831209f46cf448d8856175a137c14b12a224dc488894d124a191c246894d0b32250449b84d3087a0d340ba89510d2e13843238331107a20fc49983411f0220a44158eab0f9a252c0ca85c5051a37744a18b49054a124c7988e211df209bc363448d808e1cc42e0428d891a3a7c2ad828d0cdd052e0a58a6f135a29440cd83ff06a5108e34a879e85df2b9455e8ad50c222c52124c4cf1c99052e0a5824902da0ffc4e089d913b626e44e38023099e1a4c31289d7093a194c71289d51e4220a47558e5f032a3934135860705de2d0c34543ff869a0ed20afc34d1f0a13840af43b9892e2da4051424992a225044a78937122224cc1a08175069a18944a690b304d6429c75588291e42252a0a5c59904920ee44e18ad3154e21e443d8a7d158205a42678341033618945688e55078204dc0208acf1e4220a441687331d56397c3dc81ad214e393443b8a4f051a181c0238ac702963a145bb8ac50a8a0ffc07e8acb214a100465843b9849214a432584cf0772270453c8419155a3e040cd8829105a1ccc76484231572395409b81ad156e171430a861984ce) (ReplayFast.packedGroup 6 0x428883cb0092314c5a980431abe14f40378df107e617ac29b89231b0615f43d085a119821fac08a805d0fc202341ca856480df2d4c6af812100aa33040378c171b0501be118826880ab0484201838920a20d44030404981b200cc6fe803d1bf200046498511005601246af80551be217ac084842e80ab00f46fc80491abe14f406c80331bfa0004649802b005a0f2c02a8cc1012a03ec05a872103d2107c6c182311fe9015601980d91bfa00f46fc8001192600ac01683cb17ea2fdc1c4905109c6360c475872103d2391c13a8a65049a37a46f083df07c606d436f84c2809303640198dfd007a37e40008c93005600b428883cb205a05141688cc11b06026407d80b30afa124c2e187271bd20e5411281eb0f0216842ac855b144100b601e8df9006634ac016847104220c22016c0d9006637f401e8df90002324c01a83cb216a1d3439281ff0176360c04985d8800300042cc800598a62d4c04b4001800234ac11e800508f6314a002c0011a5608f402483cb0062357c0028df1005a36f2002c06f1b060f2c1f38de9000a093c61e8cc0805b016429e860107361f743ef87e304061e7438c8b4114ca00b41698de919f2367c15c8806806301ac2a882091c8601546f4908b14ca00c43d2871b019601e2000c06f1b0615f41e5809f18a62d4c6af821116a6357c29e806f1b0615f428887a1198201740c084031be217ac2d087e70fd6080c2c987e10d9a07742b180010a023c3a04fc511079607243a6874f0f46089453285a11bd217ac1f38df0807b00cc06c8547007a357c04f80bd024a3c0c2478222824b02f41a28032817b0364019803d1abe027c64985471bfa02f4695852b1e0606f46c181250447314c30881cd87520fca092c0d90796016401581250e4223aa0dec2310b1e141a092c3951c8e1c5c0f68b451bd20e946f840bd81b200cc04f8c930a8e37f41e58035216a1d3439281ff017a02ec6c180951c6e330420181471be20fcc084868518a5027e46d8345073901de02c810d152501be2c7809e807b00cc2a380d917ea2fdc5a984e918a60514104806900ce2024279852b1692175432d83c51b1a38a429790a1085a12741a2806e806701dc6fc8033007a13d411f80d90796091c7218c931bd2422c19485152052032e07c826880ef00cc01e84f518a614c411f8dff01b20f2c46d8c9303de390c194802b009a37a467c80cb1b0601dc6af8dd100b204943a9848f137d04960e683610f3a1c1439d81251c020c946cf4077807a00cc11f853103de013467c84f518a6236c649802b065203641e584e91d3a33041ca805701fa36f405a818300ee1c82065c03d006608fc29881ef001a391205ccdf901b20f2c629847101f6170c1cd908b07ca37c201ecd2b007a37e405c847513bd00f669580b90196360c4ef8d0b006614946ff80d9079613a474e8cc1072a1d443b087651c8e1c940ff8c9307da37a401e852306dd032e69580b901962d0c68589de819700cc69580b918a6277c107870f1abd02e60198dff01b20f2c12282371926360c194857f03fe1c8438e85930eba088c3a88dd1198213a42e040978832357a01bc11904d100ce6ff8dfd01b20f2c0198df903f61f9c3ae80370172314c2098d5f09ae360c3a881bd1982025c649823d0195135e11889df083308546de441380862fd45fb82d100be360c3a88cc1022a0ef4604808d179605b424d8c60817300dc6ff80d9079607ec3f787250fd6391c3f3820314ca37a405c8d5f042e09d43a48dd1198208c459d40b981b20f2c1688e431b0608f46498097005602ea01bcdff01b20f2c0fd87ef0e4a1fac2c987e70eba34ac0e48c53006e360c3a88cc103fe02e464941ff806a23aa05cc05d0302128c423403781b20f2c0fd87eb0b2634ac0e48c530fce080c2ee8579006e357c10890b50e92324c6608235019500de69581c918a603641e58c5d013e324c23a8d18806737f46ff80d9079607fc46d852b1926104c62990791246360c04b8b431abe06f43b28725017602e4019803701f233e46f48ca10d0a0ea42688d29011d104e46d8c931bfe03641e5802b09ae0b441188d5f091e277a0ffcdfd1bfe03641e58d2b03fe314c2098c93006a106426bcd83012e02ec38e875d0ea20c4466084e91ba1106669580d91bfe37f40ff8c530826324c01a83cb1686078c660809501761c842c98d0b2169078e08a805d014a34b40f184a3119602340478f1d1caa327a209cd2b0a3a15e41e58e391b06104c6af853f0832330468587a08833147402e8847023a0e541d48df11bd2426401e875506dd104e27485c7198237c43a888e9213107fe695851d03fe324c20c84131abd106601780d90796083c7f3874d0e4a135a209cd2b005e13a42a241ff8a3a37fc2098d830832357c6e88059041e14fc47881fe883313a466084190ea1104e11a841313bd045e02e81168c230ebc26545c780be04722e1c02b012a41bc38f80b48b8337e428b847519d100ee3518f031d3205040f78e43072a0a14330862d009a37a4700803b19f1033e08f8245019d167e6fc8599843e36f22a2ccc101661c842c98413216901de38b80768a530ebc262411d807e04742cf44f58a6208fc3ca44e3846226c226bc1070179045e08b808c8997151c78144c5824210da249c51107b22c6a247c2131b790ca604b80950652))) (q (q (ReplayFast.packedGroup 6 0x118a001c269047a02840018847199e423c08783cb0856128c00e835f06de0d441a6807307ca151c1d48acf03ee174c6ac8d011a8e354c2bb82f30071000e00280a1007e09a411e81b709be000c12c8a9913d60e6432786e5097207241f283af0065000e0db84df007e08f41b7801d0006148c1f2864f075e04740478033086a006429e8b670b9a001a001c34f09be2b3c151864f00e6000c13a829703ee00cc1798d591a6e0ebc1d4857d017600e46a940358c9e137c1b380ad1e7e025c4378034854715cc64f8a99075202b41f18e2909d506de11e82a304b2024c0db81c913d506de0db8325075e14f408e42a386de15a40dbcb4909250016050803f04d208f44948005013a211c667908f1812043c59c84cd071a139c215881b09363c340db84b90d3a0dbc7d185d2800b09a400e80a1007e09a411e80050d32139c03e836f21ae14dc1f283e3153100160508269047a0a8c2ba82591532072436086291306124c1f28005003204722bac6c10c5209a4050823d06de124c2b4c0ad00e5124e2d183d485470dbc2918f8715321c0c05640a184d208f41b040058d8219f4314803f014201f400284b9096615a401940a18d8218a4050909f0ad20a8c77c85948063124c01845659aaa36cc10a8dea8ac7087c6ab454b80e60d7a2a2c067101112de29e83a51f4a12a425b853f87ee0a6229ec435072610da29bc3af213d148e1f28c9f041d14562a88515041114863db851d8d1a1264047451796a6401c5e54515802a1762287cf6f0d0e1264265450798e6085464641cd8392083c04783af039914060bf84e2849f093c22f44e3929e1bc44a8449389262c543788b1289271bcc37a8b1688e711cc24944d797d6177c5f744c388fa152c29044939be6177c6fa424f9c2e17a46be824f197911ee1098c4c88eb36dc2f48db488e7178c2f48dfa85af0b5c12e82e78a9a268c45783ab18aa019c29782e705520b2433b442f87aa107e2a8902d028a08241a7865b00d21b9425e858b2021104e12e801c880700c450f9007115e09721f6c11b007e2f121f2c3df0bda34946ac820d1b6d0f8e1ef829704ea08346ac8ca30176041447a43df987636ca1eac5470bae174c5a4858d1e221c2a1e9c4370ad20eda1e8c8fd0dea23fa1ccca9b0dea2a721b7c1c900390d86107801c868b35546bc82511bdd083e10790ed1a8d083e1a2820f190e345a1a2cc2d041a30fa194c3291bda17a46f543298bda17bc6f94325864a37bc2ef8dec864b179c2f68dfa86130f146c64211986e093462341df986e077c62841c9839208446da820d1a450956278820881ff312c60e80ff184107fe0ff8c50824b04946f3812504a9096612c8308854337946a982151b610a5e14b8d468007000c5b2824f172d096612c8ca3049a32aa12cc25904a634da144c28905423372184ccb71aa2093c6bb42759a0e34041278c9a842308440e4425d84ba348c616821f1a2d097612e82190436313212ecdb5043a30fa12dcdf51af6095c65d4211842a084468b424b81fa041c6104205840e0814278800b03dd07566488c7304a231ea05ec1d5049602f46ac41b5824a37b40da8c8e84ab0f4c647424b83aa00f410b81dd9be60f64646407b83ba01ea115c205040e005459441dd83ba084410b8c2c84473a3c346420384ae32f20ffcc370ea230820f4cc3718a2095c61041df84a230c20eecd23189a083c6ab4173887a05ca0eacde51892085c6a941bd83aa06f46ad824d1afd07566bb8ddd04a235420e4cd571a02086c6a341bd84b6095469b41b587a6379a0c0c24b0cb104966f183d507a23222086c4e90a9a2fc465e8c4f00ae0fec0818728815b02b46ad8d3704ae328a06ccdef1af2095c1288cb909d23552056c0d9015a094465f40d99afe097465540bd87b231ca05dcd5507a2354a05cc52b0e0501be0378b72816b138452e40b3802a08aa055c043165902a60f584d50d821b147608f28813f13547ec409788e612e4371409395222a8203bc68d0d0e125429a82c50c8101be02c81830079016667a8c6907b233c2024cfd1132500f660e8c4f07b2312201dd09d11f900d68218033811a023c24e862e80632c348418b0e805b0e643d540219e5e379a002cef900f9000601980010b06001427a823f0a62314c2db80211bf200b410b81ef1abe002c5a6402d80660004002823f0a62160c2db80211bf213d462980d90796091c6498329005600c46af8059005a0f946f88109073602d438f8078805b03641e580330002001411f84f518a614c42c185b7004237e41238c93065237a48458515020e40a2010c5470075001601983451a56000401980d907960014629802d1b060084649803503fe1c842c98e1903be145c6f48df9075239ea010c24508f50016695800101b20f2c035802f000a357c01e8df10042360c0248c9303fe1c8438b80771b79012602c802f07960fb46f48523072e0dbc3d2871b021a01e2010c001006603645fa8bf703aa08dc2ba85891c8a02ac6608c93004202a405c85250a8e3c8c520403d9a56000406c83cb07ca0fac6f48c930a4600b46c181ff1f623f9a016c7d1000100160358033000203642a88129078a00146c68208800b00040198551025203641f58d0f0856324c660850f01710006019803d1bf200040028001007a167a000c02d01b200cc6fe803d1bf2) (ReplayFast.packedGroup 6 0x314c01e80370a56327c05c8573124637c46ff83a91b0637442f083271bd100f60028d0a806f10646fc40358496319c0808c1c80330e6454c4005800a007432c4005800a0064001803504ce00f401b80bb030100f600280350242099c001803d1c861f541f981f8807b0f9401e4035800a00640018055006a0164021809713f6392c34280a1064a06541f981b50a1e08a42b6834f039d0286098852880b306040e483e50a6e08bc2ec86a11e7d00d600c8055000a000c02c80bb0462025c01a835e812f193c5b5851c806b0d4402181d120f2392c34280350c220fcc0db40358c9e137c04b8f3f006a00cc077863080b3006402a8005000607240c083e30c6a0ebc29b85fd0ae213ec1174055800a006402c80a1008609a411880a9073202f4194847300aa093a05ecc9f01720c92054c1d10d820a4c273853517ae0ca423984330c4e173c2e6822c8143148c0e4405980322a641af834f159e07dc6a382fb161900f60e48c9f0ae60f7c1d4812507e62be2002c019000a0d7c1a882be800b001401e81d10032000c0898059015217b42ef852b017a02e428785470c9e328432c826701420cac37286230d4208b2050c351031605fc455810704960e240a14005943e001c01e8019000a18d416f8b66800b000c089803d0032264447d80b10cb22be41188a99014203ac0028d470ac630c2002c1f7000a051a075c52b0e0615cc0de80ad09460d44079403f8d823284249403d800e083c01cc01d04d100de32782670b21006601e8039006219842e8803f003203ac0908037008602ec11881310d0e11cc23a845f19422f5c114863300aa085467982851b32011c70b8cbb1be635ec169896f01320c4409d87610efa0c2a098c0430c220ebc21a808d022e0e4a05dc7950faa02ea01bc03f000600e42e8803d003203ac0908031030207240e683af0a6e127421a83c5098600dc2b483c503c6103201bcf13006e1032075c20f00b2177c05e80a9091a132a054c0590bd211d423d845e803300e401885d1007e000c4c8865904ce23ec04980a901d608c402181310d0e32842cd813f052e085400c413f9812430408b4131808618441d78117015903ae32c8267007e00e42e88031132223ec05481c90a6e0ebc001803d039a06040e189d51caa176446581e30a7902a6133806f8c6a070c1e089d4807b00e401885d1007e000c01e806f02422cac29484c5075a0a843468653015211d422f821503ba15b2054c09304221304567406f807e00e42e8803d0006044c02c81d904ce10dc10880a900dd02f66ad8db904263142037c03100de195c65084e308a238ba054c6f104fd01be0c5850080b3356462782131b6d00f61078529039100e601f80030d8203ac32c8267046200e47e580a9042e18e43c0801d08560e9c1d281130bae11cc47d81df153100e612680eb0cb208c413386c10a6a00fc001803920be14a4316847308ea117c00e85e5042a093c05e8c8c8073196400e824d007e1964133843309ba10dc1c680eb0d8214441188ca10a6a000c08980390c3e18b43159089076e0f4c023867d207a1a741e386c50b2a12a42f28483007a09644b78a890162016409f88d6807b044c098818b06fe062c0398297130a00f40378059042624241458d3e817b23744b780b115161bcc5464039822609d42f280b9049e117c05e803912d909d60c5827506ff05fc0d28059128909d645a896f03bf041c0ef424d81d61b04288865904ce00fc001824d0a52007457c82110a0e2dca126c65900060074133811304232be44c880b111f5044e6398c8504263072075c03f0006060432c826701d63f2c34e8217045e0d841d3909e81d7196401f8267086e0d841d7836e80a3103421a403f800613ac2e8865904ce159411883f7007e0ca4265819500a20fcc1d480eb042619546d940eb828617b46274051807e196400184eb04ce159411883f70652151c2e9850507aa175c0e8803101d607ac68d805106fe161431984e308a2044a0cacd590bda35520a3c211049a084c6d7411382fe195c0a686f108023eb2075c659000613ac133856504620fdc01f83290a8e174c2eb84cb071a0f545a481d10062044c021905f181201742828dcb004e03ac0ca403f8cb2000c27582670aca08c41fb903f0bae2d2401885d111f6024c2ba83f3028e3c243c0827500a212a41c68e29007e1a341dd8687181232845d0403f8a8e0ea401f81f7159e20240ba816d1f3115d64c880310ba22be40da80b103d6346c6478c730ab207dc71543f7864a23ec1fb80928acb099c2b245698a8e1d7a2b2c3e30ba114460f586391a3513ae36080030cb2099c00e83e30a6a328427585110c5a07ac82f81b5031605fc05489448a231c0c194856511f626442cd810b20062c32275c267003a0f8c118832508c5124e0c5863488c723ec54c83f7868a042c0ea43e387be0f9447d810b18e631b4151c20d190909d624a84990f01085e2568f2883f30ca40dbc1b515f1047626a8fcb097a06141fb83a7008a14f4046410f822a083a05dc5350d0d028669b8d73042630da01fcc73186204246aa40398b36085c60e81a5184d006663981a519a5000e3e980030222047c08d80191bfa357c6c18cc11be2314c13381f91a56236c7218df90a22085c2f5908b0eb10066001800784ce1962002c34f159d000e0018269047a)) (q (ReplayFast.packedGroup 6 0xf7c03981d50bce042c47d400380060ebc29b805d011e232c0318e7480b3356c693820d1b71015e0e4803d000215cc62c84fb00ae00c47408c151ca60d8425684bd193e21c202bc03d0526083c64f8793068a118c01085e70216324202ac10b18cd01464a881c7132d00fe48088fb0de223fa01ec481000100be1f580ce80433ef447e40159ca23b62001c52508ee14a41d783e100a1000600a8021000637f45fb8bf5000200f46ff8b5318a600bc6fc839d0006166201ecbf717ea17740178df8804300040018015073a2fdc5fa8dbd0042099c0178df9043e314c5e5802d17e100be295802b805622ba010cdbd135237e410f8c530f2a02ec29a8c2314e100560018d2b000600041ce8dbd0432086c6298b431bf1002601e80fe8007000400185150002000c16880151a4a2fa45f5802104ce08ac004802b1be611cc6db821b143d00ae2a689a300d21512010c01517d22fac000800305a209a411a80210a9a13a45a189a3115e313c0348067200e00bc40483251f0e149c25b853d05ae11b474d40158002000c28a8659002a099c010c0010006008423980010006007411a82d10056401c12e8bf10aa600fc02a8ef10a390156018811d042100fe6468c6d04363212015c01d0002000c1688bcb04b9005632c82670002000c45789a3002a41640338069168613a42a68659046a0b44015802f0bbe135c1928bed096e14f432982e6805f000400188af1346005482c806700d22d0c274823505a20074017853d074a00fc32984b7094e12c429f403f8a9a3ffc201402f881600f40508d27043236e2015cb25164e2024279822e80430ef427d9086801313c427980b30411000e32c8267000600040048b53189e0084647902d197a03ec2a8820900ce01a400b800b028a00ac5f5802f11f60f44778865302e6056445580551b6d00be0008021030200242a882090036000c5a98c4f0cb200ac6f98c8f03a6015c23a821f003900260018001004206046be8659005611cc6f9802f189e002400e402f9bf62fa45f58bcb17e200b408a8203153100b6021805f015638fc046402b80062fa45f58001004206042a681411e06126401681451346194c3964009843e36da001c65904ce00840c08001005e15448168145041201a40338059207e000c00b800b001200ac2f4805b11f500ae6468cbb01f623ec1e886531de205cc0ac88ab1b6a060c6794009800200840c0802f0aa240b40a2820900d2019c02c903f00062d4c3608ca1006a23ec45a85e90b35000e781803f072a00245b28b4717c207b404a80fb00560f6400140598cb2099c000802f16a600840c08551028a08240348067164e2c9401f8c4d0bd240b401a88fa80af1b0429a809f042100fe2958808805f001c0008021005e11cc32c805700d6007402c83bd116613f42a99007007e087c47d8107190900fe010818108e600fc018899100ee166a01fc021007e060202cc02108e6016410f805b0ade237a02dc06b006901666468cbb04b603ec46f4057805e0004010818100ae017c0558043011a126c5f88bcb0a2e13c42aa855302da3bc482f892b006211a405c4057805e11cc00080210302313460e80571166401c01f803111f601bc4c8405798a207fc0f4876711be25c411280b103f500be0108181000200b60e9854d0a5616f44d188af001601a403389fb08d22022010c05b1afa00b407c811b0222047c6278cbd0042000408f811b189e044465e805701f2099c2a882091bda03441e580971be60ca41cd84290f76391c38b8a651bce390c692802f043a01e2010c057013237b46fd832504ae0fec06f872b0f7a1e5c21384250a760e541cb83cb004237ca016c05b0cb208f4692800100b215445a98209189e0f0c04b83cb016e37cc1f3821d005a379a02cc05b0cb208f469280591be6007410d8db680b3016c6fd8d7d0cb208f45f48beb0002074c2a684e906ce32f412b89a3021a22bc5f8800b002a01a403383c3072637b40548809086a01642b5839881b3196c86f40b78aa2082420f83090bad016e003800100b608f406c405b8002016c06d8b2f07da145c5f88bcb093605b477885550aa624ac01886c5094e02da06dc05b0826196206cca370f36005412a40bd9de21edc10540b98d8a02de2548c6080b700042a6809717e2016a04bc8db09d215340e9903f028a268c0bb800b003601a4217811f0786025c32d8f69069e1b9485c8527097200a41d58c0d21420b342ac82490a3d025e5a485d71c521c2a02dc8db000213a42a681d306ce196413389a3115e002c00a8067200e02a402c80310bbe135c192865317da3e9429e4059800222bc80389a30786019c03488db09d2153450f809711f6016c02c40a99f0e3be4266405b800213a44d1839300ce01a445783670a9a074c081805b07d2249c04980db15fd016e06c8be517c6016a050c8df11ee17244814097964e2c940f4805b90123e1c0494059993608646584055830633d201ec03d191603ec65c403d8212040c633403780862f5a002c67d0d061ec401940039c9202da000c39d000600146498d5f1bfa000401b848f18a600f402a8115024233046f881a500b633e46ff8ca10242045434384cb21920f5202ac48f18a636f410a8df90142324c6f89079000206940858cf919420ae46cf903505a6239201bc003000a324c6af8dfd091e) (ReplayFast.packedGroup 6 0xcb45374007865a29a419680550012022c528832d12ce1bc4196831b135a29ac1a18bc9003620a402d8e5f000d0026196805501160024528832d12ce115c02384c708761bc4196869309b20c6c0cd89ad10ce21944348a33149a192c75482fd1f1a070c414882f14be372c46a8eab0f5e1d0c00a90710136160406a800b14b2022404184310182048a045c32d00aa26aa003c00714bd01560458055065a129402380950125025e7c2907d05e1024e52884c70de21a4c18d80930ff629aa049c6f1102e207473387cd1e42024c54d886b10da411c32385ad150d025602a832d14a23954161813702be12742528047098e0cb4378831b012620a441687330ff2259c43388691476066c76882d50b8a06b446a83590d0e155c08585f881273c8472b8a7c80ab0154045c32d14d1015602a832d14a10156378832d0636022c535892512ce219c43486af038e133c02388d514763c841a088291056006c72f87cd2076076402a850301c229647768a4c81170cb41ae8a3b12ce24940e388d503361bc4349831b1e420d044148eab1cbe0c5c406826b0c0e0d5c1fa846480f323844994009893a39b400482c306b20f5a03bc4a5008d015e2ae89ae807b0cb4134803d00ae2d9c16185fd16d63d3c385820080e335246818219186501a68708d4880bf0bec79c856100e220443ad822080af0cb401e8a6d00ae259a02dc6070c1a016a02bc32d14d6015c196865910ce294443489ad06a22ba40b481bf02e212bc0518a4d0c3a126c4ef82fb13c2058202bc32d14d6017c02b832d0cb22944526833b00c63d3c4ef857313c20bec6e983591b81018e09b815304f2011a02fc32d19fd016e1bd804680af0d740ed403d865a00f44b340558c0e18340aa8046807b00f41968055135a0d74289846480ab0cb4439403d865a436c4924039869e3e147bd40358c921882017c421082a262a015c16d029e0632003c6f1000d006e377823a802b1a5c18c400d81fa1112004c6530011002e309860b0876121c1b18f54801338c40b682b505d9001e2ce83528003001c0018001001213a40058471073900260018c5300023304006800300021f446c180090006314c2cf800700062fdc5fa80010a4a00aa004c003198200246ff825713be099c4614009800e074c00180010b06154428a800900aa00f42ea8209028a360c1348de1003608fc129888d11861494238400d820603ec6f8802f1925001e0018d5f0006314c1ce848f0007000c003800d022a2fc42aa8bcb16a6005401a834d00c2101425f8e6e806b03cc39a80a7080900560018007001a045400a85170062000413485b3061e01945e5803917e213d42748433086e0eb401a8368807305d40b6849f011500d65f38b8104362f3a006c035001a000c00384e9205a22cc8038098806b0034003800309d240b403b80970006001c1de85530aaa40b4459800d000213a40328e7f1de21a34343825d0d6e1afc71d900502320ffc13380f7103606ea006c0630001002e1de84fb0a6208fc2db823f1fde08141de853103de00341238e4300ca09a40dd85430ee203da004c5830ed9001e00480030016001c28b8031002b2fc42a9805f134602f428e400b800600245a9807706ce017c4d18c5d000213d40038269046e0054187879300f2096c10d856e8013001c0008009006a002c1b38009000e000c0008269048a08dc11f80391e7e0254209403980b200fc02d81e8801700240038001001600d601a806e8017000c2a8820900360514000858303a604a42e98039111900260048007000600040058035890200d2005c0211d46437a004c0070002120400080070006002c02b8269047e002412e88cc80af000400180070016074c13485b30b5e16a41db908906ca088a005c1d30a9a14944d188af0ae2002c00d80691ed2410424c8093083a169c2d48057173500560e98039002a3a3c290409984ba174204bc25d061d02560e9854d0a4a410c2b8407980f2349a049c1d30a9a01ee2b8849900f501e664d82571a0d01de06c87fe80ab15442c185d3028a04a41338ea3083e10b42dd403d8aa21e3c0a240159ca21a1a001c0010006091432c4003800e000c0008269047e00545c1836e802b00040038269047e005403b80030b06015403c836f0006000473d8547025212642d880770c9e08fc2c1868906be38a41c6864f09be0d441a78361003a34b424f865f003e0f7c84d850d0b96061c2ff8093007a042c1518c728127238c0e588e480f308fc2da82b71baa0ecc047807880ab00040038269047e005403b8003025a0dbc2a38e7b085604a200ac00700ee000400185832122180c3708269048a08fc1b785b3003a0d842d7854718b239ec1d8852907be1a2432f86bf002a20d400f805480f7394421f4077800e01da03cc07b003901de00080030b0601e4049807706de09a203bc531047e01dc2db40938002107400140798002000c18780311706160c03c82670bae174c1c881bb085a0f14203900b022a150c721807a80f32e0c134823f06dd000e00087d1000501de73f8fee80df0f4447d40679f7e2532001c0010006018e11f865880b31e9c04940578532015c25584bd01a5015e2dc8587053101560828054807314b47cd4003800e00e4001854b021e02b2001c003039100f6636810b1a41000e02c820f00ae00f4000835f0006)))) (q (q (q (ReplayFast.packedGroup 6 0x3c00d834d0125006e007806113262c4c5708321003600c406983fc803723f40b88532801f01840b6800f02e203e2007c061001e00ec7fc802d069e0cdc00d403b932a0cdc1a7897d009205b44a988b5132e25bc0ce89dd01ae20bc3a181b308ba00ec4ba8efb008e39a40fc81370ac2063c24d898080770c043f4400f80c20254034800f004600b400dc3210076070c4ed86ef0036018c75f8458807700ec48080630f6a3afc023400f80d2025403081db0dda196c1b884df00de2f7c2338497008e003c09b8279005b07c44ec400f82da062c5f8802d001e0f3c0638b1c80d301a402486ff06be001c4ba802306024292034c99500c2025432d83711502137c0b680ad00de257c034896f067e254a037c3710106126c5a681a1027501a65fc8dc10a5e0c0424b8975008e183470383cf05762fc416d40638642018c0254061803a01bc083806915a621ec43c89c315a20184376907f02b90186560832100c20cdc1a88ad500961ed403b406182d221e443d8ac102de01542428497008e09e42118137154e062c03080da80d3041c037806913ae2c4c57083210d2a066c0dd8003000e064455c41bb83361a541908a9b067207dc0d58ab9000e185c1ad80011796357a034c10700de06ec17d801900d2073c1a88030839f066c4ec89b906421a5400181ab000e2702034cac306a2271a00cc6ed0062073c00c81f700d106ee17d810700de06ec19b81d303da0d4403990a503920e1c2528321008e2c5c24480a3161d07b619b89d9064242941c341d3866e2b8c4e38351214a2b940e4822700ed06ee17d864903a607b40b485ab1e1a05bc0df8205008e0bac0db8a9d03ee06ea102c4af02d212941dc827b10d641ac43a41ed831227646e4832106ba36ba084c8bf11ba16ac08441d391ce220c4408a83138e01540fb849b00be2b62083c97902b2264c03782fb12a613840b481d312de07dc0dd835b06a22f6c6a7810701fe374c24d895e837716ac6a4406f80de0ab20c1c31b01a501be101818300de070c0d781bb11ca23fc473900f000e0bec19083a0830706bc4be8979116a060c0f6896e84070bbc4c9420196a62d34227818a83ff32d4654820d193907ee0418c111c5107e6323860d1eae27720f7cfa915c904a633a88110eb604a20f6c0d70eed06ee0dd88fc83d704dc5ec4195863a06520e5c195063a2ae20c4c18913860cfc53e419183562a6a0c4c33b032104ae0e5895c80af1bcc02b4101887a1254269862b20463a540c484530d861b047ee8f37009e388425985b31ebe04ac08041e9832a0c7455e41e5832a0c744e041e3863a2a9a0efc195063a238a086c5f1038e18d4086894c83bb0d340b941d9868e10220ebc1d706720d1c4bf41d792d60cf44b941d5932a2644378899683a725e44b7833912f907464ca897d063e25d20e7c1cf003206dc19c8adf0dea2b820e7d08515a107361a881728397265c4ca897912de064c48541c9832a06f60de8ae3063a2aea0dec32306422ab20ddc8e711fe238c45f8fcf11c906de5718a9d06722b4a0dac94d038e264a0d1c96f0b8a26420cbc657129d0656001804a83272de41a3877912c906361a5834912d1061e191804a830725e44a9905d12dd01be0e1806e82e705cc0bdc2b104be242a0bbc28d12f105ce0bd895282c7264c4cb86f31321057656a86ef15a505664c989950dea26420aac9d708f2276a0a3c0ef1305050e0a984970c66050606380cf05723d8a09fc607019d04ee26f816d06e2196c297401785f607dc86f8d4e801f005c00740138026043a098d061217e1b02012cb350c5a08cc32680df0ca2114408980cf186a0a0c3ea8025066504b63168b710cca031a094c2fb03ee1812092c26f02da194c24e819305e239b452280ad0fe5010e0218041018d048e71482ae823b127408e412188d605247184037994200dc0c5411f8aba0bec6e9411d816e065a04dc09b0fed046e70d8239037d04663c08a390179044e0eb81d10179044633f87b0821f00941b2902302b904362ae860f02c1042619c84f880c3010c03040e982d206fc04280e880c306fc2008060820f15cc1f88feb0745040e00382c514e503fe27088b308de2f32026cca103d601347f9409d834e06a4635405d80ba0272019c4410c9a03fc01940a599be2dc4316864d09ea037a04ec0270802029404e85d71ba206a464c8c7d04a231e2080c651071d03fe24e86230c9a387a07dc169069a386c0df8e6f029e12fc0c78ba1031611ac24d82f1178e01745a98009011a09a48128045060d03e61a681bf02de1bfc04f839e81ef0bfc0368c2481532f34103843d015102d60138443016903c62578e9081d71a6437b8f410d86310434340df800e30ba06dc0071729036614d828881a7001c02540d1800e0792067c0070595031e00382cc817b001c16440bb800e0cd205cc69b034502de37e82f48167001c76f40b1800e0b1a056c277115d02ae3288ee6815319442fd40a785f60b62051c3470c3502861338162813f001c833409b9d96418a001c6ed0005001e19780068057126c0154099878a10b439c80e7018102567fc897c8127264c17789d68117071c4be40659f9a253202dc1691b960aaa02ac16920ad00f64bc828d138500561388940801737242fa820d1a65002606380f100ca025a003c007065a29b2003c007007a) (ReplayFast.packedGroup 6 0x7e1ed801c802f240400a800b21223a8c37c88c1003a22f400b88ba802b002c0d7801f002a0cc437e835f06aa41340bd40158406005402e800b003a005400f81c30aba06bc4b7899706961f6c0e2851b081e106c210890b130226244c281fb0b660f140c2401591f6237400f800b0662005445a8199035e239c02681df050a115402384c9091210ec00f89010696191c2e286d3105206bc0a384db11ce238c34b87af02f20efc41a883710660d2c32385c50da620b43fc88291c5a002c19886a30aba07842f981f3081e0f342cb857b0c0e146430488f30b4a13540fe83ef0fce1a741b584ef1dd614e409b8058802b005402d805d8386264202dc01f002a070c0bb896f132e035c018801c802b007c00e88fb11ba080c0bb82fb002a240200fc00b0662007437c8ea300b60174030864f1e821be475190df0c0606bc7728cdf0c3e18a400f806301ae01ca031c1ff006e05ca00fc01f01de128202ecea30df2016c86f805d00c312740bd405d8c9e3a8c7728cdf20e6003a02dc2930406016c56780171531016e08f817680af183c02b4059818e033c0f38f0a80af0c0c18f8dba8093353c5e58c44807f0aa404882a6807b17c40e38d7500a21e144a0402d818e04bc05e400f91ce0124472400d9266252c00c893e80170074005802d001a003c01e81c7007d00f6271894a801f003401681d4801b00f4016800d0016003c270834d02ea39bc0df84bb03060d7c37f865305e214bc274902d0932023c02b805100b2253c5878a9d15e201b42e2855f18c901660e3807912820ddc1a08321188d015e473890111f6237447685c50682157c702404d9156070445f403d805a0034005817302ea03e41a681750ca60bc40fa81bf01aa25f44cb899112de068c1a08ecd1e4100b6005800d02e205ca00cc2fb002b07dc3fb834701464334415400d801640140058ffd00320054005802d001900ee20481d9067a2a0a016c079038e195c01f802c801b252c4a888ab129e250427181391f8a133c190819b1cae09ac49b88290e66397c40686071266033c00680308033005400580188067272c69889da80630d1c2e2809a803307540954015802a002c0e6837c802b002c00c8014805b064c48040159ffa00c437f802d002a060c01982fb05f22532019cdbd0642065a016c993132225f44858057132d0066005802d1aea002c007835100661bb41af80070032065c17981568067002c01680650016003c1a8802d05f600540d785ab032e01e40848321021a07dc0038d46805b25e44c986350aba056448588b5170a20443ad8f451ee1003e0b9800b803a003c092800f001600ec0168ae303362b4c0038abb05e62b8c18d849d153a06dc0fb81ab214a1a5c3768b17053e439a016c03b0016003c0168457008e2b4c47f8b0f005a00f458b864b09b2132421d84571b9602fc450889f093a2a742e28347038627640b48e5507822b8c0a7803303361a5c14186d5105220b471687af1d920efc6149063160203542a0805b037211f43288083095e101c2628af10232142c2439027047a02c201ece8d036100b60e4803d005900ee005803b06360174069804d001e00ec003800b0636017406986ed0036127418d80d3007e01640ec81f706ae001c1718241015231d468180711a92069408580fd043633546b08ca51ac601041d7811680bb00ec007835706f9012646e906b11c500ee007800b0076000c190804915be1bc4572404d959e1bc456a40499d1a3fe201ec1bd000500ee007800b099e127401d8dcb007a012453e8acf15aa239443d81271582070c0cd83211e42270c41481691caa0f0407f82d50e6604dc02081ad06b603f402e8cc08093003c005803b007a12740268061009205a407f8063066e01cc4b281f7105a3b243fc835b1abe353c19081a915be239c63c85c5047a0994682810504361f62031cdcb017e0f0472a804102d200cc141849d01fe0d7c0df8f0d023603b425d88cb0f8a19ec08980df05aa08c44368a43110501264e5835513aa26e402489c680c3127457288a30a9222944ed832102d203fc16a835b1abd01360d78bd506f20d540e188dd11ce23ec024c5c503ee0c846ee81451aa100f624e837d0df63a348718073007a07dc6af83211ff100ee0e4802d893a3dbc37d90e3037a00dc685400b8016265200dc49d006e1a1c34490791d0d002e016800f0076075424e801b1caa0f041ab804102d2001c786816f037e386c08d84af01da01fc02681d706ba002a01dc02d03aa003c016849d003605a407f804900760d6c4bc8997034625f40fb8d5f1ada074421c82a51b9634ec14183131a8900ee02483c11caa01040b4849d01fe13841af8f0d02de06fc70d811b097603b403f808d03ae07dc3e281110cf600ea024c86d10820e2a01dcd491ac6185c6b3821b0d5a340c11f8d648037006c4cb402d801e0df41ab800f0df612741be90e3066e3a347b7802d000625bc4a986ab0d5225e445a897d03a205940fb80d7033a372c22b86230366011c141873d0e7e1d0471687751d92098418982e11a86116c11f80b0805b003c746896f12a6003c45a86fb093a438c7b786071d1a035c52d817703ee21244be8d5f195241c40e880f3093e1cf422b85cb1c5a011c7a881eb1301006e45a8953031a25bc4c880d70b8a1fd44168ec920c605da007c01d00c2)) (q (ReplayFast.packedGroup 6 0x196419f887303863bec0b688d5008e1f04042848914b2002c5378bc90c8e1ed44158a6d0f9a003c5308a6901c6156c09a8133029204fc337400b82da1f0477d804714d6001c1a7860306e2393c536800b14d202b449d83210c1a37da007c6591d4629bc1a18815038220b449287b9038623547678a6914b2111c51d400b879e0af45f8818a8013125c51f81508007099c001400583323daa001c021001e007c0018021001e11fc00540038016003c8488021000a1bb4198800300120404023815b005617c4008862920e6008c82f801d00660052008c6c1047e00fa004c00500160cc4001800f2122138401086ed093a05a414f8e550782006400e835f003602e4009804100e641d4055802f0c5618a400884111c423be4266807d0bb200244ba8abd156e06a42e2844918ed00260018a63002e002418e828f1581005e0d18016805f1bb401f88750261008e75980d9053a0a1c664400f82e6003c01080050dda413401d400f8042002c7a0864f001e2dc48578cdf0b5e0ba2007c17300160cc400286ed003a3a8c86f802100060a7c01e800b004200143768ea321be0cc400e829f001e3d042fe8b6b0e161a6472980b916ce00dc32784e709be212401184a90d7e0e8c0b380b90ace3d040018a5b12ea39447b0858f086606047f6829105ca0bcc0178ac6801f3a8c0074021806200143768049013e0084568802100160124848800502c62c543258ae1067a1a5c5868331000600c4376801d06be01cc0fb85c50daa20a4415882d1c5a1dd47648b7904ca098c03380d5062611540b482e1008e06e422e84c9033e24a4078823f0c4e344405840498042024a01dc0050dda002c1988e128043001401d816300420124002803b009a05540b181ef004200c4376800b08aa027c023800b06620014376801d06be01cc7cf81f705f613242448f93066e05a400181a9034e0144303812901ca11342ae87bf16222bbc733869720a6112c36a8aff1796021c2df84a31eb6033463840518d8203c412281b9116631c2026c03b000a00840e181628077002c7519091009a27544dc89c3001600143768ea3066200ea026c05103860174026896e80a3002c84888bf11ba23ec026c00b000a1bb4751833102ee00ee00e82fb0526437c31b4033827a03da018c00b000a0cc4001803b006200ca024c1c700cd00c601d800500160cc400180310dda424475190df20e6007401ec00f1fee0c747fd403b80620014376800b02c63a8c30190df20e625e400e807312ea41ac4be4031800a002c198800300623a8c0b180338cee0c740f78ae08063002c19880050dda1b0411f803f0cee42440019001116a238c18e88e680471a6419886c502fa388200ac90b1282065449b400983d22b92002c00b0662002437e835f000a0774005833100121bf41af8073000a007400a80232122007c2f8802b0c6a01442e2803d12f2242c738897c805722d40ef88e6804722fc48889c300da0be40fb8048803f002c37e847f0c5a2dc409690af0226040c2d785a901be13f4284807a800b002c19880090dfa0d7c00e8015093a13b40398019003e13840b48e55078202941868d0b053e01040879075000a25e40f18ac0800b07dc6a78d0505e6086c43a8dab000a04c200fc84f109a270c09881f70c5a00dc6af8d4f1a0a0a6c4e040198f6e081a00bc97b12fe41ac4bb400d8df20a4c08f4009801a2c340068017036a00340058331003e424400b8169113a264c44d8ae10396002400e9091162a2b441988a9b1e4220b43fc85c5006203540df81b906b624a4029859715f610842fb400d8032003431a4019801a002c00f80171132225c00c834d00120ed200cd0911622191c54c8adf1f0220b4764882b0eea1f341a08991159e3f1455b8455008e122400e8897113205a479c80a718523c04577826b15fe181c04180cf01a23d72006c00b003e424400b8023001a0d340ba8e6f1f0a05bc00e81bf097e01447a3855d0032124418287cf0115006641f894106820784207841b09ee251c2d9818501923fa2006c017004600ac00e800d09220c14615855d00321f3c560402b8046002c00f909100a2005a011c00b003e4244011834d1f0a00742ae83b5001213fc28288a510da220c72d85d3175d008e00f800b002e4244011801d0aba00ac435886d00e629f4541805500760bec34b8485104900ae0b4801910f621e456083410a360784562841b0842112c24d808315962b1c04384a3071a3d6c152854f0169008e8488331132e2b9456a8a9f03d20a147968489003a157417d8f9703ee204402f875b15e60884035844a803f00544eb801513aa05cc005804d0d960cc400f814709b2005c00a8953109a26e42e289c70046066c34b81e5102a146c22a8829105a27344e987f90936020c015843b0992269471887af0aba07840a483bf0be6103c21080270b2e273c0618184803f013400a89c30c8e1b2c4dc80331f1220ac3e68775003d013600a800b00b201344eb4059802a2752026c33113b63a8c37c801d0526047c4e1400982ea0d3470d81bf02de39bc00480fb0801005e00a8017117e002c19888fd107223ec46e88e70b8a0d0440a882b105a1f3476487f9009a0d340ba8e6f003a06fc2ae80d50be609942cb81f51dee025c3038b8b1155013600b88fd11ce23741a0881510561dd43e688fb11ca) (ReplayFast.packedGroup 5 0x1e4b380090df621a4528800f000e004453683210002004c1a7900700722d4c1fc4013801e001c4b380090df629440088a6d0642000434a90c7008e13240cd886710d2196452680130c0e3f5c40b882101ea1e0c76e8a3d124a41fc5b589ad031228ec272800506da0c62009d0c7000e1bec5b3868700861f54016824301b50046003862d01d5003e004896714a21bec32786590052291c1408fb508c229344d6826d0382249414f8d9f056602ea005c9670cb2002c0078a46801700244b3886710d200444d689ab0386372c24e88d501020214534802700160494526400b92ce002c5378867001221a40e188d5023a29b43498085008e10ec32c83491d5220bc3a1800501aa28ec06e8a610246296424383dd1eaa297c1c283c8802300244b3800b14de19640c1886710d2011c2648011093a430c16a83c102be39541c58a5111aa0cdc0528a4d026e066c72b8a6d105220b419081390e663b240d680fd070e0b4c13285c514d10046004896714de19640c18925038e23545348011018a0d340ba865320420b7453682f114a228ec8168417062900464b38925038e0a5446a400b8012259c24a90230016050c31989251cfa12bc4d581c71cde119446a400d828626aa005ca6d002a259a004c9670cb2002c0068a6d0026002c0148967001219645358a47038224940088047006a29341a783710402416a008c009001a259c00581c1124a10f424b801102762932008ca4714d629b47e78a50801b002c4b3865914d6291c00886031d461be419b8a4d14a2118417b803504da0034023401192ce002c5238659001d002600589670cb200440048a4d148e3a8c00740098016259c00b80110016291c4d68a6d0016259c32c8351149a29ac433860f14a202ec40688211dba3b54023800902de249402b8e3d1e550046535801114da259c00582cf002e291c19182f7135a0d440b78a51017609ec03a401794da005632c8013830e291a008c00b12ce196452389ad2122003e230804a801b429413e400b94d6002c526800d124a259c00781c701422352007c9ab001b002c526896714a2277c17d8659001a011c24b845502a629b40a0860702c21574534400d93be0bec32480070cb212241758a6d14d200347cb8f9114dd002e4b3865914d621a44338a510336004481089ad1356136c0e1816d1df6235402387c1010a10ec2648a3b0016296419f8a6f0d2e2f243da8829105629b471687af0f52003c1df8a6114d209cc52f84d5085a208c20380e702420302008c96714a200444d6834d1476219c535865914d2032c46a80e9124a277c0b88491060a15743e78a6e802328ec433886914d6))) (q (q (ReplayFast.packedGroup 3 0x31bc25a820d1aad000637e90af00221a1400040138026005606588d4802719640038967001e012c004801312aa29b2009ca51001219640038967001e012c534800b06ca219c86189250306004c526902101c20454027817e8027001c537869312ce133c32c800f0096219c005836b06ca002472b83731052297c7168e5f091640ec023859709a23a241ba814d14b202640a58a60801f19644b380070306219c0058009001e00441608a6c80230d9437e90130bb5003e2308a470cb2259c003818310ce002c0048a51064229b437e901316e218b41c1800f013a05ac059400fa15e1bf41b2849d004a02dc7d5400b8016) (ReplayFast.packedGroup 2 0x6645378693099e0dac6c883491cca26ac414882f093a062c74387331c5a397c3a18137035a3bac7268005015e121c30380d514b23ecc345401192ce002400588670cb2001c0c1800f0096004c4d683650d0a01140e08925093a29a400a80810112372c4ef8e4314b23d341c08e970182157c3f984f11b6a)) (q (ReplayFast.packedGroup 1 0x24003800f0096004c00689670012004c4d68011000229340e08e2512490006008804712ce002400588670cb2001c0c1800f009600045368013135a) (ReplayFast.packedGroup 0 0x1865912ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26126 : (runProg 6 (evenMask 217) (s26126,get4 s26126 0) p26126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h78 h84 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3845,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R (R (R Z5358 u48 48) u84 84) u112 112),Z960,Z960⟩,⟨Z2021,Z6624,Z2021,Z2021⟩,⟨(R u113 Z2934 113),Z7796,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z172,(R (R (R Z4534 u48 48) u93 93) u112 112),Z172,Z172⟩,⟨(R Z1305 u93 93),(R (R Z5535 u87 87) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2240 107),Z6983,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3089⟩,⟨⟨(R u16 Z358 16),(R (R Z4897 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1428,(R (R Z5845 u48 48) u112 112),Z1428,Z1428⟩,⟨(R u113 Z2514 113),Z7402,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3317⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5160 u48 48) u78 78) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1781,Z6314,Z1781,Z1781⟩,⟨(R u49 Z2700 49),Z7603,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1014 u24 24),(R (R (R Z5409 u48 48) u84 84) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2065,Z6739,Z2065,Z2065⟩,Z2975⟩,⟨⟨(R u65 Z227 65),(R (R Z4704 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,(R (R Z5582 u87 87) u120 120),Z1321,Z1321⟩,⟨(R u45 Z2306 45),Z7084,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u88 Z398 88),(R Z4953 u22 22),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1529,Z5980,Z1529,Z1529⟩,⟨(R u49 Z2531 49),Z7455,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3375⟩,⟨⟨(R u109 Z659 109),(R (R Z5197 u84 84) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1869,Z6400,Z1869,Z1869⟩,⟨(R Z2757 u22 22),Z7706,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4134 u78 78) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1135 88),(R (R Z5430 u22 22) u87 87),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6842 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2997⟩,⟨⟨Z277,Z4781,Z277,Z277⟩,⟨Z1351,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1351,Z1351⟩,⟨(R u109 Z2327 109),Z7144,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3206⟩,⟨⟨Z480,(R (R (R Z5007 u48 48) u93 93) u112 112),Z480,Z480⟩,⟨Z1587,Z6052,Z1587,Z1587⟩,⟨(R u49 Z2590 49),Z7514,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3464⟩,⟨⟨(R u16 Z778 16),(R (R Z5242 u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u45 Z1892 45),Z6442,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2792,(R Z7743 u92 92),Z2792,Z2792⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4308 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z5489 u22 22) u48 48) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u43 Z2222 43),Z6872,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3052⟩,⟨⟨Z328,(R Z4825 u87 87),Z328,Z328⟩,⟨Z1386,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1386,Z1386⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7246,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3255⟩,⟨⟨Z512,(R (R Z5086 u78 78) u84 84),Z512,Z512⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6120,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2648,Z7540,Z2648,Z2648⟩,Z3521⟩,⟨⟨Z907,(R (R Z5324 u22 22) u84 84),Z907,Z907⟩,⟨Z1972,Z6574,Z1972,Z1972⟩,⟨Z2843,Z7775,Z2843,Z2843⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5372 u84 84) u93 93),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2046,Z6656,Z2046,Z2046⟩,⟨Z2949,Z7817,Z2949,Z2949⟩⟩,⟨⟨Z185,(R (R Z4604 u48 48) u112 112),Z185,Z185⟩,⟨Z1309,(R (R (R Z5561 u48 48) u87 87) u112 112),Z1309,Z1309⟩,⟨(R u43 Z2245 43),Z7002,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3101 u92 92)⟩,⟨⟨Z366,(R Z4908 u78 78),Z366,Z366⟩,⟨(R Z1435 u32 32),(R (R Z5855 u48 48) u112 112),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u113 Z2518 113),Z7422,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3321⟩,⟨⟨Z606,(R (R (R Z5173 u48 48) u78 78) u112 112),Z606,Z606⟩,⟨(R u43 Z1792 43),Z6328,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2714 113),(R Z7689 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5413 u84 84) u120 120),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z2075 u48 48),Z6756,(R Z2075 u48 48),(R Z2075 u48 48)⟩,Z2983⟩,⟨⟨(R u65 Z237 65),Z4738,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1325,Z5595,Z1325,Z1325⟩,⟨(R u109 Z2314 109),Z7094,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3173⟩,⟨⟨(R u1 Z423 1),(R Z4963 u22 22),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1542 u32 32),Z6000,(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨(R u113 Z2551 113),Z7459,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3388⟩,⟨⟨(R u16 Z685 16),(R (R Z5208 u22 22) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1879,Z6414,Z1879,Z1879⟩,⟨Z2769,Z7723,Z2769,Z2769⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R (R Z5439 u22 22) u120 120),Z1141,Z1141⟩,⟨Z2175,Z6849,Z2175,Z2175⟩,(R u43 Z3009 43)⟩,⟨⟨Z292,(R Z4790 u84 84),Z292,Z292⟩,⟨(R Z1355 u92 92),Z5685,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2336 45),Z7191,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3210⟩,⟨⟨Z488,(R (R Z5042 u48 48) u112 112),Z488,Z488⟩,⟨Z1591,Z6068,Z1591,Z1591⟩,⟨(R u113 Z2603 113),(R Z7523 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5264 u93 93) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1931 109),Z6516,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2807,(R Z7747 u92 92),Z2807,Z2807⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4352 u22 22) u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120),(R (R (R (R Z5499 u22 22) u48 48) u112 112) u120 120),(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120),(R (R u88 (R (R Z1250 u84 84) u87 87) 88) u120 120)⟩,⟨(R u107 Z2227 107),Z6908,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3067⟩,⟨⟨Z335,Z4868,Z335,Z335⟩,⟨(R Z1407 u92 92),(R Z5792 u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2495 49),(R Z7251 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3262⟩,⟨⟨(R u107 Z545 107),(R (R Z5103 u78 78) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6140,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2662,Z7545,Z2662,Z2662⟩,Z3540⟩,⟨⟨Z929,(R (R Z5333 u84 84) u87 87),Z929,Z929⟩,⟨Z1984,Z6586,Z1984,Z1984⟩,⟨Z2851,Z7781,Z2851,Z2851⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R Z5388 u84 84),Z993,Z993⟩,⟨Z2050,Z6680,Z2050,Z2050⟩,⟨Z2962,Z7841,Z2962,Z2962⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4674 u48 48) u112 112),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1313,(R (R Z5568 u87 87) u120 120),Z1313,Z1313⟩,⟨(R u43 Z2252 43),Z7006,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3105⟩,⟨⟨(R u88 Z382 88),(R (R Z4932 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1468,(R (R (R Z5865 u48 48) u112 112) u120 120),Z1468,Z1468⟩,⟨(R u49 Z2523 49),Z7441,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3328⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z5183 u48 48) u78 78) u112 112) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1827 107),Z6348,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2725 113),(R Z7694 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1122 88),(R Z5417 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2088,Z6797,Z2088,Z2088⟩,Z2987⟩,⟨⟨Z262,(R (R Z4752 u78 78) u84 84),Z262,Z262⟩,⟨Z1332,(R (R Z5627 u48 48) u112 112),Z1332,Z1332⟩,⟨(R u109 Z2319 109),(R Z7128 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3181⟩,⟨⟨(R u65 Z446 65),(R Z4973 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1560 96),Z6016,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2555 113),Z7465,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3418⟩,⟨⟨(R u16 Z732 16),(R Z5220 u22 22),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1883,Z6422,Z1883,Z1883⟩,⟨Z2779,(R Z7734 u92 92),Z2779,Z2779⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4258 u84 84) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,(R (R (R (R Z5459 u22 22) u48 48) u93 93) u112 112),Z1161,Z1161⟩,⟨Z2202,Z6853,Z2202,Z2202⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z298 u78 78),(R Z4797 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1361,(R (R Z5699 u48 48) u112 112),Z1361,Z1361⟩,⟨(R u109 Z2360 109),Z7200,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3235⟩,⟨⟨Z500,(R (R Z5050 u48 48) u112 112),Z500,Z500⟩,⟨(R u96 Z1608 96),Z6084,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2614 113),Z7531,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5293 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1955,(R Z6536 u92 92),Z1955,Z1955⟩,⟨(R Z2834 u120 120),(R Z7758 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3739⟩⟩,⟨⟨⟨Z160,(R Z4414 u87 87),Z160,Z160⟩,⟨Z1275,(R (R Z5503 u22 22) u120 120),Z1275,Z1275⟩,⟨(R u107 Z2232 107),(R Z6949 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3074⟩,⟨⟨(R Z349 u87 87),Z4876,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1411 u92 92),(R (R Z5809 u48 48) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2506 113),Z7258,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3266⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5111 u78 78) u87 87) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1755,Z6164,Z1755,Z1755⟩,⟨(R (R Z2677 u84 84) u120 120),Z7579,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3569⟩,⟨⟨(R Z933 u84 84),(R (R Z5341 u84 84) u93 93),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1991,Z6596,Z1991,Z1991⟩,⟨Z2861,Z7786,Z2861,Z2861⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,(R Z5402 u84 84),Z1003,Z1003⟩,⟨Z2056,Z6708,Z2056,Z2056⟩,Z2970⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4696 u48 48) u112 112) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,(R (R (R (R Z5577 u48 48) u87 87) u112 112) u120 120),Z1317,Z1317⟩,⟨(R u107 Z2276 107),Z7035,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u88 Z389 88),(R Z4945 u84 84),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1490,Z5903,Z1490,Z1490⟩,⟨(R u49 Z2527 49),(R Z7447 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3357⟩,⟨⟨(R u45 Z622 45),(R (R Z5188 u78 78) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1853,Z6368,Z1853,Z1853⟩,⟨Z2736,Z7700,Z2736,Z2736⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4032 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R (R Z5424 u22 22) u87 87),Z1128,Z1128⟩,⟨Z2102,Z6812,Z2102,Z2102⟩,Z2991⟩,⟨⟨(R Z271 u22 22),(R Z4768 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1341,(R (R Z5644 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u109 Z2323 109),Z7139,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3193⟩,⟨⟨Z471,(R Z4987 u120 120),Z471,Z471⟩,⟨Z1583,Z6036,Z1583,Z1583⟩,⟨Z2575,Z7493,Z2575,Z2575⟩,Z3458⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5230 u48 48) u87 87) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1887,Z6434,Z1887,Z1887⟩,⟨(R Z2783 u120 120),(R Z7738 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4268 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R (R (R Z5476 u22 22) u48 48) u112 112),Z1165,Z1165⟩,⟨Z2206,Z6863,Z2206,Z2206⟩,(R u107 Z3042 107)⟩,⟨⟨Z309,(R Z4814 u87 87),Z309,Z309⟩,⟨Z1381,(R (R (R Z5720 u48 48) u93 93) u112 112),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7218,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3239⟩,⟨⟨(R Z507 u78 78),(R (R Z5076 u78 78) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 Z1655 96),Z6100,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2635,Z7535,Z2635,Z2635⟩,Z3506⟩,⟨⟨Z883,(R (R Z5305 u48 48) u112 112),Z883,Z883⟩,⟨Z1962,(R Z6560 u92 92),Z1962,Z1962⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7768 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,Z3769⟩⟩,⟨⟨⟨Z164,(R (R Z4494 u48 48) u112 112),Z164,Z164⟩,⟨Z1284,(R (R (R Z5516 u48 48) u87 87) u112 112),Z1284,Z1284⟩,⟨(R u107 Z2236 107),Z6958,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3078⟩,⟨⟨Z353,(R (R Z4889 u48 48) u112 112),Z353,Z353⟩,⟨Z1421,(R (R (R Z5828 u48 48) u112 112) u120 120),Z1421,Z1421⟩,⟨(R u113 Z2510 113),Z7264,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u96 Z3294 96)⟩,⟨⟨Z559,(R (R (R Z5133 u48 48) u78 78) u112 112),Z559,Z559⟩,⟨Z1772,Z6296,Z1772,Z1772⟩,⟨(R u49 Z2682 49),Z7599,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3579⟩,⟨⟨Z945,(R Z5350 u84 84),Z945,Z945⟩,⟨Z1995,Z6610,Z1995,Z1995⟩,⟨(R Z2865 u24 24),Z7790,(R Z2865 u24 24),(R Z2865 u24 24)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z5360 u84 84),Z982,Z982⟩,⟨Z2032,Z6626,Z2032,Z2032⟩,⟨(R u113 Z2937 113),Z7803,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z176,(R (R (R Z4536 u48 48) u93 93) u112 112),Z176,Z176⟩,⟨(R Z1306 u93 93),(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2241 107),Z6984,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3092⟩,⟨⟨Z360,(R Z4900 u120 120),Z360,Z360⟩,⟨Z1429,(R (R Z5846 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u113 Z2515 113),Z7403,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3318⟩,⟨⟨Z579,(R (R Z5161 u78 78) u120 120),Z579,Z579⟩,⟨Z1782,Z6316,Z1782,Z1782⟩,⟨(R u113 Z2708 113),Z7604,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1065 u22 22),(R (R (R Z5410 u48 48) u84 84) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2068,Z6742,Z2068,Z2068⟩,Z2976⟩,⟨⟨(R u65 Z231 65),(R (R Z4706 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1322,(R (R Z5583 u87 87) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2309 45),Z7086,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3158⟩,⟨⟨(R Z401 u80 80),(R (R Z4955 u22 22) u93 93),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1538,Z5988,Z1538,Z1538⟩,⟨(R u49 Z2532 49),Z7456,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3376⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5201 u84 84),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1873,Z6406,Z1873,Z1873⟩,⟨(R Z2758 u22 22),Z7708,(R Z2758 u22 22),(R Z2758 u22 22)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4142 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1136 88),(R Z5434 u22 22),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6846 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2998⟩,⟨⟨Z283,(R (R Z4785 u84 84) u87 87),Z283,Z283⟩,⟨Z1352,(R Z5660 u93 93),Z1352,Z1352⟩,⟨(R u109 Z2328 109),Z7162,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3207⟩,⟨⟨Z483,(R (R Z5024 u48 48) u112 112),Z483,Z483⟩,⟨Z1588,Z6060,Z1588,Z1588⟩,⟨(R u49 Z2591 49),Z7518,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3465⟩,⟨⟨(R u16 Z779 16),(R (R Z5253 u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1913,Z6446,Z1913,Z1913⟩,⟨Z2795,(R Z7744 u92 92),Z2795,Z2795⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4338 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1170 u24 24),(R Z5491 u22 22),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u43 Z2224 43),Z6873,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3056⟩,⟨⟨Z330,(R (R Z4833 u48 48) u112 112),Z330,Z330⟩,⟨Z1397,(R (R (R Z5745 u48 48) u93 93) u112 112),Z1397,Z1397⟩,⟨(R u49 Z2490 49),Z7247,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3258⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5088 u22 22) u78 78) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6132 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2650,Z7541,Z2650,Z2650⟩,Z3522⟩,⟨⟨(R Z908 u22 22),(R (R Z5327 u84 84) u87 87),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1980,Z6578,Z1980,Z1980⟩,⟨Z2845,Z7776,Z2845,Z2845⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u87 87),(R Z5382 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2047,Z6670,Z2047,Z2047⟩,⟨Z2952,Z7834,Z2952,Z2952⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4632 u48 48) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1310,(R Z5563 u87 87),Z1310,Z1310⟩,⟨(R u43 Z2246 43),Z7003,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4916 u48 48) u78 78) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1436 u32 32),(R (R Z5856 u48 48) u112 112),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u113 Z2520 113),(R Z7434 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3322⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5174 u78 78) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u43 Z1801 43),Z6332,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2718 113),(R Z7690 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1091 u87 87),(R (R Z5414 u84 84) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2076,Z6758,Z2076,Z2076⟩,Z2984⟩,⟨⟨(R u65 Z239 65),(R (R Z4746 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1326,Z5596,Z1326,Z1326⟩,⟨(R u109 Z2315 109),Z7098,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3174⟩,⟨⟨(R u65 Z434 65),(R Z4965 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1545 u22 22) u32 32),Z6006,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u113 Z2552 113),Z7460,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3390⟩,⟨⟨Z688,(R (R Z5211 u22 22) u93 93),Z688,Z688⟩,⟨Z1880,Z6416,Z1880,Z1880⟩,⟨Z2770,Z7726,Z2770,Z2770⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,(R Z5440 u22 22),Z1146,Z1146⟩,⟨Z2177,Z6850,Z2177,Z2177⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z294 u78 78),(R Z4792 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1356 u92 92),(R (R Z5688 u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2337 45),(R Z7192 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3211⟩,⟨⟨Z489,(R (R (R Z5047 u48 48) u112 112) u120 120),Z489,Z489⟩,⟨Z1592,Z6070,Z1592,Z1592⟩,⟨(R u113 Z2604 113),(R Z7526 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5267 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,Z6520,Z1943,Z1943⟩,⟨Z2810,(R Z7753 u92 92),Z2810,Z2810⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R (R (R Z4402 u48 48) u87 87) u112 112),Z141,Z141⟩,⟨Z1254,(R (R (R Z5500 u22 22) u48 48) u112 112),Z1254,Z1254⟩,⟨(R u107 Z2228 107),Z6916,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3068⟩,⟨⟨Z341,Z4869,Z341,Z341⟩,⟨(R Z1408 u92 92),(R Z5798 u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2496 49),(R Z7255 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3263⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5104 u78 78) u87 87) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1731,Z6152,Z1731,Z1731⟩,⟨Z2668,Z7560,Z2668,Z2668⟩,Z3553⟩,⟨⟨(R Z930 u84 84),(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1985,Z6588,Z1985,Z1985⟩,⟨Z2852,Z7782,Z2852,Z2852⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,(R (R (R Z5392 u48 48) u84 84) u112 112),Z997,Z997⟩,⟨Z2052,Z6692,Z2052,Z2052⟩,⟨Z2963,Z7845,Z2963,Z2963⟩⟩,⟨⟨Z194,(R (R Z4675 u48 48) u112 112),Z194,Z194⟩,⟨Z1314,(R Z5571 u87 87),Z1314,Z1314⟩,⟨(R u107 Z2270 107),Z7008,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z383,(R (R Z4938 u84 84) u87 87),Z383,Z383⟩,⟨Z1471,(R (R Z5866 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z7442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R Z5184 u48 48) u78 78) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u107 Z1828 107),Z6350,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),(R Z7695 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4029 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1123 88),(R (R Z5419 u22 22) u87 87),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R (R Z2099 u112 112) u120 120),Z6798,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z2988⟩,⟨⟨(R Z268 u22 22),(R (R Z4754 u78 78) u87 87),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1338,Z5630,Z1338,Z1338⟩,⟨(R u109 Z2320 109),(R Z7134 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3182⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4974 u48 48) u87 87) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1563,Z6020,Z1563,Z1563⟩,⟨(R u113 Z2556 113),Z7467,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3452⟩,⟨⟨Z750,(R Z5221 u22 22),Z750,Z750⟩,⟨Z1884,Z6426,Z1884,Z1884⟩,⟨Z2780,(R Z7735 u92 92),Z2780,Z2780⟩,Z3675⟩⟩,⟨⟨⟨Z87,(R Z4262 u84 84),Z87,Z87⟩,⟨Z1162,(R (R (R Z5460 u22 22) u93 93) u120 120),Z1162,Z1162⟩,⟨Z2203,Z6855,Z2203,Z2203⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z299 u78 78),(R Z4798 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1362,(R (R Z5700 u48 48) u112 112),Z1362,Z1362⟩,⟨(R u109 Z2361 109),Z7206,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3236⟩,⟨⟨Z501,(R (R (R Z5068 u48 48) u78 78) u112 112),Z501,Z501⟩,⟨Z1617,Z6088,Z1617,Z1617⟩,⟨(R u113 Z2616 113),Z7532,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5298 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,(R Z6540 u92 92),Z1956,Z1956⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7762 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨Z161,(R Z4416 u87 87),Z161,Z161⟩,⟨Z1276,(R Z5507 u22 22),Z1276,Z1276⟩,⟨(R u107 Z2233 107),Z6950,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3075⟩,⟨⟨(R Z350 u87 87),(R (R Z4878 u48 48) u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1415,(R (R Z5810 u48 48) u112 112),Z1415,Z1415⟩,⟨(R u113 Z2507 113),Z7260,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3269⟩,⟨⟨(R u107 Z556 107),(R (R Z5114 u78 78) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1756,Z6168,Z1756,Z1756⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7588 u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3574⟩,⟨⟨Z934,(R (R (R Z5347 u48 48) u84 84) u112 112),Z934,Z934⟩,⟨Z1992,Z6597,Z1992,Z1992⟩,⟨(R Z2862 u24 24),Z7787,(R Z2862 u24 24),(R Z2862 u24 24)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,(R (R (R Z5403 u48 48) u84 84) u112 112),Z1004,Z1004⟩,⟨Z2059,Z6712,Z2059,Z2059⟩,Z2971⟩,⟨⟨(R u1 Z213 1),(R (R Z4698 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1318,(R (R (R Z5578 u48 48) u87 87) u112 112),Z1318,Z1318⟩,⟨(R u107 Z2277 107),Z7073,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u88 Z391 88),(R Z4946 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1519,Z5956,Z1519,Z1519⟩,⟨(R u49 Z2528 49),(R Z7450 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3359⟩,⟨⟨(R u45 Z628 45),(R Z5190 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1856,Z6372,Z1856,Z1856⟩,⟨Z2745,Z7702,Z2745,Z2745⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4064 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),(R (R (R (R Z5426 u22 22) u48 48) u87 87) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6829 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2993⟩,⟨⟨(R Z272 u22 22),(R Z4770 u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1342,(R (R Z5645 u48 48) u112 112),Z1342,Z1342⟩,⟨(R u109 Z2324 109),Z7140,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3195⟩,⟨⟨Z472,Z4988,Z472,Z472⟩,⟨Z1584,Z6044,Z1584,Z1584⟩,⟨(R u49 Z2576 49),Z7500,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3460⟩,⟨⟨(R Z773 u80 80),(R (R Z5231 u87 87) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1888,Z6436,Z1888,Z1888⟩,⟨(R Z2784 u120 120),(R Z7739 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4294 u48 48) u84 84) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1166,(R (R Z5477 u22 22) u120 120),Z1166,Z1166⟩,⟨(R u43 Z2213 43),Z6869,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z310,(R (R Z4815 u87 87) u93 93),Z310,Z310⟩,⟨Z1382,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7238 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3241⟩,⟨⟨(R Z508 u78 78),(R (R Z5079 u78 78) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 (R u88 Z1660 88) 96),Z6112,(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨Z2645,Z7536,Z2645,Z2645⟩,Z3512⟩,⟨⟨(R Z904 u22 22),(R (R Z5306 u48 48) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1967,(R Z6566 u92 92),Z1967,Z1967⟩,⟨(R Z2839 u87 87),Z7770,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3789⟩⟩,⟨⟨⟨Z165,(R (R Z4496 u48 48) u112 112),Z165,Z165⟩,⟨(R Z1301 u93 93),(R (R Z5521 u87 87) u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2237 107),Z6962,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3079⟩,⟨⟨Z354,(R (R (R Z4894 u48 48) u112 112) u120 120),Z354,Z354⟩,⟨Z1422,(R (R Z5829 u48 48) u112 112),Z1422,Z1422⟩,⟨(R u113 Z2511 113),Z7269,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u96 Z3297 96)⟩,⟨⟨Z565,(R Z5137 u78 78),Z565,Z565⟩,⟨Z1775,Z6298,Z1775,Z1775⟩,⟨(R u49 Z2687 49),Z7600,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3582⟩,⟨⟨Z957,(R Z5351 u84 84),Z957,Z957⟩,⟨Z2006,Z6612,Z2006,Z2006⟩,⟨(R Z2866 u24 24),Z7791,(R Z2866 u24 24),(R Z2866 u24 24)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5362 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2043,Z6628,Z2043,Z2043⟩,⟨Z2942,Z7809,Z2942,Z2942⟩⟩,⟨⟨Z178,(R Z4546 u93 93),Z178,Z178⟩,⟨Z1307,(R (R Z5539 u87 87) u93 93),Z1307,Z1307⟩,⟨Z2242,(R Z6992 u92 92),Z2242,Z2242⟩,Z3099⟩,⟨⟨(R u16 Z362 16),(R (R Z4905 u78 78) u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1433,(R (R (R Z5853 u48 48) u112 112) u120 120),Z1433,Z1433⟩,⟨(R u113 Z2516 113),Z7410,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3319⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1784,Z6320,Z1784,Z1784⟩,⟨(R u113 Z2712 113),Z7626,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z5411 u48 48) u84 84) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2073 u48 48),(R Z6754 u92 92),(R Z2073 u48 48),(R Z2073 u48 48)⟩,Z2978⟩,⟨⟨(R u65 Z232 65),(R (R Z4708 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,(R Z5587 u93 93),Z1323,Z1323⟩,⟨(R u45 Z2312 45),Z7087,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3169⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4961 u22 22) u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1540 u22 22) u32 32),Z5994,(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u113 Z2549 113),Z7457,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3378⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5203 u48 48) u84 84) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1875,(R Z6410 u92 92),Z1875,Z1875⟩,⟨(R Z2759 u22 22),Z7709,(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4143 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1137 88),(R Z5435 u22 22),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2155,(R Z6847 u92 92),Z2155,Z2155⟩,Z2999⟩,⟨⟨Z286,(R Z4786 u84 84),Z286,Z286⟩,⟨Z1353,(R (R Z5675 u48 48) u112 112),Z1353,Z1353⟩,⟨(R u45 Z2334 45),Z7166,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3208⟩,⟨⟨Z484,(R (R Z5031 u48 48) u112 112),Z484,Z484⟩,⟨Z1589,(R Z6064 u92 92),Z1589,Z1589⟩,⟨Z2600,Z7521,Z2600,Z2600⟩,Z3488⟩,⟨⟨(R u16 Z782 16),Z5257,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u109 Z1918 109),Z6448,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2796,(R Z7745 u92 92),Z2796,Z2796⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4349 u22 22) u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1173 u24 24),(R Z5492 u22 22),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u43 Z2225 43),Z6875,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3063⟩,⟨⟨Z331,(R (R Z4844 u48 48) u112 112),Z331,Z331⟩,⟨Z1398,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1398,Z1398⟩,⟨(R u49 Z2491 49),(R Z7248 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3260⟩,⟨⟨(R u43 Z531 43),(R (R Z5094 u22 22) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6134,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2651,Z7542,Z2651,Z2651⟩,Z3524⟩,⟨⟨Z926,(R (R Z5328 u84 84) u87 87),Z926,Z926⟩,⟨Z1981,Z6580,Z1981,Z1981⟩,⟨Z2846,Z7777,Z2846,Z2846⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z991,(R (R (R Z5385 u48 48) u84 84) u112 112),Z991,Z991⟩,⟨Z2048,Z6676,Z2048,Z2048⟩,⟨Z2958,Z7836,Z2958,Z2958⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4656 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1311,(R Z5565 u87 87),Z1311,Z1311⟩,⟨(R u43 Z2250 43),Z7004,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u16 Z371 16),(R Z4921 u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1439 u32 32),(R (R (R Z5863 u48 48) u112 112) u120 120),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u113 Z2521 113),Z7435,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3324⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5178 u48 48) u78 78) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u107 Z1815 107),Z6336,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2719 113),(R Z7691 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1093 u93 93),(R Z5415 u84 84),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2079,Z6784,Z2079,Z2079⟩,Z2985⟩,⟨⟨Z244,Z4748,Z244,Z244⟩,⟨Z1327,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R Z7118 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3176⟩,⟨⟨(R u65 Z437 65),(R Z4966 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1556 96),Z6008,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2553 113),Z7463,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3412⟩,⟨⟨Z696,(R (R (R Z5217 u22 22) u48 48) u112 112),Z696,Z696⟩,⟨Z1881,Z6418,Z1881,Z1881⟩,⟨Z2777,Z7732,Z2777,Z2777⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4234 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1159,(R (R (R Z5449 u22 22) u48 48) u112 112),Z1159,Z1159⟩,⟨Z2178,Z6851,Z2178,Z2178⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4794 u48 48) u84 84) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1359 u92 92),(R (R Z5693 u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2338 45),Z7193,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3232⟩,⟨⟨Z495,(R (R Z5048 u48 48) u112 112),Z495,Z495⟩,⟨(R u96 Z1604 96),Z6072,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2605 113),(R Z7529 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5280 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1946,Z6532,Z1946,Z1946⟩,⟨Z2827,(R Z7754 u92 92),Z2827,Z2827⟩,Z3735⟩⟩,⟨⟨⟨Z158,(R (R (R Z4404 u48 48) u87 87) u112 112),Z158,Z158⟩,⟨Z1255,(R (R (R Z5501 u22 22) u48 48) u112 112),Z1255,Z1255⟩,⟨(R u107 Z2229 107),Z6937,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3070⟩,⟨⟨Z344,(R (R Z4871 u48 48) u112 112),Z344,Z344⟩,⟨(R Z1409 u92 92),(R (R Z5802 u48 48) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2499 49),(R Z7256 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3264⟩,⟨⟨(R u107 Z548 107),(R (R Z5107 u78 78) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1742,Z6156,Z1742,Z1742⟩,⟨(R Z2675 u120 120),Z7565,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3557⟩,⟨⟨(R Z931 u84 84),(R (R Z5339 u84 84) u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1988,Z6590,Z1988,Z1988⟩,⟨Z2854,Z7783,Z2854,Z2854⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,(R (R Z5393 u84 84) u120 120),Z998,Z998⟩,⟨Z2053,Z6696,Z2053,Z2053⟩,⟨Z2965,Z7847,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4676 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R (R (R Z5572 u48 48) u87 87) u112 112),Z1315,Z1315⟩,⟨(R u107 Z2271 107),Z7024,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u88 Z385 88),(R Z4939 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1477,(R (R Z5867 u48 48) u112 112),Z1477,Z1477⟩,⟨(R u49 Z2525 49),Z7443,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3352⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R Z5185 u48 48) u78 78) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1837,Z6352,Z1837,Z1837⟩,⟨Z2731,(R Z7696 u92 92),Z2731,Z2731⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4030 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1124 88),(R (R (R Z5420 u22 22) u87 87) u93 93),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6800,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z2989⟩,⟨⟨Z269,(R (R (R Z4763 u48 48) u78 78) u112 112),Z269,Z269⟩,⟨Z1339,(R (R Z5638 u48 48) u112 112),Z1339,Z1339⟩,⟨(R u109 Z2321 109),(R Z7136 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3183⟩,⟨⟨Z455,Z4979,Z455,Z455⟩,⟨(R (R Z1570 u78 78) u93 93),Z6028,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2557 113),Z7488,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3455⟩,⟨⟨Z764,(R (R Z5224 u87 87) u93 93),Z764,Z764⟩,⟨Z1885,Z6430,Z1885,Z1885⟩,⟨(R Z2781 u120 120),(R Z7736 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3677⟩⟩,⟨⟨⟨Z88,(R Z4264 u84 84),Z88,Z88⟩,⟨Z1163,(R (R Z5461 u22 22) u93 93),Z1163,Z1163⟩,⟨Z2204,Z6857,Z2204,Z2204⟩,(R u107 Z3037 107)⟩,⟨⟨Z300,(R (R (R Z4808 u22 22) u48 48) u112 112),Z300,Z300⟩,⟨Z1365,(R (R Z5701 u48 48) u112 112),Z1365,Z1365⟩,⟨(R u109 Z2363 109),Z7207,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3237⟩,⟨⟨Z505,(R (R (R Z5074 u78 78) u84 84) u87 87),Z505,Z505⟩,⟨(R (R Z1624 u87 87) u93 93),Z6092,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2617 113),Z7533,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5303 u48 48) u112 112) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1959,(R Z6548 u92 92),Z1959,Z1959⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7764 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨Z162,(R (R Z4450 u48 48) u112 112),Z162,Z162⟩,⟨Z1278,(R Z5509 u87 87),Z1278,Z1278⟩,⟨(R u107 Z2234 107),Z6951,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3076⟩,⟨⟨(R Z351 u87 87),(R Z4879 u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1416,(R Z5819 u120 120),Z1416,Z1416⟩,⟨(R u113 Z2508 113),Z7261,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3275⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1768,Z6182,Z1768,Z1768⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7596 u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3575⟩,⟨⟨Z936,(R (R Z5348 u84 84) u120 120),Z936,Z936⟩,⟨Z1993,Z6598,Z1993,Z1993⟩,⟨(R Z2863 u24 24),Z7788,(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R Z5405 u84 84),Z1005,Z1005⟩,⟨Z2061,Z6722,Z2061,Z2061⟩,Z2972⟩,⟨⟨(R u65 Z221 65),(R (R Z4700 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1319,(R (R (R Z5579 u48 48) u87 87) u112 112),Z1319,Z1319⟩,⟨(R u107 Z2278 107),Z7081,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z392,(R (R (R Z4947 u48 48) u84 84) u112 112),Z392,Z392⟩,⟨Z1525,Z5960,Z1525,Z1525⟩,⟨(R u49 Z2529 49),(R Z7451 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3372⟩,⟨⟨(R u45 Z634 45),(R (R Z5194 u84 84) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1862,Z6388,Z1862,Z1862⟩,⟨Z2748,Z7703,Z2748,Z2748⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4102 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),(R (R (R Z5427 u22 22) u87 87) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6833,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2994⟩,⟨⟨(R Z273 u22 22),Z4772,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1343,(R (R Z5646 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u109 Z2325 109),Z7141,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3197⟩,⟨⟨Z475,Z4996,Z475,Z475⟩,⟨Z1585,Z6048,Z1585,Z1585⟩,⟨(R u49 Z2579 49),(R Z7512 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3462⟩,⟨⟨(R Z774 u80 80),(R Z5232 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1889,Z6438,Z1889,Z1889⟩,⟨(R Z2786 u120 120),(R Z7740 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4296 u48 48) u84 84) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z5478 u22 22),Z1167,Z1167⟩,⟨(R u43 Z2214 43),Z6870,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z320,(R (R (R Z4821 u48 48) u87 87) u112 112),Z320,Z320⟩,⟨Z1383,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7239,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3246⟩,⟨⟨(R Z510 u78 78),(R (R (R (R Z5083 u48 48) u78 78) u84 84) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 (R u88 Z1666 88) 96),Z6116,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨Z2646,Z7537,Z2646,Z2646⟩,Z3517⟩,⟨⟨(R Z905 u22 22),(R (R Z5319 u22 22) u84 84),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1969,(R Z6568 u92 92),Z1969,Z1969⟩,⟨Z2841,Z7773,Z2841,Z2841⟩,Z3793⟩⟩,⟨⟨⟨Z166,Z4506,Z166,Z166⟩,⟨(R Z1302 u93 93),(R (R (R Z5527 u48 48) u87 87) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2238 107),Z6970,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3080⟩,⟨⟨(R u16 Z355 16),(R (R Z4895 u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1423,(R (R Z5831 u48 48) u112 112),Z1423,Z1423⟩,⟨(R u113 Z2512 113),Z7271,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u96 Z3303 96)⟩,⟨⟨Z573,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z573,Z573⟩,⟨Z1779,Z6300,Z1779,Z1779⟩,⟨(R u49 Z2688 49),Z7601,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3583⟩,⟨⟨Z958,(R (R Z5352 u84 84) u93 93),Z958,Z958⟩,⟨Z2017,Z6616,Z2017,Z2017⟩,⟨(R u49 Z2902 49),Z7793,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R (R Z5368 u48 48) u84 84) u93 93) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2044,Z6640,Z2044,Z2044⟩,⟨Z2946,Z7810,Z2946,Z2946⟩⟩,⟨⟨Z182,(R Z4548 u93 93),Z182,Z182⟩,⟨Z1308,(R (R (R Z5554 u48 48) u87 87) u112 112),Z1308,Z1308⟩,⟨(R u43 Z2244 43),(R Z7000 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u16 Z364 16),(R (R Z4906 u22 22) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1434 u32 32),(R (R Z5854 u48 48) u112 112),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u113 Z2517 113),Z7414,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3320⟩,⟨⟨Z593,(R Z5169 u78 78),Z593,Z593⟩,⟨(R u43 Z1789 43),Z6324,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2713 113),(R Z7688 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5412 u84 84) u120 120),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z2074 u48 48),Z6755,(R Z2074 u48 48),(R Z2074 u48 48)⟩,Z2979⟩,⟨⟨(R u65 Z233 65),(R Z4733 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1324,(R (R Z5593 u48 48) u112 112),Z1324,Z1324⟩,⟨(R u109 Z2313 109),Z7092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3171⟩,⟨⟨(R u1 Z420 1),(R (R Z4962 u22 22) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1541 u22 22) u32 32),Z5996,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u113 Z2550 113),Z7458,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3380⟩,⟨⟨(R u16 Z683 16),(R Z5207 u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1876,(R Z6412 u92 92),Z1876,Z1876⟩,⟨Z2768,Z7711,Z2768,Z2768⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4144 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R (R (R Z5438 u22 22) u48 48) u112 112),Z1140,Z1140⟩,⟨Z2169,Z6848,Z2169,Z2169⟩,(R u43 Z3005 43)⟩,⟨⟨Z289,(R Z4787 u84 84),Z289,Z289⟩,⟨(R Z1354 u92 92),(R (R Z5682 u48 48) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),Z7171,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3209⟩,⟨⟨Z485,(R (R Z5037 u48 48) u112 112),Z485,Z485⟩,⟨Z1590,Z6066,Z1590,Z1590⟩,⟨(R u113 Z2602 113),(R Z7522 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5263 u48 48) u93 93) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u109 Z1930 109),(R Z6496 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2797,(R Z7746 u92 92),Z2797,Z2797⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4350 u22 22) u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u88 Z1241 88) 96),(R (R (R Z5494 u22 22) u48 48) u112 112),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u107 Z2226 107),Z6892,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3065⟩,⟨⟨Z333,(R (R (R Z4854 u48 48) u93 93) u112 112),Z333,Z333⟩,⟨Z1401,Z5789,Z1401,Z1401⟩,⟨(R u49 Z2493 49),(R Z7249 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3261⟩,⟨⟨(R u107 Z542 107),(R (R (R (R Z5097 u22 22) u48 48) u78 78) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6136,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2652,Z7544,Z2652,Z2652⟩,Z3525⟩,⟨⟨Z927,(R (R (R Z5329 u84 84) u87 87) u93 93),Z927,Z927⟩,⟨Z1982,Z6582,Z1982,Z1982⟩,⟨Z2848,Z7778,Z2848,Z2848⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,(R Z5387 u84 84),Z992,Z992⟩,⟨Z2049,Z6677,Z2049,Z2049⟩,⟨Z2959,Z7839,Z2959,Z2959⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4673 u48 48) u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1312,(R (R (R Z5567 u48 48) u87 87) u112 112),Z1312,Z1312⟩,⟨(R u43 Z2251 43),Z7005,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3104 u92 92)⟩,⟨⟨Z380,Z4925,Z380,Z380⟩,⟨Z1467,(R (R (R Z5864 u48 48) u112 112) u120 120),Z1467,Z1467⟩,⟨Z2522,Z7438,Z2522,Z2522⟩,Z3326⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5181 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u107 Z1818 107),Z6340,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2720 113),(R Z7693 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5416 u84 84),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2082,Z6785,Z2082,Z2082⟩,Z2986⟩,⟨⟨Z247,(R Z4751 u78 78),Z247,Z247⟩,⟨Z1330,(R (R Z5620 u48 48) u112 112),Z1330,Z1330⟩,⟨(R u109 Z2317 109),Z7125,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3179⟩,⟨⟨(R u65 Z440 65),(R Z4967 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1558 96),Z6012,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2554 113),Z7464,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩,⟨⟨Z724,(R Z5219 u22 22),Z724,Z724⟩,⟨Z1882,Z6420,Z1882,Z1882⟩,⟨Z2778,(R Z7733 u92 92),Z2778,Z2778⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4236 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,(R (R Z5455 u22 22) u93 93),Z1160,Z1160⟩,⟨Z2201,Z6852,Z2201,Z2201⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z297 u78 78),(R (R Z4795 u84 84) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1360,(R (R (R Z5698 u48 48) u112 112) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2339 45),Z7196,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3234⟩,⟨⟨Z499,(R (R Z5049 u48 48) u112 112),Z499,Z499⟩,⟨(R u96 Z1605 96),Z6076,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2612 113),(R Z7530 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5287 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1950,(R Z6534 u92 92),Z1950,Z1950⟩,⟨Z2830,(R Z7755 u92 92),Z2830,Z2830⟩,Z3737⟩⟩,⟨⟨⟨Z159,(R (R Z4406 u87 87) u120 120),Z159,Z159⟩,⟨Z1267,(R (R (R Z5502 u22 22) u48 48) u112 112),Z1267,Z1267⟩,⟨(R u107 Z2230 107),Z6941,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3073⟩,⟨⟨(R Z347 u87 87),(R Z4872 u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1410 u92 92),(R (R (R Z5807 u48 48) u112 112) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2505 49),Z7257,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3265⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1754,Z6160,Z1754,Z1754⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7578 u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3566⟩,⟨⟨(R Z932 u84 84),(R Z5340 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1990,Z6592,Z1990,Z1990⟩,⟨Z2857,Z7784,Z2857,Z2857⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R (R (R Z5398 u48 48) u84 84) u112 112),Z999,Z999⟩,⟨Z2055,Z6700,Z2055,Z2055⟩,⟨Z2968,Z7848,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4694 u48 48) u112 112) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1316,(R Z5574 u87 87),Z1316,Z1316⟩,⟨(R u107 Z2272 107),Z7026,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z386,(R Z4940 u84 84),Z386,Z386⟩,⟨Z1489,(R (R Z5868 u48 48) u112 112),Z1489,Z1489⟩,⟨(R u49 Z2526 49),(R Z7444 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3353⟩,⟨⟨Z618,(R (R (R Z5186 u48 48) u78 78) u112 112),Z618,Z618⟩,⟨Z1850,Z6366,Z1850,Z1850⟩,⟨Z2734,Z7697,Z2734,Z2734⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4031 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),(R (R Z5423 u22 22) u87 87),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6809,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z2990⟩,⟨⟨(R Z270 u22 22),(R Z4766 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1340,(R (R (R Z5643 u48 48) u112 112) u120 120),Z1340,Z1340⟩,⟨(R u109 Z2322 109),Z7137,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3189⟩,⟨⟨Z459,(R (R Z4986 u48 48) u112 112),Z459,Z459⟩,⟨Z1572,Z6032,Z1572,Z1572⟩,⟨(R u113 Z2558 113),Z7492,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3456⟩,⟨⟨Z767,(R Z5228 u87 87),Z767,Z767⟩,⟨Z1886,Z6432,Z1886,Z1886⟩,⟨(R Z2782 u120 120),(R Z7737 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4266 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,(R (R Z5463 u22 22) u93 93),Z1164,Z1164⟩,⟨Z2205,Z6858,Z2205,Z2205⟩,(R u107 Z3041 107)⟩,⟨⟨Z308,(R Z4813 u87 87),Z308,Z308⟩,⟨Z1371,Z5706,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7214,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3238⟩,⟨⟨(R Z506 u78 78),(R (R Z5075 u78 78) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 (R u88 Z1653 88) 96),Z6096,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨Z2628,Z7534,Z2628,Z2628⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5304 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1961,(R Z6556 u92 92),Z1961,Z1961⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7765 u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z3765⟩⟩,⟨⟨⟨Z163,(R (R Z4452 u48 48) u112 112),Z163,Z163⟩,⟨Z1283,(R (R Z5510 u87 87) u93 93),Z1283,Z1283⟩,⟨(R u107 Z2235 107),Z6956,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3077⟩,⟨⟨(R Z352 u87 87),(R Z4885 u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1417,(R (R Z5823 u48 48) u112 112),Z1417,Z1417⟩,⟨(R u113 Z2509 113),Z7263,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3291⟩,⟨⟨(R u107 Z558 107),(R Z5126 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1771,Z6220,Z1771,Z1771⟩,⟨Z2681,Z7597,Z2681,Z2681⟩,Z3578⟩,⟨⟨Z941,(R Z5349 u84 84),Z941,Z941⟩,⟨Z1994,Z6600,Z1994,Z1994⟩,⟨(R Z2864 u24 24),Z7789,(R Z2864 u24 24),(R Z2864 u24 24)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,(R (R (R (R Z5408 u48 48) u84 84) u112 112) u120 120),Z1009,Z1009⟩,⟨Z2062,Z6725,Z2062,Z2062⟩,Z2973⟩,⟨⟨(R u65 Z226 65),(R (R Z4702 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1320,(R (R (R Z5580 u48 48) u87 87) u112 112),Z1320,Z1320⟩,⟨(R u45 Z2300 45),Z7082,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u88 Z395 88),(R Z4949 u84 84),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1526,Z5978,Z1526,Z1526⟩,⟨(R u49 Z2530 49),(R Z7452 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3373⟩,⟨⟨(R u109 Z657 109),(R Z5195 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1863,Z6392,Z1863,Z1863⟩,⟨(R Z2756 u22 22),Z7704,(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4104 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),(R (R Z5429 u22 22) u87 87),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6839 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2995⟩,⟨⟨Z276,(R (R Z4779 u48 48) u112 112),Z276,Z276⟩,⟨Z1350,(R Z5647 u120 120),Z1350,Z1350⟩,⟨(R u109 Z2326 109),Z7142,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3201⟩,⟨⟨Z478,(R (R Z4997 u48 48) u112 112),Z478,Z478⟩,⟨Z1586,Z6050,Z1586,Z1586⟩,⟨(R u49 Z2588 49),Z7513,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3463⟩,⟨⟨(R Z775 u80 80),(R Z5234 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1890,Z6440,Z1890,Z1890⟩,⟨Z2787,(R Z7742 u92 92),Z2787,Z2787⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4306 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R (R (R Z5483 u22 22) u48 48) u112 112),Z1168,Z1168⟩,⟨(R u43 Z2216 43),Z6871,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3047⟩,⟨⟨Z323,(R (R Z4822 u87 87) u120 120),Z323,Z323⟩,⟨Z1385,(R (R (R (R Z5743 u48 48) u93 93) u112 112) u120 120),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7242,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3252⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5084 u78 78) u84 84) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z6118,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨Z2647,Z7538,Z2647,Z2647⟩,Z3519⟩,⟨⟨(R Z906 u22 22),(R (R (R (R Z5322 u22 22) u48 48) u84 84) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1970,Z6572,Z1970,Z1970⟩,⟨Z2842,Z7774,Z2842,Z2842⟩,Z3794⟩⟩,⟨⟨⟨Z167,Z4508,Z167,Z167⟩,⟨Z1304,(R Z5529 u87 87),Z1304,Z1304⟩,⟨(R u107 Z2239 107),(R Z6982 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3083⟩,⟨⟨Z357,(R (R Z4896 u48 48) u112 112),Z357,Z357⟩,⟨Z1427,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1427,Z1427⟩,⟨(R u113 Z2513 113),(R Z7401 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u16 Z576 16),(R (R Z5147 u78 78) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1780,Z6308,Z1780,Z1780⟩,⟨(R u49 Z2694 49),Z7602,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3585⟩,⟨⟨Z959,(R Z5357 u84 84),Z959,Z959⟩,⟨Z2020,Z6620,Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z7795,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26126 ok26126)

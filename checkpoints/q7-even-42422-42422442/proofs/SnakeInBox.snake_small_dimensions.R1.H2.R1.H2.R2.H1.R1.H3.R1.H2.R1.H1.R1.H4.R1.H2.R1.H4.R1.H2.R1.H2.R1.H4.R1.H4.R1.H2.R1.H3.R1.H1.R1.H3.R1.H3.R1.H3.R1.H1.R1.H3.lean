import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s36572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7852679219) (lf 140747018207246) (lf 57349)) (node (lf 2080595987) (lf 79169333723152) (lf 2080595987) (lf 2080595987)) (node (lf 4362559541) (lf 864793387331960860) (lf 4362559541) (lf 4362559541)) (node (lf 2023623) (lf 936823494854443016) (lf 2023623) (lf 2023623))) (node (node (lf 9739988966106397196292) (lf 141303419248833) (lf 936856485370658884) (lf 9739988966106397196292)) (node (lf 1499303) (lf 1144013269854748707) (lf 1499303) (lf 1499303)) (node (lf 117111747289221) (lf 7527136360068471586846) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827023) (lf 127558315409512) (lf 1827023) (lf 1827023))) (node (node (lf 87420906365067) (lf 3326247) (lf 9002839868166017318962) (lf 87420906365067)) (node (lf 1368207) (lf 1143993478645252112) (lf 1368207) (lf 1368207)) (node (lf 130305886871749) (lf 9371810779537410097204) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547813) (lf 1062972120760156228) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509573) (lf 3490135) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 6715425574329711493144) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353743) (lf 7600977398250670227520) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057823949) (lf 6789068428839538032652) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1204363) (lf 134705544077493) (lf 9002776801278559600660) (lf 1204363)) (node (lf 88521357615247) (lf 900827138058944536) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953542815) (lf 13422362652) (lf 12953542815) (lf 12953542815)) (node (lf 14564368585) (lf 950352989259120652) (lf 14564368585) (lf 14564368585))) (node (node (lf 110511187435657) (lf 3449251) (lf 7674611236765148987428) (lf 110511187435657)) (node (lf 127554490237064) (lf 12482723875) (lf 127554490237064) (lf 127554490237064)) (node (lf 1646665) (lf 1144001175227400222) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191888) (lf 1062972118612672548) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1187857) (lf 3178809) (lf 1187857) (lf 1187857)) (node (lf 63225610018867) (lf 6862999522521609830416) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707854107422429315212) (lf 1144013269855305780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577847527) (lf 140753864646772) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087049461892) (lf 3260771) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639155) (lf 864774699392434200) (lf 12416639155) (lf 12416639155)) (node (lf 8855446076609906966672) (lf 12885884992) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13503521126143666995278) (lf 6789140486433576091660) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 4630814725) (lf 1144050111280365750) (lf 936838893184614436) (lf 4630814725)) (node (lf 1008894837821472912) (lf 116561319460892) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114259615) (lf 16107044892) (lf 17114259615) (lf 17114259615)) (node (lf 104576584825608356753915930) (lf 1004410478573158414) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476885643) (lf 3522833) (lf 1153051257985663012) (lf 11476885643)) (node (lf 26941055131685) (lf 1144021520621748288) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 7600959372857044434988) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876163) (lf 950357389318963242) (lf 1876163) (lf 1876163))) (node (node (lf 88520417992845) (lf 3260741) (lf 88520417992845) (lf 88520417992845)) (node (lf 6863008549520194945170) (lf 112159850332176) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125265038) (lf 112162400469046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15638257865) (lf 140748226887688) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671546503) (lf 3285391) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023607) (lf 139648178307096) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726248130400632852) (lf 13691191372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017742) (lf 936825693676109836) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 2617368583) (lf 17114816699) (lf 101165807632432) (lf 2617368583)) (node (lf 10773348923200854310916) (lf 918828892922937388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 7379508364282998194206) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 140751649538068) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835723) (lf 3408159) (lf 1153035865225297962) (lf 112711552835723)) (node (lf 7315234829) (lf 1335416) (lf 7315234829) (lf 7315234829)) (node (lf 13758980235) (lf 1144008871808794668) (lf 13758980235) (lf 13758980235)) (node (lf 7047258181) (lf 116011630624816) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422724115) (lf 3359055) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 954846689523630104) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 918836586618650682) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 7674728314962298044424) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520954929289) (lf 3449251) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288703129) (lf 11543085084) (lf 106115288703129) (lf 106115288703129)) (node (lf 778263) (lf 1144030862041350228) (lf 778263) (lf 778263)) (node (lf 141303419363565) (lf 9003074034455920082956) (lf 141303419363565) (lf 141303419363565))))) (node (node (node (node (lf 155655) (lf 16846348531) (lf 936836693356052500) (lf 155655)) (node (lf 10671579275) (lf 810727101253836816) (lf 10671579275) (lf 10671579275)) (node (lf 3959857181) (lf 900825483422728220) (lf 3959857181) (lf 3959857181)) (node (lf 1777753) (lf 1044957718224109576) (lf 1777753) (lf 1777753))) (node (node (lf 9740205143287027277828) (lf 1157564758318907584) (lf 1044949473497514064) (lf 9740205143287027277828)) (node (lf 12416508069) (lf 878307492667850806) (lf 12416508069) (lf 12416508069)) (node (lf 8412670170696942895236) (lf 105563719991326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 134154579869812) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9731956871) (lf 3326251) (lf 1153035866164822072) (lf 9731956871)) (node (lf 130853293572238) (lf 6862900443329807499280) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912724033677) (lf 112162266251316) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944167) (lf 1044949469739245648) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840616371656237060) (lf 3440987) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098977826827436180) (lf 8264952076524132401176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178579145) (lf 7822347334334842257472) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080994218402152652) (lf 738678309214519308) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 1597587) (lf 1103514964915290292) (lf 1098959680723877908) (lf 1597587)) (node (lf 8191075032088930599054) (lf 10939990040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341559) (lf 13690830876) (lf 17114341559) (lf 17114341559)) (node (lf 14564270233) (lf 882782498349154316) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 3211529) (lf 1153014974101405732) (lf 1138699)) (node (lf 58827831861259) (lf 900825489529700416) (lf 58827831861259) (lf 58827831861259)) (node (lf 57729796874311) (lf 7084360466799689891884) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445746397715736690848) (lf 950352991003951142) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 26939175854089) (lf 3326265) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 9371756716550672252944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 43435743043599) (lf 837769594302578742) (lf 43435743043599) (lf 43435743043599)) (node (lf 15503777959) (lf 630578717843881992) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677910023) (lf 3211625) (lf 1677910023) (lf 1677910023)) (node (lf 12416639143) (lf 109961363914776) (lf 12416639143) (lf 12416639143)) (node (lf 696403) (lf 8265069196502723313736) (lf 696403) (lf 696403)) (node (lf 132507192090831) (lf 9002749775282748817420) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 13221568645) (lf 13872496543863466164312) (lf 91270202916902) (lf 13221568645)) (node (lf 1008911880453030032) (lf 1597468) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362543153) (lf 6641602572536254922782) (lf 4362543153) (lf 4362543153)) (node (lf 2056413) (lf 1062972117136277518) (lf 2056413) (lf 2056413))) (node (node (lf 42333143932939) (lf 3293461) (lf 882798990016774186) (lf 42333143932939)) (node (lf 3020251173) (lf 1144024269602144328) (lf 3020251173) (lf 3020251173)) (node (lf 8560262142083443769540) (lf 112161729380396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892547) (lf 1004410480452206634) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817679) (lf 3211591) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 123154966773776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 9371900852629469298742) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175145161) (lf 7674584199774221926408) (lf 16175145161) (lf 16175145161))) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 864777994168942620) (lf 66524279119897) (lf 66524279119897)) (node (lf 134704470204565) (lf 116562057658446) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946225) (lf 1098955282677366796) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 9597689991) (lf 2089087) (lf 129753110380592) (lf 9597689991)) (node (lf 11611185285) (lf 11543273516) (lf 11611185285) (lf 11611185285)) (node (lf 42336097181701) (lf 8855247890182446678046) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241820749) (lf 116009886548010) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552835717) (lf 3522847) (lf 936849882931986480) (lf 112711552835717)) (node (lf 130303739076749) (lf 6346364587667236257808) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 7315693605) (lf 129757338239024) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3490127) (lf 12013707411) (lf 12013707411)) (node (lf 7852171301) (lf 6346391613663047041048) (lf 7852171301) (lf 7852171301)) (node (lf 53331750363153) (lf 116560715481146) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941613) (lf 8781587002582412951560) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 864790088797028380) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 16107110512) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363537) (lf 666610813397794830) (lf 141303419363537) (lf 141303419363537))))) (node (node (node (node (lf 1106053) (lf 2007157) (lf 1098966279941685268) (lf 1106053)) (node (lf 837756402512576650) (lf 918841536031588368) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362444829) (lf 105561169854492) (lf 4362444829) (lf 4362444829)) (node (lf 5973385241) (lf 140752454746120) (lf 5973385241) (lf 5973385241))) (node (node (lf 10268778631) (lf 3195139) (lf 1071984265401319528) (lf 10268778631)) (node (lf 15637880999) (lf 1008913531129298998) (lf 15637880999) (lf 15637880999)) (node (lf 6912811079) (lf 113260301500446) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457315920) (lf 1004393987374891044) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13892722831) (lf 3162419) (lf 1153051262549065832) (lf 13892722831)) (node (lf 62126769446929) (lf 7527046280379342618640) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306960629957) (lf 8265096207105371308084) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927751) (lf 140752455336016) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190661) (lf 3408225) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 7822239225953552613400) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579089) (lf 8265096213702441074752) (lf 132505178579089) (lf 132505178579089)) (node (lf 1067481769849749676) (lf 882793497290637324) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1409359877) (lf 8523800691) (lf 9002839851673342902292) (lf 1409359877)) (node (lf 106113677910161) (lf 107212987154460) (lf 106113677910161) (lf 106113677910161)) (node (lf 1532087) (lf 13825064988) (lf 1532087) (lf 1532087)) (node (lf 761883) (lf 1071979316256817164) (lf 761883) (lf 761883))) (node (node (lf 2885902347) (lf 3178765) (lf 1062939679261065252) (lf 2885902347)) (node (lf 12550774955) (lf 954870336271843392) (lf 12550774955) (lf 12550774955)) (node (lf 57729259970569) (lf 7600878308063751618604) (lf 57729259970569) (lf 57729259970569)) (node (lf 876647) (lf 1004410480183771174) (lf 876647) (lf 876647))) (node (node (lf 44531361882121) (lf 3350935) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617462112403) (lf 8264979093723850162192) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 7527136373262611120182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66527500738633) (lf 7674485120582419595272) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3691241495) (lf 3178861) (lf 3691241495) (lf 3691241495)) (node (lf 12282388631) (lf 8855392002071987912728) (lf 12282388631) (lf 12282388631)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 6789167508031340363788) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 11074183301) (lf 13872496543862660726840) (lf 828755800662409258) (lf 11074183301)) (node (lf 417827) (lf 954870333990141982) (lf 417827) (lf 417827)) (node (lf 17248559265) (lf 7600833264370896437278) (lf 17248559265) (lf 17248559265)) (node (lf 1826971) (lf 122606285127700) (lf 1826971) (lf 1826971))) (node (node (lf 42334217707533) (lf 3473689) (lf 1071950177184907306) (lf 42334217707533)) (node (lf 26941055082509) (lf 1008922877850550356) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 9371873825534146887724) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925283) (lf 1044957720505810986) (lf 1925283) (lf 1925283))) (node (node (lf 114909770817673) (lf 3424585) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864371) (lf 711652306021744664) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434569) (lf 139650191573046) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315742763) (lf 7674611221371986198536) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330428896601853558792) (lf 3228021) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511308769138242387992) (lf 86869471903772) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9002984002601856041108) (lf 13825409102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695761) (lf 1153022669072302092) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11208351879) (lf 14093884496544902529118) (lf 140749435043890) (lf 11208351879)) (node (lf 99517413499013) (lf 878307492533633076) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 6863008537417445982238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 14966587440) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828891648401546) (lf 3260709) (lf 140750642249776) (lf 918828891648401546)) (node (lf 129753983303820) (lf 774698303697944592) (lf 129753983303820) (lf 129753983303820)) (node (lf 100344827939109294114947140) (lf 837768494790950964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906709733) (lf 17180549168) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 86871619387416) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461164236816) (lf 12483231802) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13429734148749317144652) (lf 720654015100207116) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824107) (lf 1144013269854748700) (lf 12550824107) (lf 12550824107)) (node (lf 2023641) (lf 122609505820752) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 1062937482520002574) (lf 141303419314385) (lf 141303419314385))))) (node (node (node (node (lf 1597573) (lf 13724918087124272316468) (lf 9002749779680795328532) (lf 1597573)) (node (lf 10551960965571011592206) (lf 878288798956634136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423169371576303644) (lf 927851479636181020) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 8120901705) (lf 122606285062156) (lf 8120901705) (lf 8120901705))) (node (node (lf 9731907717) (lf 3293443) (lf 140753461575790) (lf 9731907717)) (node (lf 15637717129) (lf 12214362166) (lf 15637717129) (lf 15637717129)) (node (lf 13490512007) (lf 9371900839435329765406) (lf 13490512007) (lf 13490512007)) (node (lf 141302345474209) (lf 122606552743972) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10671480967) (lf 3359031) (lf 1153055660864077932) (lf 10671480967)) (node (lf 1369155863667154960) (lf 774698308798349328) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8707854109071898132676) (lf 1008905280631341108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927463) (lf 1071986468652433516) (lf 16040927463) (lf 16040927463))) (node (node (lf 810731505810817156) (lf 3539297) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512781245968695318) (lf 837753101628162072) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 132506252353681) (lf 123158187999296) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856897103) (lf 1098966279404814348) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 2483134469) (lf 16577880247) (lf 1153052356423565332) (lf 2483134469)) (node (lf 123705863905425) (lf 109955994902556) (lf 123705863905425) (lf 123705863905425)) (node (lf 2089147) (lf 123153356161052) (lf 2089147) (lf 2089147)) (node (lf 679963) (lf 1004392886386851854) (lf 679963) (lf 679963))) (node (node (lf 11476770955) (lf 3293453) (lf 6789203550022498926628) (lf 11476770955)) (node (lf 12550758539) (lf 12885426211) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485877768) (lf 8264979109117012951084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106994141370981130044981282) (lf 1071979318001647654) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605750796) (lf 3506497) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602810945683) (lf 7527136352371890192400) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405532684431) (lf 864791192066850870) (lf 131405532684431) (lf 131405532684431)) (node (lf 13282196222757368004680) (lf 87970057420808) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268893319) (lf 3342701) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 1008889887468552216) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 8265069198701746569292) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114718443) (lf 9002776796880513089548) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1105927) (lf 8523833451) (lf 1062942981286101034) (lf 1105927)) (node (lf 1466531) (lf 10603749406) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 94568603549726) (lf 565315) (lf 565315)) (node (lf 2056395) (lf 122605479002132) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017453136196747268) (lf 3391773) (lf 9002812842170206535722) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 15033720928) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 9371954890327439704108) (lf 5167996939) (lf 5167996939)) (node (lf 8929278100447367282850) (lf 1098994318964588586) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936836693155233932) (lf 3440973) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412501) (lf 837753097467166744) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434513) (lf 7822320309438543102010) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846266603) (lf 7674647250169005228040) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573028832560988168) (lf 3252619) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526455) (lf 837764092583575580) (lf 12953526455) (lf 12953526455)) (node (lf 729111) (lf 1080980466855444564) (lf 729111) (lf 729111)) (node (lf 13577312605488510992464) (lf 8560226075896518934540) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1122313) (lf 9445881521099734106334) (lf 1062950677867495480) (lf 1122313)) (node (lf 1324087979878400006) (lf 12080021539) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 112713432342661) (lf 7822257243650597011486) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 116011631378500) (lf 778319) (lf 778319))) (node (node (lf 17043571204107) (lf 3211559) (lf 140753326932016) (lf 17043571204107)) (node (lf 16040419495) (lf 900799095143366672) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939107644646129676) (lf 7822284277342989189172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443613413) (lf 1071979318806954034) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944596496389) (lf 3359063) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 8264916047727113371672) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858316945) (lf 8855337980866691924032) (lf 114912858316945) (lf 114912858316945)) (node (lf 13429734148748914294828) (lf 720657313635139596) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 16845856939) (lf 1008906378532012060) (lf 16845856939) (lf 16845856939)) (node (lf 1728663) (lf 1004392885984198664) (lf 1728663) (lf 1728663)) (node (lf 1153054011731804368) (lf 1153014972625010702) (lf 1153054011731804368) (lf 1153054011731804368)))))) (node (node (node (node (node (lf 90117) (lf 16577896691) (lf 1153035863346249742) (lf 90117)) (node (lf 2080595979) (lf 107212047613968) (lf 2080595979) (lf 2080595979)) (node (lf 4362559533) (lf 102262634922012) (lf 4362559533) (lf 4362559533)) (node (lf 1630359) (lf 950373879711924232) (lf 1630359) (lf 1630359))) (node (node (lf 9740205138888510980100) (lf 141304291786976) (lf 1044942876427747396) (lf 9740205138888510980100)) (node (lf 1368199) (lf 1144013272338382900) (lf 1368199) (lf 1368199)) (node (lf 8412670172896167502018) (lf 7600923336363444011038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2089183) (lf 129756533358700) (lf 2089183) (lf 2089183))) (node (node (lf 9731956875) (lf 3162411) (lf 7674728341350577111096) (lf 9731956875)) (node (lf 1958055) (lf 6346391609265000529936) (lf 1958055) (lf 1958055)) (node (lf 112713566560397) (lf 7822320306140008218676) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369543845) (lf 1099000917779185732) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 3539287) (lf 46732801187861) (lf 46732801187861)) (node (lf 828761849185206420) (lf 6862999526919656341528) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573265) (lf 918839885153534016) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057823917) (lf 7231790286609372577804) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1335435) (lf 134706416615636) (lf 801722100888240148) (lf 1335435)) (node (lf 10805829787) (lf 918841536568459288) (lf 10805829787) (lf 10805829787)) (node (lf 17114341563) (lf 1144024264971190300) (lf 17114341563) (lf 17114341563)) (node (lf 14564368537) (lf 1004396184787566604) (lf 14564368537) (lf 14564368537))) (node (node (lf 13490069641) (lf 3514795) (lf 8560054952304818077732) (lf 13490069641)) (node (lf 1044936279761125512) (lf 12483584058) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453701) (lf 139648580960286) (lf 44535120453701) (lf 44535120453701)) (node (lf 8302034753247350751392) (lf 1071979317867429924) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9346855575561) (lf 3211577) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878454323) (lf 7084360451406527102992) (lf 63225878454323) (lf 63225878454323)) (node (lf 8707854109071898083468) (lf 139650057355316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911047) (lf 5239505895649074839560) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087250813060) (lf 3309923) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957927) (lf 105563317338136) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906933904) (lf 1144019866925072448) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13503584177088541573198) (lf 8560027917512914272268) (lf 13503584177088541573198) (lf 13503584177088541573198)))) (node (node (node (lf 9463472261) (lf 66528440393785) (lf 1062939682751217700) (lf 9463472261)) (node (lf 1008911880453079192) (lf 123158389325852) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 2089119) (lf 983068) (lf 2089119) (lf 2089119)) (node (lf 1827037) (lf 936826793389326350) (lf 1827037) (lf 1827037))) (node (node (lf 13624500363) (lf 3178773) (lf 1153014974235623462) (lf 13624500363)) (node (lf 3288703019) (lf 918844288233209928) (lf 3288703019) (lf 3288703019)) (node (lf 128107668906181) (lf 8265042159511796252716) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876131) (lf 950360687853895722) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059469) (lf 3293509) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061901273753084066) (lf 113259361976336) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092016033906830) (lf 113261912113206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506789388489) (lf 6272631650169745866760) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12282224791) (lf 3342703) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136281) (lf 774706000279355420) (lf 66524279136281) (lf 66524279136281)) (node (lf 134705007239381) (lf 139651667968076) (lf 134705007239381) (lf 134705007239381)) (node (lf 1974385) (lf 1044912086343614476) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4764852231) (lf 16846315707) (lf 107762877497392) (lf 4764852231)) (node (lf 10773348927598900822020) (lf 1080958476085649452) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 7527082316872943042590) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 140752454844436) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743109) (lf 3440927) (lf 1153051258388316202) (lf 95117487743109)) (node (lf 95119232770189) (lf 983107) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 139649520484396) (lf 15772278987) (lf 15772278987)) (node (lf 7047258149) (lf 122608700391472) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422773267) (lf 3408207) (lf 3422773267) (lf 3422773267)) (node (lf 64325255864357) (lf 83570937004056) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 112162668904506) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943787) (lf 1153029265873731592) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715631349911) (lf 3473785) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 1144008871808172060) (lf 12416622745) (lf 12416622745)) (node (lf 974919) (lf 139652204838996) (lf 974919) (lf 974919)) (node (lf 132507192107217) (lf 1153051256375050252) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 548871) (lf 16577880243) (lf 1044923084413141012) (lf 548871)) (node (lf 12550660251) (lf 878301992559493136) (lf 12550660251) (lf 12550660251)) (node (lf 3959791645) (lf 918839882200645660) (lf 3959791645) (lf 3959791645)) (node (lf 6510288981) (lf 1062972116733624328) (lf 6510288981) (lf 6510288981))) (node (node (lf 84122371432583) (lf 141303352131776) (lf 1098992669026058320) (lf 84122371432583)) (node (lf 11208532105) (lf 900827140072210486) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172895966150788) (lf 7600959365160463040542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 134155385176180) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113809185431687) (lf 3178801) (lf 1153035866970128452) (lf 113809185431687)) (node (lf 35737416605713) (lf 86871082516496) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960662733) (lf 9371864822732938641460) (lf 130306960662733) (lf 130306960662733)) (node (lf 7986815079) (lf 1062972121565462608) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190675) (lf 3490139) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296204436) (lf 810731503863889944) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912724066449) (lf 927847084408291392) (lf 114912724066449) (lf 114912724066449)) (node (lf 1080994218402152620) (lf 765699906978791436) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 7158066364012550996100) (lf 134705476960436) (lf 140747420860436) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 10201096216) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581215) (lf 1144026463994478620) (lf 1581215) (lf 1581215)) (node (lf 761939) (lf 1004410478438940684) (lf 761939) (lf 761939))) (node (node (lf 1006739467) (lf 3260681) (lf 828752495148138532) (lf 1006739467)) (node (lf 10994520700901422022666) (lf 918839888039215168) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259986953) (lf 8855247897879028072492) (lf 57729259986953) (lf 57729259986953)) (node (lf 843877) (lf 1004396186532397094) (lf 843877) (lf 843877))) (node (node (lf 44531361898505) (lf 3178813) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319405306755432466) (lf 6863008529720864587792) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028197556239) (lf 102266795671606) (lf 61028197556239) (lf 61028197556239)) (node (lf 9076870068535266164902) (lf 7674476113383164837896) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691192343) (lf 3228009) (lf 3691192343) (lf 3691192343)) (node (lf 12416639127) (lf 112160387203096) (lf 12416639127) (lf 12416639127)) (node (lf 942163) (lf 113263120072776) (lf 942163) (lf 942163)) (node (lf 16175194347) (lf 1153011673955860492) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 10000375941) (lf 13872496543863466164280) (lf 1062940782262845478) (lf 10000375941)) (node (lf 303139) (lf 878307491057238046) (lf 303139) (lf 303139)) (node (lf 175926222979120) (lf 6715389548831227346974) (lf 175926222979120) (lf 175926222979120)) (node (lf 1810587) (lf 1071979316391034894) (lf 1810587) (lf 1810587))) (node (node (lf 15944059559941) (lf 3375385) (lf 936842186350526506) (lf 15944059559941)) (node (lf 3020251149) (lf 1008918479804039244) (lf 3020251149) (lf 3020251149)) (node (lf 7969930299079227113608) (lf 8265069181109560524844) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892515) (lf 950373881993625642) (lf 1892515) (lf 1892515))) (node (node (lf 88520417976457) (lf 3342663) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 131951059927056) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 123157516910646) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080992019110461640) (lf 1153011673687425032) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 31337759301641) (lf 3506545) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023577) (lf 900806791724777500) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002018649834406084) (lf 8855446074954330406990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 140746883989516) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 10134560903) (lf 1720444884832141406) (lf 130852622024752) (lf 10134560903)) (node (lf 15369347237) (lf 13087637548) (lf 15369347237) (lf 15369347237)) (node (lf 46734143692805) (lf 810734802398773278) (lf 46734143692805) (lf 46734143692805)) (node (lf 6241820701) (lf 122606956314666) (lf 6241820701) (lf 6241820701))) (node (node (lf 774698310208405636) (lf 3178789) (lf 140749836845104) (lf 774698310208405636)) (node (lf 95119165653132) (lf 6715299469142098378768) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928820162629) (lf 819754096281436212) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852564549) (lf 130856849883184) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3539279) (lf 12013723795) (lf 12013723795)) (node (lf 7852171285) (lf 6715326495137909162008) (lf 7852171285) (lf 7852171285)) (node (lf 62127843385361) (lf 123157785346106) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722712141) (lf 9002947931467330224136) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 119309428072601) (lf 3219847) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959840811) (lf 1008905279020367900) (lf 3959840811) (lf 3959840811)) (node (lf 1777875) (lf 139654083887216) (lf 1777875) (lf 1777875)) (node (lf 141303419347177) (lf 1153002877996924942) (lf 141303419347177) (lf 141303419347177))))) (node (node (node (node (lf 1138821) (lf 66528306159701) (lf 140748226986004) (lf 1138821)) (node (lf 1946329101) (lf 9663963152) (lf 1946329101) (lf 1946329101)) (node (lf 3557138461) (lf 12885426204) (lf 3557138461) (lf 3557138461)) (node (lf 6510288969) (lf 1004380791624548364) (lf 6510288969) (lf 6510288969))) (node (node (lf 110511187370119) (lf 3219847) (lf 140753058922600) (lf 110511187370119)) (node (lf 15637733513) (lf 100066497855542) (lf 15637733513) (lf 15637733513)) (node (lf 5302181895) (lf 8855392005370522796062) (lf 5302181895) (lf 5302181895)) (node (lf 123709890961569) (lf 950352990869733412) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10671480971) (lf 3195187) (lf 1153052362060709992) (lf 10671480971)) (node (lf 1369129474381414416) (lf 7600833256674315042832) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 121509793800333) (lf 954862085102796852) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927719) (lf 1062977070374420584) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235077) (lf 3440993) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 819738703118647320) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353737) (lf 954868682172563520) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080994217999302828) (lf 936836692819181580) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 2483101701) (lf 8523800679) (lf 7674728321559367811092) (lf 2483101701)) (node (lf 123705863954577) (lf 100066497314844) (lf 123705863954577) (lf 123705863954577)) (node (lf 12550856863) (lf 1008922871206674460) (lf 12550856863) (lf 12550856863)) (node (lf 778323) (lf 1099000914021089292) (lf 778323) (lf 778323))) (node (node (lf 5033517067) (lf 3195149) (lf 1071946878650023972) (lf 5033517067)) (node (lf 11611234443) (lf 1008913531800387648) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 8264961094718503436332) (lf 57729796874249) (lf 57729796874249)) (node (lf 942183) (lf 1004417077253636134) (lf 942183) (lf 942183))) (node (node (lf 44533509398541) (lf 3375425) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945179827) (lf 102264245534736) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 7600923349557583544374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528037642313) (lf 7674512142180183867400) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3691175943) (lf 3195245) (lf 3691175943) (lf 3691175943)) (node (lf 16577388723) (lf 954846691940007960) (lf 16577388723) (lf 16577388723)) (node (lf 1990867) (lf 131954818023496) (lf 1990867) (lf 1990867)) (node (lf 140203907735759) (lf 7231889365801174908940) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 13221666949) (lf 13872496542763149099064) (lf 882798996190953514) (lf 13221666949)) (node (lf 1351843) (lf 89620801847326) (lf 1351843) (lf 1351843)) (node (lf 141300197695649) (lf 8264916051025648255006) (lf 141300197695649) (lf 141300197695649)) (node (lf 1728715) (lf 950352989795991572) (lf 1728715) (lf 1728715))) (node (node (lf 42334217805837) (lf 3490073) (lf 1098971775351783466) (lf 42334217805837)) (node (lf 59926672416805) (lf 14228676692) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 116559775957036) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990851) (lf 1062965521945559082) (lf 1990851) (lf 1990851))) (node (node (lf 720655664502898824) (lf 3457353) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3557187621) (lf 774702701744455704) (lf 3557187621) (lf 3557187621)) (node (lf 44535523123217) (lf 7379562422871689527354) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449960523) (lf 828737101985349640) (lf 7449960523) (lf 7449960523))) (node (node (lf 10330573011789929414664) (lf 3277173) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719541) (lf 10603446300) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 139651802185806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695729) (lf 7674728317161321299980) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13355835527) (lf 17249067259) (lf 882806692772347960) (lf 13355835527)) (node (lf 125906229502117) (lf 954870335466537012) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 7822239229252087496734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 122607493185586) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891447050372) (lf 3309861) (lf 140751447654448) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 819734300642738192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 102266661453876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443580645) (lf 17181597744) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944596496403) (lf 3424597) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025331) (lf 6715389545532692463640) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912858317001) (lf 139650460008506) (lf 114912858317001) (lf 114912858317001)) (node (lf 13429734148749317144620) (lf 639588116121894924) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7969822186296669536392) (lf 3408255) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824091) (lf 864791188308672540) (lf 12550824091) (lf 12550824091)) (node (lf 1777815) (lf 1004379691844468744) (lf 1777815) (lf 1777815)) (node (lf 1153054011731837160) (lf 140748226936846) (lf 1153054011731837160) (lf 1153054011731837160))))) (node (node (node (node (lf 1138823) (lf 13724904574675183108148) (lf 765693303735009300) (lf 1138823)) (node (lf 1288081172555055126) (lf 810737553325326360) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1423172670111186972) (lf 954873077803057180) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 5973286937) (lf 950349690724188172) (lf 5973286937) (lf 5973286937))) (node (node (lf 10268778629) (lf 3318163) (lf 140753864228980) (lf 10268778629)) (node (lf 15637880969) (lf 13087719478) (lf 15637880969) (lf 15637880969)) (node (lf 15503843527) (lf 123155906297886) (lf 15503843527) (lf 15503843527)) (node (lf 123709622460577) (lf 1004403882979688484) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13892706439) (lf 3424567) (lf 1153055660998295662) (lf 13892706439)) (node (lf 11216124835161333661712) (lf 94567664025616) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8117504253868195217548) (lf 123157382692916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577798375) (lf 1099008066416705644) (lf 16577798375) (lf 16577798375))) (node (node (lf 954846693886673028) (lf 3162467) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104703966975552176150) (lf 102264782405656) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8855446076609906966728) (lf 9371954901322555981888) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 69826572574799) (lf 140748226920460) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 4630618117) (lf 17114783975) (lf 765702107344224292) (lf 4630618117)) (node (lf 123708011454617) (lf 109964249595932) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114292383) (lf 15033171996) (lf 17114292383) (lf 17114292383)) (node (lf 1007691) (lf 950352989393338382) (lf 1007691) (lf 1007691))) (node (node (lf 13624254603) (lf 3375377) (lf 9002812838871671652388) (lf 13624254603)) (node (lf 15771984011) (lf 12886237248) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485861384) (lf 102266124582956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892581) (lf 140752454991910) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750792) (lf 3547567) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 8855301925681393827856) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 105565330604086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13282196226605860044872) (lf 882793497022201864) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 12282175639) (lf 3162479) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813337) (lf 123155503644696) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135043605) (lf 113263388508236) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718439) (lf 1153014972490792972) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1006706695) (lf 8523833403) (lf 1071950180540858410) (lf 1006706695)) (node (lf 1351717) (lf 13087522846) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 9371720695450234617886) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 1004410478975811604) (lf 1663131) (lf 1663131))) (node (node (lf 81000834017453136398098436) (lf 3440925) (lf 7674674290458467172394) (lf 81000834017453136398098436)) (node (lf 3020201997) (lf 15033983072) (lf 3020201997) (lf 3020201997)) (node (lf 5302214667) (lf 1080958476622889004) (lf 5302214667) (lf 5302214667)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069))) (node (node (lf 936836693155233928) (lf 3457357) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825639461) (lf 864774695634042904) (lf 3825639461) (lf 3825639461)) (node (lf 53331750395977) (lf 900822188109135930) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726091) (lf 7674674271766769500168) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560971784) (lf 3375481) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 927836086473162780) (lf 106115288719513) (lf 106115288719513)) (node (lf 680007) (lf 131955623329876) (lf 680007) (lf 680007)) (node (lf 13577312605488242360368) (lf 8707800028486463782924) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 13745036271623) (lf 141304358904033) (lf 1071957877122252856) (lf 13745036271623)) (node (lf 1324114369164140578) (lf 12080930868) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 125908377215173) (lf 837756400163045406) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 122608701145156) (lf 1040479) (lf 1040479))) (node (node (lf 43432789811215) (lf 3227943) (lf 140753461166128) (lf 43432789811215)) (node (lf 1400975) (lf 1008885487810871312) (lf 1400975) (lf 1400975)) (node (lf 100344827939109294114897932) (lf 8265006135112823734324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676933) (lf 1004417078461595704) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004497941) (lf 3408215) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 774702706844860440) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573321) (lf 900825486644019264) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057873101) (lf 6272559594774731063308) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080612379) (lf 3539327) (lf 2080612379) (lf 2080612379)) (node (lf 102816351084699) (lf 100063611633692) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 1004393985495842824) (lf 1827015) (lf 1827015)) (node (lf 1153054011597586640) (lf 882783596853985294) (lf 1153054011597586640) (lf 1153054011597586640)))))) (node (node (node (node (node (lf 155653) (lf 16846332147) (lf 87970862727188) (lf 155653)) (node (lf 3959676955) (lf 878288798419763216) (lf 3959676955) (lf 3959676955)) (node (lf 4362559517) (lf 12482723868) (lf 4362559517) (lf 4362559517)) (node (lf 2023575) (lf 936823495659749384) (lf 2023575) (lf 2023575))) (node (node (lf 9740205143286557491204) (lf 141304291786944) (lf 1098986071956291652) (lf 9740205143286557491204)) (node (lf 1892519) (lf 1144013269854871604) (lf 1892519) (lf 1892519)) (node (lf 7822338331541218279556) (lf 7822284265248361283614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826975) (lf 129757338665068) (lf 1826975) (lf 1826975))) (node (node (lf 113809185431691) (lf 3195179) (lf 9002893914660080746552) (lf 113809185431691)) (node (lf 16040386703) (lf 6641539514444890226704) (lf 16040386703) (lf 16040386703)) (node (lf 130305886871693) (lf 109963242962996) (lf 130305886871693) (lf 130305886871693)) (node (lf 9003074085041038983332) (lf 140751649931332) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319140) (lf 7084360455804573614104) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132505178595473) (lf 112163071557696) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057627309) (lf 8707529812508821061644) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1597579) (lf 134706416615604) (lf 828743699055116308) (lf 1597579)) (node (lf 10805829775) (lf 954870333587488792) (lf 10805829775) (lf 10805829775)) (node (lf 1581239) (lf 1008918473160097820) (lf 1581239) (lf 1581239)) (node (lf 15101272265) (lf 116007872364556) (lf 15101272265) (lf 15101272265))) (node (node (lf 13490135177) (lf 3547567) (lf 8707628904894762926116) (lf 13490135177)) (node (lf 127555698213000) (lf 12482797626) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729259987013) (lf 6715425585324827770924) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191840) (lf 140751649669156) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 26939175854093) (lf 3227961) (lf 26939175854093) (lf 26939175854093)) (node (lf 92484965266054652776169490) (lf 8855247882485865283600) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 7379535399074901999670) (lf 1695823) (lf 1695823)) (node (lf 16040911015) (lf 720652915320127496) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3342691) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 7600959361861928157208) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609772716176) (lf 139650862661696) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13503584176538450182222) (lf 8707601870102859120652) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 10000343173) (lf 66528440295481) (lf 140748495519780) (lf 10000343173)) (node (lf 1008911880453079184) (lf 10939727900) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1144019870952112286) (lf 139646433427484) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1810643) (lf 1004417075643023374) (lf 1810643) (lf 1810643))) (node (node (lf 7453250302387237781643) (lf 3195157) (lf 140748628820006) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 954873085252239432) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 109962706092076) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925351) (lf 1004403883382341674) (lf 1925351) (lf 1925351))) (node (node (lf 88520417992841) (lf 3342661) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929043885775664726162) (lf 116557896908816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 954863184614424630) (lf 1712209) (lf 1712209)) (node (lf 16175145189) (lf 738665108900970504) (lf 16175145189) (lf 16175145189))) (node (node (lf 12282159239) (lf 3375473) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 810734797835190300) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704738771093) (lf 8855392031758801862734) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 1062926485121531916) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2617434119) (lf 16846250171) (lf 114359947362352) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 11543085091) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 7600869293167915466782) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 122606553661476) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787525) (lf 3473695) (lf 1153052357899960362) (lf 112709673787525)) (node (lf 130303739125925) (lf 1597560) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 7084369478396991160372) (lf 13893197963) (lf 13893197963)) (node (lf 7852630117) (lf 122609505796144) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3440975) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 10200776728) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 927843785873408058) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846250155) (lf 8560226073697495678984) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520954912905) (lf 3506553) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 819754091852234780) (lf 12953526425) (lf 12953526425)) (node (lf 581655) (lf 15033368672) (lf 581655) (lf 581655)) (node (lf 141303419363561) (lf 1153055654421626892) (lf 141303419363561) (lf 141303419363561))))) (node (node (node (node (lf 155659) (lf 16846315699) (lf 1062937482922655764) (lf 155659)) (node (lf 12550627475) (lf 864780748316999696) (lf 12550627475) (lf 12550627475)) (node (lf 4362510381) (lf 927847081589604380) (lf 4362510381) (lf 4362510381)) (node (lf 5973385289) (lf 1071979315988381704) (lf 5973385289) (lf 5973385289))) (node (node (lf 9731907719) (lf 3162371) (lf 140751448309840) (lf 9731907719)) (node (lf 15637733541) (lf 918841538581725238) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 109961766567966) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348696) (lf 17181179987) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671497359) (lf 3211569) (lf 1153049061109858372) (lf 10671497359)) (node (lf 62126769446957) (lf 6641602564839673528336) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301325) (lf 113261777895476) (lf 121510062301325) (lf 121510062301325)) (node (lf 7047274567) (lf 1071979320820219984) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 98966247473176) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 113262583201856) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 87970325856268) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1089541) (lf 8523817079) (lf 6789203541226405904404) (lf 1089541)) (node (lf 106113677910169) (lf 13087473688) (lf 106113677910169) (lf 106113677910169)) (node (lf 2089153) (lf 1008919572671741980) (lf 2089153) (lf 2089153)) (node (lf 761931) (lf 1044957718492545036) (lf 761931) (lf 761931))) (node (node (lf 2885787659) (lf 3293449) (lf 936838887815643172) (lf 2885787659)) (node (lf 10994736881380184383522) (lf 927847087293972544) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729796874309) (lf 98967589650476) (lf 57729796874309) (lf 57729796874309)) (node (lf 876645) (lf 122606686961702) (lf 876645) (lf 876645))) (node (node (lf 44533509398543) (lf 3244349) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319406406267060242) (lf 100065222246416) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644900102929465414) (lf 9371783759039157452854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1908841) (lf 1152998479547695112) (lf 1908841) (lf 1908841))) (node (node (lf 2080563219) (lf 3260777) (lf 2080563219) (lf 2080563219)) (node (lf 16577405111) (lf 113259898847256) (lf 16577405111) (lf 16577405111)) (node (lf 679955) (lf 954873080219074632) (lf 679955) (lf 679955)) (node (lf 140203907735783) (lf 7674593209172499939340) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 11074117765) (lf 13872496543863466033208) (lf 93469226172458) (lf 11074117765)) (node (lf 319523) (lf 900827138461597726) (lf 319523) (lf 319523)) (node (lf 12953526433) (lf 6862963501421172195358) (lf 12953526433) (lf 12953526433)) (node (lf 1827019) (lf 140752454795278) (lf 1827019) (lf 1827019))) (node (node (lf 24740957921293) (lf 3408153) (lf 1044928579018031146) (lf 24740957921293)) (node (lf 7315234859) (lf 13691805772) (lf 7315234859) (lf 7315234859)) (node (lf 8560226109437932765320) (lf 927836089292013612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990891) (lf 1004417077522071594) (lf 1990891) (lf 1990891))) (node (node (lf 114908697043081) (lf 3375433) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639475) (lf 9664659472) (lf 3825639475) (lf 3825639475)) (node (lf 44535523155985) (lf 131953610063926) (lf 44535523155985) (lf 44535523155985)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 31337759285257) (lf 3178869) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617616408) (lf 918821190502694940) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8117540287063797563540) (lf 123159127523406) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 6789203536828359393292) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 11208302727) (lf 1720444884832075870) (lf 134151156957232) (lf 11208302727)) (node (lf 12148056197) (lf 819754099167117364) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128261) (lf 98966650126366) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241755165) (lf 10738098224) (lf 6241755165) (lf 6241755165))) (node (node (lf 918813498284261508) (lf 3195173) (lf 936856480001851440) (lf 918813498284261508)) (node (lf 129753983303844) (lf 83572547584016) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535388872717) (lf 100067638165556) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852564517) (lf 134154579509296) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013756563) (lf 3293521) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 7822131139562495524888) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 1080966173204283450) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722662989) (lf 1153035862943596552) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8254873651) (lf 98964099989532) (lf 8254873651) (lf 8254873651)) (node (lf 1827033) (lf 17046683768) (lf 1827033) (lf 1827033)) (node (lf 132507057856721) (lf 87970460073998) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 1204357) (lf 66528306045013) (lf 6567779561946705330196) (lf 1204357)) (node (lf 10478164980977407000588) (lf 13087408144) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11658630516849915559964) (lf 1144019866924613660) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 8120967257) (lf 1004384090159480844) (lf 8120967257) (lf 8120967257))) (node (node (lf 13490004103) (lf 3252619) (lf 1071986464424575084) (lf 13490004103)) (node (lf 12416491657) (lf 12214255651) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 954849990474891294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474257) (lf 1004396186398179364) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 113810124955787) (lf 3227955) (lf 1153055660595642472) (lf 113810124955787)) (node (lf 1369155863667154988) (lf 8264916043329066860560) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130305886822541) (lf 116560312827956) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798631) (lf 1071984269629177960) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 100065759117336) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085524113) (lf 116561118134336) (lf 123709085524113) (lf 123709085524113)) (node (lf 1957999) (lf 1044923083876270092) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630585349) (lf 8523800631) (lf 8560226080294565445652) (lf 4630585349)) (node (lf 123708011454623) (lf 107214597963804) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114292407) (lf 116556286296092) (lf 17114292407) (lf 17114292407)) (node (lf 680011) (lf 140752454778892) (lf 680011) (lf 680011))) (node (node (lf 9597722763) (lf 3244301) (lf 1098968476816900132) (lf 9597722763)) (node (lf 15772000427) (lf 105564055994432) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 819749698234925100) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942187) (lf 1044957720237375526) (lf 942187) (lf 942187))) (node (node (lf 44533509398537) (lf 3408193) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816485367955) (lf 9371783738148436525072) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644899552838074382) (lf 7822284278442500816950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13282196226605860044900) (lf 1153002877594271752) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268893331) (lf 3244397) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 116558433779736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 13422755912) (lf 1728659) (lf 1728659)) (node (lf 17114734831) (lf 8560054939110678544396) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 13221798021) (lf 2056315) (lf 936842191719497770) (lf 13221798021)) (node (lf 1368227) (lf 10603487262) (lf 1368227) (lf 1368227)) (node (lf 140750441873568) (lf 8855211861385427648542) (lf 140750441873568) (lf 140750441873568)) (node (lf 2056403) (lf 1004396185324437524) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 3522841) (lf 140748897255466) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 123158389522528) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 1008900882584829996) (lf 1663051) (lf 1663051)) (node (lf 1990819) (lf 1071972721200316458) (lf 1990819) (lf 1990819))) (node (node (lf 7674566190327676371080) (lf 3375437) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3557187605) (lf 810731499300290584) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192783) (lf 864793391090106426) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960491) (lf 882780298319101960) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330573028832560988180) (lf 3309941) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639157) (lf 810742494416699420) (lf 12416639157) (lf 12416639157)) (node (lf 729159) (lf 1008922872817385556) (lf 729159) (lf 729159)) (node (lf 62129722499121) (lf 8707745985290935238668) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13356032135) (lf 17249067247) (lf 936849888300892216) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 819742001653530654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826911) (lf 116010826072120) (lf 1826911) (lf 1826911))) (node (node (lf 918828891648401540) (lf 3326245) (lf 140753058463792) (lf 918828891648401540)) (node (lf 129753983254668) (lf 837748699420655632) (lf 129753983254668) (lf 129753983254668)) (node (lf 100344827885064449117683724) (lf 7379562419573154644020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638241477) (lf 17181696048) (lf 15638241477) (lf 15638241477))) (node (node (lf 46730922074131) (lf 3473749) (lf 46730922074131) (lf 46730922074131)) (node (lf 99517816152213) (lf 7379472332187444281368) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573325) (lf 7527172407557188288576) (lf 123709085573325) (lf 123709085573325)) (node (lf 110016382146554406048989228) (lf 7674485122781442850828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7969822190145161576584) (lf 3441023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845856947) (lf 900819985864507420) (lf 16845856947) (lf 16845856947)) (node (lf 1728711) (lf 1004380791356112904) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587536) (lf 7231889366900686536718) (lf 1085498367919587536) (lf 1085498367919587536))))) (node (node (node (node (lf 1204359) (lf 13724918087123332661300) (lf 6567806583544469602324) (lf 1204359)) (node (lf 1288081172555055118) (lf 878300893584719896) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12953542839) (lf 1008916274136809500) (lf 12953542839) (lf 12953542839)) (node (lf 8120901657) (lf 1004392886252634124) (lf 8120901657) (lf 8120901657))) (node (node (lf 13490004101) (lf 3326211) (lf 765702099828031524) (lf 13490004101)) (node (lf 101166211170440) (lf 1144021519950659638) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893165191) (lf 131951999451166) (lf 13893165191) (lf 13893165191)) (node (lf 141302345441441) (lf 1004417077119418404) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 13892837519) (lf 3506487) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 9371720687753653223440) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 131953475846196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257863) (lf 140753327874156) (lf 15638257863) (lf 15638257863))) (node (node (lf 954862087250813074) (lf 3195235) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512781245968597014) (lf 7527136356769936703512) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8265082710607389065360) (lf 131954281152576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438324303) (lf 6272631652368769122316) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 2483200005) (lf 17114783927) (lf 90170691289124) (lf 2483200005)) (node (lf 123708011454609) (lf 112163272884252) (lf 123708011454609) (lf 123708011454609)) (node (lf 1499295) (lf 1144037459110920220) (lf 1499295) (lf 1499295)) (node (lf 614427) (lf 122605076348942) (lf 614427) (lf 614427))) (node (node (lf 10403045515) (lf 3440913) (lf 9002839860469435924516) (lf 10403045515)) (node (lf 8633913990596238000266) (lf 12885450816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 105564659515436) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 116009885630506) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605734408) (lf 3178821) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133602945163411) (lf 105562780467216) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191291231262545068174) (lf 9371810780636921724982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13282196226605860028488) (lf 936836692550746120) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10671546515) (lf 3211631) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136309) (lf 131951596797976) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762974726248130400632900) (lf 116561923440716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911055) (lf 828739301008605196) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 2617319431) (lf 17114816755) (lf 140748898172970) (lf 2617319431)) (node (lf 10773132750418740527108) (lf 1144021518340046878) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 6715425577628246376478) (lf 1614019) (lf 1614019)) (node (lf 2056347) (lf 1044957719029415956) (lf 2056347) (lf 2056347))) (node (node (lf 95117487743115) (lf 3522845) (lf 9002839863767970807850) (lf 95117487743115)) (node (lf 7315234853) (lf 16107724912) (lf 7315234853) (lf 7315234853)) (node (lf 13893214411) (lf 131952938975276) (lf 13893214411) (lf 13893214411)) (node (lf 7315726437) (lf 140751649718314) (lf 7315726437) (lf 7315726437))) (node (node (lf 936836693155217544) (lf 3490125) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3825639445) (lf 900803493189877784) (lf 3825639445) (lf 3825639445)) (node (lf 62127843418185) (lf 109963645616186) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726059) (lf 9002839845076273135624) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 1080958476085461020) (lf 12416639129) (lf 12416639129)) (node (lf 974931) (lf 9372026969911710318676) (lf 974931) (lf 974931)) (node (lf 13577312604388730732592) (lf 8781587004781436207116) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 13745036271621) (lf 141304358904001) (lf 1098979474886524984) (lf 13745036271621)) (node (lf 1324114368157466630) (lf 12080144436) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 117111478853765) (lf 102265185058846) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 116012436684880) (lf 778271) (lf 778271))) (node (node (lf 43432789794827) (lf 3260711) (lf 140753863868464) (lf 43432789794827)) (node (lf 1958059) (lf 79172890492944) (lf 1958059) (lf 1958059)) (node (lf 130306155323595) (lf 864790092555223092) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676901) (lf 1071979319209607224) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 3424599) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 94568200896536) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178595529) (lf 109964048269376) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057873069) (lf 666609713886167052) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946378251) (lf 1597475) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109995) (lf 12214255644) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 950352988990685192) (lf 2023647) (lf 2023647)) (node (lf 1990771) (lf 936826793187737614) (lf 1990771) (lf 1990771)))))) (node (node (node (node (node (lf 90119) (lf 16443662515) (lf 882793497827508244) (lf 90119)) (node (lf 10671579283) (lf 774698305241579536) (lf 10671579283) (lf 10671579283)) (node (lf 3959857197) (lf 1144016568389681180) (lf 3959857197) (lf 3959857197)) (node (lf 9076798002143725928598) (lf 1004417075240370184) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 9740205143287027277830) (lf 141304291655872) (lf 140750643003460) (lf 9740205143287027277830)) (node (lf 15503515783) (lf 864791194952532022) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 8265006123018195828766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 130856850292846) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365063) (lf 3244331) (lf 9002947957855609290808) (lf 87420906365063)) (node (lf 1958031) (lf 6715326490739862650896) (lf 1958031) (lf 1958031)) (node (lf 130306155323589) (lf 9371846808334429126708) (lf 130306155323589) (lf 130306155323589)) (node (lf 1892455) (lf 140752455237700) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371454885892) (lf 3391835) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098979476296319124) (lf 7822230218754297856024) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085556937) (lf 9371864829330008408128) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307497500845) (lf 9002677717688710758412) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1335443) (lf 134706416484532) (lf 1062930883168043028) (lf 1335443)) (node (lf 10671579279) (lf 10200834072) (lf 10671579279) (lf 10671579279)) (node (lf 12953510047) (lf 112158239719452) (lf 12953510047) (lf 12953510047)) (node (lf 15101272217) (lf 122604942131212) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379382255801213173892) (lf 3178761) (lf 8781415881189735350308) (lf 7379382255801213173892)) (node (lf 127555698196616) (lf 13087752250) (lf 127555698196616) (lf 127555698196616)) (node (lf 40136939708425) (lf 6862999537914772619308) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397716005126304) (lf 140752454975524) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 44531361898509) (lf 3277113) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031319406406334308386) (lf 98965710602256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028331806735) (lf 8264979114614571089974) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577781927) (lf 6272523563778688778248) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080579607) (lf 3178857) (lf 2080579607) (lf 2080579607)) (node (lf 135802102669491) (lf 7822320290746845429784) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 112163608428616) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 8781388846397831544844) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 11074084997) (lf 66528306077753) (lf 765703206855852070) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 1335324) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581121) (lf 17046683676) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 1044957718626762766) (lf 1810635) (lf 1810635))) (node (node (lf 1155085) (lf 3277077) (lf 828755793683021866) (lf 1155085)) (node (lf 59926672416811) (lf 13423370312) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 8855355984270085161004) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990887) (lf 950367284923760682) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059465) (lf 3162439) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061900174174208146) (lf 1008885489422041104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523156041) (lf 116560447045686) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638241481) (lf 7231862342004387381256) (lf 15638241481) (lf 15638241481))) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023605) (lf 819741997224149020) (lf 66524816023605) (lf 66524816023605)) (node (lf 134705007206549) (lf 954876378753957966) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946257) (lf 1071933684510490636) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4765048839) (lf 1144052310303654074) (lf 127554087092272) (lf 4765048839)) (node (lf 12148121765) (lf 11544059948) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 7822230222052832739358) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321693) (lf 122606687879206) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552868493) (lf 3490079) (lf 828760191729549360) (lf 112711552868493)) (node (lf 130303739125901) (lf 17047249022) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 7822239241346715402292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693637) (lf 129756532932656) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 3457359) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 1143997876691763224) (lf 3557072917) (lf 3557072917)) (node (lf 62128917192777) (lf 113262180548666) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772246187) (lf 8707800026287440527368) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715631349909) (lf 3539321) (lf 101715631349909) (lf 101715631349909)) (node (lf 864792845495992472) (lf 837768490630152220) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 974871) (lf 139653010145376) (lf 974871) (lf 974871)) (node (lf 132507192074449) (lf 6272559595874242691086) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9224480056519836713138) (lf 1071944682177413140) (lf 77978150488493595035746308)) (node (lf 12550627467) (lf 900827137522073616) (lf 12550627467) (lf 12550627467)) (node (lf 4362510365) (lf 954868679756480540) (lf 4362510365) (lf 4362510365)) (node (lf 8120901717) (lf 1099000913752653832) (lf 8120901717) (lf 8120901717))) (node (node (lf 110510650499207) (lf 3187075) (lf 1062977066146562152) (lf 110510650499207)) (node (lf 12416508041) (lf 954870335600754742) (lf 12416508041) (lf 12416508041)) (node (lf 5302198343) (lf 112160789856286) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348688) (lf 17181696160) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 113810124972175) (lf 3244337) (lf 1153055658179723332) (lf 113810124972175)) (node (lf 62125695672337) (lf 7379472327789397770256) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306155323533) (lf 9371873829932193398836) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047274535) (lf 140751447679056) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283283) (lf 3375457) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796967) (lf 7084369463003828371480) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 9371873836529263165504) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080994218401956012) (lf 828750301762093068) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 872488965) (lf 8121147447) (lf 9002812830075578630164) (lf 872488965)) (node (lf 123705863954585) (lf 1144021517937393688) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341535) (lf 113257751363612) (lf 17114341535) (lf 17114341535)) (node (lf 1007709) (lf 1062965519932293132) (lf 1007709) (lf 1007709))) (node (node (lf 2885804043) (lf 3326217) (lf 1044925280483147812) (lf 2885804043)) (node (lf 10994736873683535806474) (lf 954868685058244672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120437257) (lf 9371756731943835041836) (lf 44535120437257) (lf 44535120437257)) (node (lf 942181) (lf 1004403883113906214) (lf 942181) (lf 942181))) (node (node (lf 26939175837705) (lf 3277117) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619602099) (lf 7084387473004291375120) (lf 102816619602099) (lf 102816619602099)) (node (lf 100948774286038799349235726) (lf 7379562420672666271798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66527500755017) (lf 639585917098639368) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2080563207) (lf 3342697) (lf 2080563207) (lf 2080563207)) (node (lf 12282388647) (lf 8265096191712208519192) (lf 12282388647) (lf 12282388647)) (node (lf 1745107) (lf 116561655005256) (lf 1745107) (lf 1745107)) (node (lf 132507192058063) (lf 765688905688498188) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 13221601413) (lf 113643491687329514818043960) (lf 801734202898137130) (lf 13221601413)) (node (lf 352291) (lf 918841536971112478) (lf 352291) (lf 352291)) (node (lf 17248559289) (lf 7379472335485979164702) (lf 17248559289) (lf 17248559289)) (node (lf 2056415) (lf 116009215361044) (lf 2056415) (lf 2056415))) (node (node (lf 42333143965709) (lf 3424537) (lf 1062942977795948586) (lf 42333143965709)) (node (lf 3288703013) (lf 13826023502) (lf 3288703013) (lf 3288703013)) (node (lf 8560262138234951729288) (lf 113261241024556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925315) (lf 1044951123436044330) (lf 1925315) (lf 1925315))) (node (node (lf 114909770817677) (lf 3408201) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579221) (lf 139647641436176) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412361) (lf 12214796342) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976939) (lf 765686706665242632) (lf 7449976939) (lf 7449976939))) (node (node (lf 48932092846101) (lf 3195253) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511308769138242404404) (lf 954849988058529820) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9003002018649834406036) (lf 131955220676686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856716849) (lf 7674674273965792755724) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13355786375) (lf 1720444884563640414) (lf 17181179952) (lf 13355786375)) (node (lf 15369412773) (lf 864790095440904244) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 9371756724247253647390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305045) (lf 14161281072) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046280383705464964) (lf 3227941) (lf 1062957271447273520) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 711647907975233552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 8855274923874838855732) (lf 59928551661581) (lf 59928551661581)) (node (lf 6778560549) (lf 134155384815664) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 711652312061558808) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 131953878499386) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129722466349) (lf 1153055654153191432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7969714099905612644488) (lf 3359103) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8254873643) (lf 12080021532) (lf 8254873643) (lf 8254873643)) (node (lf 1777863) (lf 116009886015530) (lf 1777863) (lf 1777863)) (node (lf 141303419347153) (lf 936836692953399310) (lf 141303419347153) (lf 141303419347153))))) (node (node (node (node (lf 1335429) (lf 66528305913909) (lf 6789140490831622602772) (lf 1335429)) (node (lf 1302559) (lf 107212584484888) (lf 1302559) (lf 1302559)) (node (lf 1423172670513905708) (lf 918844280247222300) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 6510288921) (lf 116009215295500) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432581) (lf 3285391) (lf 140753327358060) (lf 84122371432581)) (node (lf 15637880997) (lf 12215148598) (lf 15637880997) (lf 15637880997)) (node (lf 13893181639) (lf 116558836432926) (lf 13893181639) (lf 13893181639)) (node (lf 123709890896033) (lf 116009482977316) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13892706443) (lf 3277107) (lf 1153052362329145452) (lf 13892706443)) (node (lf 1369155862660481040) (lf 8855211853688846254096) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 130306960629901) (lf 9371900851529957670964) (lf 130306960629901) (lf 130306960629901)) (node (lf 6912794663) (lf 1099005867393450088) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136283269) (lf 3514795) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633258023) (lf 9371765728147973521432) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178546321) (lf 9371900858127027437632) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856929871) (lf 1062937482385784844) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 1409392645) (lf 17114783987) (lf 8781587009179482718228) (lf 1409392645)) (node (lf 106113677861009) (lf 107215269134364) (lf 106113677861009) (lf 106113677861009)) (node (lf 1532063) (lf 14227767324) (lf 1532063) (lf 1532063)) (node (lf 1007699) (lf 122606285078542) (lf 1007699) (lf 1007699))) (node (node (lf 10403029131) (lf 3260685) (lf 140748494602276) (lf 10403029131)) (node (lf 102815948431499) (lf 107215269593152) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135164195684672269221896) (lf 100067101294636) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 876611) (lf 1062972118746890278) (lf 876611) (lf 876611))) (node (node (lf 10035389073414974177288) (lf 3440961) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213615283) (lf 7379562399781945344016) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405666967695) (lf 8265006136212335362102) (lf 131405666967695) (lf 131405666967695)) (node (lf 13282160193960349040712) (lf 765699906710355976) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671562903) (lf 3260781) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 9371900836136794882072) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 139651399532616) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 8707628891700623392780) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 7231862348606289805445) (lf 8523833459) (lf 1044928582776586282) (lf 7231862348606289805445)) (node (lf 1400995) (lf 10940039198) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 774706005379743774) (lf 1597507) (lf 1597507)) (node (lf 1728667) (lf 116008409235476) (lf 1728667) (lf 1728667))) (node (node (lf 81000834017446539126980612) (lf 3375389) (lf 6789203553321033809962) (lf 81000834017446539126980612)) (node (lf 7315267629) (lf 15033172003) (lf 7315267629) (lf 7315267629)) (node (lf 5302231115) (lf 123156845821996) (lf 5302231115) (lf 5302231115)) (node (lf 1597603) (lf 1071979318270083114) (lf 1597603) (lf 1597603))) (node (node (lf 936828446616682632) (lf 3391821) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7852171315) (lf 819738698689249304) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412305) (lf 105565599039546) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960235) (lf 936823494652854280) (lf 16040960235) (lf 16040960235))) (node (node (lf 84628054252196339615170568) (lf 3342709) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107974297) (lf 819749693805658140) (lf 101717107974297) (lf 101717107974297)) (node (lf 974937) (lf 123159530176596) (lf 974937) (lf 974937)) (node (lf 62129454063665) (lf 1153029266142167052) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 7305658333200028598407) (lf 17114816759) (lf 1044936279357980728) (lf 7305658333200028598407)) (node (lf 1368103) (lf 98966986227764) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 100066161770526) (lf 117111747322053) (lf 117111747322053)) (node (lf 794719) (lf 122607895838776) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 3162407) (lf 1099008059235991600) (lf 1171471)) (node (lf 1400999) (lf 864770297587531792) (lf 1400999) (lf 1400999)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241445) (lf 1004410480989077554) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190509587) (lf 3539285) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 7600833261072361553944) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178595533) (lf 7822320312737077985344) (lf 132505178595533) (lf 132505178595533)) (node (lf 13429720636300764741676) (lf 1152999579327774732) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7969822190145161560200) (lf 3473791) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550758555) (lf 918834384642424860) (lf 12550758555) (lf 12550758555)) (node (lf 2023635) (lf 1004384089891045384) (lf 2023635) (lf 2023635)) (node (lf 1153054011731837136) (lf 9002776797980024717326) (lf 1153054011731837136) (lf 1153054011731837136))))) (node (node (node (node (lf 1597575) (lf 134706483601589) (lf 6789167512429386874900) (lf 1597575)) (node (lf 1288081172555022350) (lf 878301993096364056) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581243) (lf 109959216431132) (lf 1581243) (lf 1581243)) (node (lf 15101272277) (lf 1004393985764278284) (lf 15101272277) (lf 15101272277))) (node (node (lf 10268844169) (lf 3350935) (lf 6789167521225479897124) (lf 10268844169)) (node (lf 127555698213028) (lf 102265521111098) (lf 127555698213028) (lf 127555698213028)) (node (lf 8486430125394151096454) (lf 10604183582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345375905) (lf 1044957720103157796) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7600770206283894702214) (lf 3522871) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 32439284441139) (lf 6715425569931664982032) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132620) (lf 12080578612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257831) (lf 140753462091886) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230218758660702340) (lf 3228003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 7822284261949826400280) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8855378520966094717072) (lf 9372026958916594040896) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13503584177088541573222) (lf 738667307924226060) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 4630683653) (lf 16577781943) (lf 828752502127525924) (lf 4630683653)) (node (lf 864779649745617040) (lf 116559171977244) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 2089143) (lf 131949449314332) (lf 2089143) (lf 2089143)) (node (lf 1007643) (lf 1004403881503293454) (lf 1007643) (lf 1007643))) (node (node (lf 11476787339) (lf 3457297) (lf 1153022670682914852) (lf 11476787339)) (node (lf 1417261) (lf 13087801408) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9371810775139363586092) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990885) (lf 122606955397162) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3195205) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 109960827043856) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125297806) (lf 109963377180726) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175145191) (lf 1098966279136378888) (lf 16175145191) (lf 16175145191))) (node (node (lf 12282159251) (lf 3244399) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 10201530392) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 123158993305676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718415) (lf 882782497342357516) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 4764803079) (lf 17114816747) (lf 97867272699952) (lf 4764803079)) (node (lf 10773348927599370608674) (lf 810742501865848876) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630403) (lf 7084360459103108497438) (lf 1630403) (lf 1630403)) (node (lf 9224371956932425629850) (lf 1062972117538930708) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112709673787531) (lf 3359007) (lf 1153022671085568042) (lf 112709673787531)) (node (lf 59926403915789) (lf 983075) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 11543707692) (lf 15772262603) (lf 15772262603)) (node (lf 7852597349) (lf 140752455024682) (lf 7852597349) (lf 7852597349))) (node (node (lf 1204243) (lf 3539277) (lf 1204243) (lf 1204243)) (node (lf 7852204085) (lf 918817891967795224) (lf 7852204085) (lf 7852204085)) (node (lf 44535388905489) (lf 9371846811632964010042) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846282987) (lf 1153022668803866632) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 94566053412892) (lf 12953526453) (lf 12953526453)) (node (lf 679959) (lf 14228062292) (lf 679959) (lf 679959)) (node (lf 132507192107241) (lf 1153035863212032012) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 40133852274697) (lf 141304358772929) (lf 140749837697080) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 13087703092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 9371783745845017919518) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 122609506451536) (lf 1843423) (lf 1843423))) (node (node (lf 43432789794823) (lf 3309863) (lf 8707691962986127622194) (lf 43432789794823)) (node (lf 16040419471) (lf 9663905808) (lf 16040419471) (lf 16040419471)) (node (lf 114912724082829) (lf 105565196386356) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547845) (lf 140752455139384) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3473751) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 9371720692151699734552) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912858284177) (lf 9371846814931498893376) (lf 114912858284177) (lf 114912858284177)) (node (lf 130307900154029) (lf 6567707499954620760076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3959660571) (lf 878285499884830736) (lf 3959660571) (lf 3959660571)) (node (lf 1126002723126591642) (lf 1144014369366392860) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826967) (lf 1004396184519131144) (lf 1826967) (lf 1826967)) (node (lf 8255348851) (lf 1098956382188994574) (lf 8255348851) (lf 8255348851)))))))
set_option maxRecDepth 524288 in
private def p36572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeae38787d322ea0c52196c9e911ed0c861a58253049a093c1288f4d1ea23d641448f5b065a0d741af8f331ed605a4190432d849a3d341448f5b04a23d641278f510696094c8c18f3300a209d43808cc686430ac48c54073a2fa3d64039834d1eb501ce8be8f5906963d5c14482971e9a3d943879181235e09a423a82e505c63d9c1aa83570dba1f4c7998f6b064201cc00584590d6e09f47b088f70ec2223c27489b10ee90c8635a832104f623dc44789b10ee501ce7ab82971eca3d9c3e986dd1e560a247a6870f1c06381c8d1827b11ee23e4447889312162424489899d062e0f7419686b9024a057c3a78f31033e3da41d583ad00e5468e7ab82971eca3d9c3e982891e9a1c3c1c68909111e23dc49ec2fb04fa01847984909921646d223ad1af23020a5c7b282891e9a1c3c8be8f591ea2468c8d08321120a224c47c827d001611d47b386dd121111d61448f4d052e3d9438791af1ea24684482889311f209f40058001120e22544cf8903111e45f47ac91a3064209a4135834b06aa0d5c7998f6b08ea3d842e4882a88eb24f41a586e10d721d343aa8f69237246ec23a85b71e7a079c0d151bb89d21e228dcc7e11ed946be8be8f59235e01441aa8f32a35f45f47ac834b04a609d438083571ed545d6487827b11f7225447d4a6184a609d43818f610dfa3d9c7ab8f2b0a3a13bc5309174921346bc3a88909134b1ae444f89a4a3030afc1a58f5704a6460413a91ad8dfa0b5c7b351ab857e3d5c1298013017209d479586fd05b23d9a29cc34b04a60d3c1a88f330a723daa391c7750b8b13a427787611ec114e6028870104e901ce2e285c90c0e133422f80730a721c8c24f517d8696094c8be8f3300a246b413a86bf0e0244847b58169069646aa8d7c751055946b68be8f330696094c8d68f51235e3d6c144829723463d347b2838d23421c3c8908905120e1ff44038893112a3dac47c899f0dbe09f48b9800b1e621ae48dbc755060e3da28dac315088e3cf40f383e6a35f45f4799834b04a646bc8908807198d46be8d7826b06960cec1af88251ed546ce3c491b18eb21d6c32f51a1857e46847ab51afa35a45f479981690696094c8c583411ed60e348d1835f1eb5468e7a882bf23463d5a8d6d17d1e6605a4028834b04a60ac48c583411ed646ae1af8f5b07ba06628d4c315234f23dc4f4890aa2fb0d2c8be8f51230609ac8d35183a3060d2c1298275002600541f883470d9a0af28c0c04d1e560b547ab517da2fa0e348d4834b2302094c380880704ea00541a251a984d60d2c8d3c36b1ed646964038824a2fb3d5c8be82bf06ba3d6c8d1c289052e3d347b2870f04f623e44498905234346841568f2b0ea20ba47b3517d8696468c7ad836522fa3daa8d1cf5704a60a2414b8f4d1eca1c3c13d88f9112624148d08f2b009a09d437e8f670ea20b1c15651a1815a0b14155517d86963d5c1298701100e09d400a8019005a013402a83451e563d8405682c50556240c482888f112623e48be82811e9945f622c827b0d561c1c389917d0db23da427787571ecd467e4f58904922f05841924897912e245a8cec213015a0b2c20a82ab232224aa8cdc905112623e48b9519988ba01543818486a32f1b343c551958b6e16ec7b0919388ba015438184889193093413d489b913623228c8c9e912051e363ae878ca31f23e48c6c9eb1225148e00483288a3b148c323851c9173263445c518b900e0d1a8c4c21301b1461e4ec88eea30b1d9c06182bca3071c048c0c36b1ed545fe3808807068e005413a4cc786be3daa530c72d14c209d437e8f6705fe1f4c3fa8cc6a2fb22c449e80d9030611d28bdc895133e1ae28bcc3410686005435f8274a2ef1c2439a51759e563cc40ab812516211e4e337861f0d451e3e3c786bd0f2545ce127806104f945c645d916f93e2237a8b6c6f50e9544662f488e313c225f2887cf4906ce3cca7afcf5f0962443a88ad1192229446e02e870f04f9446688c87c5223545ae152829d0dee1d2a8b4c8070de6208a7afcf5f108e3dba8b3c82d10a24596225916393be278449b51618cfe1a7434d88790cb214ea8afc9e322bb27244a9515b8cfe18942ca86a298d33184635873318d1130e3409142897b130c25e86069dc73b8c77086068ebf1d7c3e048098c0e197c40486d910be21028acc3ff10cb219443186d889a7082401544cd89a617bc266476188ba172437f848a8ebf1d843af865ea2af18a40f951558c5207d28a9c9910e7b27b44b8473b8e7a1aac39d51518cd616fc10a914f92e6278446d514d8cce0854345914b91b227b44c8496989ae13ca151c25304aa0a8a43bc6830c0e21dc32f48a3914625a28a4c3e3032a07ca2f0c5e70bc221aa8a3c681092e13742b9853ca28b19fc2bd9143892e15028a0c4970cfe15ec29e513f8cfe161c33886a0a27b137428c513b91be27c446551398cfa081442d821d226f21ac0fbc8e7132e27e20f6c1f70be607b289ac6f30e9544ce33e81fb225d44c618f839899fb18741e1884c99d70f8c0f943c58cee182c331868c87730ee41e28d39077633f21dccba117260ee45c543c5878a0efc675512f8362086a896cf691ece1f247ab512b8cee15b430b8690a253199433b8563224f185c3445125816e02ec32f51238da21af40288274a24305a41a2511f8496098288ec04b01d9) (ReplayFast.packedGroup 6 0x3d44127891100e63d5c7028e0104f609f48b9838d071e0e5c1ca800900ce3cc47ad8113052e0c1c7b28f690f9a1d543cf831510d2111c22283e906561abc40087370e6a18642f4884d12f2466e4f889da933f0c947a8824f07d64682005c0a9064a3d347a8824f122246ac0058f6705e21d4405a82af23363cc2005d1ab04ce09ac0548021064a3d347a8824f1222094c7018e0705d23cac8dd827b04fa45cc1c6800b1e620d041a280bd07d2218c36687fd100e0aac1838f6b120e3da444a8755133e1ae436f86eb1eca3d848bc91990e921e228ddc267064a3d4412789111eae094c47b88f9111e224c485890523420abc1f4875506823da41d083071eb63cc42248a08a35702a41928f4d1ea2093c4888f570d621c4c38782af1ed23d944818297111e3d6c4858449062646ac7b382e91e5646be0928474a3570c947a8824f122202a435882af1206223c7ab8f4d0e1e3d9414b8f5b0892241444988f91256099c010807304a61da417880b51e62018413c838d19df0d041f48416964b1d547b44a0786ea0dec7ac838f1eb527565038f3c911b223400743259eae0c947ad8449235609344888f5705fa0bec798872311ee223c48583150f8627548964b0d8f860c52504c12506252756504826f13aa2c32504c9d504a6282437b8275009a0bec5314b0d8eba1e2a531cf2b122201cc7ab8f3102ae04945864a09864a0bdc1524a0788a23db2193c24d071e0c9a4eac2fb1eae0c947ad844905c63cac13382e5122201cc7988157024a2824189890b111e23dc3918f4d051a0be489687f516491c8e03089d504f90c9617e82891e9a093414b8f6512223d5c7b487cd0e46099c1be836f1ed63d6436f8801064a1d747b387f514c60622192c32506de3d641bd8f3302c2099c1f482971eca0a247a6870f049a24447ab8253057a24f417d80a9017223e479881571e56224c0308125140e00dc655c891001d1c8e14b8f651eae3da43e6832507d2244403982530e4632ac3fa86fd0eba09d400982bc8e470a5c7b28f571ed21f3403982e505c61fd479582fb1e62055c0928b24864b0c947ac836f05fa0a5c7b28f571ed21f34039872305ca0ac43fa8cee8e470a5c7b28f5705fa3da43e683251eb20dbc488807304a632ac3fa86fd04ea013402887231e5546b637e878a864b0a247a682971eca1c3c192888f11ee24f2484c2251e790c968d78a61052e3d9448880731eae094c1928909009a09d437e8f6705fa1f4c3fa8caa94c30a247a6824d00e60df41bd8f6b1e6620040b0832a92133cac7b2891100e6298402887239e66084c5ea4325864a0e3414b8f65122201cc7ab82e505c6099c7b38f2b0fa646b44848f32864b46bc14b8f6505123d34387824d122201cc7ab8253064e245c19286af0d6a200479980091ed601441c0827f0e0209d447b82e505c6223c7b38f2b13621f4c39151af85123d3414b8f650e1e244c44988f9127946b649588c302c2084c01b8185082a072422383e6927b093449e519585f63cc2488cf57235a0afc7ab825305aa0b0c16b8f2b1ea23d9c02680b90eba09d415e83e912223dac1c0837d06ee3ccc7ad8f5902c246ac1288073071e0c94489889311f209ec4eac71313a9244615f8f5705ae3d9c1618f510eba094c16a8f2b009a09d405c82bd07d246d47b080730dd646bc7ad8289052e0dbc1bd8f4d099a3d64799824d232a20040b0832b1222223c4e6881aa35f02e43ae8253057a0fa403991bb111e24448d783f11eb146be1288801235e0c9a8ddcf57089202e43ae804d121603ac09083190f861e2a8bbc78b1eda1f0c3f087eb1ed23d944239176a36b013428a80f2a35f0e3c8d5c2f71e99468e4e789eb1351460e8d38318a30311748bfc515091545e628885010cbd23564f48910914b229446a49d585fa3da244dc81b030e226c4ea5175903613a48ba41898e9e1c243b986b9136227a44cd40d99e5602b437e8f6b1eae05c4109803701aa0364090812509d23db479e8f3103121fac3c441899e563ccc01b821300e61b3c0c491758b6e16ec2458f60831308942288189039208fa663c45d091501d603a86069167250429cc9c113a50eae3b98315064226ca191c8b3064327ac4864073864201cc1f4834b04a60eac1918f5b0a723d646638f6b06ca45d2663c25322fd0c8e1d5832100e60fa41a5825306461c0413a801500a2462c79983551eb10c8e190807304a63dac1918cc71eb10c8e14b8f650dbe0a247a6870f07560c84039834b04a60c8c18f83591e66014413a86fd0e063d9c7b0845922f23d443a8827b22fb1ae447c89eb133945e61a5912300a20c8403983e904a60af405c91ab14c145d6799805102d209d435f83469373094c8bc43ab864201cc12983ab1eb226e47ad8cc787d20d2c1d083430682201c0b48f6b06d63cca4dcc3ab1eb20c8403983e90696094c1ae835f1e663dac0b4918a87570eac7a8832107d601ca2e2cf6908eb0c1c79843ab84d20afc19080731eae0b941718f671e560eac7ac8355069a0d5c18f8f331eb63dac14482970b8a3d347b2870f04f61b743e989010ef20eb644f89b887570c84039840107d20d2c7ab8253075a05a4799836b06ba3dac7ad880705120a5c1a18f4d1eca0e341d543ad864201cc20083e906963d5c129918b06823dac1c6835f1eb60a2414b8f4d1eca)) (q (ReplayFast.packedGroup 6 0x3d9c3ab878a80cb083c106802a80173d5c00482891eb611241928f51122201cc654800b1eb20fac20f8ca680173d5c00482891eb611244888073055100261928f51049e24440398e051e9a002c1db82971eca1c3c032831d06de03641d08009194a26e41f4843708720ab46248caf120a06c441a8893073223e448d91731142238c10f400992220c947a88f4d00160a5c7b2870f01b20e4c44789b11eae00241748f670fa61b743b940099eae3cf448883251ea23d3400582971eca1c3c06c8393111e242c004824f1e5602b41578905112623e44de827d22e601647988225039e3da43e683170f420484292811e839f3d3400582971eca1c3c1928f51049e244406c8f2b015a0e4415740d9801601941b780d9064a3d443aa8f690ea23d9c35b80651e9a002c14b8f650e1e093c1748f2b015a0c1c798806122e623e48dd889302be05a444881ce80cb3d3400582971eca1c3c1928f511eb20194482889311f245cc79891b71eb23d341928f51049e002c14b8f650e1e0194482889311f245cc798827d00b226f4481888f121600244888f57060e3da43e683170f4204842928909023d01967a6800b052e3d9438783251ea2244403983eb00c903661928f5104a61d443aa8f671ed21bf406c4065849e0ab415586b5000e003413e918f0655002e1928f4d1ea2093c48880731eb6002c0328f59071e09ec47c8893120a244c1f583270d6a0ab2032cf5b1eae112403240d984ea0c1c0268a6280cb01940058009064a3d347a8891100e63d5c154826d06ea3ccc06c8f670ea20e4c447890b12560c4c1ca841a85530c8c65440d9854a1bdc06c87570fbe01943c540d980ca002c1528f5b00120c947a68f51122201cc7ab8f690eaa0aa41c9888f1162230c4858315062604844ea912d195209b41ba83771e6603ac06c4393849e23dc481827d000e0aba191c425083e26e2154c4491ead01960058f5b064a3d347a8824f12223d5c0328f690eaa0aa413d827d22e60e4c0038059055e240c482888f1126242c4de84491e620c947a88f690eaa099c1348009049e24440398f5704a60c54189912d02420ba47b68f2b1e7a0894228811f18be29c4292802b0f4a05a489c919d1e650aa61928f511ed21d5412789111eae23dc47c888f1126242c48282af015a3cac174912d08920c52032c26700163d6c1928f4d1ea2093c48880731eae01941c6827b11f2224c48283071e6202bc15787511ece0ba47958157089204942128b2280cb0c947a8824f072e468419182a900c90c8e1298267064a3d44127839723420fa41a081691e663d6c4888f57055e1d447b382e91e5600dc224821308ea0c4c19180d488eb46bc7ab439780160c947a68f510723241444988f922e611d2005cf5b1eae112400541cf801e00dc7994065864a3d4412789110d65002e7ad8f4d00ca0e3c7ac8391071a002c13387131ed21c5438b86b1064a3d44127891100e6094c7028e01060e3cc405782af1e7a240c447892b1eda21d42288d0110de27d4450897d0bd233bc3048f5b02d205ac79981f3039e2e12032cf4d0e263da41928f510a463d343898f690d620c947a8824f12220abc482889311f209e4030847480173d343898f6900160134136830714c5002e7a687131ed21ac41928f51049e24443598f571eb611241cb8f4d0e263da438a87170d620c947a8824f122201cc7028e01120624144478893124223e41e783cd04f2187403285e912fa22844fa8f3d00160fbc7b6886d10ea114465f4397864a1ac47a687131ed23d441278911072e223c48186b3855e148e0578474872f3d5c7ad8253054a1bdc13a8f4d0892281c79980091222242c4958313112a0e56090821301d63caa005cf5708920c947a8824f122201cc1568903111e24ac20b4009872e0e540048f590016008400983251e9a3d441278253052e0dbc7b282750e1e1afc13d838d06890e5e0048f590016004c7a689111eae094c7ad82a50dee09d41bb8f6b08920e5c481888f1216269c4d883130242148c35986ab0e263da41838f31024a3cac07a84e9133e1ddc7b3499f8eae45da44acf5708922444039841a8d673d5c7ad80091eb2004c129800b054a1bdc13a8449064a24441cb8903111e242c18a88c311620dd47998377072a3d347a891731e6202d418380d92259148e009825300160a9437b8275072e240c44788c3116200247ac83751e660ddc1ca83251e9a3d4448886b10ea245cc7b38f31016a03621cbc39501520c947a68f51049e244415786b10eaa45cc2e2439580123d6400580a900260c947a8824f1222094c47b88f9111e224c4d38905055e1ab43a687511ece1bf413a836f06ee3d6c8bb8f6a801302a41928f51049e244400488f9112624141f582aa801302a41ca800b00260c947a68f51049e24440398f5704a609ec13e9173071a0e3c0048f311eb6044c14b83071eca3da43e68755055e240c4828907111e224c44a890b137a245418a879f088e21a422283e90656298440082750e023daa1cac3251e9a3d44127891100e61ac4359870f055e3d944828907052e224c44a8f5b11f224541cb400b864a3d347a8824f00e6002c7ac899f120a241c449889511f224541ca86b30e1e3d9414b8f5b072f0e3c2918278872b0c940058f59133e241c44a8915120a224c4de88f91206223c4d3890b1e9a) (q (ReplayFast.packedGroup 6 0x14f2592c5af0ce6173a538c5af0b9d172e23b85ca94c706c44894a618de21e2a503c5af0b95275e4cb899493ab225446649d3a27607524dec1a712251eee2ec868c8f731ee43dd86d893731ed443c49118cc616a40d386170cfa24424d5c3bb0731230e33d88c2933f27c44c748c38d1a263c4f888df13de230a080c209020208a2473c6110b52239a48fc93b123d25ce4ca8997127125c64c7894f93e227ba4a1c123042924f60ec835d03a524be33d883510d524ae30b868c9243125c26849138cfa081410d49118b8225c44f688e1119a264410c81d302561a2a484c0cf00fe3c92482c971120727b44a748f793c225ca477c5a90c1617048a983c491cf17040ea88d392e227b446648c38436179c43548b592e227b447048a1837607c244fc99711cd22564f688d891272134448c995132e2792447c8df0ffb27c449947938cfe1e4a130c04104c11d8633984770b991ca61e5861d03b11c9e27291408e471ca439386068b8b012c079448b8dd21dd21c9c9e506c7265c46942ab817203aa12ec90d0625073e0e78f5900123d24125825d1e9a0bdc18183011eae3d447b48f3105821d4448389d911de0aaa12ec3631ea2073c7ac80091e920d4c16483631ea200247a4825d072e23ac79889e9060e122a1b1c0091e920bf47ab8f690e2624f447b89e911d60b3c0e78f5900123d24155c35304b9073e0048f4904961d840e788eb13d223dc3fe8f4d05563d4417d87231e610aae3fe8f4d05560d8c3b081cf11d627a40048f4907260e5c2e247fd8ec2073c47589e9120600247a4824b05ee0c0c18087fd1ea11d867ab8009059e3d2225ec75d01720b9c15e432186260c8447641cf839e3d6c0048f4906b60972155c3e9039e3d6c0048f491eae092c1f88f5105820d6c12e88eb13d2240c25e81cf1eb600247a48f5706b63d44160825d11d627a4125830305563d3207ac0c10cbd03c6078801301e90f460cd81c907a10d8e0e78f5b00123d241b083631e663dac12c87608ffb3da479887518eaa1d4212ec0091e92092c12e439780c2092c1cb827d0d561ac412f86b30ea10e5e12588f711f227a44f588eb120a097c356875084bb097c1c8825d0dd23dac1cb8f668f4b17bc2f891608eef2704497476182d20de48c54751815e0aba35bc66f0b9d1ad632f91250a0603ca359d19111d514964c689428a470cb447544bd964a0ab224cc0f308eb141428b865e88371be441243ab82d20e9e0258198874b1c6c36c43958f8a0eaa0c4c7c503110c9624c802a84f711642dd8472839f3d5c13d81cf05ee09ea191c0af0729073e7a8832311d627a448181cf015e0c0479841cf80123d24167824b039d09ee7ab827b13d223ac191c0091e92092c16783911ed60dcc1928f670dd2097c130910f005a01040b483231ec10c9612c8807064a0dcc0048f490496380c70386f9072e0974130910f0dde1b8c8908f611eca0e9c22e80530b9212f424443978df200247a4802d008200f401c8f611e663cac22e85c922fd0e4612586ed06d2097a13dcf4d1eae09640048f490496240c13d839106960dc41b98f331ed600f4167825d11de27644da8397074a3d4420d8f6d08ea122e7b483938e261d541c94475889e46e443a8884883700247a486ed1eae0b3c1258f670ea21acc20d43a580123d241258f57059e00f412e88ef13b226d437683a50ec61d7420d43a580123d241258f57059e00f412e88ef13b222d423a83a51e5511d60048f4904963d5c167803d04ba23bc4ec89b50dda02e415e82e705fa106e7b38f69225a0eae3a78772874b00247a48f57059e00f410991950156049406a439780123d241258f57059e3d341f4839687471bc4150427b920623dc0048f4904960e3413d82790d621c4c00380611ed23cc41d282af07450e960048f4905820e8e17f8f5087233d347ab825900123d241c88341059e00247a483e904960e5e1cb82ab920623dc15682ab0d62001c13e439192063d347ab825900123d241258021002a00a40af816d02d23ccc01e839107460d0c35f86cd0ffa20344038f6b0dda0db413188ef11e227644e089b5118e274c1d283ab057a00247a4836d0dda106c7b391750eed106e0048f4906da00f47018e0705ce3cac10981870b6e16ec7b0917909150eae0048f490496240c7a88393055e1c4c05785c4874b00247a482bf05820af47a843a380123d2416783e900123d2412582ad072d0e460048f4911ee3d3412586b104fa01841c88f30872f0fc47a8439584960b04155439185f646dc7a8427b80123d24125838d074609ec7a6432586e60e940b58344864717240d040d984960972005c0530ec100267ab800905123d6c224800b051a3d941928f511222036479582e91ece1d443e986dd075503667ab800905123d6c224828d1eca0c947a88911015a0c8c481888f12160c543e680d8864700241928f51049e24440e7c1cf055d002e1928f5100161d447b386fd0eaa3da43a691b90f150aa644f89d6839f1d5406cc3031ed1002e004828d1eca002c38480d91ed101ce3e98314801700241468f6505123d6c4888f570892002c03983771ed61b7c42380d91ed21f3418a8735121e27644d540d986060022039c3251ea23d641f5800b04de3d5c00482891eb611241468f65064a3d441278911055a240c447890b062a1f0c3e687d31ed2) (ReplayFast.packedGroup 6 0x19dc3dd49cf85d246d24e4c5a922a1270e33b914c9383081490048ef8cc623ba4ddc6151ec926ce2be8ca8935f1a047ab49958cee2652130c6ef04c1265e33b8f66872b1b741ca491784a2245a348c6232291087633e821c84f3093413c432b8cee1a42194c25106510abe128832a84fb093413e424f849e0aba156c24f055911c622c847088e71164239446f88b211ba12fc24b04bd099612582648a5f19e429745c18b5217022dec5a90b791a3e33b868e90d719ec43542198cfa086210fc67d043d21b633d886c90e319ec43845358cf214d2299c6790a6514b633c852c8a6319e429842638496098a4c1c9971305252e4cb894a924b2764492498593d626124d1c9eb195526864f589ce927f27ac49f48c593d62312476c9eb11d926764f589b292b727244ad48bf939222fa4bdc9e112f526064f089de92ff27b44bf495793da255a498c9f113012276498889c933724c44e1498d926226ba4a2c931128925b64c6896c915b263445649279382249a463c9c1118d26264f48988892b27a424a488d93d222324c5c9e913751ae64d086b89313266c35c498793461ae24c2c99d0d7119064c486409307262c3204981930a19024bfc9870c8117a64bf85e892fb260c2f4497b92fa17a24a5c9810bd1251e4bd85e8892b251c24a49499292125244ec94b0929003e44e800ea47720b491cc85b040a44da91bc70f04ff093413f46898cee1a2210dc67d04351a2e33b868aa46b00841a345cb8c4219cc2e5486f8cf621ba67ec82f19f93c9633f8f24a41f18a490751438afa450a8dbc23d236d1d46127875084eb094c13a448388ba120a244c45d0911203e2d9880e82df16d40b746a78cfe1a9a352c67f0d491a8e33f86a28d4319fc35045d38b5e174a2e6c5af0b9917462d785d089cf1184273448588ba1212919c0b72239121e22e84868a7b1a0429e46a98cfe1aa224fc45f093d0af612b82bc8a7f1a0429f453b8d0214ea2a0c6810a81150e340854290f31a0c43c434784b20d1a1a4c25906910d1612c8344868309641a0434384b20d0a114c6850451487e312921e897b095c25e518584ae461289fc625227d48c60da81eea45f086431e852ea45b125c2bf84d0a45700740cf51278c2e19dc0ec8cef224d48a626e851ea44f06ac1ce51f982fe47e2912c681092e181a911c1f103ea06348d541018d0a0402910c46309953bb62dd8eeca43f19fc33885870d4525764cb895c9e9b19fc7a64903891e25a425b890312ad48763ca87d8920b241425a492b8cee24aa4a9c9c90bc6254c25c468d8cee1a3290dc1d90726214290cc22f03e1485e26e92158ce215d428c521387ae06548de52118cfa069c10d519b919e07623fec7fd089525860b88a7092a3466c4b0493b93c2254246ec93b11b9483e0db822b014207ba8a1c7b72285483642889db13df27c433d89ef10d526e634189b8922b276448a520b90b624ba904c66710b607fc461c8c30bb2175c89b44d3819e3e4a045c22b036e1a14086815b0452022c04b820709a5481e11581b70d0a043c2c282290cb61edc29f52058456480e0db86850c9604341144f618cfe08cc7b052018c2a216c4614c498d0a125c2bf8c48a3ff20bc42851fda3b625328a1c685228547ee072802aa28704748a145bf8b5216fa8fcc81711cd47de33f86a50d4247d62cc823ea3e705f4473488f8cfa223a8f8c48f097147be8ed88baa38b19b48e248df91be27c44ed8850a3db094c1c24899801e263444c51eb8cce07ec798c67d1e6147a60d381d4a3cb19f48f251e78142165c0ad51e58bce086a897c67d225d478e2d481710b8147860b880c7042932a624b8ca8a3bf18a4050815d02b602d4079804f0096132c30181eea3bb40ac0f390ea918324ec46051db93e225828ecc04301d5076e45e813a83a3076c2ec81d0a3af16a43078183102e19ac2e045cb8b5e172a8eac0cf0a9a04e23b0c5af0ec1271e4e489c6a3a724cc225512d8c2244b28e8c0470715473e2be84c28b9f16bc2e751cd8f7e45128e5c85b226f19ec89b51bf8c3a46fa8e4d1af1099471e0cb818f005547160678214a387137432f51c1909a0dac0ea48938c2a0f1440b8892a37f07541c9884c91b323644f689dc9ea33d444245137a26e086a8dec1bb2377188c0f8488f8436223c22551b9814245528dbc67f11023d828d7c73d13b946ae04b808b0055468640b884c923327c448c519d929e276a4bcc9f112f217a28cac83710761b628c5c31d073145fe31f892ea2ef204442651758cfe164c31286a0a2c327dc4b3c9c912cd44c603f81d8a25b05f40ea512181e2443e0678f9a9ed720bc1de91309ed30f8422a4f678c2a199c3464f658cee20bc42d886b12e21a327b0c5990d4d173e0ca85ce9eb7186439988508d13184c2b386889eb316cc32f4f578b0a15027a8c5e309713d36338858d0d413d2603f81d2932b184c2b4868a9257199c49547bb926624e44f8899711be26543dd821a9e67062c01546b78b5e1ada798c92b034e266410d88e9927623a2792c6710b1e1a8a702c8e30732246e4f0891a9c07199c30b892b1c030754677c993119f27844674cbf8bd2232c4f88978995f24cc49c89f1132e237c4ca821b0c621a323fec7fd13dd27464ec89d099531ecc29d499f933e237a42fc85f10ba1b6262fc04b033200840794c49821e)))) (q (q (ReplayFast.packedGroup 6 0xbaa9cbc2b107fd247e48f89faa72b06ac8df53938b1a1a9a9c8c9a511e94e3e40b8bb4a71b33f49c5d19d2415467e8cf890ca713125c2be84d0938718544e15387814a0f740dd9154a6af4d5c264538582f6277a9c1c99313020f0c8ff8cfd26771cb4408933aa6bf05ec9af53818c4a164c3a484c8a39720b40d381fb2395068e4f7898e833b068c00a819ca6ff158c06789c2a6f305f44ef5241a482334a9b4c013014d49065be8cbd17c24da49bc823526fe31649bc81fb034e337c41691cb083a32ea4a1c1a703f618440be866b248217044b7897722de23744a18218a6ff32f49bec42919c54dee3069260a6f32df411a8cdf18b232dc9bbd2d126eb44ec899537382f60f244ef5371809a03aa9b4cbe126d64da4669536f823a150a9b4d369197a4db62138c58a6d3335c1e28993119e4da45be536b97c22df48f58cd6a35b1d748d65369996e4b4466f5367881232ea9b2c5810f6e1fe29b1c6470d414d862bb87f6a6bf0eec0ea535d878a4d6e94c898ea6b315dc29f53578092331a9aac70110454d4e4cf83c4a6a307dc437534f80fe1ccc1c9534d840a4d344c7528f99fa4a3c4ed863f269b45bc897534b923a246c44f917f93ea45fa461c20510b6230a9a4c04d04e92276416884c8e8f0a0414f47418e821d1c36c400f913a003a9a3c28305394d1637c93438eae1b629a0c89119f94cfe07d8136a67b03ec10c533b9326233c4c78919035607540ec817100f20e1c152831d04ee0e6a99cc94511e940ae87885bb20554cde43c8795264e14ca08ac02b04120454114530b8e661864416867b09ae123c3cd852d12ca259c98589f70c6e21c299ac619091e19e40fd80fb0a6625944b5930b11d2177c10c533383f6086a998c49f0c0d4cbe0d89238a547132c95184d0a65b03ec93a525f8b7a497c27d532b8b7a46be8d78848a65324c44aa530b930224ec4bd8851097206941db930aa64f25ac474821c9297252c4f25325906a25ec4fa5323a2de476c96dd2db04314c868ea87c909ed4c7e3799135263b1b1c412531b814a164c3a486272632133400592e6a6331d242c984d09fcb033c7f2531791d2279a8a5d14b0d194c564f289d70d194c4e4028824a62302d4075530f877a2132986c98110994c2e03c81f4a61306ec0fa5307892e14ea982c091037207ba981c9811276488a980c4d712614bfe0278484a5fb1bfc24452fb891e453292dc6630c16156c232925aa5f3042c015411989121bec28f41138226046401552f78aee1374933513d8aee44f297ac7b7135d4bce1418076a5e3267c34552ef813e07b2976c09f03e94bae29981290fb54ba619d880ea5cf17bc30181f2a5cb0f8c7c752e38e92165c26682a700a64b863818cc6a5bf0e0c8b4838aa5bb06dc0fa52db8bca14ba96cc79b0a6614c42f2863d04314b5e036829ea5ab118c4088a06a5a7225410a52d183560f0c89652cf88c613ca966c96713ee21ba965c0fb22714b268e485c0a58f013c24352c58cf606ac41a9254a5871edc29d52c18a5a4afe8b08870a57b32a415352bb919e27a295cc48f01f64ae44f45241a482170295cc93b09714ade0b885cca507186c40885d308c612ec94184b6a56b01240535251a4a224a28bbd17714e14ace4b78977129e2374438863f04294ac603480a6a55320b495452af814e00740cc52ad92ce23928f1c81123c54aae1e481d50bce2132954c79b10e14a9e28c804f0911474602291d0a54b19b430e81ab078646fc0ea8811119a281c44a895708c6085431e84f2a5471d1c66352a1809603aa94fd1d7102e472294ec63b10e14a6e31f886aa53345bc4a7917fa2fe44ba94bc5e922ba12e294ac3c9102e05fc8df49ed8c3e27b2949c4e30f5214ea948c82d10e14a3e497919d19f94a362d484d1099a123423189470e7a16f21c9d277072647fa945c045014d4a260108198a50f1bcc89a92538d8e208a0dfc1bf24a527a6471896513d14a1693b839319f9488691085bca507179442381d8a503010c077927f8036029a93ec85b24f720b44354961902225828ffc3c323fd49e6270851aa4ef06ac1e181d8a4eb123c2975273930a26a2938c04909093d463998f50a4df1be43c549eb816a03ca0e2c1c513d549b63b487f4a4d7044429f52698222056a933c7b70a7d454e8a985bca4cb199c34681fb131e45bc10c526392e21a32930c4650b7e13c492fc95b12e9497613b82a0a4b716fc39e89910d1524163348465120a16fa451c98313f11f6629687d91146272a92cc1bd0055495e30b832a818b0314015525592f627d443844a792f6129c2df5253866205ba928c98d0e69493e37f8486a49b46bc2de482b89ba14ea413c82b0d7e209a925c63d0a5d49268b7815b01ee08627b2c1bd02dd261e336817d225a11947b248999132261a923c4ab12f1491637a8486a4871f14296524191a6074a91fc0b901e5488e9118848a47b0a041525201a4020762917c0550e0609d2900c8cf2401488e2f184b4a403264c19551b5a2de45464c7832aa29b135c296514986ea0a341da4f6780a6121a7b2c8d30b7d3d5e27e865e9c071e6c2964caf8dea120a4d1c26f04da331a0bac03102ea020c4d188a89957125c2644ca9808a01242e649f180de181a4f6c66f0d4127ae0df802a93d319e491749e18c46488a4efc6771c05276633b8cae8f77) (ReplayFast.packedGroup 6 0x2c9c1ef8d1f12a2509430b83b71256264c467942f0356076403f89df02e250ac80983df27fa20446368c6115021742630c951284a50bc1db81ab13be084c4a89425285e4ff44089013076e06ac4ef817118c217cc592844d0c2e24ac4c988cf03b200c42278c6298cb013c5424c639f36013c076906f016a04a47f94c61876e0f7c8098951284a1134a1786171256264c46781ab03b201fc4c091ff0e5a4ff4408882f13be05c40188a81164a29c43258229089e4fdc02a82131f362a1605a80ec9503188468244db817203b224ac6170ad201fc1958cef24ed0c66939873683fb095412982a0806350ac1ef8031046231b2018c3df07b200c42159258819301442e94031806250ac1ef83d9019210bc635882f18b903260188951284a185ca15867720260f7c1db80c903fa31ac5e2866727fa24ac4ef88111322264c0b889571302233c42892770e5a01e418c8621245a172c2e88c6527f2318c231821312d10c666308c69095621f4746897a83fb10bc018417980a201542e640c9806250ac1ef83d9085e3172018c3df07b233b4a158951284a0f7c0188c6b17da3484495898f129e482c2108cf080632544a1286172856404c1ef83b7019207f40189277119e264c495817883fb06aca1389df119e05e60bc8bc4806304842db803117dd05e64fa920b08422f9a018c031105e06ac30b8677076e199c9fe892b02e626ec4c78991132624644a78981285a214436f817912f6116c386805f0956020c45388a9092a22344d081fd09b625fc42b881a82f30edca1684470c6e16ac438831902f2243c48a88fb28190c6673684531de105e63e68318819320bc0d58951284a185ca15867720260f7c1db8c6f17e208c433393fd13be24ac0b9881102e205e44c8899312ae2604467885103b203244bd844f1d19032603c872d15022a14090848d00be12ac68380830c421d8491688a70ba213446858d0f111a118c2a280c912d14e6e0d8882f0c2a4e6c9add35b0d1950be1ec83df19d94e56879814f1f9525864c088cf12c11d8631085cb0ec220440b89394a85b0934128839aa8572544a1283e507be2e348f58bee92a311344a8542991ca259c471867d01f6123c4bd86350a5d4b4e47080cf0cda4b4aa13c61d03a925461ef895117dd4d3e30e934e92c318744b08cfca54b18ec296495187be0f6467690130c3e19bc352888110fe1e4c1ef83d9076e4a9468f93c71a463474593915b1e4a160c6828d091a1a380c4a88f5a92c325840ea52a587be347c809861f0cde1a9444087930a8a0f941ef882f171a347430e934f1a0a487c2bd8d091a1a033c33684d7254a05c42e68a7108c620442798cfd130225629cac82f2729508e30f866f140e508c538542587be346aa11c053033145de417861d14c6081447189d3130205c48bb542185620bb29a8d3512265507e142872aa33b21348ce8870a83b033c2af8136a837139401554198c421d82a0bc4a912f15056362874aa827012c02785cca823040c084802aa81f0264046802aa75701349d5540d855e446c1cd540b8c2e1a32a04c737131a23d2a03c1b126a707ec9a9821aa80b216c0d15403a0be0fac82654018be6180c26753ffa6a644ba9feccfd112224aa085c49d021614f29fdc0a309954fe6631854918c94fde0d588cf123607641ce807924b94fd637f84cea793028c9e4400f8e1a003a7b5d20b123e3daa9f9d20b1931470634689931302233c8e05339a67211c27b2c2071ec94fae0d39384a7bf0ac417853d98a6e16829e8c1ab13bd4f3602180eca797135c2985013889a404a8dfc811237d4a7e307929ea61b4c344715319a7a24f3453152618c4a4c6292cc1ab034e3172809c44f202507060e09258a0274f648098c429c07157426b848f1c05490e2ae84d724864982809c3df07ca4f2c9ec8bbf27be404c68953df87ca4f2c9ec93df177d4f6e33893daa7d305f430881fb13a54f669f483e527b22ed29f3c5830d4d4f669f593d903060f949f4938f27cd2e9e3078619174d4fae1f28b6527d34fac9f44bc78356069c5e353f1905e20b45ff53eb889e4faa4a5c94b10a14fbe0fd93bca7d74fac9ec53ed8c4a165426853eba796404e0bd9012a7d330dc9ec817f102e4f9e9e583df104e40429f2c94d096d4e4e3389392a7b34f6422793cb07ca0f7c5f793df17194f8e31285950d514a5e33c848f252d4f864a684b8a7bf05f480951f38cd606ac8f953dd83f6484290ec76924394f6e2c786a6a7b30f7c68a53d78c4a164c35453d588ca421a9e9c465239347242de53d183623daa9e7c4e70cbd4f3644f891ca4bf19a4232925ea7970f941ef819c93a706c44e9912ea7931d242cb84cca78f20bc4168d50a78b4f1416782c905b63eba9e2d3c51f3e0b2c84e53c585860b547ce53c382ca071a869cfc90596434a915c01124554f0602893bf8e0209d25d7c615175d4ef60d389d324214eee0298cc6a4ab123c92a53b993ea482a9dbc62f0d194ed60d881ab16dd2ebe307861d175d1c7633485c08e371c7438d8606a767198c2e04bb39766185c6ea53b18e0220a29d7c2c9059e43529d6c8350347068c34553ab8dfa0ba413a4e019c0244a29d4c1ab03a94e9e40b866925914e9623285bea747205c59353a1909a4e7e448868a972f20b44178b96a73b1604353539b8c6218bc89b53998562)) (q (ReplayFast.packedGroup 6 0x22b4001800b0dde010400680b308e612bc127850f07dd093e76687550ea2093c72280071d220c0475944738d021a1423884e907de11cc0908129026a391405a811f00b201c47488eb288e70c5c04187cf000e3b343aa824e87df1a0433f859b08e6061e3e18121062d02ce03c86810bf619fc2f684a10996133c28787ed0b4204840a781430106016c71b400d857e002c02086ef0ed2395405984a10db60032059c2bf030e11c426287cf0166143c07383ee898b0afc0c386810cfe0c5c090847307de154c2b48dcb0f0a36e2239c6810cfe143c2ce43ef8d021a141f741878d0219fc34284e901660c5c090859d030e0fbe7668e070eaa1d441278e45015251620c3c6810cfe158c2a6855f1b5102ce340867f0d0a1f0c3e7859b1d9a381c3aa8751049e391405480b1827e5162006c00b094211cc23885a90cd219d400687550ea20ab412780b30162061c3e784f712aa0fbc49841878cea17ec2f68317098a15140c384c8898b13dc4aa91db1262216c3d1879f0e2214ba0c3c6810cfe158c2a687491b9500366ff8ed1098e3b343e7831508920a6c762400b830e1d547644003800a0d2c02785150df6121c25084c50db6000a002c34b01b2001412f40038df6013c28a8487001a1d548c0834b0cfe1a1447588f12322231c12780a90006002c6fb819501da04841898317088e1f3c1218e81212a12fc70344c58696128436d800d0eaa00cc26286b301b1003676886ad00191b6e37187cd0e12502412f44c589420d2c01980d911e623d4456898d098a1b8c357c7cd0e121cda262c4c51da21ab625f8ecd0f9e04d418b44c58942013c12780a9000e020c09080ec830f3b243a8824f1c82001c74883011d61002e02785152302121c2db800b001b37fc2628ed080170ab412780a9001a061c0768121080a0c4a002c6ed0dc61bbc35786ad0db60d2c0168003000a00cc01e8e33049e241c48a800b1cb63c0c1bc8ef707d60aba005c515090e37dc0058f17212a383a6fbcdf7098a397272ac24b057e243c48591872322098406c825f000600cc01e86db0d5a1b8c37686e91c560b9c1278e339d92395476d85150b924eea715ce5f1e25385672c8395057e0d2c70a87c31c56243c8c38df381b237cc12f4e2b8d0619fc18a8e35088e221a70ac6830cfe220c71a4df38dda38cc3718e2d0dde38ac019803d1be63a7c70a4e59872a099c15f834b1c4e512c1768ebf1cb223ac196919128ca3bac18183071d5a0e5c71e54658eaa1d441278e3d000e0c047488eaca897389c1ca82bf06960b9c77486e904be23ac19682fb05ee0bf471e8ead1dd63c6e0308e909e03114477a4eef80c209e2771c8c904f21c4c0308eeb05fe38f272cc24b0bf617f42ff85ed04c203641c88ee3007a3bbc28a800b1cb1397e7058e5f1e363c0474fc5c928811dfe030827c872b099c1ca8e9f0efd467e38c86810d061d5c3ef87c09d3f467c74f8e6491f723ec13e519f85da1a0c33f8ea70fd62222751c3d703e93a46389827c9c731d548cf477f84ce0e5470e8e391d421dfc7484e9f88a23a9a3bfc41f0cfe1a141ef87e5053e0a9c12a8285008639940a5824103ca0e2c1c186f9100e0d24010802901da1dfc36c4e9184ce1a0c33f88871d4d38e63b482ec8fcb0f543a3439584ce387415f86830cfe1a141738ea11d320ac415a87e5072a111c2248e651d3611144cec3d704850e561738ea11d3e3a643e982bf062a243c48688fb133a38e41ca8ea29c730bfc17c8e391d2237e6030870f04f91f963f282f71d211f96340868305f638e46fc8ea30e321f043f28ea69bf31f2438986810cfe0184a258121025204b46fc8e9d098e168c3f88ea6a8c707ec3338214a8c307cc121545f8cfe1a14122545d8e6e516e4c68900a8b301a408f545787c207c28cfc0af233e0c4aa2ac03901b1514e31386a4a78706c49a5839e83bb07749e15451870a17241c1544f8e121b8ca048039223d51363aa8317233f467c127544b862e469c13e47758d561ac43ba40ad815a093a816d44b205a0d9c85c544b86aa0d4c80b54498c4e08e4792544781f6155c8da821ca88b189c11d81f0950b010c09f8a84a8871d5c3c447af8f5e126c29d5441898a1bd40248488a67f153499f543f8b82453c8e2525f8c1a497aa1ec167017a00aaa1dc6130655062636e8188a87317542f2868b133e086aa1bc6190e664c0aa1ac79b1c0620d496640978c46025c0c981eea8672004193509580921bd42628486a123425483587d3212150c6171804d01e54676416919ca85f005c01180eaa84b509485b82db1f9550ae85a82db1f91509616782d51f555036380837d105142be00a80eca14742bc16182cf214542be85782c921993e8ea068fc3059e3e8aa06c2db05aa42ba9fcd3f921520b6c7dd53f985960b247d553f787164e7e0b48348a7134e2416582db21494e267db82c91f4949ce009802103354966008801d033548b630a8561274143fe012801901e53f3628785a09de3084432f4e8d819e04f2690c5750d410b1e7c582c91f110b0616082c7058a42e487f93ab1f99343e89292a09a174e7c4284d07814a168a678c021034133be892941301d531be02581a098d319bc30f86a498c7132414d84ca80630f7c1f280311719318630a868c95031d249c4403180620f7c5f749518cca1a2a018c03107be) (q (ReplayFast.packedGroup 6 0x190c503832728be09b412983950cfe1a140a5814101722f0c121818b005610c454489cf9566292c51b940715610c9e0018395197a0d2c7388dcb05860b5c7358e85017212f44e783e9190a39dc6fb8375070239cc74582f705fa0bec4008e671d0e38dc193918f1e3537de7388003072a32f416b8e851b960b0c73580b9139e321473b84bd0d0250c42878e7f1bee0ddc73982f705fa0bec2188e671d0e38dc1c785271a6537de1ca8003197a39c41618e6b1b960b5c74284bd07e20e1a642ce7b072a190c2f683d506f60df472885cd1d1616ec6424df58ca2193c341868507fe0a042224d9185ae3a12642c6830cfe1a146cb8d91190a34d49cd8d929b9739c416a8e18872f17fc2f683969b7338d41708f1c9b5320d49e14d779ce20b3c7324bd9849a446a5e1c5fb0bfe4bca580c2cf1dc92bee77a82cf1d4d2bce00b80f295df0c0414e4a0985f60ffa4cec99d1c4e0b3c70e499d85b60b5474c46b18d061a145ec8bc317be2f8c5eb86ad905a4cba1cac3950d62111c23943958d5a0e524c5c67f0bfe1a142f694608f47517c33f86850f452456327865105fa0ffa3d1c09f04851e7e47988ad01011d4645688f28d633a3c356c447030d19d66218bd31876311c2d0d39b17f9166e5778af315fa2c049cd8afa8a4701b40348308898b03ec71b4005834e486a001c003018e001417cc26705d500160028003057e0d2c13382fb05ee0bf417c8e991c7a3ab42cd8eea85f3131422382fb05ee0bf422882f8898b399417d82f705fa515471b8e67098a3a1a17ccf1f1c9a3aec78d91a71411093e41a932e8167190c2f6837506ee29c2002c24f05f2099c00180c7057e0d2c341868505d60ac422282f705fa0bec1d080b30b42112474c80050a4651522d0ce9b1c7e3abc2cdd455098b148c78d448b84b20a04141939f0da600aa239c67f0d0a0fae1f18242849f000c133824f28be048415f834b030e0faa1f7c6131aed0fae77a8ea706430c84a2a439787c64bb217cc2f90cfe093c342899d04ce000c06385fd0bfe0ed417b82ea872b3bfc2248ef485f3194432786830d0a4e5c222424f9d1e061e341867f110d02ce77584491df9016633188c28017017474840058d061a1422282f7071a3b8c7564003872a099c15f834b1cb2000c002803301b223ac476832d2322243402c800b05ea38c48cf81871c59002e13383951cb2000c002834b057e00cc06c88eb065a4644476890d00b20b9c341867f01660c4c18b84470f86002c4448f1e816704a409a82fb0d0619fc7258e4500160c542238e4d0fd2222202cc07904960afc17682eb00b202cc127919f0541093e34086830cfe1a1475c805d04f209f41c686b1055a0fa4222844706260c5409081350f86093a059c3010d061a140598e4b02520c8c18983e907d6111c77c83af088902ce34086830eae1c943e087c30fc60c5c09481351c89016676b919f1da2446c1818eaa800b000c72c839504ce0d2c00282ed05d60afc0598ed71c1a016415f80b11c960e5c75c86810d0619fc34282931e2a1b8c12f88eb11da4644486832307d20fac77c83af088a111c18a87c30fae093e7e68f0c81631a0434280b081671a04342919f01663b44704824f0162391a127d19f072e0c0c75a40b3816637fc1838df5072e0c0c6fd40b38dc6097c476890d0d021a1412783ef016602c605a80b081671b8c12f88ed121a02cc17c831487df1a0433f850f0fc605342d040b38dc6097c476890d01660c5c17cc7d71d9a39141cb8eb2849f1d5c3408683060a1c943e087c30fc60c5418b80b3824202ca002c003072a0afc1a5800505ce38c48cf8e2d0dc6097c475832d030f061c17c8e1e830f1c3c13e806105fe384a002c0031cb20e5413382bf06960bd40c388ed121a0afc1a5800502420c5c0c388eb065a002c706805982963a1a002c2bf06961a0433f8005062a1f0c0c388eb065a002c7068f190fa61f5478a8f0d098e168a005c7c30d021a0c3b182f90f820bfc383871900161f4c724877f1d6d002e75a877f1c8d001622382bf06961a0c34282b1030e112447583ef065a0bec22282fd1c960e34777400380060bec1a583951cb2385472a82bf00060b9c002800b00b20c54158824f088e11241f740598f920164705424f849e148c0c3400b8242002c18b87c91c150fbe341867f0d0a0bdc2228eaf1cce0f5c123424f8d061a143898f1b119239241c687c9088a111c18a41878496098406c825f072200f437186e91c5502ce223867f0d0a11240c3812d1c6e02cc71f41878cfe1a1473f8efb016707a4123400b82420534005831680b31a0433f87c30f921f3400585a3098e3c4a002c2e70696395415f800500160c5c094813505f63912005c7cf0f923c2a002c34b057e00cc06c88f5075a23cc456852501720b9c72a80050942002c02c812102860c5c04187c900b6392202cc6810cfe16843e18315062e04a422386830cfe221c006c2fb1c99002e01982bf0d021a1427480e70a12002c18b80830f92016402d800c801700cc340867f0d0a04a400582450482111c0e48315010a1f2402c800d823e3922005ce851cf61ba42384005857e1a0433f8685000a13a407385a30f860c5422382451d0a1d3c24540058d0219fc2ce81870b35000e1a583951cb2385472a8267057e0bb400288eb11e60cb48c8898b0a4a) (ReplayFast.packedGroup 6 0x17bc2f9853d0cb608a262dc6692749315e0d5882f0c3a2604467891b1896075c1ce872d00f209dc15082a504ce0f9a629c66726b531460d5935e989f187494243938c3a0e4a482c60d1209213e30e884e8c9b0f7c3264c4d86a250ca5d9cbaf1765312e30e91fe97c7187493b494988b62522057c6ff015d2f6e3388d2083bb01ac0ee4ba7817250c24d9c61d174d098634189b28497092c13040b18c3e02c25e1c38127812e5e1ed81bb28892dfe3cd92a510d92dee2a0853f093a506a5bcc1bb16ef029434847a38f460e2a427c82f0786213a5bac20b04512dce5358acd0ede2b7258eca7f102e2b4a58ac45d08c24852589c61f0cde281a587c46108be2c362c181110a792c0622e845f0c4a16549fd4af188ba1b4c36086230b9a281c0ca882495df219c32f4ae98cca48b2560c5970f612ac622e845f0c52133a544d1e510d5292e12d82dd2711262e1fb865e921f157c92f464f907a193a3d8c45d08be02843cec6290995193e0dd86068c9b099c15345c98796509a262c267070911ce08284e50a790e5e247866d0c3611940be85bf120a25bc8ed924286431e5439687f2816319bc2e640af8b921222056c3c322ed00360588121015e000c3268473030e17fc2f6800d08a2193c0fa80a5149638647388e7f024a1ec471b87f106020a7a006c64d00061a1462c8321016202bc001864d06961a043418be317b603ec7538e35001a3934a2a8edf060e23ac78f91910f3a02b2190c473030e11540588121015e19fc34282411dea38d409782131c22079473140b1864202c47808186864302bc32680b1030e11441ca834b0626243c8c38ea728aa37ca058c0af0c9a0e541a58e191cca0c8473840af8006193423985ff0bda02bc4c5839703ea02c458d8681199e1a142628c5894971a0433f8a4b1512332c2a98cc29513155c2b48cc094971a0433f8b151626153c587498b815e19340c3800308a208dc77a8ea701e2262c7888b1b025a04d472680b11c21262e274824b072a1a0433f850f0a123c7478386e90082098447988ed0a4a243423884a1161a168a3d8c6810cfe17fc2f683971a0e07d2057c64d030e02bc327c0030c9e1ec434086830cfe2dfc58e8cd919a2069c30b80fb0aae46d410f47b180061a0433f87b119aa332c58a882d01f644e420f8cb88f63000c34087b1199a4e6c2128cb08f631ec44c581a70c2e47ac525898f0656155c5784a4ba2de253c10f886b01f620b458c498b8f622dec5748615105a155c0d18631288d1ec631f86b116f62ba430a94468d6318bc31f8f308c9f000c34086830cfe1a1462d8b6918a6314458186170aae315c416832b131e253c435885b083e3132057c473015e048432683950c9e1ac417b83031ce238dc7358e391d0d1ac623980030c9a061c212841f053e0a743968079014605343d8898b0d621a043428c5718a2312c62783c30a9e3bea4c5c6830cfe336466a8cb31972245630e938b23fd1ac6326800323d61ac23d8c6810d0619fc3428b6916f22dec5bb8b73172e2dd430a81b10a9e37c494b464f81622bba057c1210c9a11cc0c38451029605040a7829d05ee0c0c77a8edf1c9a3c7c78880af0c9d1eae1c586f90f470e0c40388228c9f1f3ca26464d830e267412385fb0c87190c16182cf1d29190e74c82c91d7d17ee20f84bc88e70f7c0c34327996e4e6c66b4247848e0b3c16e8ee8848f3a6416b8ea0830f0e540018cbd030e2674193824687d7013c37d9180864f000c1ca8cbd030e26741f58e9905920b7475f83271dd10fae0018395197a061c4ce83eb05860b5c74a83271d410fae0018395059e32f2193c4310979091e0018395197a061c6bb847300060e5465e818707d60c9c12387a30bfe17b4a2f81f4848f19fc34282471aed0fae341868508890c9e1ca8003197a061c23989150f56193412c833507d60c9c01543eb830e000c1ca8cbd0f62027c1ca8003197a061c3d880df0c9a0c7423985ff0bda0a7413b81f5029e0fac2fd86431b52193a3d8c67f0d0a1ec248ac67f0bfe1a142f6804b013207cc3d8c2431aed1eae23981870e8302349a3464d88e6061c0018395197a193417b829d0e82052c6bb4741830e000c1ca8cbd28be35da239c18700060e5465e84731aed193e340867f1a6634dc2a48d308c871a0433f86851906321c2a48c808bf71a04341867f1b36363c2a48d8687d72c0474e43278d0619fc34285fa830f19fc342832707d6061a2fec7b10f561b622fdcac11566292c544939b156d061e19381870f46262a0c3c32704da09bc1298003072a32f433f868528be0dd41c0864d0c8611740c3814b028202e45e18f330485061e1298ab10c9e245422e85fd101e061c3ae86d90eba117412985fb0bfa0bdc17d872b05321d040ab850723312ac62fe86830bfe1a1422289cf85020ed2326c64f0ca20ffc2fe86830bfe1a146fa8a368c870e041ba832728be09bc1298003072a32f43268643139e2ac415e875d030e053c28c9430956317f4327880f0d0617fc34280250172061c3ae86d9050a28de1da8444939f000c1ca8cbd146e061c15c89ce830f061c6dc49cf86ea193c48a85fd0702203c193826f04a60e5400185fb0eba0bdc17d8431139e2a2436c872b0e7e1e2a4e7c5ed0702190c503826d04a60e5433f86850f46090c5e1818b139e00aa51bc5ed0702))))) (q (q (q (ReplayFast.packedGroup 6 0x4cbe33e820510b621ac4f98a3f09ae3632996c4650b79488e33484650e66488a995ccff077a34ea993c3e31dad4b2622490ec88db0f04417860f0cd24f4c23645bd8c1e19a42de446d836220bc33e860f0cd24b2442689db13ba45bc48c873d043e0e741cc80fb06aa11b298ec0a515014c3e41689850bb2459297cc1b1130948f607d84d72479397e1718e5ea5e718a405283e304ce4b9c3d1838b25be4fd2970c6fb0905488e30c9222a5af06ec1ee81f28aff125c2bf92a2a5ab3bbc8395297905a4b2a947c60f26554a16408884aa4ef2044424526b8c4a15ec350524d81f64c9c9184ee5849e3b942018b950e5a38f45be523d843e4ab491e4caf8b0632ba911c5bd12ea1cf48ae89dd244545968b2884c89cf1d9c27352458a9a25a2921c5df12fd48f62a6852ea463157c26b932ca45b20b489c52218e66312a90dc76f1635485630f86b684e709cc176432588be0c928ffcf151ca947e6255897aa39b0f241e18ce4a3934a8c02784caa36b19a439993a5120a1cf42f189dd1eb546863b688caa33f05c405851818c3e504c75a517f93b63d6a8bbc57b092e18949ab892090a7260449d885325aa12d28a9c4651ad144ee49b844a9dbf0f2c30e882d1dbd42263db87f4995f4204657908892a703dc8e64005800a254c46847a590f61ecc2c0939d0f4a1a8288dc72d1c793f3633e8fcca12b38f484a8c2c9f9b135c07d854d1c3208642ed897f11c1042e2c1810a9f9321ec8ba4f418e921fd2799cc690f263cc62cc88849e3f20bc1e0884c9e3b1bc43a54f1989ae28fa78bc9371e2b0f2c4c088cf1236312c67e85c90e520e641ce880102c23c52616c28118593c56157918f17b13c4e47c918d055d274e0d389d3225e0d547024f11905e1874499893712322604467839919fa0d640ea493189ae476c49885db22993c3636186d510493c2e35d931c9e0f0d9c85e4aef8da61b3c2308aee9e071b0c365874a9e031b04364874a9dff1c6c3a54efd8c1e4b223f4c5430fd214f277dc2f7053d3be680984548fbb0c3c3ee4ef7929e21ba77ac05525c13bbe24284832332012437a82a68fc71f8c43c4eeb80fe3d02774c97b0c813b96416885b24193b8e9a583989dbf21344ed916f129e4a6c9084edb80a2398a76bc26707153b469fb83849d9b10b44414ec98d7a1afc4334ec5883a0d1204ace41012a0a9a75dcbc31d7346645894eb79d3a4c7c5894eb58c3e1adc92780b09d67130465484869d631d7415e4eaf84a6095c17544fb9776379c9478d4a89eb13d431684fa9d5b0a0c1844eab99fa4c5c5314ea7854e0a7438f91349d47108c4414ea184ce0bd274fc4550852220a74ec4bf24891e263ae87889d37220422a4e99900a219a74ac6bd1d1f1b344124e8b81f614ba743ce6708353a1635e86cd10451bfe37f804f198d3a067338e588767069c99e43b187660ec43034e7b8bda197a73bc8071c6939ce37c86fb0ba5399e35f86cd0f11399605192e29cc71bf413a4e5f817203ba082c10525f1397640883849cb7069c91d8de69cb31be441146b987320e7415787170d713956471917e9ca30f0c4178981123633f41cc8811063a0e1a4a4d0d5059e42a2462c82d1c251c762c287b724d5046e08d802a88db16a438e85bd12f2058423680670e2e061446289489c8339041534e4d8c2a199440b8e369c9734fc03f8b2c9c9303dc661c57d1985391e3be86d89c8b19341338e41a5ae029a71fc7491c7b099c3f24d9b8afa366a700c1ab1c0138e6417930e9c6f156c23291530d1538d6380882499670f246594e338ab6068a718c253070538b61ec923c813b0274136829c9c5718740ec885100f21cb41524e1f8cca502a709c1a7247135de40b8d76996732cc2f38e12924318942bd89209c3b26142ec91669c33135c07d8219255a14ba4f7c1a7105a27bc3b6d16f129e1db262bc267035620bc4c0891b18ae33f41cc817110220c741c44e15840a223a709c66923f127be1e5861d13b6232c426836b0b912616416844b111e24cc31f89ee8edb49ec31f92108ed71db43b589849c231ff493e4e0f834e26f489d8728939745bc4a7821d0c7e49ea4aec61d07962142002c61d00091f762b280d10ede13ec3ee895d1395131e1408267185a131c3f24cc189ae123c660485f8e7e1d1442f4e0da1620b248674d3d905e20b469e4e0b99fe205c6ca4c2d87aa099c14e4c19985a152460c4e0981ba038c0154e078c46063491849a393460a9a616c5470ab630b26fdc3351bf537fe7e485bb1ef937ee0da816e9bef06e403b4df58fd64eac1534df38b0a49a26f8c25904aa0ed26dcc60f2341290635286a30b26221251fc5a90cd225fa51aca3f148200aa519ca35146600aa44bc1951a411ae644b86b88113183c40b93a7109a05c44ee81ef0e7a180c9104087810e000404444f183763a8a233c55d0eda119c278484b9096175c4294d9b8f6e4c1a6c7c79b10de45849e54d778cd2183c3998465249a214a699c1bb013e0f740fa4d2187c64bba683c38b0706201c1a44cd994ae296c0154cd58372024c0f74cd185720ac40774ccd8c3219a423288172391332e05283e303d9330e3db84c2998320b442d879b258132e6312857b0d4532ce30e817f274d32c62f786a2990f29c4058881108c6214c8af84b4990b19ec4a789790c6e49ea641c5830d46) (ReplayFast.packedGroup 6 0x20bc89788970f9a238c61b89810c1e2142a25d40b072a0224223939728be238c20284032895046608c851a98af35045d58c57199151e609684b8a8170e5421f9430a6bf4d7c6204395872a0f04a0594671aa14f5643d92d527ae31a46a08d3f1a8e12149ea5473813606440f6546988622e6a1cac9ad011251a4a0583951aa24f1c0d891330822238c671898112360e641ce831d04ee51e41f1826728e551e66a8834b273a2f02a3bc3e320c151d628492fea8e7131414f88110e5a212a447c1b1111d51be0fd9211277a05f44718c571a8d39d65be8cb727d2334a1cac43901120e5410b8d2b105e06c4899841111c632ec48d8399073a0c7413b946f0c4e0f8c133907f1cea0e141c1829d053e21ec0ee80a528e31c6c89a546f9a5620bc1a58f151735502e21f940aa8db163c3c9546b93122732a34d461188d51963239140a86710c460249ad935a379ca198405187550ce21c8d6a935b02242239433135a221c6a893c107820fa483f9465132e311aa32c34b13264e741f18bc0935b51a420294650c2a02241a5867d17fa20bc0d88a63123a4f2c70a88e322de20044c0891b131e21441ce83c506561a3436f870f10361f5c315853912f626b42548736a8d351844cb898f22de44cca33c4391a5551961e08bfca8c310e460251a39036468c39b545f840a44bc4de8b94a89b47ac5ca544b96ca2ff462b8be0a86710fca059431880a311aa05c4311ae5463e8f58bc084030804030870f055e463c13e53c1888e085c222539d834e4e729d3c8cb0e514e2e410847f88fe174a97dc59102b14b56338858d0d4522861eb88a096a7099c5a9522b81460572911cf1511c511f6a0980ec80af11f4654941302f2015a3d2c7a50f66160432386490a76180443c4da78a8e4bea044cda72446348c0448d1b273633b45f78d1b1a4648242188cf2a0fb185441681a70eda1ac44c793c1226d02260448da71a12488c223867120fa50c45c6507d9b4e022468484472446506c68a8d230796069c3b688cb225a2fba6ddc671274d369e6d38dbb08024b549cd840f2023301479fc43117f936ee911940a9b4f488c2238da70ce250c422392231b4e506c413921f271641f44f78de31b6e2d3c40b817f00fe404479f922b2515369e9c583c7244602245a08dc3105a27bc2008bab1ac6369c6de8db9130210c472a8d409b4f189c0449223088e1e4c634866f0a8a221452085811b4e36ec99184311a8150c631393a7a8a64e9c351541b8f2631a49d3c58d11094e2e911938b28924e9a83ec827078e111c9c7840120fa2e6c21883e6a74f4e9c4f7940b881e311a9c5c44724463ccc1e380891b7a370c4168db913ba1cf48eb8c28811f11dc3108325011e132a911d38b244610e4679540981ce0572658c6710aea32c441554078aea1a8a9fdc5950f254fde31386a2a7eb11fc589491d905e06c448e53d3905e06c41ab891d873224744eb889f27854f2e78f89db13ca45bc4eb93c3a25e4f06318868ca777209c32c8649262611fc37c8518a74318549d0538b887205da9afc31115fd4c8e07d930d8c3220bc0d89429043d022698680891aed4c360448176a49b1004602507185620bba044c0890c2a1994346898f22de41c4449913317dd41c620780890cca1854346898f1232264c4c0924d078e1a1c223930d110e41fc5fe8c47105a21341ab83a120e14c3604486650c2a1a344c7891913262604926843517f949361e38615105e4d7a044c089088e4c3468d8bef0f2631a430f866f03f64c8c4428f33148216045938d05249a3432991c089261a346c3c9854517de19bc30f8c6910f634749918d05271610d4676538b878244cc42988e2a64715140fd915b0af62c9c68680cf0622135c07d8139264622ea986d2d5081e4c32429c7330c32260442985e31eb54c36044866f0c3e31a43c9844708622ff40d88439110a3ccc520858115fe30849ab8c30a5ab103c61d5223880a2fba044c089210b05dc6bbcbef080a33ca0bbc401081e3012044d30d0112199430a868d131e45bc0bb840f2266224e2188cec82ef2fbc0448827078e205c449882f27162ff2044d30d0112209c0bb860f1aee4eec6828b8d0796069c4c34a798b3221ec35445bd8aba488a0bbc089104e35dc2078d1b081e34142328a7914fa07ec334860f0b520fa433e85bd1026205421c8d23105a421467683c1036239549a5913711ee25ec42c85bf02ee1ae2842c40f1a0a119431381fb0c1e06ec84283b703ea07c404f8171164e426e06789c8a10b103c682846509d20f7496a45bd9a0a1194313882709d242142de848512de0124029916f03de069410d4d7798422fbc61d83c7102e33346bb909b105a310443d8c4681134c34044866927762fbc68d8b8d02fa07ec0d385c9119623348b788950432471410a80f7164e031c2ca80a302a94eee65993a7881e2d92044c089261b34542078c3688db38240ae40898c1e16a431484e90cfa022440b8bef270e33b441783c1036244cc4718981123625ec428839d091a1cb413b80a505423bd426740898c1e4e1c0448bef19da44cc41783c126190226334862903920f1c2078c3b17fa20bc23680a515fe1654044539f87820f1c1e58b80a73b20bc78a539787820f2c5ca538b888e1a1c9c5909aa6bf06c49af8398a71710d4443535f86ae21329abc48f2479)) (q (ReplayFast.packedGroup 6 0xe545d18f33072a02245d181bb071a03f46ca860f1b32198c60983c513221cf48eb8cff07ae46e46be80ff1b3a222c399907f2126348469983cd02e217c449185c10b7e4524476881508d6098c82240ff81120e545d180fd1b2a366460983c513221cf48eb8cff07ae06ec8dc8d7d01fe361444a91d719fe33542c89463018e26b207fccd524b503f61ca808917462ae455e867d20ee51243c98d850a8a16542cc85831afa36746c68c130c321ccc24784d70cda129c69d81b1105e1adc408884913b627744f191db12f2255c8ae8da70a5e16ac2d68467096a1e643cb80fd01fe11a235bcd3b105e1ccc30c86230d6e2c4c0ca8463265641ee25a915f1eb541de0448d991826199c30a868d131e45bc0fd84a7225e34ea253c089072a129c5d150738812355a251c60f0b52212494789db13ca25e44eb84a30d1541763c282f49d2302842ca860f0b52189c33e81b1105e4a3482e872d1d21040e081815a944f0f8ca398a2723714176050884d10920edc39691b90c064fb281fc0f723cd3cce3138d329d3f123c2a384b69d234a3c4ed846312f212342654cd582e23482236c5970142335423691de9b771bec37c8a06894f188c6994395811236ec6cc8395094e304c792861f1d2236540be81fb0c3a4ef2253c0891b4a20b40448dbb1b320e54792861f1b2a16a490f8d7d0c3a069c33e8c1303f619ac0be876d2422232c4b788e3094e074a659c4311a750e560448395078634ec2188cb29c97012c0cd4cb381120e541e18d3b034e355c91d843f1b4923460518c2c872b02246dd8d991b0a304c4688d9502fa32cc6ce866d03f618740d3912d072a232c4668d7d22de22542ca8e4a91a302246dd8d991e662344748c3c3087e34ea73ac96b11d20862643c40b197923460448dbb1b321e4c2ca8d7d0b0636342478cb31b3a1ccc2a2866f0c3e3614609866d03f618740d38853190e236c4f48171042a03dc8f480c711a245740a9807923e132ce0448dbb1b32361460981fb0c3a069c2cc87931b2a05f46598cff1cea44b40e983b700f216840ae8d7d018e502a73ac66d03f6232c466916f112a392e10c821501ee031c0ac446988d222624a5c61d078620bc4a54e2b84ce50826ddd1eb0112304a668ce0905d5315e26b92ce95d31b143c54a4183620862513c603254526b604f815c934750440a946d18da21e2a3aac4810a351ace2c584770a351686051874913464f2227dc3d31d3d0e562ae91b480d301a401543238b220572044c089088e0e544348e2b0646168427d83e328e636ec83083c11a822ff40fd866d080a34ac3598411196e099c5fe8d41165a033c8378f8d110a03b466880b50176242c1768fed06061fbc07d853f1a851ace6dd8d410c4e0f8c7998d21013e351c0b881f50c1e0694301821b11c21cf49d285bf1a7e118c2ca84ca89f74e5c27d45a18892022419185a10d66111c1ca88691b760f8c715882d20fe22143aa89ad0822289c0d8934b073a09dc4858b1b199203c40678f8e944f0d2c6a08b2d196e099c15882ed207e1fbc3f587e120ea41dc83d855f0db526b60fd86271a42027c2cc817102b6057435180f7018e19844e588d704291d561ca88691c56111c04486b307c641fc44283230b4220b45fe81b11caa4d2c1ce88f704ee1d5457f830b17c2242e13382b1053e1fac17647559b7630a41f18f331a42027c61b817125c6183c33491530b7d1ace1918e2b072a20b44348089088e4e5c19386b303f6104410d913711c62394474863710b2215c4b389fb10de1d543c98c690c3e19bc799941b110a290462b858112162bb45d492311759242e467872912c2392a3aac32703f6086c471891b130219f473a8755172a289c5158bb5073a183c389897b109a019c40a917d1d211d5630e946e8d6738ac2d083e9072a02241a58bfd16ca4e7472a45a19c560e5443493c086470e544348447110e41bc1ca8869088e221c044832307c6112483f43239c560e549cb832309f72614193c1a703622e52191c3951c5613ec4348447042e221c22283e9011216844d6830b064e099c158904520ba0e44359832289f721a476f84fb27362e522d0c3951c564e5c10b8869088e221c22283e9105a022409085a108220c9c13382b1208a417417580e70646241c8c8918712160e4418b8edf09f62ba45d54323855a0c8c3aa8ff3060e4262715c39510d202242238e2b24264e1c8398627114234cc0b88dbb0862426aa18c0cf281711944e4509ba816426c91d927d0bb227cc39e8405184230dc62d8c289b77189c6dd509b9aba35a46028ee51ac618640fd909aa8172ccc2028afea0e70e544348447110e41cc8374e2b9c560f2ca348e2b079610145b25073889238ae7158447072a21a404483d520fe221444392130c4e51cc9c392d5090a41cc8a9840508623b928a9cc37184211946144ee59aba454c6b14e2b88620e5404483d5050238ac5cd923b0bb23b92715c82d034e1db44ed88cb1c554f569db927a9bf708346fd45a18b4230ea4d6cb4927362cb21cac3952862502c1ca8089289626b4a3b83c1080a2ff29afc87b27ad26b64d6944b0c4e502c044935f076e0f0454b8a9b28e64f546a68311061a2cb465b8d21013e099c0c5874128bf00ac704810302a54d7ea25940b072a08144d6808907c641fc43d887520f610145fe935f1882) (q (ReplayFast.packedGroup 6 0x51fe43d823327ad440630d85e50397072c25c45cf8c46173a85ec765057939fe73f90bb06b6440273fc34d06a642f273ece7d1cfe197aa3ed47b12e249f2a3dc615065551de30e83cb109911ae0b8846aa8e721fc63440d5806e084c06a4fa5859e0b7416d8fc49f3f3e9416b82e11f3d3e9685882d51f494cc63919330a8df111c9cf83b8873b20d41ce4cab8ae632aaa34c6650ac61a3a8f7c6790cca4c028ead1ef23a9512e0b38198a53b111c07e45318a6614c42f1929c9907043c64182330c8e192c29e943f8c0608a220cc7b7083150a644093daa82f505c43589f513f225ec44f941b8c720862a0bc63f0c6e446410c540b931e253c93e8993105a4c860d58f14a57f087c10e85e50bce18f431f92bf0a6939d626b854d01f619b406781fb043239d447088e512ae22fc9905017a0620da480b540993ea49eaa00c17d2779454611b8d329c1f069c9b94d79840a185470792111af245bc09a9150a7ab199c4dd492d925a0e1a9e9c6670d194f2e102821ca793155c925898f0c594f0680983e6990708cc64153b38c164eca974c83925d1316e3068c5aa66b154c99a51c18c2e47024b0c3c312c14c2e2a5930aa5d71564975539d8cd650fa677c5af19dd4aae30e92aa891705a4245476187861d82981c5532851452614b9148a59b186498149878c22261a481c54712050e5e2a58396a55b08144a7916f10b62a22745c1b1259918b607d8557273a0cac318862d0baa08749568e8a9ceb03ec73a8530a76f15b4997d299265d4e962b4943aa73b155c3479359a496263a9aac7f10fd614729a9c1c7266127668b7894f10da21bc31f91e4927324cc49c89d9129e275c9db85e0a65f263c347499f933e1a3a995c6f700a209d223fd3bf08fe09d298ac46108ba148297acf75025e3ff2971cded0d62353a96dc5b50b660d12967d46b10312dfe43785e316fd1ac630b81a7106a4d6c3588631226d4b3641a9136a497476c8b780fb043e08742f2924aa39b069c10f42b9814a0ae25c7d1cd170a0ef45c744b58c2a12d28d1c3e32599397e0268e5e857318a4a0081f284030ae41005157a5be0a9a186c3d5054d080618682009def0f8c718c26728a138561e0844a9bef1eac1794d79834e0f2c70a4b3b8f0a147a4e7c30b027124b69aa8382923b15b419548fb9dee263a2b3c567166e15b46bc47e38fde1f8a46fc1bb07ba273a315c09125ad159e2b48567167515e612c8e308953024c8ab4419822215e426e853e861b0f0430a81b113b2112c417830d08321a3419586310fae237c8974419905e06c44c7899322de24644c08a63043e0e74428841900c21c3c47d892c840318549e583c1123a20040d8882f0cfa080434683c5065618c4315912f11c626044bd885109521b7c38691a284030f0441781b1131e264c8b789191302298c897821f073a08044284283850637da966c0a522ad4a3e1e18d3aa51b16243fa51c389ba4d62340c6812385120624085cca4cf13746cd520d8d0213742bb87af227a1e043bd920ca40315a403f9200a37f50642e5811b82e246fa08bc1170235493e39b8471127e26a2924c0790c993d4603f8f50a4631efc26e8573260d483636c88651eb147e626b80fb25b547a607b926684c3137413051af892e11a28a5c6672296518a2e0d1af0b81479e1f19472a36b205c2de51918f364b348a6476b836a062c0f7425d8fb61dbc3b5825ca30f05f42e044a7818e129a8afc3c312c2395284dc17d24b5426605180fea1271574701879b09ae123c4b292c10c6e25ea781c28105390a8e78182a2a0ef1bec66349dd905e0f044ee504582d240fe02881a0957b2af483f4f33827e0baa748c32d04f938e603c82a49bf738240a940af80a602ba16fc2df20d133562b3832a957b112483744b593b612d44f2499b93362402513c5b50cbd277689993171eb526b62e6924f14e1248e416879910a218bc98a4799905a48323cbc3cb034e186433e882d0eda44dc4ed88cb242218dc428872923f2238a36dc18b1bf515fe30a857e8d6f06c410f45ad87820f1c5f240578c52064c02b457f926624e425ac94f13ae4f52253c15302ba03dc2a2852e89470b3c36d446d87ce41fa235c8112429119e0fd817b27790e56106830902120194704827105d50ae61e3861527a64f2a07fc58b281103f60448395157e2aec5d180fd1b2a0ae46ce80ff1afa1ccc23394490c4e36142de855d1c16027c1f18d2128e607d40b8818b0c0606e4482802b091e36342c1847281ff022407f8d3b01fa36541ca8ba3014218a423394490b2a456c3308e91144e382a233c08901fa36546cc80ff1a7606c49a98c128573022407f8d3b036203f46ca860f072a2e8c2338d99289216646c28669182607ec15c8d7d08ca027c0ad80f70432238439e91d70b7e335467f42b9811203fc69d83951746119c6cc862714f236942cc86a30c96192407e8d9528923614334882f15762afc0508e911c1611ac0c8818b0afe4a8c9978603064a355c8dc837105720ffa235c0a103de06d42364467811203fc69d882f036203f46ca860f0b520e545d1867d0cc6119c6be846b19fe382c9958e3909464e84a0b89da88d7027c690817124b6304c6c281fb078a1644924898e88d3044497a4467811203fc69d80fd1b2a0e545d18c13036207ec1e2898f22de40fc10c40ff8112) (ReplayFast.packedGroup 6 0x21ac437871112ba216418c8cdb19910c6640a881306312c46662842b1621425e22388812a312c465f08b7d2a6631640d38625243e111c6718cc910fe1aa4a8c8b110af6337458bce75199d2c4690f951927c61e3c58b8b112436425aa99cc592a66107c65d5533834e48ec66f4f91819e03c47c844a79d3e01e4253553181f62c6231cd30312f618e499e552f8c7225eaa96c57b199d44ee0fd913b23893d2630d8f48a99f123ca67550faa1e2f8295dc0fb0aa6123c0d392bb226154aea8d927103d954a63388e5caa4f033c7b855258b065442a91c179277d4ae630d807f25714cc61e5940080eb01d49985521877e47ca957c045255d547e05a911c93ab275489652ed846e4bb2481c4651205547610293bcaa37014c2425519a7ae45d43379240a80307ec3089400aa2f15f4983426184c2333a9f3c23d27cd545665d9513880a2f82a88c2391165543e5be8cb718b24fa466951f598d247d44f6550d99c6110462c550b997a32b4a84c40f17c1541e2c989ecaa0b404c2268c68aa07142474e46b5809e1ad2a2dc70f0e6e516c8b955018c46281aa7dc2cd29f509ee01f827aa9ff0cb44e654fd8ce60322a7dc2d7209953c6a788f8b059a3e5aa7cd03b059a410aa7bc2dd05924162a7ac2cb05b640eaa79c2cb20ad53c617082cb20b153be78b94ef05aa0b0c7c554ef9e2e41341658f8ca9db1b343c84f17857e03c244dc5bb007e05844008359113500160d3861d07961ccc2b5807f000a44c22cfc59f1e2d3c56417859f1e29532611c80fc9e235204898459f83563c4208ac1b723ce0f8ca6481f503e2167c048818b022953ae0ca9214a9d306ac4b0453191d227ec472896701f61e6c29849138c4a15ec9b193068bc327cc470885b0bc2244aa73c3cb1c21369e6d38c5a8193015406453e9877e4fa2253c48f09ae129c4b44153813e054a58cc1b1106a2c62299c48f0aa614ca9a0c835280931869a08c60a9cb05f42df54e3848603f247dc8fb1255369e4b791db1b4d53860d381fb226d082e105865ea30f19ac8c3539d82fa18449ce533f819e381c45d933ea9bf010c053801b01d95376335817d0429536e92c928aa50719b40679244a2034a0c0b881d103a6211c88054d9a2de4cca840c4a108ca157c7c992ff2101535e11d862707c20654a5181eca9ab05c4063914aa9a7026c0f954d182e24712771c1b70456040477191aaa277381c46b46b3813e07ca23cc1a707962612072c8cf2275023e072865b0c96162ca0c86b31b1e059ca2580df011e471a072c65b0c96162c23c80e50a35533e0d3923ca3ab135c8ea852ea99b20b443754cb8ce611dc28c54c987c64556052915481eb46143ae80f50579531e2078cbca98b05c490a54c383f6223aa60c0b701d9336e3348efc96334c0c10c4b0396062c62583c089160d315666d808918a92c7658e8ae48c9f1a0c3274ae98d762ba2a5fce8524dd4e8e5a693a3168952f67058da09b7320b46dc4b0381122c0aa5dc1b5069108261048228a17300541a450178842109c1a44f07a02e0dac783436986d242e2a5cc3571cfd52de3d4930683d708bc45941e383d6078c30354b5836e08bc5ba54b3914a44c2a58c5e310e1455e04d819104da455aa03c671280d52be2b0868ea95b22049eb54ab87863d6aa54c8812725529e89781fb0401506e122808892d719f44b2896b12f623a4a0d529b860e1fe249cc61524c649f23ddc93312721eec4a785d7253507560d583c303a91e063c086d8a94b32a44d654a38cde32a475a54a181c203a4015549f8a9225448f7898ea177107c15e5079a0c20b0c16b82d520a241e42fd8f8e990f10146434e739ce6174c53885150c424b1a1b3c6eb06cd40be37a848889d713ac25784709167189c354451d87f611d21b3c5bb04f622cc40e43558f0a14721a9c35506ce0da41a9902e86ab527c1aa836b2175527e80a8357203152760938f8c9fe741bc7f981251f354e262028cba9f3b4e2417082cd1f391d4601a87510105526e6328a8509954ea61df93a8a92f165431286a0a32308e4a2951318c3644c2049c629064a00ac04984caa22f166444086a89dc7051c732c2070451397611d94529c0f476c8b781fb23f1320e2c18c82820f06e411581070451363e05086290ce611dca0c858b00ae132c0c6832501be49e256ac8351dc52b462a58d8e830b05840c2405f80be0212077c025003203ba565c4e30a852ac63e687d3222d2a462a5919081ff0f9407f4a4382ce084207fce07293a08dc05081ed01fe381c0b89155037606e40da8e652936038c06e8e0903422c045588ad514862b2c1338ad115221cb4336829d0c1e20bc20f848b1cba1702732ce07046e028407f8687202607b47329496a93b08dc0508153202645540da81ed20260c0414e826704d20682a4dc0a12935381e0508e072937094c12a83e50539381e11b93fb1c0e2b04a4cc3e5046e525e216948f910611523a8c7510495381e11b80a11c0e523c70481b907ca46e2a4ac66d1b7d524e3968d0b8c2a342aa48cc290a9230c2a31c66728c622544c8868ea91f0f94050823702a6381c0f681932821523630a9264a91708cc8ad48918c2a1ccc3448891109152262da85af0341521e87a884721f9521628382f0a90706dc080822902b6081c8d54fa5840a29027cfcfa51f3d52062ec85e50971)))) (q (q (ReplayFast.packedGroup 6 0x477a792c4310ea3263c8b7875099c30f6c9098b1719792c668de8751a26632da397d117197a1cbc65b841d0ea127762048cac8ea332ec88b8cbd0e5e32dc2698cd70ea231645f0920926f91cbe5f0875118b206c42698cd713ba33143099117197a1cbc93280f707ca4bbca6a815293bb1d4462c872f222e32f431480a1163232dc0d884d319ae27740b88be119be1854a46914b01ee031c0a94b1987b64c224eec0a1222e32f439783e503d91d4688b842b19791cbe11b91171979134e26982391fc9134e66f8b1b09a632f45f0872f19ba0c443a88f25110a2774670475196361cbc66e84d3197a0c445f08cdf045e31644df8cb708624e22397cbe109a632f49c4872f0872338a397cb19195a337c2698be10e5e03c46648b1b019e1d441178cbd27120f8c62c81fb105a10c465b81b126960f0494c83991fa2235c18e869f238a3f3c0b8855f070e4c6c6624b1997c2134ca63475197c2134c65e840f1fad1cbe5f084d3197a2c6c66f8f9118b21cbc662913f0ea2338c43d8cdd062227769c389bf8782530a3a8cc59163632f466f8869110a20b497291391976103c65683e3086202943a48cb7054a0f0413b912a8e5f3e4462c81fb1636134c65e867119be189c5348a650c321d4435089dd0f8621ec671882d257e1cbc39892e52272087465d88e913f649ec437885710b210c48bd8cb7137e2c643d052e581ee03ec97b8ccea57f338c416861916364b9499a8cbb257e4a6499f52bf93b64afc4285335905a186491d92ad227217944a6812928f14b966718e1d27124afe1e0933e93bb32f495f8cde8ea33e4462c8b1b09a632f466f85450b1a15d466e8ccf13ba1d448ef8cb6a57f337444289dd270d3e462698cbd0c4e08bc79292d517bb2f7444244d39636337c313823b0926134c30c8cad1fae0f8466e87330ad63e4466486711cba1a8c43f857519c6333c416879b091e2f8499a8c59036e07d403c8b7f27c13e465f0823b0926134c65684a109d2535c669846507c254ac7c88b1a9fcb124c250944919922f8495f8cbd09a632b41f094d72a56334c23290871fca124ca248cc917c24afc65e84d3195a3f5c66e8cdf07c2189c5358a6710fe1a54671930b199e4bb48f3809f036a04140ad4fe597c24afc65e84d31fae3374a248cc919be189c2498e5d0d4621fca534fd7995a3f5c65e8fe5222f4afc5f04fe597c232b47eb8cbd0c4e4b546648b1b019e03c49728f8c9e4b189c7924fd78c4e4b54664849309420f8444094d70d52334ca95859917c203c42328b1b019e3f5a269ccdf0696445c58d84d3295222046648c6919a6209c5f080f1102e3f92269d1170c4e3c9443f8ce319ba445c3138be1295a333ca8586a30ce203c4269550b97c2337c2498cdd0e662c6c1a584a10d2a15d466480f1019e46d47ca8cd3263e281c90a80531d3952b65f08cdf105a445c58d84930e66189c3cd933518b210849b351178c4e52b488b8cdca95b51246648cdf0c4e124c8da8cd30f2651cca53c58319c64c2c6675387887e32da8d0d1a12403107c65e515f834e457a8d0cb1b16fa31642239201234208fc24951a18796069c21c91312342338a900ccbd034e2c6c1e5861d19ae41f4900826119c54afe9c4844719be4afc66b94c9270b10dc62c52bf99be265c4c7916f257e08ac62c9515294e4cfe2188cb6a57f111c07e92bea3bf10fc671512b83624d2c1ce5121886232ea84bc5590ea13c965f08b1b0d4a19c48908cc89c3f08cc6418f250926333c7018cc896ff253c8ed879b0ab22dfa58bc40f195918b69c28be084c3069c130916f26662f82130cb1b198a263c58b8cd72256387c3168cdd04c2332258bcb1b198a072410b849323be069c0e48cbd248221fc84b89ed17c244fc66e857b162e33228efc447047d31568f58be0960706ec0db8cb718b2298c21c8cba8927124c6628b0317c2410458d8c550856316262ad21f208203c49c38c54a21f153499f4c55a95a487c65b8cc919ba134c0d88e752a592c0e66284931606542c8ef8c55221d4b9622492e4a21f189c90f80f11636443ca8c8cb90d46333c2a285930ea23372a8ccb1b243e332406786470d2a134c7c9854d1b36333a62acc552a15477ea8591df1979134e66e8b1b09a63322a85cbe1197a4afe62c921b886e4e22581ccc51606338c5f08ce1997a31645eec43b27112c0e90f8cc9042e32f45ee8b0318ab03f466f4bdd997a338410b921f024203c490d857b17ba159462a4bdd9f264194067831117b9486e66e921b199d33869eb887b0112338290dc54d23aa477e0448bdea3ab03ec1888e750bca475283ac95509ed410690f859523bd2da60db8b11821a08a23a8c79b0a6203ec95f4493892633122cfc59f0895124e5be8b69243e2c44249915b01e232f46648be11636033c1888f8c89272da43e1921f162232f4330866f17c2332466985a90c2205f48878695243604844428cdf2a1603f41e58c59190611046678cb70cf2152c0d5882f25a2402483a88cb119a0dec4bc873d0146410424985bf0ea23cf290dccc901e22c6c269c56509a5443e90f8cc927c603c48878b1a96d32f8466e8b1119be487c65e93d70b2621ec3c9921b16d20f2c62c940119a52da60448b68a4372df4671861d079620b42028a6514d2334c65d817d086632dc0d592d1119622944a78c8513ce) (ReplayFast.packedGroup 6 0x24e2253c6790a8e123c2d4866908ca251c4bc85e912ae25344b384a6849b093438989a480f720d403d920a8ea308a432d8c488b3f0c442cf4731835644c464288ca8c6720bc0d886328d1f24dc1e08f148c6727bc12791fe8c5b0c445bf91d28b3f0f0c0d5882f1c22167a2e8c82f07820c447ad91631c2915ce24785510f364a9494844d9823a4bda249c07f0e6615ac7ad89e313ca45741b18f1088f7135493a446b88ca43c218fc1fb0f2d01f68c394e50dd64b3a007c31f197a003c65b847b16fa01f46718cdf105a11ac65d8e1326d911ae900831f801e32dca89912084c311ec5be8be104c247ac62c4261801e32dc1308433197509865f0847b16fa24ac4c7894f19be01f493e8ce280fb4e1c007c47b16fa01f466b800f18aa316203ec31f001e316423d8b7d04c2124c66f80fd105e0f0c03e901320fe21fc4408ce319ba4a648bf407d99be0c7c0078c5904c203f423d8b7d0c3e19bca39807c863f003c62c847b16fa06ac1c68261063e08f466f8cbd17c2543c899861f0cde2584471431f801e316423d936a84c32c6c0078c5908f62df40d58cdf0786468465d923b14c6338c4718261119e44c203ed15f19c5003e0078cad1f9e11ec5be807d19ae06ac66f882f001e32b494a8cd30c3e19bc4b08965046a10bc2498c6919c6220466e8e1f269e2c6a03ec47b16fa003c65683bb035618b203dc91f063d003e5f0800f00f608c465e823319ae101465d873108f62df4495834b2816337a03dcbe108f62df403d8cd71256263c4a7807d243632f203dc00f08d62f843c98c6900f616645ee8cbc80f711ac007847b16fa06ac641849300f651b46348cdf085e220466786190c6617746648ce321263372248c1ab105e312c9238be288d72f8423d8b7d0356334c2d4807b19ae4de41e18cde80fb10842178f2480f72f840078c830926333c247867908d5003e66f847b16fa124466b86170cee2c6c0d58a6914ca20bc1e18495198a15cc66987610c42332433291290ac638044c789911a16449c9d0817112ae01f403d88110ba2118c5f080cf250605cc279863509b2003c4bc457388f62df42488cd7078606ac9bc8be089232c6c1a5847b16fa337c1e18573197a2f84347893709223374394c311089511ae23d8b7d19be0f0c30e882f035625f44bc88a513b644b4a138cfd08d6334a248c34b163615cc65e847b16fa337c1e18be10d1e101465d89f50c3a20bc0d584910ea21e94394897d296633123d2c67b0cf2338c3978cce8ea318dc49787308e531a3c4ac89f508f62df466f861d105e06ac31285930e52232c4bc85a90c6e334c497866f1f92338a394c47b16fa0f0c30e81ab225a0764669807915021d243b08fd109991a3e23d8b7d19be0f0c0d588cf226244b46628cd30c4a19bc4b04491963611ec5be8cdf078618740d5848d092227d4467913103b21ca46624491891a0d2c58d8be109223314347872980f24982347c34b163615cc65e8be1092233142c98625091a11ec5be8cdf0c3a06ac5348a650e520e4c62788cd0e5a1b7c386873d099210142318cbb0d1e1cc621d8ce2892311ec5be8cdf078618740d58a6914ca44c403f848f092223341c98c4f199e1cf439884a50d1e338c397c87b0f491a3e497862f10ae2164a72946b103515ce23d8b7d19be0f0c11a8493269e3374440803120fd134e2cc8792863f06ac18f89aa88f715cc62c872f197a108465d868f196e134c66b847b078a263c4a7920b085e338a397c68f196e11ec2698cd7078a1cbc671898f129e482c65d857327091cbe2b98c5908765452347c4d319ae15cc62c8cdf1f22134c66b872f163615cc62c856d0ad2155c66e8cc52286333a2b9c573196e134c66b847b0d1e32ec33188c323bd1a3e99f857397c207ec23d84d327fe335a23dc72f1636134c66b89dd18b215cc664856328d2263c23d8ccf1c0e2f8223dc68f1976134c66b872f1636277462c8573199251a44c7847b19c64a6465b8751083a09123a8c5731992134c66b872f1636277462c875128d2264444a8cd3131e11ec6719299196e2f848e2817122de338458c475193ba1d4462c447b93ba316423d875183f62f8223dc72f1636277462c84d319ae15cc6649469131e45bc66986230ea2331424b85af0c9e32dc3df81b1160648944c8889514d6299c10c80f70a862b2c5f08647232a471423d92b68d1f134c66b872f1636277462c8573199251a44c791db22de158c3328cd30ea2331431185af040a230c53191f919c632dc66784970c9d15ce6698751198a50645f08195195a4d9c4ee8c5919a61d446628be103f6134c66b8667283206340c981710ce611dc3978b1b14d6299c58b868f28c6263c063916f23b63f5c2c4857319ba333c07d933d25b206c46718435196d2c5e3978b1b09a6335c5358a670a8a15b42ab809319ba333c107920c93bb334c3a88cc50c4606dc5f08b17045a108465d8b7719922774a0c4b7783fe134c66b872f163651a44c88895238a10240b8945719592c5e65e8cd317c22ddc58b4fd7a4f2024a5bbc1b70ea22ddc66247518e5e2c6c2698cd70ea24e927e8cccf08c64a0c664475197c21d4462c8fd1197a486c5f04fd1836e188c210822d07ca32ec0f889dd832a27727e7d50919793e462198cbb28fa5432792ccbb2416338a3a8cbe10ea2263c7928cbb255a)) (q (ReplayFast.packedGroup 6 0xeec4e94a218356394250fc3c92381287633d90928b83183c2e040958022025250cc54b1981285e4168c849423153470c447f8ce611fa507c1b115a9282e3438c18940b19a49bd4a0381ce41724ffc61319a927f633791808a6721c48b0853293bf0a7c0f482a0938f010c98849b390c64ba216cc1cd0109092e377933904950b4e16982d91f111206339848092d340ac87e49319f023e1c1a88f7e8d67424435987c90f9a423a359d0690f8a419a18ac315234e23222abc2390c4e29e20c0c1a1005606e44f040cb8cd6032c0c0821483a7099c1f1829c823f2b942ab81d31492047c4cb898f22de44cc4b4464f87c61aca08fcae50aae292449881d3023e193c55f8a2d0c3a0f2c4b481fb08ba4fa49de919f15a5193e10b8a811565047e56d8acf15ca155c5248931042e009400f94c9023e2afca648a152992189c2d8845f13662dfc56e909706222b9c4df864f153526ce07d8019004a03b44d98acd0a9a033c7bb869f1ee926ce00c802501da285458c8acc92d310c454d493784ce4b7a498c41f03a524260d8897b10ef238c899484f90460e1240dc627047d1dce06681388e9f02c41bf8b12823702c408d8b128d2725944fa85728bbf20bc0d589788bbb281c1c085cc8b570dd41bb85d28aaf296c21b81d383a62a9a298c3e525d9115e2ac8530876753ec83443b181a23f6a1cbc17d2751098644085991165074e5728a49159e09840e986670c2a1554345898f129e0e5c573842d196d0e5e42d92a883a7074c56e426195b6074c56e826115a60ec45678cb704c20e5c516861d0cfe0fa422e85b100520094589866f10222bbc5738a8f04221e6c8ce83c3084e2a6a1d8ccb704c20e5c516845d085e296c5698b1310223aac2148a9a872f299c5694261803216dc01482610336074c65b8acf149228b40be83b116023c0456387330aa20e5c81a858f15990ec65678025003e28542ac83b1085e21fc52d811f01f63faa1d8cacf0d9e1b243e08ae70f3640e4807869f206d0986130866b1491098665b823b0b522b3c33c8a4903fe10b45738a8f0f364aa44f989f513ee25fc49d8967138e135c566921f28922b1c49b8a1483a70ec456d8693196e2b3c52483b3145a24ac1308acd0a92074a130c45d06aa102c53541d38cce264444a8409132626044ab898f03fe18543e1867908ae135c4fe81d312d213dc20586e704c2527c49885dd0b561d3c0c48773109226d44e894dd1035074e4c781ff03a647bc130c42d151d074e204861514fe034c1308993119e177c10981d313be01e41e18c2d15350ece50a8a490d2632dc567884f0cce18542ab868b131e45bc51683b315ce10bc52d484f9492102c9ea86930032007c204884f014e2a6c53f8c2d04c1213e204840b27aa2a6c53f8e3f04c11a4e524884f0d2632dc567842d19ae21dc417882d084a2a7243bc6670c2a2b04212887714ba2b2454e8a630a9e4bc243bc6670c2a216c9048a4d0a9e068a427c3b115b51a4e1d88adb159e285466b85570c2a1a4c333868b131e492c52d469396361854a238a30876332dc00c802511020ec411d88b3295216640768acd196e08ec5678cb7004a007c215811f14b6292458c8a14876332dc4408acf003200a41d88693047a4f8c2cc8c69033628b4662884f08562942427cac708ba151c232903302fa2922349c3b1196e2204567867917ba2dfc3498a171432288c51089ff03fe19b4217823509ae28bc634885b144a16a42328be08d272f7400c801f014e2dfc01280ed076232dc44083e90d26213c11a8a31140a29343d2887714a1213e00c801f014e1174014802518d2066c4278a3b146a280c232807f1e75213e4278b4512122b12427c45d02fa401c7bc8465019e283a349ca4f1586284411a8eea876332dc5678a1f089a08f45ee83e91102085c5bf887713660064014819b004a0844102867f0da616c422f801f109e10a45778693076224b458e8a1d2422238439e8a0b147628f49968a349417461c539484f8da61b0441180190052066c00f80a707d211741a48a0b125a238c58e8981143a213c7af8a0f158a250c51d484f803200a4012801f109e28cc5468a8a90ef009401482110cfe11842d8845f003e187c3378aef0852071c43b4a1f996e22046348ef9196d282e5318a1f0766282a670c88128a5337e86882cf214d337686582cf2141335e2158cb699a719bc7e44ccf845606dc8dc494b8356252a664c3bf226133165668a5b197708cc9ed4b7f88ba0064230802516fd32de55f840514910d562c880e706a92bc63398af0995b16243c294ca98b308cca364c558b3208cc3c94c4981622f0c58949378ab21864399848f126d2dfe338858d0a322dfc28d4be1a6524a0a5eec45d08be4e025bfc78501d52df63058e36943b28742048a1694e7102453943b3840a0eca525ca4b1f390da673f836906be39fa5bbc23708a92c6e10281ff14612c6607d9526962f069c7e64a8f90b62b9a546ca8f14161e945464b0383564c949054acb90b61e6c4364a8184860222534c6230b99299e3378af094cb53dca7c49dd83f64b4c99949ab8ce21a824d2c1a7257125f60a780f092c31e0c723495b8146056a4a6c1952831251ea798f94926f4bac8f8452f891e119426b8e9f23fa14ba48fc95b09e51e960ff861b08ca033c0be89c88f2f06548dd45e98cce) (q (ReplayFast.packedGroup 6 0xcc06c88ed121a23cc45688eb065a15140a182931d9e035c0a48e3b00b604a4040861b052200e4754429180820afc12d8def0b4e1dfc38b871504f20c5c0d58979138a487417641499bfa050c1498ecf01ae1f9c25080870a6e05242d140d79bfa050c14980d71d9d050e6fe803301b223cc456802d1d860c1c71d81431c4204bc041805d1d520d841488ece828737f401980d911e622b41838e3b010e050c1d68ecf05b210543f393d8882b3b3c6fe80d780660364475832d005a3b0c06b8ed485b3010415f82d8875b00cc06c88f3115a0c1c71d88f5131a23ac19686e30d5e3b541828bd91d510d8675e8041057e38841828ed50f9a513a149c04104b60ae414982ee829305247344087810e37f216cc4e90a12092c76341a98d3e3b72043cebd05b2021a06bc00b0351021e01980d911ea2634479896d115a22e4475832d0d0e010415f8def0ca6169c2d786450bd63b2c3508135010e3b3c1b084a1095e3b1c37a902f0906013c274851f1c421fac78e80d70e0e1c7c003827d1d510d860168ec3026a00cc06c88f3115a020c02e81a985223aa2043c13500661b8c3eb84b3060e1cdc39d856f0106021c2b887090e1a1c2c30e84d7035225ec4b2853485b30b6476e42938b5e12842588ec70a0e4b8206cc041057e447c06c86ed0dc60d2c76c82931d9d0c4e38c825e85b31a7c73442b98b5e0d82149c5b30b5e293a030c1e91cd1010675e82cf001d00e601682911d8500b60168ea91d7a11241678041007223b448680610625098e0548e6884bf16cc2d886f1268502a665e807388a23b72030cebd00c20c0471d406182520a4c6fe40399d7a0b3c1ad80d904be00e43748ed280833af4167844906b63b3c371825f11da243402080731da5010601c80611cd100e62d7804100723b1c1f58e2080c300b475484151bfa01b475e835b059e3b3c371825f11ea26341d688f3117209542d885af0b6a01840248263098241dc1f5802b1d9613a471080a90266035a030c02d1d5210546fe806d1d7a0d6c1678ecf0dc6097c47988b9089209541db825b0b6216bc2da8ec700c2388417592411dba026c0f282b90056394c16c80a9231101860168ea904aa01a4021814b151e394c25184a1095a3b2c28780611db9128e75e835b059e1b8c12f88f30a4a00b475482550b6616c4251827b1daa3b643929344882b0edc12d8079054d0d8625084b109663b1ca3a8eca860f016c094808285b313a427684ef1d963b4c0a8869f0fde1692131c0490b5e4bf493884891db213a437d88471da61f4c3ba8734815f0c1476a40618ca617d434f859d0fd21692029c5af009e40bca8184a11d9604d4043402d86b616bc01688f3115a014c37786e90dda1b8c7638ed31db23b3c1f594411c4237f401c805d0dfe020c04084a1039a02bc729405385b23884183838f1d820964029806904c5014e73482d91c42014c021802d1c760c1c1c78ec10b660e342da834511d60cb41db825b0b5e2a3c3bf870f25be3b3a029c02d00a63b1c0208e3b00c20b6471088f3115a37f41b081291d790d861b08a8b01010c1e01688eb065a232413c871300c23b541838e3a85b300b4478892704b6031c16d82d9071a39a456185af079a0724175924085b339a413183b704b610542da85b305b23b041a2838b008a16bc546441584b600b413188f105b60b6476087770b6616d43e88ab31ca60e34109834907d22b0c20a4ab384b600b413188f1124e0b6c16c8ec1018e16bc3e88e5304262acc7348ac11587112475e4ac1876e096c1e681c91bee4902559c5b317aa106c17947d18b5e16d4022837903410b6613b83b70cae19542d785b50bee17e418e838f076a0ffc16c8e53008a066c0f28e688e730114a4442d98b6a05c41098d0717c9098e13b83b704b60a72029c8f5131a23cc456825b0b5e16d41318e210072014c16d82d9156637f216cc5b30b5e5104767870f15823b2c16c84a10e6e1ce43e888471da6396476c42d98ca616bc32282d8958316bc26084850a0e0bcc0074ab380ba1bfc1b080811ca607240cd40538092014c6fe8e5300ba0d8437fc12f1d790b6608c848484c723d44c688f3115a16bc02786ff1d96098c7679441205e37f4250803300ba021416c8a8b83922a2c72946ff809e16bca8185091d9e1bfc242870f1db21284423873884c716bc1f58ed3009e1c3c3e887370e6a128442392fd1db100b601685af0dde1ba47638ed307d6388416d9454805b098c0168033007a37f47298a9d951e39a2034c0430b6216d405a8068951f16bc2da8a8d83ca066a545c5af0b6a392a3cfc5eb1cf50d860198361039a1e7c131499ba9b2263a3d0c7131e36266c3d04a7f94fe2a2c16b82c31f6d2a2e16a8a7f94fe0b841668fae94ff3f1416590ce94e73d74257910494d7191c29d4a5d9afa11946ca4369a9720da2528cd1508ca3412527c6f31051262e783835d06b60d7c80c43f987f2262a1d2c839074929360b4819a8ee737fc7df4367861e1dca01fc03f06cd248e30a89228497010412541d58c3a075244dc6eb11350a0e048828282a708dc0a94a3d8c225392373c61f294513ae37384ea947719945be4a3585ca46b2519c44f2a0928c63089186945f138ca5b427b8dd609ea512c6672929288e587811e89cf030c27346b9962a047a2f2c5e50d71274e30c8f508777) (ReplayFast.packedGroup 6 0x2e8a01ccebd1d86112400385af07d63b1c01b8e530bf217ac76c803f0b761bac5cf805303e500de729802d1d2600bc2d785f90bd6111c01b8ec300720ddc76c803f00923b1c2dd86eb00a607cc5da4053800e00bc1a5802d1d26094c0348299051638ec7678ea9108e37e4a7f881c809300b4749802f06ee3b64003834b1d7a16cc2d785b51dea0fac27485091da63b2c16b86e50faa1de44da89b7124a1ddc20b83e906920e341e6403f9db23b0c0038ebd005a3a4c12985af039a37f47348069029638ec01f8ec7232651042608ecf1d96211c0968b4c807f3b640168e93005e3af401f8ed305ae0106133800e807f3af40168e9304a6001c0e68dfd00d238ec734814b0b5e16ec5a2812d1d960724017834b05d2143c14c92811d9e1284423803e807300dc01785b30b5e24b201bc5af2025001e01b80071d7a388416a802f005a3a4c2d7826720260a2c14c8ec31d9e00e4729821300820ddc76c884717bd01067548ec30bee17e476083b5071e2f5a01ccecf1d523b0c0168e930bee17e41c083751db23b041da8847071e32d201bc007088e3af471082d5005e00b474985af0bf217ac133901304da00dc01c80a903e900e62d785b5033500de6fe8ebd1d86388416a802f005a3a4c2fc85eb1ca607cc10981cd16a5001e017802d1d2609b42d785b5000e066c75e8e2105aa00bc0168e93007200b474982950b5e00b47498e531c42084c017836f1d820df476c889b1d8e3bd4274919302c2094401b80071d7a0b541298dfd025e036c4588049008239a2024cebd1c4237f40978e3b00b602ac4468a010b16055a020c5b10b6a0894a08823e800f3af471082d5005e0d2c0168e93039201047298037042601241b78ec1030a231c45b88ab00c237f409780d5000e0202024ce211d7a0b54017802d00723a4a020ce21005a3a4c0178ebd05aa0dec01ccec30892099c65e402f805a3a4c2d785b5207e16d42d986550cae00bc1ff8345071a0e8420e83af1d5200e47108ebd1d861124729835d04262fa201ccebd1d8611240168e9327563b4c16b803905323b3c3e9870f062900e60168e93009a3af476184490b5e16d46fe8039033e394c0e6835d170900e62d785b50bf217ac0d081f2805f16cc2da834700720e3402480531d860ea47548e211d7a00b47498297052a3b3c6fe812f005e0102029ce211d8200b474985f70bf20edc1a683b500da0a2c6fe40499d8200b474985f70bf201246fe80531d860ed41a6828d015d014e0168e9327563b4c1c68ebd052e0ea47678ea90fa61b7415c805d0e1e517491b40398b6616d41a38ec1005a3a4c2d78039069a0d5c0298ec2807316cc2da83471d8200e47108049005a3a4c0398ec3052e02ba039cebd089201240168e93015e0a34754838f19ca01cc73440af9bfa00b47498ecf05723414043c5af0bea17ac26784d10a123bd2024cebd005a3a4c9d58ed305ae0a6476787d300923b0c224828b1d521c3c1c78314809300b414a8e92807316cc2da83471d8200b474980391bfa0a2c14a8ea91d860e3c1a687391ca6084c5f240398b6616d41a38ec1005a3a4c01c8ea900920a24036c079005a3a4c2fc85eb1d8601b472981f3042607345aa406d8b5e16d481f4049805a3a4c1a682891d8500e60178ebd025e0b5406385b30b6a0d1c7608039071e01247614053a81a3b62024c079005a3a4c2d785f50bd601240298ef5232648bca4284d080a73b3c387805d1d8e12c40418e91114d012601682971d2500e60168e9300823b3c01c82971d85010602e802d1d2616bc91b88ff115a020c25084b123263b1a01ccebd005a3a4c2d785b50bf217ac224834d194a2c7c67282690a62067c5c081cd1ca500ce205800e805b00b40298e52805b00b47618033008238ec01e80391d9e0364475832d1bf20a3c7544041807a00e476786e3006601040168ec304b617d42f58f33009239a40f48ebd01b223d44c682eb008601a495882550942318c75486af05b2035c76a87c303524f62024c03300da3b6401e85af00924bf425080391d9e1b8c75e80d911ea05244c68ea90d5e02ba036c033010e01b40a28e68818b012483b406d810e010415f803d00723b3c371836d04ca23cc292803300da3b1c13d84ad1d960544734406d8066010432b86530b6216d402481491d5209540368e090189021e02082bf007a00e476786e306da09940438ec702863aa40a4c0391d9e1c3c019804911ea2634475832d0082096c2d78ebd0efe38ec0a484890942130406b87d71d95052636186fb00d20bba0a1c033005a0a3c76140d78dc61c3c39b408780820afc01e80391d9e1b8c1b6826511e61494475832d006600b4761825b04f612841478ea90e1e1dfc71d80872562010c1754087805a3b0c019828f0072096c4ef8e6880a700cc0228a9c807300cc016829b1d8500ce75e8dfd0066010415f80d911da243401c8ecb026a014c76a87cf062d014e6fe80391d9600cc06c88f5131a23cc45680531d9e1b8c3eb84b30e6e0c1c3878e3b060a3aa2029cdfd00723b2c09a803301b223cc45685af0e32014c12f8255002e3aa402e8083094212bc8178ec680a737f401c8ecb026a00cc06c88ed121a23cc4568525010e010415f825b0b5e17d42f58ed305de13ac3ea8ec706361bd40278053088e122495181c901ce092473440399bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e7a3c3c23d05b21dfc33791b727f61bbca10477f8f26160c337861f27f616bc33f8605a33205e412f80b1056f2c4c366880504c5077e11e866f236e4fec30f82d928e61e4c2a2858309c6072c1a58775144616bc33f85310e4a06043028193041e3adc0ef919904be3aeca8086bf0d8e201c15b9158830314c41f28725036a064c0c044e385b219bc8db823d07d21e4c2c1947327f6138c11e91b722b6187c3c9947305b215142c1840903951dd63618f0d0505072e6b98d5d1ade359c6b1882d0c321ccc349930b091e287449d885303962e6a377c61f1d0e36ec14144e3988e31046108c051852286461843d18c4e08bc0db81ee875319c434043939546291c2028aba86a302c4147c50913d9082e6bb8cfe83871a141a2834125b6203410540ab8b0a043c1a892070eea1f1c1e8828f03860e4ca0787b7021e16140ab8351238614fc5bd84e301c61e4435f80af01561be41d4834506a50e4e78687868387161408783510f8e0a3c3ba8c8303860edc1c98a750dde052c0fe872d088629dc4918a828ddf095c9e282eb14bd0e4e2c2810f06a21f1c14781c3240e1dd411883e7021e16141a8940f02ae1f1c14781c3086612f41d486ef05410a3e12993ab281e055a0e1c7c7021e0d4414781c307260a7c14e87df281e26bc3008df087270a04147c10f0f8e1dd4118920706a21614641839304aa503c0ab82a71bea1f7c3a491c30a7e26bc5bd86470bde038ca09877f086e0bdc357828e87270a7c14e872d00f2503c5368a770726286a1e8c19907a2012c0ab47c78b0a1dd41188c8308861edc44387f68f0f096412983528eff2fa45c28cf719f633d484d8cf88ef3156ca1d477786a2503c0ad47758f6e043c2c2853f135e196ca1f473b8c960ffa39cc739059e50aa39cd0b505aa3ea2371ccdd05921b8a39ac80310811c9611b83e525dd1c661ef93aa8e2b004400d80f28e1b0b247a7470ba30637e2383c5ef0be21caa37fcf7d1e5207347de435188c20d42374cfbf05964322254c6e909524352377c7df06111ba616182d51f751b8e66e82c321591b7636e82c9059e413236ed03d058640ea357c949275e0b0c85b465588be118429d811e8c8b191432a82c305ae429232ad0b1059a4272322c2cf05ba38322fec337278117de2058b8285bf02e416f45b181720af22d3c0b92175168e29b87f68b3b095c29b45718c3a119a2b7c56f218e0b3c84f456f85920b0c855435188be0d4408f45378f6e047c2fe453583f6069c4ea94dc8a4b008c57944ef946222d49ee44eb8cf23c62267d0d305aa0b0c7dc44a985963f2a251c4a31c4e0b2c75f44a385860b54711449980420054079433d8daa20e4015833d101d0d462c2853c804f005c01381a085bf010c07942d3a9f64162168c2df05a6410c1688f9685bf40f416f8f8c858b0b14811902906a240921a7c34f203e43741ac90d6869f1264810834f21b112661b283512039120e83e8b54882f00540b68498882b008400a80ea87d7004c67843d183ca01140cc43ad8d7a1afc91a82bc87471edc9b0438d80620a9a1bdc13502524bd21b6c6bb24a5098e131944b279d0d864178890868f07c418dc1b51a0d0c5e806900f0f8a402a18ac2b913e90c4e01090ae860f0d2c0184305837212a2178c98f28d10b6611e946c8573233c510817103a90aa62008c0285271f1c3e79068852306745268384851f329c2028bd485130f8ca69428396263d9c90a427b8672203a135c82114e109965d98baf0c1618445dc426380264a220efc09f05420a9c0ef807484bf38d475c421384260da212dc03108a9084e0f3835283530f643a3419f8f7e244a0cdc3c902fe205c8184151a6322f4a043c151010e10b4609418590fe39720bbc6f50de6281a0a8c08710c205442168d5682a310240a841619a9a15b45964151810e10b467f41498cce2652043c861010e35da0a1c3cb1719036e117945281b346ac0f740d785d603569e2800e815f1bf41d140ab8dfa1be44c540a984d60bac176878701d9021e43081768103027c15340738aea1374953922880db08e497740698b0649a2030c3d703e5016e1d0834880a71304938404985ea003a01fc75724dd00e6178800e806f08940a2823e805f0a0c015402d8d3e221a003c02d1d2600bc133802d1d2600bc01b83811db20dd4760880106f63b0c003834b04a616bc01f83eb1d8e1bac01c806905320a2c71d8ecf1d5237e442388f91342206201ccdfd005a3a4c017803707023b6400385af007e0fac76386eb08b209bc1ba8ec1100209441bd8ec304a600e44238ecf1dba0a3418987eb1d523b543c5871300161d348be4039807201242058c42809300b4749802f006e3af41bd8ec30892098a01fcebd1da60b5c0074039805a3a4c017803706ea3b041bd8ec30caa195c1ff85f70bf200e414691491d520e3c69540399d7a00b4749802f006e0dec761844907023b641ba8ec11002001c026834b0b5e16d476786df108e2064154892907a100de75e80371da60b5c0168e93008200ba01bc0371ca6001c017802d1d26195c32a85af05d20fac763803906de0df414a82971d820ffc76c8dfd1d9e021c44d85bb0962321c6ac4039805a3a4c01b802f1d7a17dc2fc8ec3089200e41bb8ec1007e0a2c75483b5071e34ea01fce53006e3af476184490bf217ac6fe81f3039a) (ReplayFast.packedGroup 6 0x7ec41781ab081e0804897439b84ce0e2418e925d07351f3e6ef8bb5115622c46a384050f9e101421b8d688f9f20bc0d587cf081e488a459c217047e0222458c431113522ae0c28d94913735a44558185830a30da130c23704c118163d582ec89b7099c750826589b60bb20c2c41f030906e60dc81f4830b10ac6b488ed116209940c28dbd0c0a22d411d8881116616645a2889b04ca10247b48c66916b181443488b51bad22e611b8f68916310ac6b48c97030a36f430288b1168a482447682651bae226e956824f11ae226c6a348b19bb635a464b860504ca08dc0c288b10e8636f445882371bbe36bc50c8dc90b06027c93448b1a412375a44dd4d1172d1d0e07f90408c0b10b46f1426584ca30da1f6c7830e861fea18ac0cf0cda135c703907484cb107c5da8265085e0c546b48d471bc610249058d1513ea2604467840b0c090c562138265976a22c447681851b7a19b4132889b062a23c45a28d691bc6325c6ef8d4711721cbc0d383c3105e238c6e4891b162e0fb41cc48f184ca0c5444081851b7a08f42cc93e3211a378c3978dc90a8e36ba18ac89b04ca06146de8de310fe23c45a28ddb192e0c540d38e75033e3722478c265047a4f8c6b48ddb1bbe351c6d788b9105e4c5ca5548ed83f607fc63c489b913622c64788d68913710a46f14265883e0992436c2670e823342132cd69186e375c132842d084a10ac44d46059bbe003c3028d468a6703ec2478553266d061620f8184862b0c546ed4185830a35a20a9c0f702a506160c2842d11d619c429994490c4e08ec5a292d50d4637742ba8dd91b8a20b4965842b192514ce47581850a6652a46ed453391d608d429988fb11d6061411a8533116222042c68447081649043c287f70f2a325c42d886d13f2227c4de8bb491632ec464981a724763762299c8eb046a10b45db8c99034e23ca18acbb51bbe36bc9a78d46830b0c5447586712892189c11d86a3243e15d421281851bc606145a288b10a6649f44fc889f085622e2299cd451bc236b46e388350f3614cc07d842b19290c56216831491d723ac6eb43159bc6404c47a842508560c545b6824f17210c5618a824f034e48ec6a2431598e623b418a8c9491f723ec5b048f1992e069c47848fb979e231461a48f591ea23ec4758d1119ce345c5c3920b106a27d44fc8981113e26f46338235243e340ca558d1291eb23d447dc409186d23d668b8b8711ea109c63348f5834e48ec68948f39bc623c691d8dde91db4fcc63948eb8fd230da31ac6150c6917669a6891c8baf4ab44c7891d0bb2175c91c48c9881233e23f4c8c911561fa2464c8c9085e1fa4464843f1bbe265c4c7916f117123263f488b51bc6109c6a386671376377a463c99f14c522e66a38a63192d22de88d8848916b378c9048c969137226c63992091a9122c642d8de2915710146ca489b8cce1a344c7916f129e298c9f947e9986e1fa46b4488d8b22022a3f4c7e9107310dc64b481d8822003a3c0c77b0f01026e04d829c90070f8c3fec26703a6277c0f289368fd310c46a3913322de263c4cb8dde8a87150c08f47e78b123d023f2d19314051f66158800e8fab039c9ef47d181be47ea3e7d133192d1f1e41793828eff20bc49589931302185c3bf47878a120bd2005c92f11f607641ce81730732215c789800a8eff4ff41e1933b18951dd630b892f077e06040d589f513f2233c4eb81d9026a0caa302cc4b0c0a2f8a31ac91d12e61ca2302c72d2491138e1198f610b32192c35485f316210b663db8912856f4dd45f14201880a488a0e5c1b10402266c4cb419987824be20c0c92f077e1ff206ec2f505d636ec3c44075839619bc8db823d28e61e4c2c182d90c3e4fec2d7867f006203740b281810352485414186bf02ee0e343f2829f033201d20d4c16510423acc7534181847a4fec30f866f05b203740b291b7039600c4a3987930b0616bc33f80b11626207c75384250302066621581dc830301d4a38829e82cb46642ee40dd835208f49fd82d90c3e19bc0e58031236e09742718eb501ba51cc3c985830b5e19fc0c0829f056e01d40b2819880eb01d43918840856f187c33784e31d6a16bc33f86bf0d9a0a0c9898262830308f43c993fb05b2187c33781cb006246dc12e84e31d6a03742c185af0cfe466415b825e81bb0b6411e93fb29ae08f49fd82d90cde46dc12e87751446187c29883e5013e06d404084e3134606048cc80dd1891138e0bc92bc835308f49fd82d90cde46dc12e87930b06187c2d7867f1a6618140d4425d8cde187c98f81770505077e96086352589072e1a5823d0f26160c33791b728e60b649fd81cb1b6a37b46f48dc11ba2077c5df861b04ba353c41a87ce84bb097421e8c9e84bb08f43c993fb1b6a19bc8db8de90b063744a398ded05b2370470183d912ce27dc377825d0e5a2b2c6b8877f0f0e0a9c00787c70dcd097611e94731bda1e4c2c18dd127f636d45df861b05b2370433791b71bd2069c50e88331062151470191db138a135c3cd848f15c62b7c223812104ba1f620efc23d0cde46dc0e58de928e637b416c8dc10f26160c6e893fb1b6a187ca1a91511a9d072e11e866f236e4fec30f82d928e61e4c2a2858309c6072c1a586ef03be1dfca1081df001e08f416c834b0efe19bc8db93fb0dde1f1c4fe8f9e8f9f06ac50e47c798be)) (q (ReplayFast.packedGroup 6 0x1bbc03e800f1f3e098e9178c4880fb19bc30f867f0b5e0ac483882ef04be26b4366886304c5002e03e800b1bbd193e0d88e052265130e41b89b880172c04005448190424fd2005c4810242002c32784c30eaa20744ea8a1b193e37040ca9133016223842318957250637440b180b10cde187c23e89fd18ca1c9a3aac00b0c9e20744ea8a1b032a02c43a5c2b105f21454715464f890204840058447047e1e4c63484c3276a1d2c327881d13aa286c64f8de91b8227742c987ef02e22b0475a474b801616346f4864f91a60c4464f89b72985130e4698d4e89032c04240800b09862d34269c23909a5130e24088d30016111c8fa887b143620744ea8d4f193e2b845728b4d136e37b4158871703f63a2c507912b072b1e5442a831d04ee0e541ff448189022d344ea800b0cde187c33f8a1b103a2b8457282b11c562b8c5298dbb01c60834a21806528223ab2240c9d5169a111c005861f125a0ea621c888482ef05dc3a54373832e12020fbc1f71595042e2c7866f0b5e13741d4810b041a1f443aa80648017002c4ea40d9845606dc08089e10c4606542e780d906e63d92177d41302f20bba049c4e1283211dc2c4818d0125002e0058a1a8213135c567400b8016111c21b8a4f0fd206540848245242637943338d4f193e4d6c9978b4d0c26158c5878db4821310c4527800b086e1b6c3278de50cce353c40e87d5193e4d6c38b932f15ca2b846e086130f2a151408485491b6a130c6e84b0fa8323702527c4391bd91fa603e87e91ba903660db822b020203621cec6c10da60e724dbcbbf077e353a478cbbf23d6327a327cde900fa20e40058b0111e2286c0dd8623088e0654909864f048923c64ea8a1b1602293c0058de50cce23c464f8ded1a9e4edc5a648f1903a2b9457088f091a710c44ea400b93aa10e45808de50016234c58084391bca002c8f589b680172efc1a583e9086247ac63a800b19412c0621b89d495c7099c06e4a9f953e326a56ac11f0b0a1952567c54724e92b161278d6a8327064c2404a9f921a0fa45b88c770016328a50cc17127dd267e2b0899e88e71024691400b9256264c467898f129e246430b8835077e06ac0058a18815711cc0554a9384562da2529c5af1b7646ca29ec53d023d28661df93d0906315140ab47ffa3621e2a3f2c5992a211bae4c686a28a5f18342a3852e8d93189c5294107820e2b8a29cc355243e1f9203eca1b13aa19ac29c8ac5103a10c415881fb00fa16dc6a7929911ae0f8c715826705f247843d54539959e275204cc67111d501f61a5807d177e2b140fd80990cd605f44a181a727ba277447088e3112a1cf446780cb147a3d243758471128214e440c87ff1062538203ec07d0d922864202843d18f501f61a58ac508622efc03e8d4e94a71664436d2030d45026650d8b4d103a02644ea8ad514460e9615886db07c62a3204cc405103a0e942db886d17324fa4a0084ef1a520edc408809890db0ac42188ad514461b245c98a93280213bc1db881110da0cd426246c9958a0d2c03e8bbe874b2b1456a8b0f0c4e08e458082392892288c3648437087a04346418a9f1ada358469494831aca16541d246c994a61b22587c34b162210dc2188b0e96232e6463d807d087a34a2587cb6f00fa31d212acd2103160f8c04f91e704aa37cc0ad811f28212b8e11c81b70202320c08f8ae2960b0f8c04f92dc960316643519203193d0e96a1a8d5a80e71e14338858d0376189c33f8e3d185a38fc3a2873f28820244039849f0a32194c26f83a50c0d2bce3db864095df19e49804ae3a35600ac0c883d095bf39940554ad593aa10c46f28ac50c1627546a78c53159f10dc64f47538ea60e12564c889157901f6202807c958b293c6f64ac38c524c72084c1092822382413893988fab1e143ea48cd98a651321cec53708c24dbc08f4397a4b636da03ec67b0c2216a4a9081ab072e0efc41a850d11962334467897908b21bac48c894f0e7a0e74a16807d07312b06158827105d91c5e41a935080fb1c5c03e4ab3880a31fa54ec2f705392a3e58f824f16092a3604f825510d902661338c2d1dae026414840738ce201ca4e6d46524d521c613384c50ea7478c1c146418aea20aa0b1c267273101f640086110cf619ac2d4807d103221644e6887111aa1d4c15781630c8103961cb83bf01c92a2e2028d2a9507103c6914a77880a35ca12ac25504a60a72484c8350cf6242253acbc127d2328a1cbc611072d29c621b8ca294db21ec7a64a5f8c1a50c2527c43913a91b261f1806d04ce1b043648b010e96020250ec5bb09f12416247854712090a260c882889437103c68f4a19880a34a2500c575245127562028d70936f103c63548d3881e2e2a286c66b225a234c51e43158a9a0c5227fc4ff0a1a197a3dcc7bf023e1ee24d1c40f164d2686223840f0415266e2078cec931b192c1144973880a2cca4b6cd671aba369c6b14965880a35aa4a4c4051add24b62c789aa9253103c6364925881e346a48ec4311a9524362028c7c91f710145cd48f5881e2e32475c58d167522c63c287f48fe71fd434f87f29073376c41c8dde80db099c1f1823900da027c3a091e70316517a41cc8b10f9e23ac44d88ab10720614a648b45062226fc6a348f3880a35a2478c2b10db60f8c43648ed80f205c496b48b585020f7404f82a48403) (q (ReplayFast.packedGroup 6 0x121e2db908087530f8c8ab431f8cf6505a168c56b13a5051e1ef8e44828718742ef413d937e002a03ec5531349015e11e8742800b01f402b800b088e04f400280fd121904f600280570f26111c63485990279001603e800512e501f6218800500ae002c223807d07820f2c0a18b0701fa20dc44b8b6a82870f2c1e083b70f26187c2238143036e52d496e8797028e0c7a0a1cc690f262bac21d8f3080fb015c6348447086e01f40a184d30751050e00280570cde002c4d18b2d1616173c0ca91331022238c4c08f1f0c32332c59f407d886e015c63484470752001402b8c690f26166443d8b0b15da149c5a7400580ae001403e921302862682107c3c1151501f60a1807d00160b442028949121a083c69542d1888e015c634807d027b110c44240058016050c00283cb11f500160a1844700ae31a4005807d110a1e4c2a2866f0c3e001416884051292358c18880cf027a357465c8d6723aa0cc6221890c827b01fc42988bd027900160a1844700ae31a4005807d110a487c1688331088210144a4890d000a3572198c00b066210146ae934f1a550cc603e894885a3050c47d420f862226fa0a1c44700ae31a41d4807d8242015c63487930cde187c96a85930fde01f40b28143041b19bc30f82f505da076e05c847c8287003c07882d080fb268402b8c690f2621ec2c08593086e10c4005892903f6103c5418d051a1a33b430c953080af01f40a184d300ae08344b940578286015c0ca80b10cde173c41088110016076c03e861f041e083419883c1151601846548b79090e002c41684051aba186426389cb13b622dc40e44c781ee03ec97b8d6686630834107814300ae065405881db14ce01f430f8405154620741f1826728a20c745078d2b037618ac84a833105121e1401582b305d9083e0a1822f121a08360a1866f00ae173c0ca80b100fa20741f1874b098e058a02bc14300fa134c4d189a10016103c02b83c11125015e2078893103a076c2cf840f03f6002c416814300fa19bc72a92990362193c745898111ae0c74317885505620ffc32d820f041a015c408921502e2277410a84f31a11015e53d866f0c3e3c7c42586190e5a341402b8593014a0c94268459f8b3e050a263d31b13f9076e0ed8a770286131c0ca80b103b608bc651800b103a1a3c1db83c11aa20cbc718468f801610c49e38d510c9e0c7477b44f3818e23aa1cac7850fe5050e0058143072a13cc47d83cb0a4e2432279c143080a13cc21e8d2a89e7050c1198395001601f447d840516660f2c337861f29d206ac34788db13ea2564225892f0c7e18bc31d869309e6358a349c61d079620b426c87611ace1cc46ae43958286076c53b414380160e541e586930a4e10dc0a184f9886231da0a1c447086e08fc03e91f500160e541e586930a4e050c337861f29d227d44ac892f103a18bc31d87d5191e38ac13381630ed21fac063814b09f20a9c231874e89e7033c8e2817101624854231881109e604d46274731891e1cc2349c39503b610dc65186930eab10c46a846938cde187c00594e910ed0e560a181db0016111c5e08437047e2dc41ca83c108622e521cac1fb001620b45168a29103a10c41588b951d161c5c89583950c9d050e4d0800b03b6050c21b88f5150624a4293c00b0c3a07ec76f8811298a4ef2263c1db1505050e1e381428983187439844bb8a4e1e820edc07d0cde187c5368cd303b6059425d85cf032a207ca5289ad00c2005421c834907c60e0a25dc07d088e21ec22191f483b710e44d041a992d6042203ec61f0016111c03e8239045e06a40ed88851bd62d2c64e840f1a3a065425d80611a9a0f04895881d04ee074a030c1bb00c112ee058846313da151430f807909821b9c6d98bdb0c32373c247924b27c9076e0d48439129106a603e822f047219bc30f800b088e1fa444289ed03b612ec18884c70b9e065440880b10d2626fc6a890971a8649ac5ed83e303511a4e18893c7194631dc1e0862d22ca324430c926b1919131e3378239045e12ec1888755001512ee0058b4f16162cb44d19299078226fc38b85cf13b61f3494241db888e002c3f4888513da151403e822f047219bc30f81bb098e0c4434981fb10c6173c0ca83d7102202c40f9846300f213043738bdb03b6425c25d8daa83b736dc0ed8dd290c710c44d04693837627b42a2800b0cde187c65189290b9e06541eb8811016207cc23184c10dce32345ed94370d263242263c1bb13da1514005866f0c3e2d3c26385cf032a2de41448811104202c459f848708c650dc5ed86931685131e21884c6906f0f041e38c5c83b703eca1b81da89771ccc30c94370976238c8ae91e513c621223f4c00b00fa08bc11c843f0fd20c4421c890d137e2a2a3f4c43912e51d562cf89bf1335167e1178928898f2ccc2008b26863f0f041e38b1e80fb01f44a4807d11f6002c2238755110a01f433784051ae6131c18f8d2b0b3e2cca263c00b079627b43378d73105a0c7c5998493103a26842638d5c863f002c119949718fa0c7c6ae47558eaa111c0908443047d1d5603e88fb00fa1d5403e8405001631f410087d1887e34aa3aac23312e51c9e695913318f90bbe3b08c8c80fb111c21c807d086e08fa03ec447110a27b4337861f125a525c2c1814f00fa0594177878f0ddf3e7c00742ef8cde187c06e407d8cde) (ReplayFast.packedGroup 6 0x2043ef8ad486470ab41038189000a111c12283e30872221c55e42ad880a103c67984310112167c4c7916f081e0ab48998cec855b081c4944089831202240028965124a20745a48adb074902261038005088e0484122800b0112001464d820783120c8c15684370b3e264c4c0898f129e002c33389390c2a20b44348005088e221c4d08411103a2a8455283e304ce10f469583c1125e3c7c42890bf299a216442b86ed07221c249c8402f9526081c086822b036e04043a191e70bde00ba191c44310a50c564089326855b10dc0028964850b1ed43c2928c849b03c43398cee83eb099c4ef41af878218d20c4c8fb086206bc21b8189001618544668b70835f00145dd41898312002c0028447042e2a020d6c0e70645062647d8bc108762dc209ec447273e11b207cc66b0cda36f2072c3e310e102d62a887330ae501ce88592ff1fbd019e938951b07a100b60528c2c800b00140058447016a00b4a6487cf10ee03e447d402d805a03e44b9402d816a039443b806703f6103c002881d01f200b4188840517362a8c6798aa71ade0f5c71e80731c7e358c6ae8a5f02e224da016c0f9027a02d4072881d10ee019c434840f000a111c2028b9b154633cc5538e3d185a5104052802d0ce201cc442928728a607944b4402d9aba358c772855f20c643c401690ec81f310c403340e5800a019c20284311ad1019e09e80b503f6002c4168005088e019ca6480e480cf019c545813d016a002c0fd800500ce351c3358b2d103a183c54a8a9b081e33b454c8a97031221a422382b1035a03e41db81631c56099c06387ab02e2085446b88db13b2272c47b879501ee03ec43883091a860cdc1bc8285228a258478e8885290d06b65968d4703f60c446a683e302c638ac13383a90ed21e143d580ed1a8205c405d831514be350c6cd8d3e81f307ec0058985261e387422581ad035e204c40a8933126a253c4ec89cb112a49ec38480f90196216444c4067800a04f405a818903f6002c1e0824f22563a2c13b863710b2215c40e81f500ce09346b440678e2e44ac3898e55130220b4307884d1212205422d8066849b20e41f18803121641fa0fac13d016a002c0fd8e8b10ae216431b8717078244ac3898e55130220b420780051a2a29f4307884d12122054033c067049a240413e418983f6002c41680e58f9e0c9c2d4860f10ee44dc10d8a2b172a216442b88e307821c5c895890913021c44033884d04fa20541268900816b07d448681f509f207d448680e5081e07d463680b514b60e9440e40b580160f040fa8a5b14ae103c6368005192e039409e882d161620742028c7d056206241888c9d07c6058c71583a904ce1e143c187ab01da323c0b880b519b62044262833712c214dc1428308831304f440e81f500160f042028c7d05620afc0028c970c1e103c6368a5914aa0394313882d10d2111c8b291670896062440988150e5a24cc647894f125e533442c87950e1245ec48382ad041e22141f190de841f0e5496a41f5887a10dc005820f027a039421b844710d20cc418c822f036e189c25284051342358c06783e303e207d47c7923304510626067866b0016183c416916522ce112c4098933126a253c44a8957125e533431f863b031228748e244a58016001409e80e5086e111c434833111e6183c18c822f036e189c33d8b33168207fc42d927d0f3227cc51f84eb09aa2d0c08e914104522cfc32587330d4616045a54319845e189c41b40e5827a103c00287cf094a2dc452a8a59080a31f427c800b02fa0f2c33585e7080a183c41680e525a206ac99088cb114a285c28689f513ce24bca66885110b21f3418c44a58016129421e8437272e320c00580050f9e183c09e882d080a23ec6958d6725a206ac46588a5142e14344f3848d091e118c42887551ab9129621e800b272e00143e7866b0016183c09e882d081e10dc20288fb12e634ac5528aa102fa179c07292d103564c8418888cb114a285c28689f513ce49eca668c4b10b20c66384831883eb07d45428f8e8633129418c413d8016111c3278855299204f2327c64f0fd2215447d840527d21f4453b4877a662002a42ac64f121a110c42a413d8c9e04f44b9485594ee193e005813d10aa193c21c8b4f04724a7242ac4310c9e085c3f4843914ea35423aac72d0c4a1654264464f887229c2198c6c9152622143259190827b0cc43f4813d0eaa10e421f830b001e085c335800b0c1e10144d084491a561c9c1339401105e193c47088fb063a1cf41f187528eab04f4185800f06621fa42078d2314ee085c335800b0c1e10c46a893c7078229d4899864f07c6238418e873d10e104f6198875510aa10fc09e8a8a90ab29dc3aac439066204f43aa433190aa10e419848638d3e132a42ac8531945179e47385e71df9214e21b8a76906f19c496a888501b51fa600287e9087223ca3f4c0051bc51f6e4c680da8ae71e6c3ed89c523b6253c2b947b398ae02c23d6d2af0dcd1e9e2a6913a8f4307ec508474b8caa2dea045c39d01151d0e1158b048d9308ac36447318a9a381a1cec45f07391a4e11d8ce08d1f04fc4e3403f8fc200fa315c3771ced17963358a3c8bc708f4a1445df830a303a0c9c623032515f62be8a2e8b3f265c00545278f5a1e9c3d9811f0db113ce2f185e4892318742484115960a0452268c6192201)))) (q (q (ReplayFast.packedGroup 6 0x6f622982a6815716144bf8603037a02aa4bfc10f02022b7a1cdc97f0c2e10ac002892b1326233c4f1839b18a234ea1cdc39b000a33fa4f1c42b08660e6c0029073041517de20985f6933700146be4919800a3612479c26707110e6e215843d12fe24ac4c988cf1302263c48c88f3000a25b469d81ab03aa20bc1e193fd18962f8c0b888110e5a01e41cd48f3886e23ca4bfc42b121b00145d148f38856001465e8537800a102c6ab42738fc209cc29b48b38c4625fa44cc54d13351f6e338890c89c302dc3ed439189c20e4210dc5b70435024e2308092911b3acc029463b878622621dcd46f077103c628780f08bcf18ec8cc44f3845e23ca0c3c425030d02ce28a85e6801b02cc00644c188b613ca20bc3c109810d1e0108416832722841a340938326024a243c4e9090d14e6a3685388da7111c459433d8da60cf21cec39d111902761ef809c8227047408f811293c309c41c5804b05d5277e2058b3293bb392c1c549d98a8a153c556808a93ab362c6aa8da31a72153c9a041a3887a35ec5548d531afe34f4045885b0345274e97b8c28938b48244e2460da4c6482a2f4cb9b16ca17a45df452b8c1a14aa4e7cd37000a2fe2295c1b1106a16a433d852b24a9272e28986b48a5706c42d482050c1a123c4bd8ee911c614ac7d247bb92661eec8b7894f0c6218bc54449c79b4a001462349c598a634aa4dfcb65118a2f4a0d1c545034526de81390ef0b7643da1f7c60b07dd26be30985d889a3065426849a5842e538a4d1cc9d18ee488464644d18ce64e2a168c56b00fe260449d88cf09a20b42005c82f001526866a68d2f0e6634e24bac6490a6524b66be8b3d125a2e8a48fc9ed030918f64ba863d123d21c63068870933703ec92588bb01a2273a4c6c85b180922de75388b692ff0794a5245a395de255494143ed87da168a4b9c67d036220bc88c8a6292db310c0028da092d730c40028d8c92d336740028c4092cb32244b1c00517a525263e78c36926b341431c8d0c925b36846c6863919110d9e0fd80fb267a45c41b3492997b617bc5794845834e3d2231cc48f0aa619e430e81a701f64aec03e89e9108a18e2492cd671ad21e6c4b6490d94021f84320490b83624cf2483cb2f000a2bd2481cb37000a2be2480c67b160523ee836884720cd23de313930887732e3c1dc48f59a5631dc4628d5091e7189c96e48e797de239c62148eb917a310a473c3bd17f9234e6238bd3118a301222bc4572265233635e9414917b2fbc0cd8b648a5b31146138c1f185e14b46d348b7962612fe153829d097e1c7c8b641f783ee26f244cc82f244d16b600285ac90a70014223885316c5224e5a8824f16b11dbe2ac924a876315943b783b090ef1cb472040e189c2038404c48718cd2240a42ac12d02663c8a098c1311ee5214e00288b316a120de3e785de903b157c61148138a8214fc2f786470d451fa635d87e890071bf417487908fd31b143c847db882a08423e8c41b06a51ee60de8e648a7b117c230853c8f63006c9b440118022006c075478d82964f32171c0b905c64dc23aacd1907862e22035c06b13e11c9e8d48df88e270afc07545438da611843dc854286873b441a146ed8ce244f2327c8671d323b24406838726910d061a0880e88ff404c1ef847e876b0ff4406834886470c8c15341c5838a0ed2290c04d00aa14822cfc22f0b3d18ee77a84bf13d918d603f8db48a87117c2a1414d800211c2078c2e9029a03c22f3c6fb258d129e30684a68b3f06dc3ed45738e3a04443db89af0c8e17bc8fb454b979a2f2c2328bce8a5b30fc3cd8c2e89f303340698b40898b31f49058c7689732c4c2838792894b2e5ca5d944488db1afc8cb443b8eca219a208c0050cda3612207cda101fa3222202c4d70f36152c20243958c4e0e52202c67b12fe258c4f994b10a590e560db92188723137c85d4331808649fc075432380863902103c2bf040d0ac635f94ec855b188c91795232a0102d605a8d0c84374e3c5df42079f3e4f146dd878c82a7031c0a9420181ce4bea0efc8811e9906262bd8497139a526c7ef413d910245d2040c5510c3620d43cd848f03bd00b690594e913e9002e1de929e800b020421f800b000a02040168431027a29dc202907d18f904f621e8080800b0204002843112c9020620280808113099c15040818102519c040802d001620bc0d58089005a002c100800512ca001421d8c9a810302046958189000a00b40e4813d069610dc8f58a9e827b00142238887005a002c0e4813d086e090a0c4c081000a352a040c00b105e00b40d5808101134dcc2cf932113250206016800b0402001464d84371ad500b6202802d087e0ac2016c81d064607ec1568189010202242cf89931276263c8b7800b0cce081c0028447066224e44e5821b072230b471e802d00f2027c3968245110e2ccc6ae906f025a52021c8c08900160cc4333893905610cc615680890b3e263c8b78323226607ec0c48081132624ec0058667080a18546968c2d1c7a00b403c809f0e5a357c59a8569287212e2191c00b010202243338207064624e463e43238102081c55942b1810202242cf898f22de081c3934081903a062415686db040e001422382b106460f8c04084391591020617c826707c609140a78a8d01021ec47804323855a0ac40c486db06460f8c1338e2b151a) (ReplayFast.packedGroup 6 0x506431185cd08c60a14090815308520b444cb898f132645bc5318d4d02c250dc69f42d19bd236d44d78d4e82a7199c0138285241211046f58ded02a62652142cc9f193a32340a982848497009c2b180ab01b219cc12582d1283205c421283270916523430a899701ee03ec8a58993228e048c4678d4317c62eb2168c0d9084a122c4cb898f132645bc5318b951a9a0b4469f424b8d0e009c090824101b219cc5b88c9f193a24ac4c982d1191a1d8427d8c768323265c0a9c56d0e664b344c940ab81b2092c30a83250c46054c0558b3322a20e72055c0ab02a7092c1928615092248249e9898f22de298c0a98191169d054e30a93d3131e45bc0a9449181b20c940138b0b08ee024a192c027064a150c8f58c7c864b150c8f58324864310b419043258a8624ac4c988cf1302263c4a78325049603640138677161616442b38c77098a1d845f18c4b19463234259887d1e1e12422b3c02706c1150e2f4842d17810c9619285430acd0c962b391eb0ace092c192861527a6263c8b78a63087e2e522b3c325049603640138b71132e264c4c0842918ee1d844d14325804e0c942b1cc7d0a8747ac5cd4325821e092c01386670649092e216824a8a4f102468f448b804e23c223bc237112d092e6f6824b241235c218dc2670636468a06cc41f01b111ce9048d50888348246db43219b6a27046db40d9864203621f7c425073b27142168d728643061430586670d1a0c844c7916f14c64824212839b885a35421b0c66708520c9649c8ca28643061430586670d1a009c4c7894f084a131418ac42d19450a8e5e08c5317290a1664e868919190936360854282a707ec0a9416382c6003a125c027193d054e39281712296054c10e41a3884a27120c8c429165905269048472821f48248c740d9815606140fd842527fe34aa065c98f22de298c2048cec8157009c63e4097804e024e2048c6c80bf253402f4027886e009c21580051aad02166d383211209017e31485890ce611dc2e580930a364eec656824c804f032c4f1802700be07fc215839b036e001404b8997132222542058cbd087a02ac06c8919010a471206cc7490509009e21589f1004e10ac1cd8667000a036412c8253141a2aa4309814913221cf41f185790ea6065455740d9804e017c3e183e908560e6c0db8685000a043c2d78623032a25b430a80d90882064404b8997132626644c088c1081632f46c28d7d1a762afc0678563105e0f8c348826705124c9c3cb80791166341c1328811103e2084746941d0c9200843be896110921c9c07691950e461f8c7d641918736043c06c84410856188c0ca896d0c2a017c00284d10ce62c942e68811103e149c4cb89931a762604417840b109232f4396878504ce1e1c3fa40d9885625b421e80d8821f009c215800507de043c04581a31b2a102c0ff937f085600140c88d7c834710ac48c419182e200142158cbd07360c5451d410f88560014013805f03fe0e6c4f18d7d167a15a42058cbd0f0a0f8c13382f505da031c4e18171020324dc77d40d9885602ae0028d3b27aa369204bc0270856022e0028b3c804f017c215839b000a009c04b920f032a122c2cb808a812f032c1cd81b70456009c04b8623085606540559205135902ae002867315e22aec06c40278736017c0138597241e0d841cd8027199e0edc0db822b021e0284907862900be165c15181010856199c00284f10ed6064405592a3064a1b0c5568a871556331c417854929261332055c39b00be10ac0028abb0739009e21580050b7e02ac12582590d86094c36a8a6f004e20a41a940ab888616fc215800511920e6c115805f01560a8c30a83e90856199c002843d0346276469e85671c9a501468045bf885616fc345c005157516fe221824b087a0a8c30a839b00be0fa42158667000a2a4c69e865b140205c438e81a313b2159ca02925b1b2d159e6ba8d811b0e153ca0242a387360a8c02f85970856001455a808a86c3009c04542a3873608ac02f83e90856199c00282a306c202ac6bd8613087a110c4ea448b881229ba1b0c623045606dc0028195156a2adc0f78ee301150a8e21e842b000a0fbc6bd8d390546360c2ad8951131e253c90584431b450a8e2158005156a092e1cd839d00bd06ce2048b2280bf017c065c42b13e102160b891a280bf0d8415184a10696278c30a81ff08560e6c0db81c90cce1a1c33b800511160f8c05291a30d2205c44cb88390816321c4c88993167a16a44778267112a1cf49bf8815019616fc238824b1282251485f8f4b124e22bc42183cd00be02140d9897a86c30e6c15186290e850a8e1b0817113c60e6c0ca88390cce1854002842b0546159c34589910e7a4ecc40883e30ea222540c5819103fe0fa4343888b167a102c65e821504ce031c3a9843d05f2044c4bf82f505663fcc78e848b03e90a8e1cd83e3013e0a8c2158005157e00ba1b0c9e3000a10ac4d084411b3a10ac1cd8667000a102c65e9327102235f41b08d3a940328041cd49a193c610ac33380051342367c4dd843d1a9926861cd842b13c628043338615000a159c3458993130210f469e840b197a4c9c4088849112226844dd8d7e940308ac69049f187d21024105475184b247b2132c26505e9043e087875093c710ac4b6484f84b21b0c12986d5109d25fe363836d1da11616007840b19e5)) (q (ReplayFast.packedGroup 6 0x4e3439688110c9a02542684373862a107c1518267019608ec239819308a90c5618a8c3b083e3014214839c862b30ec6218aff0546032c5fe8373062a2d921b9c0cb06e61154116842d0ce90dce61d841f180a2bfc1de887d08560dca1decbfd188630ec30a8c05110631042ec842f17a50c5630e84950f8e308489483c507de30a2151c4250ada0a8c20f84c7062a2e346768d1f19e615e41e19401030a187c33780ac862b10ac2048d2b173635c41de83148adb0a8c20f84c7019608ec74d84250476115443f856d19da348c679920b13f2227c8998579885631b22b6c4091a5635cc6b78d710ada10ac63e456d877a1c5c94c9061141e1f344ed835710950a8e263841f180a15b4151842717a6310c5b2842d118a311a151cc05085a0a8a2b6c0cb04763a6c22a8c43188221fc623927d13ea26042128c43105a2fbc5fe88e71ed63d6c0d291551841131e2bc84c70ada12040498c05073b109c1b9cc47188620b457f8bd3073a2bfc1b98bd28af31074263456d887e131a23bc0cb084211da263c41f098e0bc42158674898f131c211842f063715b418d8c9a8adb024c2b644c797de131c68d456d97fa310c5f78bd3263230122b3c2a3180912061428c3a83bf2fbc06c8d1a828f27b4337861f04ce077c8ba820d0fda051a0d1c1970196115411a89ed0c3e16bc133867f012e44fc24081a303ba2c4a2b1c66f0c3e099c0658d07016209ac00a81a31d3a223432641dd84ce032c0a38eff03ba3a9a248c8810046032c133847316263b4424886c722da051a2b0c4810c3e16bc133867f01961e4c90f88b7028e077477f416b8b5e099c06583831a0e50640b58eff028d11ce30f823b08e50ace5ab889316cd02ae133829113c2011454e40a984ce341c3d189370042005477d80a8813b064c13380cb12fe2204080925924e60274945916b1d4e0bdc4f08290813b032c0808881243e02ac88e809d05ee0be2080c267020218120c9c0cb109e2204133823b0c4e479c0c98091031602aca03811f0056528415982f88157099c06584db1cce3a0476840978cde187c04b80130155150e5aa8be507862fb204bc66f0cfe083404b80dc8a4f3c8478285bb1cc106e68c9851905d20462048c0910371134613380cb07160e148e8928b09222932263c4230125124613380cb1da2172c73384da89170e2c0b4838488ef090422a4473832a064a220c09316910dce46191390cca03dc07d837287df1d840c243e597362efc5e086ad16e10eee15c93b91bcd0e762eb8c408737093c64d437393a630c21b0cc9b01b22f4a192ca8f16510c6e6f2831b1ad50c864408c6886374c646a542ef993e093c6f640cb81960546177901307b20f7c018807505e210ac6028c4302a22ff218ac17b0c3a4fbc63e42ef9466032c17783df05e10bbe1ec8bfd1886032c17783b70062404c57f8c3b035620bc24a8c21143e46fc17ac66518510bbe1ef82ef05e3024c14242ef87ca2d92138cb31166a2cac9cd8b08804709c4009861f0cde0dcc05540178046005c12982571d5e03b43c282ec85a326fc62142a3988e2ff45f7807b16c90a166b584091a35092e7b78f630b763cd20d1c5070f0d06466238bd316ca1ac45fe414996c61ac45fd40cb9466108406583e507b2108c0a44161a5c62efa0a4cbd318762d945fe86b1188d032e0a480cb084228cc64d414981960f9401883d9084628cc0fd8de71bca352c5dd88350c3a0eea065c3e500620f641db84230196043e0138b7102f64f4463b40cb87ca00c41ec83b727d60a8c30a8bbe815711f406e4097a982294a049c191004e024c04b8c77193e199c4dd8314812f024c0138c9f06c20642049c1910cce024c2128161138210b46a893191a45024e212819124120a140c89209084a025c1f08093015637046f68d4f10fa298c5bb916f05e22d3204bc10f0322199c24589c10509024e0c880270196024c01380cb193e109464e809707ca31dc417819101b2199c0ca840b001e099c9938d07102206d444891a31919025e01380cb193e109463b8191012e054c5b840cb832210940a481610196265a0b0c5270321052605581490346092c1f080d9032a188c21281910b5e1a1c4cb898f22de298c6a084731a9a2cb40b0840b0d06033c00782d10b4a34fc3998267264e341c4108ea7004206d477f93cd1fb10b46205800f032a0c6a125c47701b1068e21281910156199c6e08de91a9e15844634149884a02ac0a4410f8852043c0c8cd71004e064463e415387be1dfa0a4d1eb0cce0c9c5de8bab133e4cca055c42d0156054c6b88d730c2a068a055c42d02a602ac0a44153804e31f404b80ab82a602ac6b881918c2a0fba055c15301b206440ca86730c46173423194190b9e204405586672412092c4cb898f132645bc531840b0642003c2b492cd0e5a38f41cd424b885a37b20a9c0d90322065433986230b9a118ca0c85cf103e204426880270156054c64f8c7d191a265c2b4899308164b34007872d04ce1e1417a82ed0a1216743fa41918156054c0c8824b173635c40d384c72919092e904824b09160a164cb898f22de298c1cd424ba41210a48c74191804e03640558b71193e31f42b38c77092a0bba0a9c0ab01b219cc12586230b9e06542e688112832118c0a98d6f1ae206446ae41538cce009c05580d9049619cc2e78811032a) (q (ReplayFast.packedGroup 6 0x94c75780d485db0bb4322800e849b01e441840eb81d6047e67f80ef800a2fba075cbef004b107c0124033854a4cac14e402990b614aa012c0030b09007e001803280330ecc00c801f00061b3c360879121fe2b6c077845d18921bba00cc01f000603bc00c8025023e03ac03a8ada803f2b9400c80290dae009400f842514922a6c0138cd9273606c4573824d2919047e077811f08ba118436786c10ce60dca077c3a3073a047c22e86cf0d822afc5698003001e0d743c88acd05fe220456e8b731446285407780d107623f542bd8465158d0d761ce86cf0d821ae41ae878a85ff2afc001800f073a047c00c86cf0d820e7c2c193e7047a14f432a867113d60bfc3c894f0873f0e7408f846108be0e7c2c092c2873f2afc001839d0d9e1b043c586b916e603bc1cf43b3957e0e8e0028a48873b29241ce8005157d0e7e001800f1fc60b5487c439d9492036456d439ba1061a7c886435d823e16041ae424d81ee09321cbc2dd216d0dce98a851b0aee1e2a01cca7f00710d763db865486b70b9c91f42f385e6292c007434d89be46c428c43258f7a190218dca210c76312c0b882770e5a38e40eb431594661152169c2d321820b3485442d385920b7487142d19aaa00146014247933a091c32183f109790b1e1618f7b0b763eca15cc2d50596406c2dd90c88557101c60241f5948611d20d6c3b305860b4a0b0c453021f043c16782dd20d1043e81e82d7208503fe7c682cf1f11032e7cf82ab0c89002ea7a82c68007109415c80031a9610b46f3842b1936107c56240038856109420f809318862f4c00580cb17fa000c0fa8b648007000c20f809317a630145fe8c431492291c00580cb046e10b4623927d13f2227c7d280f704ce1c9404f8741031637ea04ac5911161002e00582b91a36002c15c8c3b00160ae4204841f1ad5002e00580ff17de2e3404984231a4602542128cec812b009c04a40ff801603fc0498c05085a311c087843d05a1043e07f8093085a002c2b340ff8016108407f816116e2327c212810e82c3108c21082b9084a058470782a281ff108421184250321002e001800b083e024c11b809f01fe06b42168c47180a310c6108c290c2a20b4332855b28090be65fd8bf517ee18549f88e328573002c00180cb047a3a6a080c5b702010ace0d58986850b1d5467441c58ce65402005c42b001504066e183971bc502ae00a802902d20712036c1fb1481002e216800b083e1094177400b884a0a1400182b300ea061433580cb001610b403693c704ce04040b880ab10221704396829f05ee0be417680e71d0101b600182b300ea032c005884f144601b2159c425000610b4441800b11720a1420f809306e635ac72d8c9a85472eec5ca8bc116e2185462942859886109420f800301960a140058075109e10b4511806d020202ac4088b65180a311c9c68bfc850b30ec216800b083e000c34388831172109446982b284d710fc5fe41f58c2a0ae447189932785066e5e28beb09062fc2005c0030196002c22a823d046e066c62188f11bc9066e00180cb0016115411e842d0336068c20f82848347107c049419b8006032c22a823d046e311c5e98c3b20fa2d92005c00b1a3e002c0d1887f1a3a31b4691819b171a231420f8cf28337000c03a823d01fe189ca248d051a124c2c399855d14a232bc686400b8346002c6218409083e35c2005c00300ea061441380cb03ea002c204826b033a066c5cd841d172909ae204800b000603fca24826b083a358c6ae91b51add09ae69f8d4d236a35020fac00300ea0614065882703ea067445e41f5800601d40c2881701fe51246208c210b7a30a20d1c88308523a8c0d181dd8902024c5f741a39d460c6a087c3c91c1e043a0c9d02d06b60d741a6901482d72bf406c8b46828f0c9459040a995fa009c5a3409d8c5e3a2a04bcd2319da02563588c6c8047058464f4003884a10ac20f819303ea02541518267019602740018023030a02a405583791022025c5a68c9f12862efa04bc66b0c1e1d4c4b7897722de229404b84ef25a231da04bcb9b16e2298c5ca402393da051c0cb85628007027420f8003085a064c1cd82ee8007107c0c981f50546099c001861f0cde068c04b802304d605aa04ec41f032607d41518267000621fc440809d0d3a0dcc177839b0b5e124404b8023104205ac18a81dc85df35c41778d4e87370dcc47a8185012a0a8c13380cb07864b448f988a51022279c1c58c4b24b21cb4268864c86e70f945ca409d83ea220420f81930546099c001809d0c3e124404b8023104215840b543158ec223d20c9c0cb054607d411d845504ce107c239819283eb109404a82a3019607d41b9845508ee09040498d6b085e37946a583bb177507d604a82a304ce000c065837308aa08b420f80931ad62b645a48adb1bca352c64d882f0362298c47088e30e7a246c18a85af0c46065499383831a0e208440f831d002a06d41cf91a304ee36c40fa861926061c6c77f8dcd12c20e8c26d4373812a107c0498d6b1a963b3443e842b0736379a18ac82f04ce032c0c2866b0c1e1d4c18e839f04ee1ff204ac425062a310c20f8c050546099c0658bfd105e0dcc5b2861d078606ac04a8455046a2f4c10289bd277a238c0b8891b23160e0a04ac37316ca2ff418a8c43083e30141518267019621fc4408c47122a) (ReplayFast.packedGroup 6 0x48aa042c4d7140a1da404246b782de00aa35ac90d16b519d61bd92f502463f02327c6fd08b902563278095197610ac0208663182610dc842464f812a32ec215864e8557000c1558454812b10ac4428591021a19d400184770402039c1198157053202543fd8875110d01ee5f98c1516b62fa403d8c008d632fcc60a8b5b18224e34600464f8cc610dc3274675821a094c33a82310d5b10dc34746758b22056406f86748d1f14dc32746898dee1fd233ac7b90eed0c9e19387f88cc700140138d988cab15b428c464f8c9a304a205c40b1ad519362018c048c8b1b842568709249d16c66dd8460812f025c5c642bf85f225a2104c2bf04110f9615f83e481d70afc2d8400f81d6003a158c2bf05610ec615f83b080670afc0194095812a003a065c2bf019506e60dc800e802f005c00743bd877a003a132c265001d074e0e9800e8007000c007464191e6003a31dc2bf0fd118de15f89ca8c5f3a84007427384e6003a198c2bf06610fb61f6800e8c530afc5744613857e4762070c0e1001d0b7e15f82de8c170afca174011857e0042270c2bf09c10e4615f839088db0afc236447f857e11fa156c2bf0559181615f92a08bd30afc32742018402003a131c2bf04c50226044800e8bb34c9c007420d841a003a107c20f001d175e15f87fe8a7314e400743a5874a003a2e2c7d5001d026604c800e8b83234400745bf857e27aa24cc2bf0931149615f85248b6f0afc38a43ad857e0eb22d3c2bf1a1d169615f8c488b3b0afc9b8458b857e1a3a20ac2bf08290d1e15f834681eb0afc07a4589857e298201fc2bf007d161615f8eb087670ecc0074579857e25f21aac355001d15de15f86b48adb0afc9174567857e52fa2b1c2bf2691158615f90ba8abb0afc85e453d9406003a298c2bf277d14b615f926e8a5742640074529a5e6003a277cc2d001d136e71e800e89a30afc73144c7857e3b6a18dc31b001d131615f931089830afc5e144a7857e317a24ac2bf0b89124615f918489070afc89142e985d2003a134c269001d09d615f827485cf0b9c00740e981d2003a172c2e5001d0ad615a800e89031df400744778f0a003a239c2bf0f1d118615f879081e70afc07942bd857e0af222fc783001d0bae175800e88bb0afc3c540e381c6003a072c0e5001d10a688d800e840f19ec41a81ab197e3d2206ec20701ba003a073c0e7001d0be6620841f00060be400742098cae194432e80b71a1e47640f641f19e3e4c5c35b4091836e0f8c14481f10122062c08982090055101e0c5802a87df001c16182c91d2d0f9620a858b09310aae1558030858f3e3416b8f96839b0734138c27105aa0b0c79341cd839a0b5416582c6839b1bfc1618fb1039a3dea163d0c7039a406a138c2c71e5105ae001800f02d6166c2058270858f0b2c7a740cd830a000c007816b019a30e45fd8c4526ba2f4215cc18504cf099c16a82d71faa3f842dd8f8482e705cc2674267936e0b843b9417385720b1c3b940eb84ce0f541c140758006043c007406d80ea01b202bc3df004a015ca47406d885603ac012806d1876007c5dd8c9b118a35ac1a58ad7123a045e46281fb034e1874416867b07863a2c94c8e5526964fbc31b885910ae276c0b9897b109a214436f84c08033006408b43bd80325282017c019005d042e00c810a874b00641d243bb80321e021d9c01912c1045600c8114820b0064082408f8032023a0e0c01903810c9e00c885e8637006470442ef803250f2032c01900c9098600c91aa84ab00648e34237803221920d1c0191011054e00c91588203006436c402b803200aa075c0250006003c61d84131a3501d6215801f084a068c0c8406d804a379c62380271946007c2128d511782383c0a98d2280af0f7c02b4069804a01b46df8c29004e01a2036c01f175501a66df8c2923d6323a012c075202601d40c2801f00d2067441388eb0006003c209802480d3109411e801f0006003c0348ded1aa22f041e1907880d301d40c280690cd616a4080860f085601b420f817d0c1e03ac69588c518ed03ae1e180eb27de27d4262406d885620b433d801f172a2dc420f81fb064e2e6c93e885b13ea27e44c1897b113e1354246806d0a522c345d641018856107c177406980ea061400f8425188e2d942158611178e310c5fe841f00d22634a0440eb835601a648d88cf13020f0c18d405788aa220400f8003001e2eec6f28de70856326c46290791ad60f0c014c41d1a95007e11b809f0766007c130842d085637cc02b80eb112e107c12a84250b2e16440148c3a80af0ecc0758425046e007c216872502e2225c20f825501b206142a285970b22040200fc2370e4a05c404f8425085a52643138057289201d40348531030a069400f852d278e308461884a71851007ea4c800328921c9403a8057046e027c034800f083e10b40b8801f05f224946b943b38006003c20f82ab88260aaa1d8c6c30da10e8e1618f42873f000c2d342f9881635ba080c6630c1604044c693ad05f100a651281851ad60d846f38d4b1b6200a46e6439d8006509400743739d921e7a1a7c2fb02b50b162068c1285830d3c16082c486cb3b847768e5686bb346406c8bec86b319cc20d85d285830d941ac82c0858b0b1449842dd85ba3eac17090c085bb0b7416d8fe285830b0487342ffa19a0b547da40d584ae))))) (q (q (q (ReplayFast.packedGroup 6 0x22a130c6b500fe266c604420f92d6154c103418d82fa2e8a09ec13d000a098209ec2c517dd01f611a94a880bf04f402f9267024201f4004818d0b1a002493384dd0f5e19c410792290a364f148c982ad0e4a03541dd420f89ba16349338009041e470c3138f4d0ce213142c5804f009a146437187eb214612cc256873d1ea9083e3138f4d0b1a13743d786710f521f8489e851f05da182c3819193055a1c94080413d827a017c9338671041e1a4c5d4420f80be499c103418d88ee005c176867109ba0264074858d0372189c57992f70f6e0064107818d05320a0614b92e6827b017c09081c900fb24a444087b7047e32c202fc67100be32446e88c3112d61a4c212813d175a350c03f82b680bf01f409e896500fa03ec09e8121056625b410389c7243e48b411f805f050232cc6ab4281a45a0014808405f836225b4417820701f6048433f9299043e24cc47489fb10de1e541408abb00be3654307831f091a029493042819c2a0c2c23b87e6840f266c610413d8ce21634349813d050210946da8c8d18422ea49bb8d3e80fb0acc2c6848f00fa327c651861906aa2dc44b28281084a2f4c2d48c7702fa081a1aac6710d26259203ec553056619c407d807d0d2625b49868355000a311c5fe83b9a45a50ca1aac55301f601f4338869312da4c341598da51a7648b41a0c4311aad01f62c682b300fa2efc07d8553094204849868b95084a214c496407d81f6123c2a984a10cf204843e181a70c72186c03e807f257627a46f681cf1276233c3d89459096e390c7fe86e1127a25ec2248833106a49441e742b3885a0acc2c6887b0ce2110c098407780ee00aa168c375098d0ace53686270c12163443d89ed0ce23f2439791b71ec20b4441b85a9064e0acc6068c091792123c21c8c0112e610fc5f942b3864e163443d89ed14da189c16888370ce23f241598f61236e2e8c644868f086a4ddc69d43278ce246dc4b642d18b1a21ec53685f1000a0b4452287b5064e21e2168c87b0ce23d84536862712c600148db86090b1a27b47e4872f129230844b585a9091e10e4602897304d50ace1aa91930a790a06440891e84c3104c67f41bf93160da40ce8169284506ce1fe843a82af36142af8d7c82673e64845813320d9051e36181471ee204cc7f64147825a5272098c6a110361a9a095c005186d02ae0d3861d2a5e4842045c2690091022600289ef17dd00262c0872f0f6e0bec661854110261b642468881011200140048c83087a08bc57f8b6512da311c6108bfd278e105a004c2fb19861edc8e180090e5e1604409853f0c8e1b644408089011649c40028c291842454c055823903d22bfc2af92c92205022e00288b312ca022c4b640898b021edc17d86d91102304c3db858105f6204c8e1853f09ca00243c686d911021d9c3238541093a17bc6618089190610f421b822f014e0bdc15e8269195201243e787eb053e0edc6be8d851a760acc5d140898f6e160417d86d91102259439787b705f6470c2c0853f09aa204c36c888112da104427280090f1a196c2a0849d091a330c12b867d03f635f46d2861902561f646ab927d2476216c044412b9b0a369420980d319fe04ac12a86e6825736146be81fb14ba49c46ca8e2913923f4c484817102fa157c69d81bf1746098459e4089a48627ca004c5810f6e0bec36c88811026470c661872f0012055c11c8233011202ae4b68963000a022e5b28005188e2314319901081132e9c044896d12ca304c5d180c70c3a14d43e78a1913f902261db8f0312da00ce9478ba2801316043db82fb0db22204409853f09ca1d9c2a0849d0c0617bc8e18cc30e5e095c0048033057a010427780ab05ee022439687eb041a022c095800516ca308403f81cf0abe30a2095c8371826266c0958d571b4a2e8c48a8d3a82570b446c187a51741022e0458afe8157180c2f783e30512101c9734033886e08fc36d8289005500262c087b705f61b6444088130a7e13943b386590c8e150424d849d0c02180c2f791c30e5e095c004822f025604c405581470fb200cc0f981b30dda11842d886f927461ce20d9c689052e11843fa40338e5e16043db82fb10261b644408009045e470c2a085ef0c0214fc272812b04ae127405581470fb2079c17b803281570a041ee92d701563c0c028802a828f241c0a3908508122bda098c25701da3c5c23e911d002a1f6437f882725ae0d02095c1271e2e44743ec92d70889049e09581cf024e1b5479740098b021edc17d86d91102204c29f84e50ece191c2a0849b093a17bc8e18cc30e5e095c11f843d086e0bdc1f383b9057a0a7437f91991cbe09a40158131001204ac7a9413187720f9c4818907026206745898811210a06cc35841319eca173440393a314e6441a095c12b02611cf61678f4681ff1cf416a80fe8e7b03fc16d903c8ddb3e7c0658f17009e1bb2393c08b15ed1c9640f94ea8e2b4214105907318251bfe1d981010e8a1fd2377c16d070d1b7e2c282e48d131bf434446d98a8214fc2f793628daf00d4322437b80ca0ffa004c6d506f6002236ac37b10a91b461cc8641863a190233ad04f071e41422adc80d10cd049e09681271e5104ae095867482634bd409a81308a93156c2a48c8a8d9f156c2a48ba48a17142c7ab46c3a0ca3e4c0928fee8d8300145b246b9a3621bec23045978b2e) (ReplayFast.packedGroup 6 0x3db488494df052a12a4175405f8b02047402f405381d20124090844700de08fc42980630092001402d8053182e2f3431c8c2680a7018c024802d000a016c610854d211a001477594cf00a6152c843406f81d2001421b812b16ca111c4b6804900c60014223805b0796081c6148c0500fe01bc70840e9800a30c204ccef505e5018e01693d70b260124002805b185230dc0318c310a9a02640f58b650c2200141129003087a10dc5fe8c05131a0efc0d5920b030227d4094919a81330014618844712ca03ec80187492535018e01682d8809300b4024807b09c6258a024c07b0112012401687e50d8101260e486d3105a1db44ed895d0e5a0f2c0d388cb284e012403c8447005a085c0e491f50cf600142cc87f90f2a53344fa89f9113e02ac8e69211091a116c03184ab04064fb451c817518350226223896c80df14bc09288708093069c3b693a6808b3e7c024402d8132016c0168089008a53ac03e879300de4c6c072c1950e4a19bc313816511663ad41c1806121710386223868e813300b41f1808880df00b4022808900fa1e4c1178195016253ac40884d30e4a0014223805b12da259479f800515fe291c1e0912b261e09dc18587d904e60c246328162808b02240168627000a111c4b68a47008a1b6c0378599299208e435189650c96041a037c045088e01bc21b896480df00140228c37088e25b4044802d00de0264070896e8133001457f860f0cd210c45fe83c10362283c4c2831d06160392022c44712da001461b860f005a01bc33d8c05131a49f44f989f513ee255c49d896701322bfc074804512ca081451f84eb245a13548f48c3081d3001461b8669088e016c2a285810b2630c4103915309ae49d474f81232489011601681b7045e00140448a470c4e1bac1f184f3072a01140c58112813325b43138599299208e443689648117192439d4089800a2fbc223896d078e20b4016806f000a022c61b8ccd1b7230844ed916f129e49f4602843712ca532493d8aff0c7e022410e8e491861022e223896d078e20b4016806f000a016c33784d315fe022c61885810f2608bc2008965180a0264070d2991e7d02663db84471266276c4aa844b1586081c45986190abe073c428812f09621cb493684f48117001401684d315fe111c4b6806f249a02260028447086e259479f83c701f606c4507923d06ae17540f8402d800a111c01686c112da2fbc4f78963080210dc602407d8c3e19bc02d85990fde164c0b282ed041a076c7cf402d811200145b28005088e25b41e5861d0c3e19bc03e8c05131a00b43cc8bfd0d1e10a203ec44712da187c337800508622ff48af807c811302244a4844712da00145b283cb0c1e20b42188c05131a49f43cc89f50e5a2604a3b8811080601041ea830d07164744148408990d20014223896d16ca4f1c5fe939703560224602927d271a27d43478811119e246c2e4839902e21902044c00516ca111c4b68bfd0c6601f621b896280df001402d8c2880bf1edc36c405b80b6022c5a6808b011201bc02f805b14262bfc59e807d161602648e58b2d083a2cca045c671236e01bc02f8089064e022c55c8c13013234ec462834081330f0c2b88116811719c48db806f00be0724045883718aa2592045c089064e017c30e8671236e19ec03785a9182632240be948b1906081c4b5848f087a34ec1e181ab0286252c465896f03ae12c42f2408980b60acc3388b4f236e271a037c2b3088e271c223896d00de0014223805f0112258c34786331e7d022602f861d0112001422381c90ce2522c62c8c83040e25244b5848f0b5210dc21e8c0512022ff2044c00500b62bfa037c05b00de01ee0028afe80df111c15989c708ee039c002806f0c5e2fb42e282a880df017c29c823312c614f4020808880bf01bc02f800500b601eca248afe80f701bc360805e80df016c33885e30d262bb202fc05b1746512459e405b8566017c03e831900b62e8c2c6806f0f260acc02f807d0632016c41b921f1afa01fc090896d138e304c416817d056e11dc03d820f1e7a536c804407b8cd605f49c992d50bde19c465887db227a1e5406384632566179202dc05f086e0014326847700b603dc037921f25aa16343c982b300be01f418c8671044e25b44e38207180a49f403d89f7245202644b58967041e11ea03dc477024203a4958808b227a01ea045c50306e6122202dc00500de4b542f9921f0b1a1e4c159805f00fa0c6433887b916ea08a432d864d210a11dc04c80e90a32392c0dc848925fa0e2435f805b071501be14b805f056601f418c858d00de136403dc96b040e154c0e7826100fe1b02037c2cd056e017c03e807b0fb201bc0df820a80df0acc02f807d06320a5c0458121014e0adc00b82cd00de007403d82230fb20ad421e8477009203840e082b300fa0c64338858d0cfe0bf43fa87f70e8a1cfc14d869d0dfe341c2d98e4b0346207c2818b1280f70acc02f807d06320adc03d41bf8566017c03e8319052e0484957808b063e39040c981bf0e8a469218fc2b300fa0c6421e83e6859b0adc23b82ed00be0acc03e831900f710f421b804100f5022e15b808a858b1c347a2408b88ee022a14bc297056f017c03e86ac855b001c16182cd1dcd0a5e23b805f056601f418c87e7086e10f417e807b00820bb203dd085041641cc03d408b81d2)) (q (ReplayFast.packedGroup 6 0x18ec78585170a2a06440a480df045209541bf8287053d08a604780ab05da026c01480d7000618ec28b85150fd600fc0e2c5cd037b17bc2f8941e832306545344149815600a404782ed01ae026c0018f0b0fd621f41f78643029210740018011082a071c1ef829f06461884391414981ae18ec36386c507de190c43384e108e902ae176808f10fa220404d86f900060fbc06b8643104e208c10e88050a2e02ac2d3844f0f5502ae00f806d1bca109406c8bd102923112014c00305da023c43e809b07de035c32181bd0382207c0e28029077601b4570402985da000c32180d707de026c0478881037a07040e2801f10fa02ac6f3834b15ae30ec6f28bbb193620b47098117005235aa055c2ed0136023c440887d0006190c06b83ef037a07040e286f908c212642db91b10b86171c00f8811084a1cd40e38607091a077c114882d0c2a109433b866103221a34151898f132631848b780ab18ed08a630a8425011e198443e868d13262f046a8844f1441077e2128022838b000c78b881f0006182c1dd41c18df2106c9898475056106f600182ed011e220404d83ef01ae190c325865d037a169c0e0851514d2071412081dc838b1be43bd8099060e0e0a0e0c23d01ad06f60de82ed0136023c00186f908c23a541a580d7016e1fac0798043071906f6047887d05da026c001806d15c20eec40f845103b9023e176809b0df2000c1f780d70c860ec4239862905e607040de9135011e159a0dec0d705da026c00184730a1e1b8c01f90a3037a0afa0e0c00301ae0bb404d84730a5a1d6431482cd07de190c2d381c10ace506489a844f0645070600180d708e614541668a690acd06f63eb87cb0591026e00183ef01ae190c17681df038a0b3415982eb05e2070404d82290e261bc489282b7056a0e2a04dc00301ae3c5c28785150086012c97381bd0f3a3c7438f809a83830bc4159800305da035c0e281df07de190c0e0822901ae0bc4159800305da07140ef83ef0c86000c16682fd0b4e449430981ec85fb21cc20f8ec885e3000c15982ed01ae071416681df07de190c17e82f10b4e197443982f31d920fd41c281dc85fb077c175824085e70b342eb42f187160772175c2b300060bb40e281df0c520b648518f1d08a2047a16cc00301ae0b34239850f05761454371862905f221fc1f786430e5a1f5c3e582a7064618946558613016e1d7c164ccdf059242ca15dc23b27ed0ace1ef82b30005071600181c508a607741ef81c585da077c06b80031e2e1dec28a851710fa0fbc32181c507160e142d383f50ab50ad60f281bc838b3c5c04b82a9131607141f5860483eb0e2c4c5809683bf077c0fa838b056a00c20fac1df00060fbc06b864305da113c1c282bb10fa1fac0fa82b1083e3b441d7829e83eb037c3bd82d903e90aee0ef844f070a035c00183ef0c860bb423982bb05b30fd41f984748577113c00182ed08a2077c139846d09f63b420fac55b03e9077e15a8273003e0bb400180970576000c17680d7056a025c16682731ce6077a166c51708e50aee1f780d70c86129c1d3816708ea0ade0438882856b007c06b800306960aa4159c45303b90aa61a583690756262a14ec7cb0dad0a5e82882cb1f1d09ce43f802484c339e472785bb1d11047e08f8002849f157432f40778bf217d42da8076847b3c5c00142299e2e1c4c28b80b70bad088e239800281a313e40688afe83af22040eb845503ae0c84809421d85623962106cfa7059e3f1a0ebc23d00b6000c78b81d7110250941069012841f1d7437e8460841b000c1ef826283af08f402d80031e2e22040eb84a884173ec41618fbc83af22040eb8203047608f400182fd0416164c3d882f70fda0a92105c75d00b61fe4378846083e30b0c7e141d7847a016c0018f170072075c17e87f283af016c11a823d00063c5c01c800909ce0114440823b088e19fc2f386f70b4a20dc17e841f085a1fdc34b81d701d20304939826710463a647ac41d7808a169401c80d50cfe0aec3b28e8504ce49640288a43144e00aa0e6c6291e39066e0778be8823f487c2394097823e025c0cd888104b5025e0cd805b023e000c04b81210476113478b81cd008a035c3ae81d6839b025c090819b00b6047c0018f17089a08ec131819d03e2134400980470406107c0e685f716a9080e3ae80e883e308ec0018263033a06142b6812100b63c5c01c82670e0214c40098e8f01d107760d681dd05aa0b3c161903b27563e2a0eed04d05960b247c693ab2079076e07f80028383010c02581ec8337047c216841f023e0bc40e0819b17ce2f145f2824f17e1075e17b80e9053a0a7c3a487b0839317ec08741c19a36009c5f7419b884a047a04bc11f164e066c21681bf0462007c04b8d1a83372c9c0df801f04b621f40ee819b1a36007c0138097884a025a0cdcbed0842066a0dfc42d004906e63578563095106de5c68b2718da24d468f41b38cca52ba031c02d2a0e018a0d1c7cb0c8905d61b0896482c7154c991412988fe000a092c3910005048e00f94c8822720340d941078282547a074c5610005026612c88070201022633685a280df16d41a3405380c60124016800500b6014c2c0800900de2d845af8b5d08ca157c039910b018e4b8404c406f80a6001402d808918520f2c02480090b02018c016800500b63084090807f0abe) (q (ReplayFast.packedGroup 6 0xa4005801500d20dd40018055030a05cc01d842500df0fc41a480210dbd01a633985aa8077000c23687ef110221f400a8333066e00a400586df017e0a44339845108560564018c14702d500560018029001601542b684d1002653f400a846d012e00c41f886de8063000c267808d007600c200ac00b0052000c02a84d129fa0054263856d068a08a400184d1008e0bbc71640558982201c1bb93b10ada0d62014c00300aa00a406b80450eba002c01f86f90a5a02643f5836d1e1601a43398379038900a602a8807000601d412385fb005210bc2109017056e01ba03ac45100e9023e26f86bd0cbe19cc411405588a20152034c003011e002c33985af0a2a14044ce865f07fa2034034405581d6002c02a86730b5e0324001842b0052058450381130bda03cc1f8880d01e9058628a80fe822719cc2e9816906e20e9c07f40558192015407580030386113c15485fb005215bc213811302c20ce44ee41c388a2076a0b0c28501b2150a089c421084e0d0a079c3f10641032602a80eb0016000c06485170a2219cc06b875d0226076c22980f282274d542c440f381e60a9c0f2898b07160d72064c00302c2035c06483fd0aba044c010843f07690326075816101ae000c4ce80c907e203d20b0c0eb02c2002c28281c3097a02e41fe879f041211d42ff81cc841317e40e6c01f0006184c30281ef08a607ca0e1c00b0a1e14540b080030c8600a41f7834d084210bc2ad847482c3007c001864b0cb605b4047802901ae08b410483db07c2070a047c65d0ca2195c325808e80ab03ac00580030cfe10b433880550576143c06b80c90226142c047c3fb01e90156075800b00aa114c25c901280ab09cc44080eb0006023c08f81cd00aa0b6485140559102000c08f81cd00a9023e0b0800301d62204314800b0ce20be4139842d0cfe08d434f82eb0eba044c22e8589075a0fec11e92db0d020a8c3af808f1f450a4605c9278847b2204001875d0b121d1a0b0c00301d62204314846d001619c4216867f02c20e2c245823d046a1a7c34e82eb0eba11742c48dbb0df649cc14892591c9616148e880c90a360cbc26684dd10824d4a11ec16109160e2c0758003110211b400584b9202e49cc10182ea82c3114c1e981db01d6000c440846d001619c4139842d0cfe143c20a86a3069217ac210823d05d503ae001816105da0fc41768045000603ac3668321884a0d0a18fc04709a10c3635e85628617216c6ab4307a2f21ae217fc1fb12150276997863101390bf62c789ec85e31ccc30c907a85df1fac51a42db982230242ef91b518150b3616a82d71fc50b2667f8c13087241ca12dc54d04b50b1640885d88583033c3368a5f18b6119431e42b78eb2219a15ac3a706a10ace518914f29b90ac6129825705d90a8e78b857708ea1c1214fc96b0aa2081a143c22f0c4e024212dc66d019e1e9c398817112aa1eca082c031020901863138060803300643a5419383260e0c04b425580b63c5a120c75d27f108f6089851c8097012c1a890128193032416a82db1d2d08c63b1875705d9088e3458a46841b083471782d71c49083616a82e11dcd082e00382cb058638920f8c185173e00145b0415d9c2e0b5473740698b5e000c07a842d087500ee3f787eb0fc20b2c16a803b2196433403490d082070b2c17f408d8006404c1af820a80630b54374400b800600c404681030015041637482c31f65040e22884a8820307c47da40d181a213e461440c99c4a0b3c70d408d8eba023406440f380061ce47d18847284a114c07982db05aa42aa079cfbd059e3e82064c4610005023e04782d501921f2c16d90b281930b6c856408f800608343e687cb1f810236005803108a21bf41ce406989da068a005c00b0eba000c23086fd006203fa02ac44f1df5002e02a800b02a1015611184550fde10b400180550dfa11843ad800b006253bc0ee815d0b2e015c049808f18521c74505405581e6000a005c0030062002c00181010062000c158805504461bf4118842108c203241a5825b0fde108c129863b046e53bc2cb815d02b2015c034808d06f60cd40828103011f023c83242318062000c1588055008e088c018800308aa1fbc0ae94ee8193000c04b848309a2005471a84cf1d8a0b0202ac6fd00aa08c4064837d104908c637e8055002a0dbc1ec83448193022c028405580060f7c13a405181ae000c064805500a208a60b981848383019405e82ef0dde0842080c01f29dd03ce0058031800611cc00180310b160b7c07987e101560402081ca0b0d9e47ac2a44101800600c416f80f3085600a2079c00300623c5c0a582df08aa1c64357403180063c5c063803102022e9c02685bf04461f0c401874d0eae03cc22a85790ff20a3408182c3272a43ec86284bb2001040e8618ff921c212ec87240f38202088c0018f17009a03cc3f7845102050406001847300061494018863b056204040e084270052037a080c75d06b6040402586f903e907060018f170062126432183ef01be00a43f782310206056c24a8421044e07d468381c08063000c15887191e2e007c24c83df00620f6425383450fa103c616282cf01e1064675282cf1de505261c48353012d03c61d18f4481bf1abc00140ab85160c2204dc4d10ca9023e16a82c31f1603c482a402980060bb406b809b011e1fac05580290d96) (ReplayFast.packedGroup 6 0x7a01fc003002a098c0c287010dfa15b4133401fa22a4e8c12581b70436205c31a4015803e1be400586f1007a54a489f8671085a009401f8e410646005201fc01f00161be49fa803d2a5210949e0401f803e00f62288000803f00f437986f516260614216802500060b7420a8f1718de19c4293801f000610b401282dd1e2e44fc00886bb007a1bd490b849f05a610543798b13030a31bc29395290ce21afc33f8235084a071c09285190d362104303403d885a0094001803d0476014401f84151e2e0e9c1a8882680a3000c38282dd085a0094001804f019500f62168025000600f4382803f1e2e144c28486a6807f0b74001403d98d2209a00fc0030cfe007c5324035a1d20b0c86d402989be1482011c3f9049d007e35e80e90182030c1fc865f085a3b22006d215001a0ae4001400782060402000c0070006000402880b90406043c014805706ea417c128838120da200483486e501d21d8c835834b0ece1d943a68e6f1cda39c45d3859d09d209cc00f802300d20614725817502be059c31b84ff20c6419422c85b905261dc44d889b511aa26244e882af06521c444b988188053014400080b9000600a410180e9061a043a014c42d0052000c0288001017216741398883000601440008ba70bf60152014c007200a014400080030052043c81e838900161454287875d007a00fc29684e920c6419483587eb0346419a003c051000217ec0038051000202e4001810f006a2e9c2ce801f0046364402e80e900ae1d943b380691c96059c27f834e80d319cc0c783f91de1017602880010006043c5d3804d0252000c6c88051000202e4087859d174e013401a800701d21af4366876504ea01741c383f105f610940ad834902da13fa02ec00300a2043c00080b901d21d9436686c51b222e9c2ce8023006a001c04783f705ee0bec10882a502b60f943f8913480af000c10180e90906043a01ac2d71d05001e00080510006072400080510bf6000c14c80b9088e03a43b186b305160b5c847904b05f63fc4385812105c5000600181ad001613a4028850f0a2a001c36e871900020b0c82a905300ae3cdc09a84af006a411c1469057053a0c0c82d4035806a017433a8083114e22a4196893f04fe1aac238405785320a2c82b90470dc212b43eb870f0cea1cdc4d389a9065a24fc0a6827e8003000c0d68051001613a4287851520c6419402b87c30fd61f84833906b0dc212b438481a3053a1cdc0008f39134e0a2c196827d2091015e00181ad00a21c64830805705320a2c82480690b163fb2034c003035a001c82f838f20ce1c3c00580510a1e419428a9063095a1b8482681dd0696111ca2d91730f9623f48358927007e23ec1e74057800639c402881ad0dfa39bc17981f90016143c832871920c2001ca01851520c6417c27481dd06963ce42578057051a41241c7805d006a13a4223841f0856109413c8d2518e223e447e88ff243e463449f8927115a349c48b8c4d08de0f34488808280af3ce483382a5053a0c0c83540518006014403482d505964132028c00302ba372c02b805101fe002c092806d146a21f444087ef07f219cc2108203084a02fc0a3859b01b22d22036c00300a203fc36f842d084a10ac05f8057146a22043f781470882166a02bc00300a203fc037800301fe014400581dd0046007c02b82731d99015e43e806d03be015a037ca350fde056405f820280ab01542c881ad00a20e7c3b187f505320d3a02ac1ad05c60146028906905aa3e5a028c2e1058d00ee2b68267009a167478b80bb013500c61ba9044801b3bd490f9192800f001c0b68029001a013412c80b70056000c00580110046107c1084023885e0252003c00d000600a4005805505a2145c73985150a0a4eac38c86fd00460cbc25e8187030a001c179865f236221f42f44023801a000c014800b00aa0b4428b8e730a2a1bf40c285fb000e00c4179887d1102008a018c67f0d06008a003c00705860d92011c0290006002c02a800d0bf60b4428b8e73030a013438c86fd0046162c262814106020a943f5806e804700a4001800b00aa00342fd82d10a2e39cc0c2851500760144018800b001a00a4036809527561144011805680df002c28a800304c20bcc73582c31ce1014600680030052002c02a82d10a2e39cc28785150a0a220c3bd8451030a0984028841f0ab605ac73e865f025a39c2028c6850842156c32f4031801a000c01482d1009a1c6400f84c505c6220c3f08030807700ec1618fff1ff616ec7f4403b9fea3fdc2dd8fe68063114405581ec802b004c1018050801b114400180290076002c288801506ea0dbc006864f08da18a451a87590946082c183816d07e6405c1a4821109f60ebc00d8273094a047c95a916a801b114400180290076002c283801506de015443e87eb110210940378337001a464c2cb807508560bec018407588a201d2006c06f101a005419c83370b66000c014800b00aa0dbc1ba803b0fd61094440887d08a2141c28085110b962c9400685cf0f3e03d4267808d012a089c4a38297028e211c054408d88a2000c108801b017a056495a812713be166a037c0030052002c02a801506ea00ec3f587e1084a09641dd806f011a06f4592408d910221f4228802906de464c2cb80758856000c2678003128e0a5c42380cd00d33e2c1618f8c8077)))) (q (q (ReplayFast.packedGroup 6 0x46c429f8165093a088410e81c0802b160402d80150d5217bc94984610dfa015a00ac0150dfa02ea00ac5810fc202ac027805b0f26087409984610eba035c0038295010e00544238034815700042c0805b190602e43f080bb0dfa02ac230875b0a7e051404380fd12c902ae05d80b90fc20b9408880aa8177002406b40b98002320c3f28572816f01041ea838a80ab0154266801e816b21840854077800201da043c00112d90216000801f1b3a36844b5829f091e0bc2025c00108863224000844310f6012c8fa8557009e31a402d808f003e07ec05b825b1b06058c6988435107a14cc04383d701c9012e000872f011e110c00f804b010a08fc02e896b0002189c027805b01f202d46ef8dbd02c6443c3d388ed1a6902d6000804f00b602d448c408590f6023c00f87e50f9e000402d80b71b0a000443d87e5031a151c04240b780021cbc4b5404b80021cbc43d808f0886007c02587e50f9e01744b5800100b602dc07e8d82816f000453c85f110f61664353864910f21e543f280af1b4e05f45d0405d80023222025c00108863224000804f0e5e016c43d808f003e012c6c08d89019e1194243908728ea3e6a025c001009e023c02d80f9003e012c6c980b51b05012e00f848f011e013c0fd805b01f2110c0b186390096443c3d087a7016a01e40d2817100ba07c2025c001009e1cbc02d887b003e012c6989453107a25d205ac0cf0e6211944aa9244815f000407e40a98cde187c00f87c3244227941b181d502e202c44fe919901b9026e000801f236a20e416d4095800210dc6ab409380022e8a047c001182502360008d5681071554565897124ad00fe000861f0cde31a48fa823f05fa059401f4077805a221203ac001049100ce000803280df05f4160403f8c3e19bc01f80dc80db06ac664406b8cde31a403e93f680d3000444240658002198c60940558dc6428c25980f0807b02640a9402980021c52011c001000a361452e8d95019e060c7c1401f8002081a00ec49b064900562a2804f10f6016c01c93c50d1211842be801b000a0054016881c803700040ab4015800a016c43d802d18550046000813c801b06d40c581f2800700140018011039600345ff84310806301a006c00d002900460028015187a003622480108007003400089c700060056000821728350046000800500220054206819a802b00044d2800d12460b0c396809f07c60a9417b90de8023000c006c0051875002e0008005134a03f4005800d21d64c3c8ee83d706d6066a006c001000a269400581bb076e0f1c0778003013e0104348853d186616846128c1d1dde11aa005c00100160f0400189ce8017000422589850f7606c44e740038002269425a939b105a15fc30a8217000a000c22489230e5a22d45fe4003813e112c00183b7078e03bc02081d3054e0ebc39692770709000e000844b088a0e942d6400180ca06fc01e800b00020054001400b801600041ce400b8bf6037c000c00d0002002c001803d01a20b347e54001801a107c00f800104da09bc01e82ab047619fc0a8842d085610940018671227e016c03480110d3600a4011806b05ee0a94036801b003a084402a406d883e007c02d803d227e19fc215800300da08340378021119a0af2037c1c71dfd01b6012800280d7000c01e800d0951008e3d880a7003a0844011820b0072148c03591b10e421f02011c585041a008a014c4fd092200e2008c01f227e19c4000826d000627b408c84910951003620f801f000209b4137803d055608ec33f8151085a10ac212800309c213142ce8011082a3c5c05d81c70ce244fc02d833105f201b4244800d135614642f585d6801b3c5c02d867105c619fc34d850f0aea0ab4006828d0e3600a4184400d854a0c0c006406d851e1692034c67117b615d426e861f0231019620f801e802b005416b8396803f007c2168c05188e10945fe920b13f210ac44f8a6317a5017631381ee80af5094357805705ee01743ae846080bb0b7c057405788ee509435784bd0a0a2bec28b819107f1015612b802305f601da028c85d0985013e03d81d70e4d012e6c08b391b0632046ba8639173900a600882b10ebe1f042708065005208c201fc6a1029e1a9201dc55906cd0096107805b1469007e00180930815005686082cf21f1004e19d85fc801b003488991110f9243d2006cab121f21f143e990fa800300340008314801b0034001801304c6220402d8015003d0036001801304c6003422880150076004c001826308a20b7400ac013047610b40128003082a0ad478b401384760034001819d08a200540dc8827001a000c13a80130ac615b40c280030406099a01dc24108b9007e00582dc802b209c228823b033a08d42168025000600540658045009e3c5c90b913f036e012c4c5401588a20034005805b00061abc001875d08b9003621680250006005413186fd0e020034000869f0d3208ec0c2819d00750036001801504c6003400f823b0339007e001801504c63be2006c42d002a1c0437e8003004a007c01f8f17001900fe00f842d03ae0be400a87010dfa1bdc001856d04c61af435d8025242e44fca9487c1222a4e8c001830f030a00fc68f8d05016a348a01fc21b02fe0c5a00fc42d03ae0be400a87010dfa1bdc001856d04c61af435d8025046a08ec0c2803f1e2e485c89f87c10662) (q (ReplayFast.packedGroup 6 0x2b0c00f407b800e017c04380a7252e0122038c08707921874047846700ad017624781a8808b011437c807a80870bec06b40218d3a218a00dd21f0f264722007d13f004a023c02e800f033e0082007c1210f4e096c0b8802307d2226c067802900de07fc00280870a5201c49ce8535102202dc019400980460fa404580cf005201bc002801f0036010c02e807d00fe226c00780410bb2204492f87690752002203fc02307d2022c014801f000a010c02e807d0c3e19bc12d816513fa008400380dc80fb07fc0028171238a297c46d88ab119e065442280708087008c002801b003e0fa404580cf005201bc0ff8443014e02fc0218071001e01fc455807d02e2471446b88db129e24ec467920b1e9200ac214948080fb27f4373806900fa3caa021c3e9017e030c01180290176010c1f183948087189c1178443014e216c1f480290116010c0ff8005032a226c02a85a901120302061c023003e022c06786950cde1a64243889a817f110c053885b003e0fa4014808b008607fc0028023017e19bc44d80550b52003c044822f03d6189c060c021000e045205fc023000a006c00f83e9011600a40ff80db00e2003c03f88ab0c3e059405f8171032e471446d893b119e3d240e89481076e21da05fc023019e27f43738f2c80f701143c480d6804701ec01140bd80d244fa01fc66f292e00fa004c0cb04c9001e0048006802320dc007c08f004a003c04940078022001c17640bb845e4fda000c001061502e600082c88167000411140ab8002066a053c001138d026600081308117000448c407180022432037c0010a6d017e000896a80af00044b2405580022972027c001081d01360008410808f000418c404380020e4a01ec00123e900e60008244806f000455c40358002090a018c001047d00ae0008d3a8047000459e40218002363200cc0011b31005e0008cfe802b0004443401380022222008c0110b02001c844401180121edc008828d0611004602d8007001200e43db858104a6013400c8021022203b2003c00700460052003c0010022160400387eb0fbe1b64088804f0012004c112805b122627b43b4872f0056035c08380150c8e192432587af0a7608fc00b83b30c024b9c01883ff11be1112018c00101ae031c00f83a1088a0cdc0438097006200140958817121e30a2018c001297a36144878d94805700042c080070fd61f7c36c81110026089409880010b02001c3f587df0db204441808009002608944f6872f0c8e1924325853b047e180c300802b0062079c1ff8a368057000400387df0b02191c29d87eb00261b641128111050208fa008c0010b02001c3f587df0db204440048013044a1bc402d84610eb24a4c2f786a10c96008c11f8f1701ae1a3c0088a0905a20dbc9734023800e1f7c2c086470a7612743f5801312261b644f6814500460794945402385320a6c0fa829b053245a40c940158002160400387eb0d4217bc02f84690261001e003936480271aa435385ef14d5003e2af806e800f016c00a8921001e001c3f080130c8e196432d80350dfa1184172802b0046160424d83010a81008e24d86c70b02248439787070e561a8c41f800100b6466400f8041054a025c38a825f076e4f041ff80310472013c01180368057000401a805b0b020054490800f000e1bf423082e50026139432d865301aa1f8433f83b30086010413482a50e2a054c01e89b310160cfc14193c1034200ac3139305093a078a021c04100021c540a9833f04d200ac038874a8027000400780d50b021ebc009845f008608dc38a80410175010e2c087af001e03543f08013076614ec24e86010bde00d41728001008209a438a8043067e0062021c80f06f6022c0bc8826806b003c05d401380b6160400a8921001e001c23086fd0df6002402a4007803e1d7424080d7000e466413884b10209003e3f080151242160402d80b3001e002402a804d10061d6c2df853e801f0054174800f06020a82007c581002a24843f0872f0a8214fc409849d0936191c32c865b09ca07f400083b30c02180c17482e708be1204059801f00b6003c071831b04720a9c00982830e9e00f438a4013802609ec19e93c08027209c1bf809902dd003e1d985ef05d20b9c22f805b009e11f488e8035001e064c3d591a503e9003e000801302a6052438a8811001e0004043805b0086304c5b2802d00fe313c5ff40138002016c009804300ae304a021c001000a1f3c48c890d0f4a355a01ac0010c0617bc1e881f3076e00d404b88270e2a084c4d9831d054209dc01b80051b4a25946d48d3a806f000404b808700b6304c9f8802d1b86333409540358bde180c67540158b02016c00a804326ca1f8401a8037150a0c4c00b874a806f160412a8035827e052c4094015a6ca005405d80470fc2117c055858100b600d401b9177014e4ac424e8540806f016c337861f006e05943d64037800216043c98037239d00d605d804701aa1f842c0805b006a1e4c33781e903c207944599215060a545c315865b09ca1ada01ac0010176005422f80ab0e5e016c0629177006a015e01689c6806b16040208087009e00d40f2800100b6025c0118c12806b00040208e0b104e04ca012c0011b09005600a93650fc21a7434c802500124f12012c0d50b02016c33f86fd008e0c7c14a802508c2082c3ad857d2526) (ReplayFast.packedGroup 6 0x19c400e8575105617bc2468439011a25cc2d48f0902ee20e2007c00f011900be21f802a805b06ac3128003000a161c3b088ab0b524b4428688cb114a118c4f38c4b0e5a32ac264805f091a19e40a1401b8036000c053800b00460014015845700ae1564016808d000207fc90589f712ce00bc02380a700061f0c0028093010202f400f402f8f3600140268025229a176c202402d8006029c0058023000a00ac22b807e8037002c03680228017029c3cd8003000a002c11c82330126015c0fb80158e2e0234009c4310055002e0018005001600ac21e804e8017000c002800b0126000c0029449004a189c0538835286a2b44548801f01ee12342ca80a100360552005c0a70f36000c00584370e2e015a005c005011a00040ff920b010227cc00f921f27f6009427588aa8007000c053800b0079000e00580570026000c04780151876016c031802d18d2014c0339153210d0056047801517fa00bc5b2800b00ae00d40118775086e263201ac02f16ca185c04780150026002c02b8bfd000610dc0868c0501c2080417a860c805f023c0058057002a2ff400180b3086e3014905840113f202ac4eb83c5186e188c048400b802a2ff400580a7005e014461d402f802a2ff400580a7106a023c0d88013000e016c024806300be30a407d923d003e175402e400b802a2ff40098003001630ec003935f010e017c00f8163015e008a005c08f00261a1c21c800a802b10c421e80570026023c602800b087e01ea009c01317fa0054047800300ea00d4011401380ea008c001808f0072016415f80a7011e004c02f80750046000c059810d086e30144c68401015600bc5b28083010230ec00f859512b501d602c80a70026017c15f808f00ea2ff431683c1010d01d6009805f057e0164036c0a7212e005202cc03d0026017c15f805900461564043806d18764d64a3d406d810e004c02f808f057e016401183110ab201b45fe80fb0006023c92589331176112c09d83b7079601e447b8b6480db023c92589331c2a021a01ec44300ad004e0098023007a0166001808f088600e201ec0130046000c047803d190600e201ec03d17fa029c0098023057e000c0478c3b00b2015c21b8c0501c2482c4fc89d7036627fc614852b003d01665fe80a700a34e6c043403d8026008c001808f087a00e602b8035a53a021a009c2bf0006023c1888013187600d40538039087a015c0288b650c4e00f4a0380f718521594218808f0622000c60292ad1176421409d807909e1014621e8057011e0c4423c8086807b023c01a80a7057e0c440098c3b007210f402b84310006189ca038c29037619ec0478c05131a081495685e112de42141eb8797114230dc0b88a3f18b613548a0801e8073029c04780b317fa00e402b8437180a2634200818101560a1c5b24039811e2ff40cc8086806b0afc043808f0622110c02b9461011e081421f8bfd0782223a009c2bf011e004c0288bfc802710fc15f8687011e0c440018012802b10f402b4013802641ba001c00317fa00f405380350166005402c80572532263c0368c3b007202741e28c3700ea007c8d78d8f292101d63bc854f1852106402f406d80062ff402c80570362005401e80a7011e0124031800700b6007c02f9357185101660018bfd007a029c01a808f045608bc0118c3b086e3014200920b015627e44eb83c528d24e9461b8c29129a007a00ac2bf010e023c0018bfd006a005402b822b045e008c0d78c3a802b000c5fe803d014e00d4047939b033230ec18882390045000e036801f006a00f405380870006008c00a8057045e30ec2b4947d0866301200ac003004600f40538087002a017c07d83b8802b023c01e80a70006085c01c8077006a189c011808700da007c0dd800717b60afc18887331c3a0f741e380ab051210c40729153090a43c2001c087007a029c0478035037608e41158c3b002a015c3dd800308960f1c04f805880db00d40dd803d014e023c21e8057010e01b40118239014230ec00a87bb0006112c1e3805981561a4461b8059286501b6047803d087a015c05381210072018c03b82bf227e425c1888c2900be15942bd90f2807b09ac047803d1876021c22181cb00ad01460d78086807b00d40478239045e008c02b808703620f0401e82bf0e521744499801f22de1dbc10f895300bd00f601a822f00ae023c059800700b610e402f8c2900a2301201ac08f00fa038401e8bfd011e01f46028b6503560efc0368c3b006a01d430b810d0886029c41a898d10d618344fa89f90cca233c4eb8c2903b20cac073824c80db00f45fe807d00da021c4178b650c3a023c60281ab077e110c02b89bd2632547475588e3015605c4408891b0da101b66028b65007a2ff40d5808f014e20d44c69239125e060402b89f50466233c011806d0622007c0318c4080fb01f403fc43700ad01f601e8bfd011e2d9421c80a70c66021a01ec431007a10f401a403d887e023c60280a7007a0afc5b2807d00ae2314043407d8466008c18894e7010d00f6047843f014e00b4029843d0079014643d87e5004603ec44c93cb11ca259c084801f22ea164c32489b900a220ec1d983ec8017001460280871876072c5fe843f00fa008c0438015014e000c201800a80fb021c0028c3b279235e402f8b6500fa45bc9568a6304d6029a03ec98f274a))) (q (ReplayFast.packedGroup 5 0xc002800d0032002400d805f00161f0c034800f0ce215d404c400f8006015c0fd80050016008c00680190012006c02f87c300d2029c043882d004a1594067800f003e1864399801118d200c400a846301622c4c0b88811238a2364424401580060014006801900121f0c034801118d219bc005801b00be008c0128565019e003c4598015010e007c399801d03ce065412e839b233212fa00ec0b113fa48548cc80448023021c0018005001a006400487c300d2002c00d805f004600942b280cf001e007c399804d1156026c02a8011058216f400b87dd02e20b1200ac02513da0154039400f8c4a0622005c0090f8601a40018005001a00640538087105a002c02f8c830222160ca9280570db2024c3ca8e130029003600180050012029c0138057010e199c30a8c530056230c218808c8013000c002802f000600140048019001a45bc4c78997010d00360048003000a019489980568013000c00280870012008c006801f0886015c00780250246024c0d38021115600744c34021800600140178003000a00240118087001a110c02b81230126012c15f80a9001f10fc0078463001a110c02b8003000a002401194490126069c338804b010e02cc0158033105e143441c80850c3e02b405a808c801f003422180570006001400480232892024c0d3804b057e007c043843f005600cc91089e506c64b44a13919f107100360048023001a021ca24843f00060014049802b006600b2006c443000600343e180870012008c02b80050246024c007804f006a008441c869903f6189421f802b29d2238c8974021834e18740fd867d0b5214d4a6e817d0566235c4e4884312f2118c051848d004100d60018005010e002401180570246024c05c803f115614d400ec43f0065003e0018005004a034c02b80090046021c05c8093001e22aca0085c10065003e0018005004a034c00680c70f86189405c866f00820372006c0090046021c0018005057e10fc2ab947f19a6024c0198057280222aa004c009001a487c9af801d057d003600486250886015c0018005087e00ac0d88121017202cc018800f057e00742c3923100be03ec17f85590076239445f800d018e00d47fe8041008500d609780a5039d00362ac80fb026e01e41f18041268e00341de80431ee9003e00484430006001443d8439001d00760018005004a033c02680090c4a110c02b843f005606c40fd81211cea159402f87bf0af6125c8a2930701ee526c26a82191fba23844728957117e13dc3e48138801300740018005024210e4004808c803b000c0028443087e00ac02b8087003e058c02f87bf00960afc399856b0c32) (q (ReplayFast.packedGroup 4 0x401585a90021004e00180050012029c043882d001a006400582bf001e0054049803700ae384c04680170696045c009401780060014006801900160afc0078015012601c400b401584721b24027400f80060014006801900160afc011800f002a006c117806b086e00a200dc0150046003c0018005001a0064004800b057e016c012800700be033c02680a7010e20b4049861d003a006c00f8463248a25644af898111ba08540b8817b242a025c408884908661cb403784da803f000c0438009014e20b4002800d0032002c15f800700be016c0128023002a007400d80930c3a19bc30f80b1162605c440891c511b626044678849113a4aac39683b7012e17743a3401d800a024c337861f005600cc0d594e912b24a0c231811a8037000c0028023001e07fc04a40158046003c0018005001a0064004800b057e016c012800700be013405388ab0b52135c33d8005087a10dc015808d0002004690581ff1145003e0018005001a0064004800b057e016c01280cf000e017c04380a700ae07ec39887a7221e096c46b895512de05c403c88ab29ba4a0c8eb85a90c1e024c2318055012e189c2c98061099600ac24689088017000c002800d003200240538087105a1f0c034800b0046006c02f800f023a27342cf801f0126124c21e8032801f) (ReplayFast.packedGroup 1 0xf0006001400680190012002c15f805b004a001c02f84d7009a029c33d801318aa10dc21e88ab011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36572 : (runProg 6 (evenMask 217) (s36572,get4 s36572 0) p36572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [39] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h87 h88 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2902 49),(R (R Z7117 u64 64) u88 88),(R u1 Z3 1)⟩,⟨(R u45 Z631 45),(R Z3979 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1520 30),(R Z5138 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2238 107),Z6005,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z162 u20 20),Z3310,(R Z7377 u16 16),(R Z162 u20 20)⟩,⟨(R u87 (R u84 Z967 84) 87),Z4465,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1775,Z5269,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6276 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z328,Z3506,Z7695,Z328⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z4767 u78 78),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z1975,Z5616,Z1975,Z1975⟩,⟨(R u113 Z2557 113),Z6640,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z477,Z3722,Z477,Z477⟩,⟨Z1353,Z4979,Z1353,Z1353⟩,⟨Z2083,Z5761,Z2083,Z2083⟩,⟨Z2772,Z6907,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2992,Z7225,(R u65 Z28 65)⟩,⟨Z752,Z4088,Z752,Z752⟩,⟨(R u95 Z1601 95),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u107 Z2270 107),Z6050,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z185,Z3333,Z7417,Z185⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4545 u62 62) u126 126),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1837,(R Z5311 u124 124),Z1837,Z1837⟩,⟨Z2482,Z6336,Z2482,Z2482⟩⟩,⟨⟨Z353,Z3581,Z353,Z353⟩,⟨Z1258,Z4827,Z1258,Z1258⟩,⟨Z1994,(R Z5651 u124 124),Z1994,Z1994⟩,⟨(R u113 Z2612 113),(R Z6710 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3771,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u95 Z1387 95),(R Z5018 u124 124),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨Z2099,(R (R (R Z5786 u62 62) u124 124) u126 126),Z2099,Z2099⟩,⟨(R Z2810 u23 23),Z6936,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3047 u124 124),(R Z7301 u16 16),(R u1 Z45 1)⟩,⟨(R Z825 u78 78),(R Z4168 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 Z1617 95),(R (R (R Z5188 u62 62) u78 78) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u45 Z2312 45),Z6144,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3399,(R Z7485 u64 64),(R u65 Z237 65)⟩,⟨Z1096,Z4588,Z1096,Z1096⟩,⟨Z1876,Z5474,Z1876,Z1876⟩,⟨(R u113 Z2509 113),Z6406,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z381,Z3637,Z381,Z381⟩,⟨Z1301,(R (R Z4881 u62 62) u126 126),Z1301,Z1301⟩,⟨Z2047,(R (R Z5685 u62 62) u126 126),Z2047,Z2047⟩,⟨(R u84 Z2664 84),(R (R Z6778 u16 16) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u107 Z556 107),Z3823,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1420,(R (R Z5056 u62 62) u126 126),Z1420,Z1420⟩,⟨Z2178,(R (R (R Z5835 u62 62) u124 124) u126 126),Z2178,Z2178⟩,⟨Z2834,(R Z6976 u88 88),Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3147 109),(R (R Z7333 u16 16) u88 88),(R u1 Z100 1)⟩,⟨(R Z906 u20 20),Z4338,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5238,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2329,(R Z6230 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z283,Z3462,(R Z7622 u64 64),Z283⟩,⟨(R u30 Z1115 30),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 Z1925 109),(R Z5507 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2525 49),(R Z6466 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z4915 u78 78),Z1321,Z1321⟩,⟨Z2063,(R Z5729 u124 124),Z2063,Z2063⟩,⟨(R u113 Z2719 113),Z6863,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,⟨Z1451,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1451,Z1451⟩,⟨(R u43 Z2221 43),(R Z5861 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2868,Z7032,Z2868,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u113 Z2930 113),(R Z7182 u16 16),(R u1 Z9 1)⟩,⟨(R u109 Z659 109),Z3997,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1525 30),(R Z5148 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2242,Z6012,Z2242,Z2242⟩⟩,⟨⟨(R Z167 u20 20),(R Z3315 u124 124),(R Z7383 u16 16),(R Z167 u20 20)⟩,⟨(R u84 Z1017 84),Z4476,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1781,(R (R Z5275 u62 62) u126 126),Z1781,Z1781⟩,⟨(R Z2456 u64 64),(R Z6286 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u87 Z332 87),Z3525,(R Z7758 u64 64),(R u87 Z332 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4773,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1982,(R (R Z5630 u62 62) u126 126),Z1982,Z1982⟩,⟨(R u49 Z2576 49),Z6653,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z485,Z3737,Z485,Z485⟩,⟨(R Z1358 u94 94),Z4986,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2087,Z5768,Z2087,Z2087⟩,⟨(R Z2781 u126 126),(R Z6917 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2996 u124 124),(R Z7236 u88 88),(R u65 Z32 65)⟩,⟨Z772,(R (R Z4114 u62 62) u126 126),Z772,Z772⟩,⟨(R u95 Z1605 95),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u107 Z2277 107),Z6073,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z194,Z3352,(R Z7422 u64 64),Z194⟩,⟨Z1062,Z4554,Z1062,Z1062⟩,⟨Z1843,Z5433,Z1843,Z1843⟩,⟨Z2486,Z6350,Z2486,Z2486⟩⟩,⟨⟨Z359,Z3587,Z359,Z359⟩,⟨Z1278,Z4837,Z1278,Z1278⟩,⟨Z2009,(R Z5660 u124 124),Z2009,Z2009⟩,⟨(R u113 Z2617 113),(R Z6719 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3794,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u95 Z1391 95),(R (R Z5027 u62 62) u126 126),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5797,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2816,Z6944,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3073 u64 64),(R (R Z7308 u16 16) u88 88),(R u65 Z65 65)⟩,⟨(R Z829 u78 78),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1636 30),Z5209,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z256,Z3418,(R Z7571 u88 88),Z256⟩,⟨(R u30 Z1100 30),Z4620,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1884,(R (R Z5486 u62 62) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2513 113),Z6424,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z388,Z3644,Z388,Z388⟩,⟨Z1306,(R (R Z4896 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2051,Z5697,Z2051,Z2051⟩,⟨(R u84 Z2673 84),Z6787,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,⟨Z1429,(R Z5063 u78 78),Z1429,Z1429⟩,⟨Z2201,(R (R Z5841 u62 62) u126 126),Z2201,Z2201⟩,⟨Z2844,(R Z6980 u88 88),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3211,(R (R Z7339 u16 16) u88 88),(R u65 Z115 65)⟩,⟨(R u84 Z921 84),(R (R Z4363 u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1744,Z5243,Z1744,Z1744⟩,⟨(R u45 Z2334 45),(R Z6242 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z292,Z3467,(R Z7646 u88 88),Z292⟩,⟨Z1140,Z4736,Z1140,Z1140⟩,⟨Z1943,Z5593,Z1943,Z1943⟩,⟨(R u49 Z2529 49),(R Z6480 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3686,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1325 30),Z4922,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2067,(R (R Z5741 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2734,Z6871,Z2734,Z2734⟩⟩,⟨⟨Z608,Z3866,Z608,Z608⟩,⟨Z1466,(R Z5117 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R (R (R Z5869 u62 62) u124 124) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2874,(R Z7041 u88 88),Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2946,(R Z7186 u16 16),(R u65 Z19 65)⟩,⟨(R Z665 u78 78),Z4020,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1533 30),(R (R Z5154 u78 78) u124 124),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u43 Z2246 43),(R Z6028 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3319,(R Z7389 u16 16),(R u84 Z175 84)⟩,⟨(R u84 Z1024 84),Z4496,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u43 Z1792 43),(R (R Z5296 u62 62) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6296,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z336 87),Z3553,(R Z7845 u64 64),(R u87 Z336 87)⟩,⟨Z1221,Z4805,Z1221,Z1221⟩,⟨Z1986,Z5638,Z1986,Z1986⟩,⟨(R u49 Z2587 49),(R Z6672 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z499,Z3759,Z499,Z499⟩,⟨Z1368,Z4996,Z1368,Z1368⟩,⟨Z2091,Z5774,Z2091,Z2091⟩,⟨(R Z2785 u126 126),(R Z6925 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u43 Z3011 43),Z7255,(R u1 Z37 1)⟩,⟨Z811,(R Z4124 u78 78),Z811,Z811⟩,⟨(R u95 (R u87 Z1609 87) 95),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u45 Z2301 45),Z6092,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3372,(R Z7430 u88 88),(R u1 Z211 1)⟩,⟨(R u87 Z1070 87),Z4568,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1853,Z5447,Z1853,Z1853⟩,⟨(R u49 Z2495 49),Z6376,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z366,Z3613,Z366,Z366⟩,⟨Z1283,Z4854,Z1283,Z1283⟩,⟨Z2020,Z5664,Z2020,Z2020⟩,⟨Z2642,Z6742,Z2642,Z2642⟩⟩,⟨⟨(R u43 Z531 43),Z3810,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u95 Z1398 95),Z5043,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5809 u62 62) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2820 87),Z6961,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3077 u64 64),(R Z7322 u16 16),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4232,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1661 95),Z5215,(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u109 Z2321 109),(R Z6172 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z263,Z3436,(R Z7575 u88 88),Z263⟩,⟨Z1107,Z4676,Z1107,Z1107⟩,⟨Z1888,Z5493,Z1888,Z1888⟩,⟨(R u113 Z2517 113),Z6432,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z397,Z3654,Z397,Z397⟩,⟨Z1311,(R Z4904 u78 78),Z1311,Z1311⟩,⟨Z2055,(R (R Z5707 u62 62) u126 126),Z2055,Z2055⟩,⟨(R u49 Z2688 49),Z6812,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3845,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1439 u20 20),(R (R Z5070 u78 78) u124 124),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2205,(R (R (R Z5850 u62 62) u124 124) u126 126),Z2205,Z2205⟩,⟨Z2852,(R Z7000 u64 64),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3237 u31 31),(R (R Z7352 u16 16) u64 64),(R u65 Z126 65)⟩,⟨Z926,Z4432,Z926,Z926⟩,⟨Z1754,Z5247,Z1754,Z1754⟩,⟨(R u109 Z2357 109),(R (R Z6248 u16 16) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3493,(R (R Z7672 u64 64) u88 88),(R Z297 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4753 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1964,(R Z5605 u124 124),Z1964,Z1964⟩,⟨(R u113 Z2549 113),(R (R Z6489 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨Z1336,(R (R Z4935 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2075,(R (R (R Z5750 u62 62) u124 124) u126 126),Z2075,Z2075⟩,⟨(R Z2755 u62 62),(R Z6885 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z614,Z3881,Z614,Z614⟩,⟨(R u95 Z1503 95),(R Z5126 u78 78),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u107 Z2229 107),Z5930,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,(R Z7064 u16 16),Z2883,Z2883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2968 u62 62),Z7200,(R u65 Z23 65)⟩,⟨(R Z746 u16 16),Z4056,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z5158 u78 78),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u43 Z2250 43),(R Z6040 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u84 Z179 84),Z3325,(R (R Z7396 u16 16) u64 64),(R u84 Z179 84)⟩,⟨(R u84 Z1031 84),(R (R Z4507 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1819 107),Z5302,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2477,(R Z6304 u88 88),Z2477,Z2477⟩⟩,⟨⟨(R u87 Z343 87),Z3572,(R Z7851 u64 64),(R u87 Z343 87)⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z4810 u124 124),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z1990,(R Z5644 u124 124),Z1990,Z1990⟩,⟨(R u113 Z2602 113),Z6692,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3764,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1383 u31 31),(R Z5009 u124 124),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2095,(R (R Z5781 u62 62) u126 126),Z2095,Z2095⟩,⟨Z2793,(R Z6930 u16 16),Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u107 Z3041 107),(R Z7291 u64 64),(R u1 Z41 1)⟩,⟨Z821,(R Z4153 u78 78),Z821,Z821⟩,⟨(R u95 (R u87 Z1613 87) 95),(R (R Z5184 u78 78) u124 124),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u45 Z2308 45),Z6112,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3378,Z7434,(R u65 Z226 65)⟩,⟨(R u87 Z1082 87),(R (R Z4581 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1862,Z5459,Z1862,Z1862⟩,⟨(R u49 Z2505 49),Z6392,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3618,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1290,Z4860,Z1290,Z1290⟩,⟨Z2041,(R Z5669 u124 124),Z2041,Z2041⟩,⟨(R Z2652 u20 20),(R (R Z6767 u16 16) u88 88),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u107 Z547 107),Z3817,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,(R Z5048 u124 124),Z1414,Z1414⟩,⟨Z2169,Z5818,Z2169,Z2169⟩,⟨(R u87 Z2828 87),Z6969,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z3119 45),(R Z7328 u16 16),Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4247 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5220 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2325 109),(R Z6188 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z272,Z3452,Z7586,Z272⟩,⟨Z1111,(R (R Z4702 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u45 Z1899 45),Z5502,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2521 113),Z6442,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3674,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1317,(R Z4910 u78 78),Z1317,Z1317⟩,⟨Z2059,Z5719,Z2059,Z2059⟩,⟨(R u113 Z2712 113),Z6833,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3854,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1444 84),(R Z5091 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2214 43),(R Z5857 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2861 u64 64),Z7022,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3258,(R Z7358 u16 16),Z141⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4461 u62 62) u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1770,Z5262,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6266 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z302,Z3500,(R (R Z7684 u64 64) u88 88),Z302⟩,⟨(R u87 Z1187 87),(R Z4759 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1968,Z5611,Z1968,Z1968⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z470,Z3716,Z470,Z470⟩,⟨Z1343,Z4961,Z1343,Z1343⟩,⟨Z2079,Z5757,Z2079,Z2079⟩,⟨(R Z2760 u62 62),(R Z6901 u16 16),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨(R u95 Z1507 95),(R Z5133 u78 78),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u107 Z2234 107),Z5972,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2891 u88 88),(R Z7106 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2921 113),(R Z7162 u64 64),(R u1 Z4 1)⟩,⟨(R u45 Z633 45),(R Z3980 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1521 30),(R (R Z5145 u78 78) u124 124),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2239 107),Z6006,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z3311 u124 124) u126 126),(R Z7378 u16 16),(R Z164 u20 20)⟩,⟨(R u87 (R u84 Z968 84) 87),Z4466,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1778,Z5270,Z1778,Z1778⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3517,Z7748,(R u87 Z329 87)⟩,⟨(R u95 (R u87 Z1192 87) 95),Z4769,(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z1976,Z5619,Z1976,Z1976⟩,⟨(R u113 Z2558 113),Z6648,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z3724,Z478,Z478⟩,⟨(R Z1354 u94 94),Z4980,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2084,(R Z5765 u124 124),Z2084,Z2084⟩,⟨Z2773,Z6910,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2993 u124 124) u126 126),(R Z7227 u88 88),(R u65 Z29 65)⟩,⟨(R u95 Z753 95),Z4092,(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u95 Z1602 95),(R Z5164 u78 78),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u107 Z2272 107),Z6052,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u84 Z186 84),Z3337,Z7418,(R u84 Z186 84)⟩,⟨(R u84 Z1039 84),(R (R Z4546 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1838,(R (R Z5312 u62 62) u126 126),Z1838,Z1838⟩,⟨Z2483,Z6340,Z2483,Z2483⟩⟩,⟨⟨Z354,Z3582,Z354,Z354⟩,⟨Z1261,Z4828,Z1261,Z1261⟩,⟨Z1995,(R (R Z5652 u62 62) u126 126),Z1995,Z1995⟩,⟨(R u113 Z2613 113),Z6713,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3773,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1388,(R (R Z5019 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2100,(R Z5787 u124 124),Z2100,Z2100⟩,⟨(R Z2811 u23 23),Z6941,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3056,(R Z7303 u16 16),(R u65 Z62 65)⟩,⟨(R Z826 u78 78),(R Z4172 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 (R u87 Z1618 87) 95),(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u109 Z2313 109),Z6145,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3412,(R Z7500 u64 64),(R u65 Z239 65)⟩,⟨(R u30 Z1097 30),Z4592,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1877,Z5476,Z1877,Z1877⟩,⟨(R u113 Z2510 113),Z6410,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z383,Z3639,Z383,Z383⟩,⟨Z1302,(R (R Z4887 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2048,(R (R Z5691 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2666,Z6780,Z2666,Z2666⟩⟩,⟨⟨(R u107 Z557 107),Z3825,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1423,(R Z5058 u78 78),Z1423,Z1423⟩,⟨Z2193,(R (R Z5837 u62 62) u126 126),Z2193,Z2193⟩,⟨Z2840,(R Z6977 u88 88),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u109 Z3150 109),(R (R Z7336 u16 16) u88 88),(R u1 Z101 1)⟩,⟨(R Z907 u20 20),Z4355,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1731,Z5239,Z1731,Z1731⟩,⟨(R u45 Z2330 45),(R Z6232 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z285,Z3463,(R Z7629 u64 64),Z285⟩,⟨Z1127,(R (R (R Z4723 u62 62) u124 124) u126 126),Z1127,Z1127⟩,⟨(R u109 Z1930 109),(R (R Z5508 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2526 49),(R Z6468 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3682,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1322,(R (R Z4918 u78 78) u124 124),Z1322,Z1322⟩,⟨Z2064,(R (R Z5730 u62 62) u126 126),Z2064,Z2064⟩,⟨(R u113 Z2720 113),(R Z6868 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z597,Z3862,Z597,Z597⟩,⟨(R u84 Z1453 84),(R Z5101 u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u43 Z2222 43),(R (R Z5862 u62 62) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2869,(R Z7033 u64 64),Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u113 Z2934 113),(R Z7183 u16 16),(R u1 Z11 1)⟩,⟨(R u109 Z660 109),Z4004,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1527 30),(R Z5149 u78 78),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2243 43),Z6016,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z172,(R (R Z3316 u124 124) u126 126),(R Z7386 u16 16),Z172⟩,⟨(R u84 Z1018 84),Z4480,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1782,Z5278,Z1782,Z1782⟩,⟨(R Z2457 u16 16),(R Z6288 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z333,Z3545,(R Z7822 u64 64),Z333⟩,⟨Z1215,(R (R Z4782 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1983,Z5631,Z1983,Z1983⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z488,Z3739,Z488,Z488⟩,⟨(R Z1359 u94 94),(R Z4988 u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2088,(R Z5771 u124 124),Z2088,Z2088⟩,⟨(R Z2782 u126 126),(R Z6919 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z2998 u124 124) u126 126),(R (R Z7237 u64 64) u88 88),(R u65 Z34 65)⟩,⟨Z808,(R (R Z4115 u62 62) u126 126),Z808,Z808⟩,⟨(R u95 (R u87 Z1606 87) 95),(R Z5171 u78 78),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u45 Z2298 45),Z6076,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3355,(R Z7424 u88 88),(R u1 Z195 1)⟩,⟨(R Z1063 u23 23),Z4558,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1847,Z5439,Z1847,Z1847⟩,⟨(R u49 Z2490 49),Z6352,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z360,Z3598,Z360,Z360⟩,⟨Z1279,Z4838,Z1279,Z1279⟩,⟨Z2012,(R (R Z5661 u62 62) u126 126),Z2012,Z2012⟩,⟨Z2626,Z6725,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z522 43),Z3795,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u95 Z1392 95),(R (R Z5034 u62 62) u126 126),(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5800 u62 62) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2817 87),(R Z6945 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3074 u64 64),(R Z7316 u16 16),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4216,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5210,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2317 109),Z6160,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z258,Z3432,(R Z7572 u88 88),Z258⟩,⟨(R u30 Z1103 30),Z4632,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1885,Z5489,Z1885,Z1885⟩,⟨(R u113 Z2514 113),Z6426,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z390,Z3651,Z390,Z390⟩,⟨Z1307,(R (R Z4899 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2052,(R (R Z5700 u62 62) u126 126),Z2052,Z2052⟩,⟨(R Z2675 u124 124),(R Z6792 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z573,Z3831,Z573,Z573⟩,⟨Z1432,(R Z5064 u78 78),Z1432,Z1432⟩,⟨Z2202,Z5843,Z2202,Z2202⟩,⟨Z2846,(R (R Z6981 u64 64) u88 88),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3234 u31 31) u64 64),(R (R Z7340 u16 16) u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z922 84),(R (R Z4364 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1746,(R Z5244 u124 124),Z1746,Z1746⟩,⟨(R u45 Z2336 45),(R Z6244 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3488,(R (R Z7651 u64 64) u88 88),(R Z294 u78 78)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4739,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1955,(R Z5595 u124 124),Z1955,Z1955⟩,⟨(R u49 Z2530 49),(R Z6484 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3688,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1326 30),Z4925,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2068,(R (R Z5745 u62 62) u126 126),Z2068,Z2068⟩,⟨Z2737,Z6872,Z2737,Z2737⟩⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,⟨(R u30 Z1471 30),(R Z5122 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2226 107),(R (R Z5871 u62 62) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2877,(R Z7052 u64 64),Z2877,Z2877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2949,(R (R Z7187 u16 16) u64 64),(R u65 Z20 65)⟩,⟨(R u30 Z688 30),(R (R Z4041 u62 62) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1536 30),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u43 Z2247 43),Z6032,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z176,Z3320,(R (R Z7391 u16 16) u64 64),Z176⟩,⟨(R u84 Z1025 84),(R Z4502 u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z1802 43),Z5299,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2474,Z6298,Z2474,Z2474⟩⟩,⟨⟨(R u87 Z340 87),Z3555,(R Z7847 u64 64),(R u87 Z340 87)⟩,⟨(R (R Z1222 u20 20) u23 23),Z4806,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1987,(R Z5640 u124 124),Z1987,Z1987⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z500,Z3760,Z500,Z500⟩,⟨Z1369,(R Z4999 u124 124),Z1369,Z1369⟩,⟨Z2092,(R Z5776 u124 124),Z2092,Z2092⟩,⟨(R Z2786 u126 126),(R Z6926 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u43 Z3016 43),Z7272,(R u1 Z38 1)⟩,⟨Z812,(R Z4142 u78 78),Z812,Z812⟩,⟨(R u95 Z1610 95),(R Z5178 u78 78),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 Z2302 45),Z6096,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3373,(R Z7431 u88 88),(R u1 Z213 1)⟩,⟨(R u87 Z1071 87),Z4572,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1856,Z5449,Z1856,Z1856⟩,⟨(R u49 Z2496 49),Z6380,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z369,Z3614,Z369,Z369⟩,⟨Z1284,(R (R Z4857 u62 62) u126 126),Z1284,Z1284⟩,⟨Z2021,Z5665,Z2021,Z2021⟩,⟨Z2645,Z6758,Z2645,Z2645⟩⟩,⟨⟨(R u43 Z532 43),Z3811,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u95 Z1399 95),(R Z5044 u124 124),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5812 u62 62) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2821,Z6964,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3078 u64 64),(R Z7325 u16 16),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4242 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1670,Z5217,Z1670,Z1670⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z267,Z3437,(R Z7576 u88 88),Z267⟩,⟨Z1108,(R (R Z4688 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1889,(R (R Z5497 u62 62) u126 126),Z1889,Z1889⟩,⟨(R u113 Z2518 113),Z6434,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3656,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u30 Z1312 30),(R Z4906 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2056,Z5708,Z2056,Z2056⟩,⟨(R u49 Z2693 49),(R Z6819 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3847,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1440,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1440,Z1440⟩,⟨Z2206,(R (R Z5852 u62 62) u126 126),Z2206,Z2206⟩,⟨Z2853,Z7016,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u95 Z3241 95),(R Z7355 u16 16),(R u65 Z127 65)⟩,⟨Z927,Z4448,Z927,Z927⟩,⟨Z1755,Z5252,Z1755,Z1755⟩,⟨(R u109 Z2360 109),(R Z6252 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3495,(R (R Z7677 u64 64) u88 88),(R Z298 u78 78)⟩,⟨(R Z1146 u94 94),(R Z4756 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1965,(R (R Z5606 u62 62) u126 126),Z1965,Z1965⟩,⟨(R u113 Z2550 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,⟨Z1337,Z4954,Z1337,Z1337⟩,⟨Z2076,(R (R Z5752 u62 62) u126 126),Z2076,Z2076⟩,⟨(R Z2756 u62 62),(R Z6889 u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z615,Z3882,Z615,Z615⟩,⟨(R u95 Z1504 95),(R Z5128 u78 78),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u107 Z2230 107),Z5956,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2888 u88 88),(R (R Z7067 u16 16) u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2971 u62 62),(R Z7215 u88 88),(R u65 Z24 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z4070,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R u30 Z1545 30) u62 62),(R Z5159 u78 78),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u43 Z2251 43),Z6042,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u84 Z181 84),Z3326,(R (R Z7397 u16 16) u64 64),(R u84 Z181 84)⟩,⟨(R u84 Z1035 84),(R (R Z4508 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u107 Z1827 107),(R (R Z5305 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2479,Z6312,Z2479,Z2479⟩⟩,⟨⟨(R u87 Z345 87),Z3575,(R Z7852 u64 64),(R u87 Z345 87)⟩,⟨(R Z1227 u20 20),(R (R Z4811 u62 62) u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1991,(R (R Z5645 u62 62) u126 126),Z1991,Z1991⟩,⟨(R u113 Z2603 113),Z6696,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3765,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1384,(R (R Z5010 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2096,Z5782,Z2096,Z2096⟩,⟨Z2795,(R (R Z6931 u16 16) u64 64),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u107 Z3042 107),(R Z7294 u16 16),(R u1 Z42 1)⟩,⟨Z822,(R Z4156 u78 78),Z822,Z822⟩,⟨(R u95 Z1614 95),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 Z2309 45),Z6118,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3392,Z7442,(R u65 Z227 65)⟩,⟨(R u87 Z1084 87),(R (R Z4582 u62 62) u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1863,(R (R Z5462 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2506 113),(R Z6400 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3620,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,Z4864,Z1293,Z1293⟩,⟨Z2043,(R (R Z5670 u62 62) u126 126),Z2043,Z2043⟩,⟨(R Z2653 u20 20),(R Z6772 u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u107 Z548 107),Z3818,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1416,(R (R Z5049 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2175,(R (R Z5821 u62 62) u126 126),Z2175,Z2175⟩,⟨(R u87 Z2831 87),(R Z6970 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3121 45),(R Z7329 u16 16),(R u1 Z89 1)⟩,⟨Z883,(R (R Z4248 u62 62) u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5221,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2326 109),Z6208,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z273,Z3454,Z7591,Z273⟩,⟨(R u30 Z1112 30),(R (R Z4704 u62 62) u126 126),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u45 Z1905 45),(R Z5503 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩⟩,⟨⟨(R Z404 u88 88),Z3675,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u30 Z1318 30),(R Z4911 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2060,(R Z5722 u124 124),Z2060,Z2060⟩,⟨(R u113 Z2713 113),Z6842,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3858,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,(R Z5095 u78 78),Z1445,Z1445⟩,⟨(R u43 Z2216 43),(R (R Z5858 u62 62) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2865 u64 64),Z7023,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3298,(R Z7359 u16 16),Z146⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4462 u62 62) u126 126),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1771,(R Z5265 u124 124),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6268 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z309,Z3501,(R (R Z7686 u64 64) u88 88),Z309⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z4763 u78 78),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1969,Z5612,Z1969,Z1969⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z471,Z3718,Z471,Z471⟩,⟨Z1347,(R Z4963 u124 124),Z1347,Z1347⟩,⟨Z2080,(R Z5758 u124 124),Z2080,Z2080⟩,⟨Z2763,Z6904,Z2763,Z2763⟩⟩,⟨⟨(R u45 Z622 45),Z3886,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1509,(R (R Z5135 u78 78) u124 124),Z1509,Z1509⟩,⟨(R u107 Z2235 107),Z5976,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2892 u88 88),(R Z7111 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2924 113),(R (R Z7176 u16 16) u88 88),(R u1 Z5 1)⟩,⟨(R u45 Z634 45),Z3984,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1522 30),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2240 107),Z6007,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z3312 u124 124) u126 126),(R Z7381 u16 16),(R Z165 u20 20)⟩,⟨(R u87 (R u84 Z969 84) 87),Z4467,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1779,Z5271,Z1779,Z1779⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z330,Z3519,Z7752,Z330⟩,⟨(R u87 Z1193 87),Z4771,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1979,(R (R Z5623 u62 62) u126 126),Z1979,Z1979⟩,⟨Z2574,(R Z6650 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z480,Z3733,Z480,Z480⟩,⟨(R Z1355 u94 94),Z4981,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2085,(R (R Z5766 u62 62) u126 126),Z2085,Z2085⟩,⟨Z2776,Z6913,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2994 u124 124) u126 126),(R Z7228 u88 88),(R u65 Z30 65)⟩,⟨(R u95 Z758 95),Z4100,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u95 (R u87 Z1603 87) 95),(R Z5167 u78 78),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u107 Z2273 107),(R Z6054 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3339,Z7419,(R u84 Z187 84)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4547 u62 62) u126 126),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1840,Z5431,Z1840,Z1840⟩,⟨Z2484,(R Z6346 u64 64),Z2484,Z2484⟩⟩,⟨⟨Z356,Z3583,Z356,Z356⟩,⟨Z1275,Z4834,Z1275,Z1275⟩,⟨Z1996,Z5654,Z1996,Z1996⟩,⟨(R u113 Z2614 113),(R Z6715 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z3774,Z512,Z512⟩,⟨Z1389,Z5022,Z1389,Z1389⟩,⟨Z2101,(R (R Z5788 u62 62) u126 126),Z2101,Z2101⟩,⟨(R Z2813 u23 23),Z6942,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3061,(R (R Z7306 u16 16) u64 64),(R u65 Z63 65)⟩,⟨(R Z827 u78 78),(R (R Z4178 u78 78) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u95 Z1621 95),(R (R Z5191 u78 78) u124 124),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z244,Z3413,(R (R Z7511 u64 64) u88 88),Z244⟩,⟨Z1098,Z4600,Z1098,Z1098⟩,⟨Z1879,(R (R Z5479 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2511 113),Z6412,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z384,Z3641,Z384,Z384⟩,⟨Z1304,(R (R Z4892 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2049,(R Z5695 u124 124),Z2049,Z2049⟩,⟨(R u84 Z2667 84),(R Z6781 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u107 Z558 107),Z3826,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1425,(R Z5060 u78 78),Z1425,Z1425⟩,⟨Z2197,Z5839,Z2197,Z2197⟩,⟨Z2841,(R Z6978 u88 88),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u109 Z3151 109),(R (R Z7337 u16 16) u88 88),(R u1 Z102 1)⟩,⟨Z908,(R (R Z4361 u62 62) u126 126),Z908,Z908⟩,⟨Z1742,Z5240,Z1742,Z1742⟩,⟨(R u45 Z2331 45),(R Z6236 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z286,Z3464,(R Z7631 u64 64),Z286⟩,⟨Z1128,(R (R (R Z4724 u62 62) u124 124) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1931 109),Z5588,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2527 49),(R Z6472 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3683,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1323,Z1323⟩,⟨Z2065,(R Z5735 u124 124),Z2065,Z2065⟩,⟨(R u113 Z2725 113),Z6869,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z602,Z3863,Z602,Z602⟩,⟨(R u84 Z1456 84),(R Z5115 u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2223 43),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2871,(R Z7036 u64 64),Z2871,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u113 Z2937 113),(R Z7184 u16 16),(R u1 Z12 1)⟩,⟨(R u109 Z663 109),Z4010,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1530 30),(R Z5150 u78 78),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u43 Z2244 43),Z6020,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u84 Z173 84),Z3317,(R (R Z7387 u16 16) u64 64),(R u84 Z173 84)⟩,⟨(R u84 Z1019 84),Z4484,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1784,(R (R Z5283 u62 62) u126 126),Z1784,Z1784⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6289 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z334 87),Z3546,(R Z7826 u64 64),(R u87 Z334 87)⟩,⟨Z1216,Z4800,Z1216,Z1216⟩,⟨Z1984,(R (R Z5636 u62 62) u126 126),Z1984,Z1984⟩,⟨(R u49 Z2578 49),Z6664,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z489,Z3756,Z489,Z489⟩,⟨Z1360,(R (R Z4989 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2089,(R (R Z5772 u62 62) u126 126),Z2089,Z2089⟩,⟨Z2783,(R (R Z6920 u16 16) u88 88),Z2783,Z2783⟩⟩⟩,⟨⟨⟨Z35,(R u43 Z3005 43),Z7238,Z35⟩,⟨Z809,(R (R Z4116 u62 62) u126 126),Z809,Z809⟩,⟨(R u95 (R u87 Z1607 87) 95),(R Z5173 u78 78),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u45 Z2299 45),Z6084,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3357,(R Z7428 u88 88),(R u1 Z200 1)⟩,⟨(R Z1064 u23 23),Z4562,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1849,(R (R Z5441 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u49 Z2491 49),(R Z6356 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z363,Z3601,Z363,Z363⟩,⟨Z1280,(R (R Z4847 u62 62) u126 126),Z1280,Z1280⟩,⟨Z2017,Z5662,Z2017,Z2017⟩,⟨Z2628,(R Z6730 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z525 43),Z3797,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u95 Z1393 95),(R (R Z5040 u62 62) u126 126),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5804 u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2818,Z6953,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3075 u64 64),(R (R Z7320 u16 16) u88 88),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4220,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1657 95),Z5211,(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨(R u109 Z2319 109),(R Z6168 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z261,Z3433,(R Z7573 u88 88),Z261⟩,⟨(R u30 Z1104 30),(R (R Z4644 u62 62) u126 126),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1886,(R Z5491 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z392,Z3652,Z392,Z392⟩,⟨(R u30 Z1308 30),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2053,(R (R Z5703 u62 62) u126 126),Z2053,Z2053⟩,⟨Z2681,Z6800,Z2681,Z2681⟩⟩,⟨⟨Z579,Z3842,Z579,Z579⟩,⟨(R Z1434 u20 20),(R Z5065 u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2203,(R (R Z5845 u62 62) u126 126),Z2203,Z2203⟩,⟨Z2847,Z6982,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3235 u31 31) u64 64),(R (R Z7341 u16 16) u88 88),(R u65 Z117 65)⟩,⟨(R u84 Z923 84),Z4422,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1749,(R (R Z5245 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u45 Z2338 45),(R (R Z6245 u16 16) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3489,(R Z7667 u88 88),(R Z295 u78 78)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4749 u62 62) u126 126),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1956,(R (R Z5596 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u49 Z2531 49),(R Z6486 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3694,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1327,Z4931,Z1327,Z1327⟩,⟨Z2069,(R Z5747 u124 124),Z2069,Z2069⟩,⟨Z2746,(R Z6873 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,⟨(R u30 Z1473 30),(R (R Z5124 u78 78) u124 124),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2227 107),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2878,(R (R Z7056 u16 16) u88 88),Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2960,Z7191,(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R (R Z4044 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1540 30),(R Z5156 u78 78),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u43 Z2248 43),Z6036,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u84 Z177 84),Z3322,(R Z7392 u16 16),(R u84 Z177 84)⟩,⟨(R u84 Z1029 84),(R (R Z4505 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1807,(R Z5300 u124 124),Z1807,Z1807⟩,⟨Z2475,Z6300,Z2475,Z2475⟩⟩,⟨⟨Z341,Z3557,(R Z7848 u64 64),Z341⟩,⟨(R (R Z1223 u20 20) u23 23),Z4808,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z1988,(R (R Z5641 u62 62) u126 126),Z1988,Z1988⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z501,Z3762,Z501,Z501⟩,⟨Z1374,(R (R Z5000 u62 62) u126 126),Z1374,Z1374⟩,⟨Z2093,(R (R Z5777 u62 62) u126 126),Z2093,Z2093⟩,⟨Z2787,(R Z6927 u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u43 Z3018 43),Z7278,(R u1 Z39 1)⟩,⟨Z813,(R Z4144 u78 78),Z813,Z813⟩,⟨(R u95 Z1611 95),(R (R Z5180 u78 78) u124 124),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 Z2306 45),(R Z6100 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3375,(R Z7432 u88 88),(R u65 Z221 65)⟩,⟨(R u87 Z1072 87),(R Z4578 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1858,(R Z5451 u124 124),Z1858,Z1858⟩,⟨(R u49 Z2499 49),Z6384,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z372,Z3615,Z372,Z372⟩,⟨Z1286,Z4858,Z1286,Z1286⟩,⟨Z2022,Z5666,Z2022,Z2022⟩,⟨(R Z2650 u20 20),(R Z6763 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u107 Z542 107),Z3813,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1410,(R (R Z5045 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2822 87),Z6966,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3105,(R Z7326 u16 16),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4245 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5218,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z268,Z3439,(R (R Z7577 u64 64) u88 88),Z268⟩,⟨(R u30 Z1109 30),(R Z4700 u124 124),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1890,(R Z5500 u124 124),Z1890,Z1890⟩,⟨(R u113 Z2519 113),Z6438,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z401,Z3671,Z401,Z401⟩,⟨(R u30 Z1313 30),(R Z4908 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2057,(R Z5714 u124 124),Z2057,Z2057⟩,⟨(R u49 Z2694 49),(R Z6822 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3848,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1441 84),(R Z5089 u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u43 Z2212 43),(R Z5854 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2856,Z7018,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u95 Z3246 95),(R Z7356 u16 16),(R u65 Z130 65)⟩,⟨Z934,Z4450,Z934,Z934⟩,⟨Z1756,(R Z5255 u124 124),Z1756,Z1756⟩,⟨Z2382,(R Z6254 u16 16),Z2382,Z2382⟩⟩,⟨⟨(R Z299 u78 78),Z3496,(R (R Z7681 u64 64) u88 88),(R Z299 u78 78)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4757 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1966,Z5608,Z1966,Z1966⟩,⟨(R u113 Z2551 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z463,Z3712,Z463,Z463⟩,⟨Z1341,Z4957,Z1341,Z1341⟩,⟨Z2077,Z5753,Z2077,Z2077⟩,⟨Z2757,Z6895,Z2757,Z2757⟩⟩,⟨⟨Z616,Z3883,Z616,Z616⟩,⟨(R u95 Z1505 95),(R Z5129 u78 78),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u107 Z2232 107),Z5960,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2889 u88 88),Z7100,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2972 u62 62),Z7216,(R u65 Z25 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z4072,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1599 95),(R Z5160 u78 78),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u43 Z2252 43),Z6044,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u84 Z183 84),Z3327,(R Z7411 u88 88),(R u84 Z183 84)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4512,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u107 Z1828 107),(R (R Z5308 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2480,Z6328,Z2480,Z2480⟩⟩,⟨⟨(R u87 Z346 87),Z3578,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1254,Z4812,Z1254,Z1254⟩,⟨Z1992,(R (R Z5648 u62 62) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2604 113),(R Z6700 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3767,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1385 u31 31),Z5013,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2097,(R (R Z5784 u62 62) u126 126),Z2097,Z2097⟩,⟨Z2801,Z6933,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u107 Z3044 107),(R (R Z7295 u16 16) u88 88),(R u1 Z43 1)⟩,⟨Z823,(R Z4160 u78 78),Z823,Z823⟩,⟨(R u95 (R u87 Z1615 87) 95),(R Z5186 u78 78),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u45 Z2310 45),(R Z6124 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3394,Z7451,(R u65 Z231 65)⟩,⟨Z1093,(R (R Z4583 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1866,(R (R Z5471 u62 62) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2507 113),(R Z6402 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3632,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1296,(R (R Z4866 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2044,Z5671,Z2044,Z2044⟩,⟨(R Z2654 u20 20),(R Z6773 u16 16),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u107 Z551 107),Z3820,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1417,(R (R Z5052 u62 62) u126 126),Z1417,Z1417⟩,⟨Z2176,(R (R Z5826 u62 62) u126 126),Z2176,Z2176⟩,⟨(R u87 Z2832 87),(R Z6972 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3143 109),(R (R Z7331 u16 16) u64 64),(R u1 Z91 1)⟩,⟨(R Z904 u20 20),Z4252,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5235,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2327 109),Z6216,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z276,Z3458,Z7595,Z276⟩,⟨(R u30 Z1113 30),(R (R Z4716 u62 62) u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 Z1918 109),(R (R Z5504 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2523 49),(R Z6446 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3677,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u30 Z1319 30),(R Z4912 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2061,(R (R Z5723 u62 62) u126 126),Z2061,Z2061⟩,⟨(R u113 Z2714 113),Z6846,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z593,Z3859,Z593,Z593⟩,⟨(R u84 Z1447 84),(R Z5098 u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2217 43),Z5859,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2866 u64 64),Z7024,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨Z152,Z3299,(R Z7360 u16 16),Z152⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4463 u62 62) u126 126),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1772,(R (R Z5266 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6270 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z315,Z3503,(R (R Z7687 u64 64) u88 88),Z315⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R Z4765 u78 78) u124 124),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z1972,(R Z5614 u124 124),Z1972,Z1972⟩,⟨(R u113 Z2555 113),Z6560,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z472,Z3719,Z472,Z472⟩,⟨Z1348,(R (R Z4964 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2081,(R (R Z5759 u62 62) u126 126),Z2081,Z2081⟩,⟨Z2764,(R Z6905 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z3966 u62 62) u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1510,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z5978,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2893,(R Z7112 u88 88),Z2893,Z2893⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2928 113),(R Z7181 u16 16),(R u1 Z8 1)⟩,⟨(R u109 Z657 109),Z3991,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1524 30),(R Z5147 u78 78),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2241 107),Z6008,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z3313 u124 124) u126 126),(R (R Z7382 u16 16) u64 64),(R Z166 u20 20)⟩,⟨(R u84 Z972 84),Z4474,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1780,Z5272,Z1780,Z1780⟩,⟨Z2435,(R Z6284 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z331,Z3521,Z7757,Z331⟩,⟨(R u95 (R u87 Z1194 87) 95),Z4772,(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z1981,Z5624,Z1981,Z1981⟩,⟨Z2575,(R Z6652 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z484,Z3735,Z484,Z484⟩,⟨(R Z1356 u94 94),Z4985,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2086,Z5767,Z2086,Z2086⟩,⟨Z2779,Z6915,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2995 u124 124) u126 126),(R Z7234 u88 88),(R u65 Z31 65)⟩,⟨(R u95 Z764 95),(R (R Z4113 u62 62) u126 126),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1604 95),(R (R Z5169 u78 78) u124 124),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u107 Z2275 107),(R Z6056 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z189,Z3351,Z7420,Z189⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4548 u62 62) u126 126),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1841,Z5432,Z1841,Z1841⟩,⟨Z2485,(R Z6348 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z357,Z3585,Z357,Z357⟩,⟨Z1276,(R (R Z4836 u62 62) u126 126),Z1276,Z1276⟩,⟨Z2006,Z5658,Z2006,Z2006⟩,⟨(R u113 Z2616 113),Z6718,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3793,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1390,Z5023,Z1390,Z1390⟩,⟨Z2102,(R (R Z5794 u62 62) u126 126),Z2102,Z2102⟩,⟨Z2815,Z6943,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3067,(R Z7307 u16 16),(R u65 Z64 65)⟩,⟨Z828,(R (R (R Z4182 u62 62) u78 78) u126 126),Z828,Z828⟩,⟨Z1625,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1625,Z1625⟩,⟨(R u109 Z2315 109),Z6152,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z247,Z3417,(R Z7568 u88 88),Z247⟩,⟨Z1099,(R (R Z4616 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1882,Z5484,Z1882,Z1882⟩,⟨(R u113 Z2512 113),Z6422,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z386,Z3642,Z386,Z386⟩,⟨Z1305,(R Z4895 u124 124),Z1305,Z1305⟩,⟨Z2050,(R (R Z5696 u62 62) u126 126),Z2050,Z2050⟩,⟨(R u84 Z2670 84),Z6786,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,⟨Z1426,(R Z5061 u78 78),Z1426,Z1426⟩,⟨Z2200,(R Z5840 u124 124),Z2200,Z2200⟩,⟨Z2843,(R Z6979 u88 88),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3153 u126 126),(R (R Z7338 u16 16) u88 88),(R u1 Z104 1)⟩,⟨(R u84 Z920 84),(R (R Z4362 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1743,Z5241,Z1743,Z1743⟩,⟨(R u45 Z2333 45),(R Z6240 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z289,Z3465,(R Z7633 u88 88),Z289⟩,⟨Z1131,(R (R Z4732 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1939,Z5592,Z1939,Z1939⟩,⟨(R u49 Z2528 49),(R Z6478 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3684,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1324 30),(R Z4920 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2066,(R (R Z5736 u62 62) u126 126),Z2066,Z2066⟩,⟨(R u113 Z2726 113),Z6870,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z603,Z3864,Z603,Z603⟩,⟨(R Z1462 u124 124),(R Z5116 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2224 43),(R (R Z5868 u62 62) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2872,Z7040,Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2942,(R Z7185 u16 16),(R u1 Z18 1)⟩,⟨(R u109 Z664 109),Z4016,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1531 30),(R Z5151 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u43 Z2245 43),Z6024,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z174,Z3318,(R Z7388 u16 16),Z174⟩,⟨(R u84 Z1023 84),Z4492,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u43 Z1789 43),(R (R Z5290 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6292 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z335,Z3547,(R Z7832 u64 64),Z335⟩,⟨Z1217,Z4804,Z1217,Z1217⟩,⟨Z1985,Z5637,Z1985,Z1985⟩,⟨(R u49 Z2579 49),(R Z6669 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z495,Z3758,Z495,Z495⟩,⟨Z1362,Z4992,Z1362,Z1362⟩,⟨Z2090,Z5773,Z2090,Z2090⟩,⟨(R Z2784 u126 126),(R Z6922 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u43 Z3009 43),Z7246,(R u1 Z36 1)⟩,⟨Z810,Z4120,Z810,Z810⟩,⟨(R u95 Z1608 95),(R (R Z5175 u78 78) u124 124),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 Z2300 45),Z6086,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3359,(R Z7429 u88 88),(R u1 Z206 1)⟩,⟨(R Z1065 u23 23),Z4566,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1850,Z5442,Z1850,Z1850⟩,⟨(R u49 Z2492 49),Z6364,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z365,Z3602,Z365,Z365⟩,⟨Z1281,Z4849,Z1281,Z1281⟩,⟨Z2018,Z5663,Z2018,Z2018⟩,⟨Z2636,(R Z6736 u88 88),Z2636,Z2636⟩⟩,⟨⟨(R u43 Z530 43),Z3800,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u95 Z1397 95),Z5042,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5805 u62 62) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2819,(R Z6959 u88 88),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3076,(R Z7321 u16 16),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4224,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1658 95),Z5213,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u109 Z2320 109),(R Z6170 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z262,Z3434,(R Z7574 u88 88),Z262⟩,⟨(R u30 Z1106 30),(R (R Z4668 u62 62) u126 126),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1887,(R (R Z5492 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2516 113),Z6430,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z394,Z3653,Z394,Z394⟩,⟨Z1310,(R (R Z4903 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2054,(R (R (R Z5705 u62 62) u124 124) u126 126),Z2054,Z2054⟩,⟨(R u49 Z2682 49),(R Z6806 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z581,Z3843,Z581,Z581⟩,⟨(R Z1435 u20 20),(R Z5067 u78 78),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2204,(R (R Z5848 u62 62) u126 126),Z2204,Z2204⟩,⟨Z2850,Z6995,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3236 u31 31) u64 64),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u65 Z118 65)⟩,⟨(R u84 Z924 84),Z4430,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1753,Z5246,Z1753,Z1753⟩,⟨(R u109 Z2356 109),(R (R Z6246 u16 16) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z296,Z3491,(R Z7669 u88 88),Z296⟩,⟨(R Z1144 u88 88),(R Z4751 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1962,Z5604,Z1962,Z1962⟩,⟨(R u49 Z2532 49),(R Z6488 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3707,Z455,Z455⟩,⟨Z1335,(R Z4934 u124 124),Z1335,Z1335⟩,⟨Z2074,(R (R Z5748 u62 62) u126 126),Z2074,Z2074⟩,⟨Z2750,(R Z6883 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z613,Z3880,Z613,Z613⟩,⟨(R u30 Z1475 30),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2228 107),Z5903,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2880,(R Z7062 u16 16),Z2880,Z2880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2962,Z7192,(R u65 Z22 65)⟩,⟨Z724,(R Z4052 u78 78),Z724,Z724⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z5157 u78 78),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u43 Z2249 43),(R Z6038 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z178,Z3324,(R (R Z7394 u16 16) u64 64),Z178⟩,⟨(R u84 Z1030 84),(R (R Z4506 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u107 Z1815 107),(R (R Z5301 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2476,(R Z6302 u88 88),Z2476,Z2476⟩⟩,⟨⟨(R u87 Z342 87),Z3559,(R Z7850 u64 64),(R u87 Z342 87)⟩,⟨(R (R Z1224 u20 20) u23 23),Z4809,(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z1989,Z5642,Z1989,Z1989⟩,⟨(R u49 Z2591 49),Z6684,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z505,Z3763,Z505,Z505⟩,⟨Z1375,Z5001,Z1375,Z1375⟩,⟨Z2094,Z5778,Z2094,Z2094⟩,⟨Z2790,(R Z6928 u16 16),Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3037 107),Z7280,(R u1 Z40 1)⟩,⟨Z820,(R Z4152 u78 78),Z820,Z820⟩,⟨(R u95 (R u87 Z1612 87) 95),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u45 Z2307 45),(R Z6108 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3376,(R (R Z7433 u64 64) u88 88),(R u65 Z225 65)⟩,⟨Z1076,(R Z4580 u124 124),Z1076,Z1076⟩,⟨Z1859,(R (R Z5452 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2500 49),Z6388,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3616,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1287,Z4859,Z1287,Z1287⟩,⟨Z2032,Z5667,Z2032,Z2032⟩,⟨(R Z2651 u20 20),(R Z6766 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u107 Z545 107),Z3814,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨Z2155,(R (R Z5816 u62 62) u126 126),Z2155,Z2155⟩,⟨(R u87 Z2823 87),Z6967,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨Z87,(R u45 Z3117 45),(R Z7327 u16 16),Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4246 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,(R Z5219 u124 124),Z1678,Z1678⟩,⟨(R u109 Z2324 109),(R Z6186 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z270,Z3451,Z7578,Z270⟩,⟨(R u30 Z1110 30),(R (R Z4701 u62 62) u126 126),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u45 Z1892 45),(R (R Z5501 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2520 113),Z6440,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3672,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u30 Z1314 30),(R Z4909 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2058,(R (R Z5715 u62 62) u126 126),Z2058,Z2058⟩,⟨(R u113 Z2708 113),(R Z6823 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z589,Z3849,Z589,Z589⟩,⟨Z1442,(R Z5090 u78 78),Z1442,Z1442⟩,⟨(R u43 Z2213 43),(R (R Z5855 u62 62) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2859,(R Z7021 u64 64),Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z139,(R u95 Z3250 95),(R Z7357 u16 16),Z139⟩,⟨Z936,(R Z4458 u124 124),Z936,Z936⟩,⟨Z1768,(R (R Z5256 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6256 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z300,Z3498,(R Z7683 u88 88),Z300⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z4758 u78 78),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1967,Z5609,Z1967,Z1967⟩,⟨(R u113 Z2552 113),Z6508,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z466,Z3715,Z466,Z466⟩,⟨Z1342,Z4959,Z1342,Z1342⟩,⟨Z2078,Z5755,Z2078,Z2078⟩,⟨(R Z2759 u62 62),(R Z6900 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z617,Z3884,Z617,Z617⟩,⟨(R u95 Z1506 95),(R Z5130 u78 78),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u107 Z2233 107),Z5964,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2890 u88 88),Z7105,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2982,Z7217,(R u65 Z27 65)⟩,⟨(R (R Z749 u16 16) u31 31),Z4076,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 (R u87 Z1600 87) 95),(R (R Z5162 u78 78) u124 124),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u107 Z2269 107),Z6048,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u84 Z184 84),Z3328,Z7413,(R u84 Z184 84)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4542 u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1833,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1833,Z1833⟩,⟨Z2481,Z6332,Z2481,Z2481⟩⟩,⟨⟨Z348,Z3579,Z348,Z348⟩,⟨Z1255,Z4826,Z1255,Z1255⟩,⟨Z1993,(R (R (R Z5650 u62 62) u124 124) u126 126),Z1993,Z1993⟩,⟨(R u113 Z2605 113),(R Z6708 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z509,Z3769,Z509,Z509⟩,⟨(R Z1386 u31 31),Z5015,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2098,Z5785,Z2098,Z2098⟩,⟨(R Z2809 u23 23),(R Z6934 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u107 Z3045 107),(R Z7297 u16 16),(R u1 Z44 1)⟩,⟨(R Z824 u78 78),(R Z4166 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 (R u87 Z1616 87) 95),(R (R Z5187 u78 78) u124 124),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u45 Z2311 45),Z6132,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3395,(R Z7452 u64 64),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z4584 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1875,Z5472,Z1875,Z1875⟩,⟨(R u113 Z2508 113),(R Z6404 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z380,Z3633,Z380,Z380⟩,⟨Z1299,(R (R Z4874 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2046,(R (R Z5678 u62 62) u126 126),Z2046,Z2046⟩,⟨(R u84 Z2661 84),(R Z6777 u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u107 Z554 107),Z3821,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1419,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1419,Z1419⟩,⟨Z2177,(R (R Z5830 u62 62) u126 126),Z2177,Z2177⟩,⟨(R u87 Z2833 87),(R Z6975 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u109 Z3145 109),(R (R Z7332 u16 16) u88 88),(R u1 Z92 1)⟩,⟨(R Z905 u20 20),Z4318,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5237,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2328 109),Z6220,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z277,Z3460,(R Z7596 u64 64),Z277⟩,⟨Z1114,(R (R (R Z4721 u62 62) u124 124) u126 126),Z1114,Z1114⟩,⟨(R u109 Z1924 109),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2524 49),(R Z6448 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z406,Z3679,Z406,Z406⟩,⟨(R u30 Z1320 30),(R Z4913 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2062,Z5724,Z2062,Z2062⟩,⟨(R u113 Z2718 113),(R Z6847 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z594,Z3860,Z594,Z594⟩,⟨(R u84 Z1450 84),(R (R Z5099 u78 78) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u43 Z2218 43),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2867,(R Z7026 u64 64),Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z159,Z3300,(R (R Z7361 u16 16) u64 64),Z159⟩,⟨(R Z960 u20 20),(R (R Z4464 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1774,Z5267,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6272 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z318,Z3505,Z7693,Z318⟩,⟨(R u87 Z1190 87),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1973,(R (R Z5615 u62 62) u126 126),Z1973,Z1973⟩,⟨(R u113 Z2556 113),(R Z6568 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3721,Z475,Z475⟩,⟨Z1349,Z4965,Z1349,Z1349⟩,⟨Z2082,Z5760,Z2082,Z2082⟩,⟨Z2770,Z6906,Z2770,Z2770⟩⟩,⟨⟨(R u45 Z628 45),Z3976,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1517 u94 94),(R Z5137 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2237 107),Z5980,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2898 49),(R Z7116 u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36572 ok36572)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s18410 : Store4 := (node (node (node (node (node (node (lf 172045) (lf 81368558387220) (lf 172045) (lf 172045)) (lf 105015911276715) (lf 778321) (lf 3490145)) (node (node (lf 972878685320454292) (lf 882803388063301670) (lf 972878685320454292) (lf 972878685320454292)) (lf 1564849) (lf 132507057823917) (lf 7526983236581629083676)) (node (lf 11879653541) (lf 52232104534031) (lf 13872528070710125068344) (lf 9298140884738121613342)) (node (lf 102816619602099) (lf 14564368537) (lf 3473689) (lf 10805493798))) (node (node (node (lf 24740957921293) (lf 111055640772630) (lf 24740957921293) (lf 24740957921293)) (lf 4094124077) (lf 9445732885817342951584) (lf 3252619)) (node (node (lf 15944730714125) (lf 111058593857574) (lf 15944730714125) (lf 15944730714125)) (lf 116561924391109) (lf 16174932143) (lf 6862999529118679597084)) (node (lf 59926403964965) (lf 50033618231379) (lf 9372081034554964132026) (lf 8043708259921224646714)) (node (lf 99517816152213) (lf 121510733373595) (lf 3195179) (lf 693631313126834188))) (node (node (node (lf 1216014783430770703) (lf 882790193923670042) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 16980091053) (lf 974887) (lf 3506557)) (node (node (lf 8117414157133615890572) (lf 945849388155682858) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 129207314784459) (lf 16443662547) (lf 8043735265026314502172)) (node (lf 130304812884133) (lf 134704738771155) (lf 9445872513899808129212) (lf 909815644810723340)) (node (lf 104465954169010) (lf 6241869853) (lf 3424565) (lf 909804095509413900))) (node (node (node (lf 117110136316053) (lf 1062939679260983332) (lf 117110136316053) (lf 117110136316053)) (lf 17114325175) (lf 1925323) (lf 7527091316375616405520)) (node (node (lf 270353) (lf 8707809066472044118084) (lf 270353) (lf 270353)) (lf 130305886871749) (lf 139104933028053) (lf 7379535385880762466334)) (node (lf 3288702993) (lf 47834326425623) (lf 3285391) (lf 1125988427461771284)) (node (lf 16711622837) (lf 6376087631) (lf 3342667) (lf 115454224416782)))) (node (node (node (node (lf 565269) (lf 801722102230433812) (lf 565269) (lf 565269)) (lf 138001528610971) (lf 1056849) (lf 3244397)) (node (node (lf 50031738724379) (lf 1125997771565187110) (lf 50031738724379) (lf 50031738724379)) (lf 1548449) (lf 139104127590605) (lf 8043492070646436053020)) (node (lf 1515689) (lf 122059751022794) (lf 69827377979451) (lf 8043618181331607306286)) (node (lf 133053122248883) (lf 1794139) (lf 3293467) (lf 882803394304573490))) (node (node (node (lf 5167751181) (lf 7919157270) (lf 5167751181) (lf 5167751181)) (lf 8389107765) (lf 16242262244) (lf 3506553)) (node (node (lf 51129237069837) (lf 129750291808294) (lf 51129237069837) (lf 51129237069837)) (lf 1646665) (lf 139654084772014) (lf 7896026204447548293148)) (node (lf 97318390292621) (lf 120410953392339) (lf 68727732084845) (lf 9298140900131284402234)) (node (lf 134702591025301) (lf 138003676356763) (lf 3391789) (lf 882782497342275596))) (node (node (node (lf 10035389090458612408332) (lf 801725400765317146) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 8523341883) (lf 16174882985) (lf 3441023)) (node (node (lf 52228882915351) (lf 909824986230341682) (lf 52228882915351) (lf 52228882915351)) (lf 128657491853515) (lf 16309182643) (lf 9371927859933582409756)) (node (lf 8707709976289488486564) (lf 121510330785941) (lf 14093889002893577273406) (lf 90170758299662)) (node (lf 3825655861) (lf 6241755165) (lf 3408193) (lf 76973733363724))) (node (node (node (lf 116560313385109) (lf 882795691616272420) (lf 116560313385109) (lf 116560313385109)) (lf 9371806279240076607646) (lf 15772246187) (lf 6862891440528599253016)) (node (node (lf 1319057) (lf 111058593857606) (lf 1319057) (lf 1319057)) (lf 130305886871693) (lf 139104664461493) (lf 7896044219945569435678)) (node (lf 11879702697) (lf 14497276114) (lf 3514795) (lf 738678859909857306)) (node (lf 67624059232283) (lf 6375989279) (lf 3539279) (lf 137447141326862)))) (node (node (node (node (lf 1646737) (lf 1125981278890934292) (lf 1646737) (lf 1646737)) (lf 138001260044443) (lf 1827025) (lf 3457393)) (node (node (lf 120409073885339) (lf 107760058925094) (lf 120409073885339) (lf 120409073885339)) (lf 9445588753034933305504) (lf 9298240007368016167116) (lf 9371657643955939688476)) (node (lf 163831125229611) (lf 7583965201) (lf 1702429936633724986) (lf 8043618184630142189620)) (node (lf 64324987412517) (lf 67626341195803) (lf 3473693) (lf 1126015366369067090))) (node (node (node (lf 94568470151309) (lf 111055641034774) (lf 94568470151309) (lf 94568470151309)) (lf 12685107381) (lf 1876133) (lf 3244411)) (node (node (lf 103914386186389) (lf 882798990151155754) (lf 103914386186389) (lf 103914386186389)) (lf 1646789) (lf 1974385) (lf 7822257242551085383708)) (node (lf 130303739125925) (lf 133055538430163) (lf 114852675792889672658419772) (lf 134151224172660)) (node (lf 9002857885867424759972) (lf 138003407790235) (lf 3359023) (lf 1098955282677284876))) (node (node (node (lf 936845490254913676) (lf 1098962979258941466) (lf 936845490254913676) (lf 936845490254913676)) (lf 8523341871) (lf 131956697792680) (lf 7895891089861657165840)) (node (node (lf 86441664369572614550765582) (lf 97864454291506) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 42336231399437) (lf 68727597867061) (lf 8043555122140730982430)) (node (lf 8707709976289488437388) (lf 119311307415701) (lf 1056895) (lf 137449758998542)) (node (lf 8120639529) (lf 16980353243) (lf 3522881) (lf 90162503909390))) (node (node (node (lf 47832447000599) (lf 1125990074983956516) (lf 47832447000599) (lf 47832447000599)) (lf 499769) (lf 68726792233005) (lf 8043492068447412797464)) (node (node (lf 125906229502117) (lf 115456640434246) (lf 125906229502117) (lf 125906229502117)) (lf 130305886822541) (lf 9150688575524852891828) (lf 9297996769550045495326)) (node (lf 16174686381) (lf 5973286937) (lf 3440913) (lf 882795697723179044)) (node (lf 67623924949035) (lf 17114587355) (lf 3293523) (lf 81368558256148)))) (node (node (node (node (lf 109962438312080) (lf 93461307244566) (lf 109962438312080) (lf 109962438312080)) (lf 9224227824150619963546) (lf 1810593) (lf 3178869)) (node (node (lf 981886983952629915) (lf 129749620408358) (lf 981886983952629915) (lf 981886983952629915)) (lf 1459212463857270853) (lf 17114734827) (lf 8043555121041219354652)) (node (lf 128654538801323) (lf 14027432137) (lf 138005018534075) (lf 7896161326730020814902)) (node (lf 101716973740197) (lf 67626072629275) (lf 3424553) (lf 666609713215078412))) (node (node (node (lf 918828892453732493) (lf 7919419414) (lf 918828892453732493) (lf 918828892453732493)) (lf 12685058221) (lf 16443547845) (lf 3391869)) (node (node (lf 121506572181645) (lf 1098971775351963690) (lf 121506572181645) (lf 121506572181645)) (lf 181424653697099) (lf 1974509) (lf 9297996768450533867548)) (node (lf 97318390243469) (lf 46734814781461) (lf 139105067245805) (lf 88520081588236)) (node (lf 65424633258007) (lf 9224371956933029609626) (lf 3277107) (lf 882782497476739084))) (node (node (node (lf 46731190542357) (lf 765702099425345572) (lf 46731190542357) (lf 46731190542357)) (lf 12819325087) (lf 16846266603) (lf 8043483056850111528976)) (node (node (lf 1318945) (lf 945863679390826564) (lf 1318945) (lf 1318945)) (lf 114912724082885) (lf 136905641320661) (lf 8043591150937750011934)) (node (lf 11879702699) (lf 9003002018649834406084) (lf 2105599) (lf 88520618459156)) (node (lf 12416639129) (lf 14832803997) (lf 3162443) (lf 93463186325518))) (node (node (node (lf 10330573028833030774806) (lf 945849385739436070) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1056817) (lf 132507057873069) (lf 6420178592157042720796)) (node (node (lf 125356406571173) (lf 1126029657402867782) (lf 125356406571173) (lf 125356406571173)) (lf 8707854109071898132620) (lf 2039929) (lf 8043708244528061857822)) (node (lf 1466419) (lf 16711885015) (lf 3211543) (lf 93469293232166)) (node (lf 103916399648939) (lf 17114587343) (lf 3375457) (lf 738671707447132180))))) (node (node (node (node (node (lf 303117) (lf 1062930883167961108) (lf 303117) (lf 303117)) (lf 105015911276699) (lf 761945) (lf 3514795)) (node (node (lf 1269787) (lf 97861232902182) (lf 1269787) (lf 1269787)) (lf 1564833) (lf 139104396091597) (lf 7600770212876601507868)) (node (lf 12416524453) (lf 12322848423588720590862) (lf 1153058410180837560) (lf 9371927861033094037534)) (node (lf 133602945179827) (lf 16711885001) (lf 3490073) (lf 17247944742))) (node (node (node (lf 42333143965709) (lf 115454224154646) (lf 42333143965709) (lf 42333143965709)) (lf 4094124061) (lf 1925349) (lf 3408249)) (node (node (lf 33537051025429) (lf 1062964968028782630) (lf 33537051025429) (lf 33537051025429)) (lf 125358017413317) (lf 17114685615) (lf 8043591149838238384156)) (node (lf 90673421238059478307651596) (lf 185823237144659) (lf 9298289549712696230074) (lf 8043735281518988918842)) (node (lf 134702322573477) (lf 122610245066955) (lf 3244331) (lf 738667307253137420))) (node (node (node (lf 10035389081661512728588) (lf 84667093270554) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 4228341815) (lf 581671) (lf 3539325)) (node (node (lf 1302559) (lf 1125993373519233066) (lf 1302559) (lf 1302559)) (lf 129207314800843) (lf 16443662515) (lf 8855419025868775440412)) (node (lf 130303739076749) (lf 119311307530389) (lf 9445872510601273245884) (lf 1098966829160628236)) (node (lf 12349530290) (lf 8389369941) (lf 3359035) (lf 945832893065248780))) (node (node (node (lf 117110136348821) (lf 90167872634916) (lf 117110136348821) (lf 117110136348821)) (lf 12819226783) (lf 1925291) (lf 7896026197850478526480)) (node (node (lf 1319071) (lf 945866977925742662) (lf 1319071) (lf 1319071)) (lf 112713566560397) (lf 139104933028021) (lf 7527109338470707314718)) (node (lf 3288670225) (lf 65426781003799) (lf 3318163) (lf 10804838422)) (node (lf 12416524441) (lf 8523604059) (lf 3457357) (lf 129749620408334)))) (node (node (node (node (lf 565285) (lf 882786895523250196) (lf 565285) (lf 565285)) (lf 102816351084699) (lf 106390194915959185433296928) (lf 3342701)) (node (node (lf 50031738740763) (lf 107756837699622) (lf 50031738740763) (lf 50031738740763)) (lf 1515697) (lf 139104127590573) (lf 8855148809891132719132)) (node (lf 1400875) (lf 5436465169) (lf 68727731871803) (lf 9297996778346138517550)) (node (lf 133053390684339) (lf 51133398278171) (lf 3326235) (lf 1125997774183022642))) (node (node (node (lf 95118293082253) (lf 137447141064726) (lf 95118293082253) (lf 95118293082253)) (lf 4094009373) (lf 1941733) (lf 3539321)) (node (node (lf 85837127663781805736280076) (lf 134148338384934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1477229061658452036) (lf 131957100495022) (lf 8043600157037493141532)) (node (lf 130304007577771) (lf 133605361361107) (lf 68727329366109) (lf 9371927876426256826426)) (node (lf 103915996881045) (lf 138003407855819) (lf 3457325) (lf 76970511876108))) (node (node (node (lf 11879456909) (lf 882790194058133530) (lf 11879456909) (lf 11879456909)) (lf 4228309023) (lf 16711753897) (lf 3473791)) (node (node (lf 34636696870927) (lf 945853783786176562) (lf 34636696870927) (lf 34636696870927)) (lf 128657491869899) (lf 1126034063570387122) (lf 6862945487022662680606)) (node (lf 8707655931444491223180) (lf 134704470319301) (lf 14093889002893308837950) (lf 129753177489422)) (node (lf 3825655833) (lf 8389369885) (lf 3440961) (lf 1125976880844423180))) (node (node (node (lf 116560313417877) (lf 945846087204782116) (lf 116560313417877) (lf 116560313417877)) (lf 516157) (lf 1941613) (lf 7895909108658213191704)) (node (node (lf 1351717) (lf 1126010965704917062) (lf 1351717) (lf 1351717)) (lf 114912724033677) (lf 139104664330421) (lf 8043618172535514284062)) (node (lf 11879702673) (lf 14899937495) (lf 3547567) (lf 88521021112346)) (node (lf 34638576050203) (lf 8523603999) (lf 3195219) (lf 1062960569982205966)))) (node (node (node (node (lf 1384601) (lf 84664945688598) (lf 1384601) (lf 1384601)) (lf 7010609527555859234970) (lf 1826977) (lf 3482023)) (node (node (lf 120409073901723) (lf 1126007667169984550) (lf 120409073901723) (lf 120409073901723)) (lf 1613893) (lf 9298240007368016167084) (lf 6862945485923151052828)) (node (lf 102816082665643) (lf 14027448525) (lf 140204713140467) (lf 8043618185729653817398)) (node (lf 64324987412501) (lf 67626072694859) (lf 3490077) (lf 1126029660020228204))) (node (node (node (lf 112160656195725) (lf 115454224416790) (lf 112160656195725) (lf 112160656195725)) (lf 12685107373) (lf 16443613413) (lf 3277179)) (node (node (lf 121506572230805) (lf 7748515309948968140842) (lf 121506572230805) (lf 121506572230805)) (lf 1712329) (lf 13577380161132188794928) (lf 8043618171436002656284)) (node (lf 103915460059277) (lf 133055538446547) (lf 114852675792889672658288700) (lf 137449759055994)) (node (lf 9002857885867424759956) (lf 9224371956933029675210) (lf 3162419) (lf 76973733101580))) (node (node (node (lf 1220629) (lf 84670314758170) (lf 1220629) (lf 1220629)) (lf 8523341855) (lf 136354744303784) (lf 5829873768000938803216)) (node (node (lf 122056529404058) (lf 1125997771565350962) (lf 122056529404058) (lf 122056529404058)) (lf 59928551710733) (lf 68727329169461) (lf 6862972508620426952734)) (node (lf 1433647) (lf 134704738771093) (lf 1056893) (lf 88520618328084)) (node (lf 8120639513) (lf 14832853149) (lf 3547567) (lf 90164651393038))) (node (node (node (lf 47832447049751) (lf 801734195516096550) (lf 47832447049751) (lf 47832447049751)) (lf 499761) (lf 1639371844329504812) (lf 8043618169236979400728)) (node (node (lf 98967590600869) (lf 1126015363751493702) (lf 98967590600869) (lf 98967590600869)) (lf 130306960629901) (lf 9298262528114529304756) (lf 9371783745845017919518)) (node (lf 11879653521) (lf 8120901657) (lf 3457297) (lf 90170758578212)) (node (lf 67623924949019) (lf 14967070879) (lf 3342675) (lf 693635709025861652)))) (node (node (node (node (lf 1155085) (lf 97859890626582) (lf 1155085) (lf 1155085)) (lf 9224218816401005428890) (lf 1777873) (lf 3228021)) (node (node (lf 119859250954395) (lf 134148203790374) (lf 119859250954395) (lf 119859250954395)) (lf 117111747322053) (lf 16175161519) (lf 9297933718055750565916)) (node (lf 128655344107691) (lf 16174948557) (lf 9372081034555501134042) (lf 8043744286519220420662)) (node (lf 101716973740181) (lf 121510733439179) (lf 3457321) (lf 76968364261388))) (node (node (node (lf 25840603766799) (lf 137447141326870) (lf 25840603766799) (lf 25840603766799)) (lf 12685058205) (lf 16443547813) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 93466407780394) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 181425459003467) (lf 16175177905) (lf 9371783744745506291740)) (node (lf 130304007577765) (lf 64327135158293) (lf 139104664527069) (lf 765700456734605324)) (node (lf 65424633159703) (lf 6241869909) (lf 3309875) (lf 7453367388276404027404))) (node (node (node (lf 3556974613) (lf 882795691481808932) (lf 3556974613) (lf 3556974613)) (lf 17114325179) (lf 15906726091) (lf 6862900443329807499280)) (node (node (lf 270367) (lf 1098986069003124804) (lf 270367) (lf 270367)) (lf 130306155323595) (lf 139104664576213) (lf 6863008537417445982238)) (node (lf 12819226795) (lf 9003002018649834406036) (lf 2105597) (lf 141297176592404)) (node (lf 16711622839) (lf 16980353229) (lf 3244363) (lf 97861232902158))) (node (node (node (lf 10330573028833030774804) (lf 1062942977795899430) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 96718788214909369626001440) (lf 139104127639757) (lf 6641539521041959993372)) (node (node (lf 3691372583) (lf 134148338384966) (lf 3691372583) (lf 3691372583)) (lf 8707854109071898083468) (lf 66528440393817) (lf 8043735266125826129950)) (node (lf 168228903354419) (lf 14564384921) (lf 3375385) (lf 141298653020198)) (node (lf 103916399648923) (lf 14966972575) (lf 3408225) (lf 765693303332323348))))) (node (node (node (node (node (lf 565261) (lf 81371779612692) (lf 565261) (lf 565261)) (lf 105015911211163) (lf 761937) (lf 3539297)) (node (node (lf 32437673631771) (lf 1062947375842476070) (lf 32437673631771) (lf 32437673631771)) (lf 1548473) (lf 139104396091565) (lf 7822131141761518780444)) (node (lf 12416524453) (lf 14027448523) (lf 2056315) (lf 8043618178033072422952)) (node (lf 133603213615283) (lf 14564270233) (lf 3522841) (lf 93469293461546))) (node (node (node (lf 42334217707533) (lf 129749620146198) (lf 42334217707533) (lf 42334217707533)) (lf 8389107771) (lf 1990885) (lf 3424633)) (node (node (lf 51129237069845) (lf 115456640434214) (lf 51129237069845) (lf 51129237069845)) (lf 125358554284229) (lf 17114456239) (lf 6863008536317934354460)) (node (lf 90673421238059478307602444) (lf 185823505580115) (lf 9372076526007534436538) (lf 8855419042361449857082)) (node (lf 134702322573461) (lf 122610245066907) (lf 3260715) (lf 738667309400621068))) (node (node (node (lf 82209907429036952849072140) (lf 84670314496026) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228341807) (lf 16712081609) (lf 3359103)) (node (node (lf 17044242358287) (lf 882803388197666866) (lf 17044242358287) (lf 17044242358287)) (lf 119860593524939) (lf 16846315731) (lf 9150566931048665137180)) (node (lf 130304812884109) (lf 121510330785989) (lf 2089087) (lf 1125988426924900364)) (node (lf 12752191671) (lf 6241820701) (lf 3350935) (lf 1062926485121712140))) (node (node (node (lf 98966516727957) (lf 7231889378995314442276) (lf 98966516727957) (lf 98966516727957)) (lf 17114325167) (lf 16846250187) (lf 8043618164838932889616)) (node (node (lf 1319069) (lf 1062960569982206022) (lf 1319069) (lf 1319069)) (lf 130306960629963) (lf 136905641074869) (lf 7600896314765679738910)) (node (lf 7583703057) (lf 122060287959250) (lf 3449251) (lf 10805100566)) (node (lf 16711622809) (lf 6376087583) (lf 3490125) (lf 134148203790350)))) (node (node (node (node (lf 1253521) (lf 7748515297854340235284) (lf 1253521) (lf 1253521)) (lf 138001260109995) (lf 1827037) (lf 3285391)) (node (node (lf 1270064576834273307) (lf 945863679390810150) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1515681) (lf 130307497500845) (lf 9150296715071022415900)) (node (lf 163830319906859) (lf 5436448785) (lf 69827243499579) (lf 9371783754641110941742)) (node (lf 133053390700723) (lf 67626206978075) (lf 3391773) (lf 107762944622660))) (node (node (node (lf 112711552868493) (lf 93463186325526) (lf 112711552868493) (lf 112711552868493)) (lf 8389107757) (lf 2007269) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 137447141720102) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14564270277) (lf 139654084542638) (lf 7527109337371195686940)) (node (lf 103915460059301) (lf 119861130461395) (lf 68727329366077) (lf 88520082333708)) (node (lf 134702859460757) (lf 120410684874907) (lf 3506477) (lf 909804095509151756))) (node (node (node (lf 14026940557) (lf 909811792090808346) (lf 14026940557) (lf 14026940557)) (lf 8523341879) (lf 136355549839560) (lf 3506559)) (node (node (lf 52228882915343) (lf 1062947375842639922) (lf 52228882915343) (lf 52228882915343)) (lf 1679437) (lf 2007157) (lf 8043537107742221467678)) (node (lf 8707709976289488486540) (lf 117112149942421) (lf 17114816703) (lf 134151224066062)) (node (lf 3825639449) (lf 14832853205) (lf 3473729) (lf 945832895481266188))) (node (node (node (lf 954862087519273109) (lf 1098968476817080356) (lf 954862087519273109) (lf 954862087519273109)) (lf 516153) (lf 68727060930637) (lf 8043483061248158040088)) (node (node (lf 1315079681447624741) (lf 1062964968028782662) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 130306155323533) (lf 9298276040563618513108) (lf 8855274911780210950174)) (node (lf 11879686313) (lf 14899929298) (lf 3211535) (lf 88521021374490)) (node (lf 67624193450011) (lf 14967070935) (lf 3227987) (lf 1098989367538040846)))) (node (node (node (node (lf 1646745) (lf 90162503909398) (lf 1646745) (lf 1646745)) (lf 9224227824150620029098) (lf 1810649) (lf 3506545)) (node (node (lf 102265185861787) (lf 111055641034790) (lf 102265185861787) (lf 102265185861787)) (lf 5167980613) (lf 8855504637150434525356) (lf 8043537106642709839900)) (node (lf 129205167038635) (lf 14027448521) (lf 140204713140459) (lf 7896107283534492270646)) (node (lf 93091568025198314593337364) (lf 50033349713947) (lf 3490079) (lf 882782497342078988))) (node (node (node (lf 112161729937549) (lf 129749620408342) (lf 112161729937549) (lf 112161729937549)) (lf 12685107357) (lf 15906676933) (lf 3309947)) (node (node (lf 121506572230797) (lf 909820588183830570) (lf 121506572230797) (lf 121506572230797)) (lf 1777865) (lf 1657395039200477232) (lf 8855274910680699322396)) (node (lf 130304812884139) (lf 1744981) (lf 114852675792889672121417788) (lf 725160913262510092)) (node (lf 9002857885867424645268) (lf 8191345281055680184474) (lf 3195187) (lf 765688907164893196))) (node (node (node (lf 1946361877) (lf 1125984577425817626) (lf 1946361877) (lf 1946361877)) (lf 12819325111) (lf 136355549610152) (lf 6715317483540607893520)) (node (node (lf 999903581619609754) (lf 9002920932959310135346) (lf 999903581619609754) (lf 999903581619609754)) (lf 100344827939109294114947084) (lf 1675405039931916340) (lf 8043564129339985739806)) (node (lf 25841409253391) (lf 121510330671253) (lf 1056889) (lf 725164212334313492)) (node (lf 12416639157) (lf 14832804045) (lf 3260741) (lf 4697931790))) (node (node (node (lf 1252047979033116695) (lf 882798990016725030) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 466993) (lf 1639378441399271468) (lf 6198817663272125448220)) (node (node (lf 125355869667493) (lf 1099008059235991622) (lf 125355869667493) (lf 125355869667493)) (lf 8707854109071898132676) (lf 9298276040562678857908) (lf 8043681222930297585694)) (node (lf 16174686377) (lf 14564384981) (lf 3490065) (lf 909817295487451172)) (node (lf 67623924883483) (lf 14967038159) (lf 3539285) (lf 738671705299648532)))) (node (node (node (node (lf 1946296333) (lf 107756703236118) (lf 1946296333) (lf 1946296333)) (lf 9224227823600260169882) (lf 1777825) (lf 3277173)) (node (node (lf 119859250970779) (lf 7919419430) (lf 119859250970779) (lf 119859250970779)) (lf 125908377247941) (lf 17114734799) (lf 6862972507520915324956)) (node (lf 128655344124075) (lf 14027432081) (lf 9372081034555501134010) (lf 8043681238323460374586)) (node (lf 103915996995749) (lf 138003542139091) (lf 3506473) (lf 76970511745036))) (node (node (node (lf 43432789811215) (lf 738675005982015514) (lf 43432789811215) (lf 43432789811215)) (lf 16980091061) (lf 15369543845) (lf 3441021)) (node (node (lf 8117414157133615939732) (lf 1125993373518839850) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 181425459019851) (lf 1974481) (lf 8043699236229295472668)) (node (lf 130304007577741) (lf 102762974726248130400632852) (lf 9445872513900345131196) (lf 882794047046451212)) (node (lf 104465954169010) (lf 6241869901) (lf 3326259) (lf 7748515293456293724172))) (node (node (node (lf 46732801155093) (lf 90164651409444) (lf 46732801155093) (lf 46732801155093)) (lf 12819292335) (lf 15906726059) (lf 7895918111459421437968)) (node (node (lf 270365) (lf 107760058941508) (lf 270365) (lf 270365)) (lf 114912724082829) (lf 139104664576181) (lf 7527091324072197799966)) (node (lf 104465417232554) (lf 9003002018649834291348) (lf 2105593) (lf 882794047583322132)) (node (lf 12416622761) (lf 14832738461) (lf 3260747) (lf 107756837699598))) (node (node (node (lf 12416393365) (lf 93466407551014) (lf 12416393365) (lf 12416393365)) (lf 1564861) (lf 139104127639725) (lf 6862900449926877265948)) (node (node (lf 1384489) (lf 1126034055449444422) (lf 1384489) (lf 1384489)) (lf 1695823) (lf 66528440393785) (lf 8855419026968287068190)) (node (lf 168229171789875) (lf 14564368585) (lf 3408153) (lf 107762944606246)) (node (lf 103916399583387) (lf 17114587295) (lf 3440993) (lf 801722100888158228))))) (node (node (node (node (node (lf 303125) (lf 7231889370199221420052) (lf 303125) (lf 303125)) (lf 138001528610987) (lf 1056857) (lf 3178861)) (node (node (lf 50029859676187) (lf 97864454127654) (lf 50029859676187) (lf 50029859676187)) (lf 1548465) (lf 132507057627309) (lf 7895918118056491204636)) (node (lf 1384613) (lf 14966972619) (lf 69827377979483) (lf 8043618180232095678508)) (node (lf 102266796671155) (lf 16711884953) (lf 3277083) (lf 1125993376136511530))) (node (node (node (lf 5167620109) (lf 134148203528214) (lf 5167620109) (lf 5167620109)) (lf 4094074909) (lf 1990891) (lf 3449251)) (node (node (lf 33537051025421) (lf 1126015363751493670) (lf 33537051025421) (lf 33537051025421)) (lf 125358554316997) (lf 139654084772046) (lf 7527091322972686172188)) (node (lf 97318390292645) (lf 185823505596499) (lf 2072701) (lf 9150566947541339553850)) (node (lf 101716973625493) (lf 122610245001371) (lf 3309867) (lf 801717702841647116))) (node (node (node (lf 10035389090458612408334) (lf 765696603746287642) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 4228341791) (lf 16712081577) (lf 3383707)) (node (node (lf 34636696870935) (lf 882803391418892338) (lf 34636696870935) (lf 34636696870935)) (lf 128656686547147) (lf 16846315699) (lf 9298140883638609985564)) (node (lf 6936768500368374268044) (lf 134705007206611) (lf 115457138711704186634616894) (lf 88520618311694)) (node (lf 12752183474) (lf 8389369933) (lf 3375425) (lf 1098955282677547020))) (node (node (node (lf 116558702772373) (lf 765702101304426532) (lf 116558702772373) (lf 116558702772373)) (lf 17114325151) (lf 16846250155) (lf 5829873772398985314328)) (node (node (lf 1319065) (lf 1098989367538040902) (lf 1319065) (lf 1319065)) (lf 121509793849485) (lf 139104664461525) (lf 7822257243650597011486)) (node (lf 11879702701) (lf 122060287959250) (lf 3482023) (lf 137449758998550)) (node (lf 1531963) (lf 8523604047) (lf 3539277) (lf 7919419406)))) (node (node (node (node (lf 1384593) (lf 81371779874836) (lf 1384593) (lf 1384593)) (lf 138001260109979) (lf 1827033) (lf 3408241)) (node (node (lf 1270064576834289691) (lf 1062957271447273510) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1450145) (lf 139104127393965) (lf 9297870667660967264284)) (node (lf 163831125213227) (lf 5436416017) (lf 1702428837122097210) (lf 7822257255745224917044)) (node (lf 1482805) (lf 52232909840411) (lf 3440925) (lf 17247944774))) (node (node (node (lf 112711552966797) (lf 107756837699606) (lf 112711552966797) (lf 112711552966797)) (lf 8389107741) (lf 1876165) (lf 3219847)) (node (node (lf 86322065875085) (lf 801734196858339370) (lf 86322065875085) (lf 86322065875085)) (lf 14564270277) (lf 139653681889454) (lf 7600896313666168111132)) (node (lf 95119232770189) (lf 133055269994707) (lf 114852675792889672658419804) (lf 10805583886)) (node (lf 134702322458773) (lf 138003407855771) (lf 3522861) (lf 1062926485121449996))) (node (node (node (lf 114910844559501) (lf 945840589646643226) (lf 114910844559501) (lf 114910844559501)) (lf 4228243487) (lf 136355549839528) (lf 3539327)) (node (node (lf 52231030431771) (lf 1098976173398474802) (lf 52231030431771) (lf 52231030431771)) (lf 59928551710789) (lf 68727597867093) (lf 6862963501421172195358)) (node (lf 8707709974640019669132) (lf 134704470319253) (lf 1153061709118423230) (lf 10805493774)) (node (lf 3825541145) (lf 14832853197) (lf 3506497) (lf 81368558239758))) (node (node (node (lf 30238650343447) (lf 90167872897060) (lf 30238650343447) (lf 30238650343447)) (lf 516145) (lf 68727060930605) (lf 6862900447727854010392)) (node (node (lf 99517413531813) (lf 1098993765584617542) (lf 99517413531813) (lf 99517413531813)) (lf 121509793800333) (lf 9298276040563618382004) (lf 9150422816960100646942)) (node (lf 11879686289) (lf 5973385241) (lf 3408145) (lf 90170758316068)) (node (lf 32439015923739) (lf 14967070927) (lf 3277139) (lf 81366410772500)))) (node (node (node (node (lf 13490266265) (lf 90164651393046) (lf 13490266265) (lf 13490266265)) (lf 9224227824150620029082) (lf 1810641) (lf 3539313)) (node (node (lf 119857371906203) (lf 115454224416806) (lf 119857371906203) (lf 119857371906203)) (lf 5704884293) (lf 9298226494919463764140) (lf 6862963500321660567580)) (node (lf 102266259734699) (lf 14027448465) (lf 139105067032763) (lf 7896125297933001785398)) (node (lf 93091568025198314593222676) (lf 67626072694811) (lf 3178789) (lf 76970511679500))) (node (node (node (lf 112161730035853) (lf 134148203790358) (lf 112161730035853) (lf 112161730035853)) (lf 16980091067) (lf 15906676901) (lf 3375485)) (node (node (lf 103914386137229) (lf 1062942977796128810) (lf 103914386137229) (lf 103914386137229)) (lf 1663051) (lf 13577380161132188794928) (lf 9150422815860589019164)) (node (lf 130303739125901) (lf 64327135158341) (lf 114852675792886373586534460) (lf 738678858970333196)) (node (lf 30239992635415) (lf 9224371956933029675162) (lf 3227955) (lf 801717704183922700))) (node (node (node (lf 29139004497941) (lf 909811795043631130) (lf 29139004497941) (lf 29139004497941)) (lf 12819325103) (lf 1941739) (lf 6862891436130552741904)) (node (node (lf 122058542678175) (lf 909834881834991684) (lf 122058542678175) (lf 122058542678175)) (lf 100344827939109294114897932) (lf 1675407238955171892) (lf 6862999530218191224862)) (node (lf 11142112670088899641358) (lf 134704470204565) (lf 1056881) (lf 738678859507204116)) (node (lf 12416639145) (lf 16980353237) (lf 3424585) (lf 7919157262))) (node (node (node (lf 84628054252200188107210772) (lf 93463186325542) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1056825) (lf 132507057873101) (lf 6346391615862070296604)) (node (node (lf 125356406538405) (lf 129750291808326) (lf 125356406538405) (lf 125356406538405)) (lf 8117504253868195217548) (lf 8523817079) (lf 8043699237328807100446)) (node (lf 16174686353) (lf 14564384969) (lf 3522833) (lf 945846092506480676)) (node (lf 94905178124558541550665770) (lf 14967038111) (lf 3318163) (lf 6272631656766815633428)))) (node (node (node (node (lf 5167521805) (lf 4697931798) (lf 5167521805) (lf 5167521805)) (lf 4094124085) (lf 1712289) (lf 3309941)) (node (node (lf 1286173) (lf 137447141326886) (lf 1286173) (lf 1286173)) (lf 1026937276964864197) (lf 17114734767) (lf 8043564128240474112028)) (node (lf 1417261) (lf 1728595) (lf 9372081034555501002938) (lf 8043699252721969889338)) (node (lf 103915996995733) (lf 121510733439131) (lf 3162411) (lf 693631310979350540))) (node (node (node (lf 43433863553039) (lf 738675009203240986) (lf 43433863553039) (lf 43433863553039)) (lf 12684992669) (lf 974919) (lf 3473789)) (node (node (lf 8117414157133615939724) (lf 909820591136653354) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 120410416455883) (lf 16846332147) (lf 8043708243428550230044)) (node (lf 103915460010125) (lf 119311307530437) (lf 9445872513900345000124) (lf 88520081850380)) (node (lf 104465954169010) (lf 8389369947) (lf 3391797) (lf 9224254819355742208012))) (node (node (node (lf 46732801187861) (lf 909817289648685092) (lf 46732801187861) (lf 46732801187861)) (lf 12819292319) (lf 2056427) (lf 8043492064049366286352)) (node (node (lf 270361) (lf 1126007667170000964) (lf 270361) (lf 270361)) (lf 121509793849541) (lf 134706483601589) (lf 8043600158137004769310)) (node (lf 3288719377) (lf 65426781003847) (lf 3187075) (lf 88520618721300)) (node (lf 12416622745) (lf 16980353181) (lf 3293515) (lf 111055641034766))) (node (node (node (lf 14563877013) (lf 1125993373518610470) (lf 14563877013) (lf 14563877013)) (lf 1564857) (lf 130307900154029) (lf 7379409283991684235292)) (node (node (lf 1333096279248805924) (lf 137447141720134) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 43435743043599) (lf 113643749955258445950812216) (lf 9150566932148176764958)) (node (lf 168229171806259) (lf 16711885013) (lf 3424537) (lf 17247551526)) (node (lf 138001394393243) (lf 778333) (lf 3473761) (lf 882786895388786708))))))
set_option maxRecDepth 524288 in
private def p18410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222a4e8c155021927261ca82bb064a0b3419a899e8c1705ec2de860a938b13d425a49c183fe082414849ad835603e24d5c5130851188e31186390a6516ce2fe85b285df0bbc153499184be035a49dc35f06c6205a310c2bd127e18822ffc5a30bb617fc08682b908e6054c49d498383be0a424b8c5ff08e91aee25f86ba92d307bc0be810f031e047c07c45f188be17c24b2c233029925362b4864c925b131c107818a8d930e544a086208be312fc2f8462d815e026a313c5bd0bc118861ca83268c3b02bc0354573896613d42fd40dd81ba259206fc0df0ae5186606e86c88c270dbc4d6460d81ba24b203dc36f00f518262a989c08c0715544c145f781ba26422e9c1dd129917160eb81bc8a03155428040ab81ba02aa056c0dd0159151e2a885468a9315442a4404381c2010a27fc55509fd14c62a9853080930384024404581c2011203bc0df00ed01e606f80788a67154c29945378aa614da297c5530a5d14d62a985348967155c25945af8ba616ba2cac6030b2916f62e285bc8b1717142c545898bee16222f1c6130bc516ae30985aa8baf189c2eb46058c1a18722c3c60d0b0d17fe31086088bfb18b430c440b8c0a102a2fdc5ff081517e62fe840a8b9f17ec20545cd8bf2102a13dc5cf04f5036e2e6827a808f038402340d181b603424aac3ef12e1156e2ad89c4878703a44e4422984520f0a2aec0e1135512de2ab84b68ab307744aa40bd81ca02f2028c0e900a102ee07280ba817f039405f40d781c6035a040c0e70101150e2ad85428a07157428140d381c6034a06ac0e301a9153e2ac854e8a83156c2a0453f8ab614fa29ec55b0a79180611f86008b33189c2cc494b82fe16e4087493b89620bf425545d184f6102c4b485d08b8f171c13d478f84f6174c2e8464782fe04442dcc94b0b7116c632385b08bbf24ec2ef478388ba04dc08d477f8efe1e3c3c1477f888210fc3bf49cf875a0b2a319c60d0c6527361cc82bc939700f401f86d489cf0684035407b81ba01640e7807a89b7136c2738428939305bc0284971862625c24e3c319079e108225ac5570969271627583d70a7d270e2ad81e109c6140a060c0e5018127061178534937f103420882f8937b0ddc1fa8315084126ee22b84ae93731064206825901ad26de247898c936b038401183c9015926ce06e822b004202b21e1c5530786134c29b49b189820d3c198457383a60dcc205857300ed07460e880fe935f0b8c01949ad80b20f144c545758c0615d24d5c165062201124d4c3ad0591268e1ab82a4923f10b4214472b8876247a364c3cb132214dc32085938c06164a35dc43908511a4639586c90d76022c348472b93461bcc043872a934f0a6c17d49a58866124a4d1c089010a1c0a487c1f3121d26860fa810e933f10f4153499d887a0a924cdc0df0796015c4c8459b8c26166a4c5c0df1315172e13d80790b9615fe313857e9333172c13d499781be01ec02489958afe189c2b845838c06160a4c9c457094d264611780ac930713444c1498f881615ce2bf86270bf9159e2b38572931b10d4153498b80f616340564963887603da31dc1af0876019400980f68c4b0d5c4b14611802200ca2bbc42f05620a8a2b5c56b0aed159613d85cb0aca1894280458d8b1a18ec2be44f58ace1842277c4f5084a13ba4c4c05306b9261e08380f4930b037c03d44b782ca0c4425b4983845214da31cc63b0c71260626484288b0b15ac2c2497f899206324bec4c7041e06324bdc20f012925e62d185ec8d370e4c192422d845a0894110869a845b1a5c11686b892cb2594056496d81ca0f4c4b64977887a03da4bac43101ed25ce263818892db0fbc21042bf862a0fbc4b9896d08420afc1be82a692e70f341e782a692e30afc18445c98b9209ea4b7c13f01f125b618a83088c8b191413d496b83e205fa4b4c56b0c09259e2b2862492cb102c2c6863b0bf516a631d85a892c710b4153460181ca0f7401780be8ad315a4300840a92c30e642b04471845a11c24afc40f061111c61e38471024a0b5c2d685e58c061792322c5c70c5f191c32245798c5e15e22dfc63b0b7d257621782a4840f081c08e495b887a03e24acc2330315255e17881488b83189c2e04939897e24e24aac0ef12a708e40d8495188b2253e2158428929b08e40b682908ef710dc21e82f48eb71d643ad82908ef31de43bd8290922f245c2bc494b8c1a16924a4c1a100c9251e15c8905920a043a4a2c4c70851250e1928941857624fe2ed85ec927b023c2878589127717dc31a493988ce10a2496c22f125924de2318428926b11a4165492f898e24ba2e1c6470b8524ce23082ca9263118c106811c925f117c214454b8aa2152a496c553079609ec05685c9125718ec2c649298aae12d4493c27b0c22184c2e64925869a0cc22b0c08f0b0e15842ee82bc924717b4318c6210c61187e09780308be310ec2144563864a17c426b85630c3d24862cf86078c5a181a2afc59f0abe181c23a491f835e03e248ec1550221246e48281108adb18bc2b6478f88861e3a48cc4c50851245e31785ea8bb718842ed491585c60a9a2cbc5970b3d244e0be890d064924462fb85f08bdf18342f7490f864e05fc486c5f10bee16ea2cbc62d0b2d242e0c8817c92130d3403549078c1a16e2482c5a7120717dc2ef4901859e0aea2d1c6210b45) (ReplayFast.packedGroup 6 0x1b1404286fe8ce303a40728659132a0c2c361849d0d7d152e04283cb0e01038607180e501ce19c4042866c8087106414485050a8203a407180d901ca039c348855115b22b5c37586650e521acc33983eb0796152c0b2816302be1c94382870b088e112425087270e3a1c841b9830f007a17ec07085670142010a2a5c0e50d66106414485050a821ca41e5822f01c61bac1f5825301ce19cc07486650aa2036456d878f0c9e152c56e872509ee1c9c222871d061e0dc42e84add81b21e3c30b80e9132a199256dc0e30dd60fac073867301d219942a880d9039e074c3828727088e1c94188844b096a1c7430a83710ad11656023856701b5034603781cb0b2a034256cc0e301ca14342848a5095af038c0728507149f293c3784a6782ce05421e9c3d314cd2b560fd818a85af000c00582d695a727942a74ad188d20b1a567c38106b12b3617082c895970b2418982ca9593116425f85390a4528fe21e8a3e94e7082c0d081870316109c2128a21023603dc0b3825d025a29ca563c5b70bda05f4192818f066a01aa562c3fd0a9d2b0e4e783ad1583109c1994abf831607540c642c585c60b1253cc45d086e2a22534c25501f229e44b14a078626131450384c513d229a41984abd867e2572491c3251246143a55dca1b07de0b2255cc41f08320bd43b64ab785120a3c0a48784955b14a42b1478581d20394018476d81d20394019476b8ed6110c3b64739955a1ce23bcc7790f092ad62bf89988b1b09ac136858d01592ace11785329563130c0c44aaf81d2039c07e8018955b110c39f4aab828603e2554c1a112e9194604a83d30181053e32e806f0ca1052e0a58287029d26560b2831109690db60e9837300f22654023436986da103c1b444ff83a613fa553c3fd01ad05061cb83248277050409d821c954b04e409f821c8ab708f42ad451d8a7214724dbc9b709dd2a8e174814300692a861e88540953f04bc08c811b14ae2a1a54ac3db15292a76097813105f52a6e234826504b6047254cc46904ba095408e4a978a3e149425f8542952b29842a08237023509861fc826095270b1c21e899f05920a8c1be83ef079a0c541484a7b87da29ea543c12f1462178454380f893c30e4c4f04a91944e14ca544c11b023203d407c8a8504622a22543c231150d2a3e2318118951b084404d4a8b88d229dc08c8a8984ae2a1e0b4821c950b03e40ee80f49507040c07b45e1825e28c40ee80f88b17162c2f04a8181ea08e407b4a7f87260c9a53ec463023529ee1bb89bc864f0af449f832694f3075c53a4a7788d2046a53ac16d04660872539c1d70439252607280e7129129c60c0809494df13241974a6d8926125411e83db0a7d29ae1fb80d294d30dd41fac3f50521035612c83f301260352533c23f017929960b5811894c7119416440ab879618e449585a90a6a02ac0fa812284c309842a74a1b85c2286a530c241091e150252fc54108be29762ff85428b1b163403b44dd89ba08f4214845f0a81296e1d582c894b30bc41514a578232095c08d4a558972294c13284a694a712e42554a07879e0f5419849c7897212523bfc77f140d260e3bf8982816b1dfc05a49c18efe27024dec77f138d25b63bf89bc857f1dfc15f45d38efe25b2210c77f0ba50a463bf8420843b1dfc148421b843609f410e412b82560462528ca3d0e01293e04386b88e1b1184214470b8e161c342838708949b0b8c2bb4a4b89920cca524c2530a9119ae343806f0cd5291e31785488da31af437b80850e3d1b3e1d780968cef19dc36880890d9d291623382110235290e264818a948306dc0bd4a3f869a0a9a511c467144528f639480850d8d28ee1ca8324920b241415d4a39815e00da487c2cd006d1ba61cb890e80e31ba436d80710cdd1bce28386f2946f0b8c1634a3585f60b22519c52d0ba128c609780f49237246c15c4a2f88ae10a250fca1f096528b631985a49457117409b8118945310dc2144a278c72173a512c2cd0571288e108811c9443082c08e477988861de250fc4f50c95287622d82e9058d286e22d82c681c303842fd85f90ace15fc0238275130902ee05d80bf047601a2505c4c71415286611f814c942f03d408f894a942b13141d78330942703d407b8a11823e063c0e34a0f8c721722506c3630645282e0d0818a94130ebc4f44a078472059c1484a05866e135a501c2d3059e1ea2500c0f701ea063c08f817b0b7204324ffc10701ed27f608f80f483770d8c0dd46458c8a15224fdc31d078527e62d385bb12d127de11e854283b7076c28149d7837205fa0e3c10f0b7205f20e1c1c704fe070a1afc44106be275a4f9c34906610d7e005844106be131421f89f3111527d626289f388be27521afc35f13dd27c6084850293df10fc220889693db001c3ff49eb86960cba4f4c4c50665260e057862d012e019c03581ff0412038c4c149e792820c9a4f2c45f0bfd278e107862c93c30af44efc93f0649277622f86ba93b7202c310c1e70c5902d604b80e5016a10822ffc4bf123d14861ca862085530ac44ae41bb837601d214cc2a90531147e29084270a3d0d7e22089d70bfe0d7c1b1881e8b2b165413d49d9898e27524ebc43f10b917fe4eb842f13b2048422f85fe93b30ac44ebc43f13a517fe4ae82a3066a0b3419185ff0bd9165e2cb810c93ab10bc21449d38016)) (q (ReplayFast.packedGroup 6 0x195c24c86b506220594071824b0d22055c1f2804309fb15244e2864a8933038c072824b0d2215440ab80e90146021c1f286690086039c2958549149e147c324864d0c9e0efc3c9896709321adc27dc447088a006224cc0e901ca195c06c81d306e614042b4852d06161e3c357815f09421a72125c15701d2039405180870cae0f94021841d051a036412586b5093e127424c852b0d3a1abc2ae8a4f02be00ec185874b0ea2154c4f2874f0a061d3435b84fb09fa28ca125c0a3083a104c14682830496166c35b424b81d203940438657062205942ab83e50cd203641b9824b01ca0a2420c83bf0d72150428a855d81ca0a2420c83bf07761ae435884db0a85092e2b481f78c2a12d20abc0e901ca028c04386570cd2038c13782530196031c127824b0d221a74352849f09461ad435b831106d9028e07180e502ae1bac051872503ee0f16129824f0d22127c38441f781ca055c35980e30dd6028c392852b147a08bc1e580e70ce607dc393837303a616640748665008603641e2869107d61524326864f0ad21e3c185815f07d31c842508708878b03a433280e30dd6036424f849d0e121c840af83e906161742181c3eb1491089e31185008147039c0ab867303ee1c9c1b981d30b32039435980e90cca038c37580d9051210640b28311014228f42a18227014a028c0538996844f038c37580e504a60c0c34840a5844e0c440b285d104f6029405485750b0615740628076844f059411340a182ca0dcc0e9822f0142089e06780cd019209ec2ba858315b5028611783cb062205941b981d30ba2102c06580c70ad6157405080de83ef16640ab80e70ce60394074866501c61bac021841d051a089c0fb81cf0396073438287130e22111c25187250d220c441f5850301ce19cc07286b301c61bac06c84cd09ca138c3918a3d078a0dbc548459982ae038c375804301ca0a2420c85510aa61ccc3488a3d0a2a29720fbc1570a46089c0fb80e70ce6039435980e90cca038c375804301b20a2420c828f04f617244cc85750b0618ac31c85990e3a1b34382807b0e4617a42a18a3d088a0f2c30480ff0e4a03ac188846f00921c1c00d81508d9b055c291822703ee1b32291c0e30dd60394129824b0d22128c389422781ca055c35980e30dd60a2420c8227045e1c442918a3c8d9b039c33980e50d6603a433280d904f618ac225871c8c57160c2ba83710d8917a626684e1147a0f2c29941f781d219940b181650e0a111c3924157808603a407180d901c2055c04282230cbe07dc203840306de0dc41b986fb0dea1bfc12185c30b8e1e3c0b181650d9a112437e45c781c6073c22586cc8b87107414680e30c86140c26684e10b8516c620e8413051a0a0c2cdcad30a05090e07180e50486092436f857189461a420fbc0e302ae0214074865f04460384021828d01b2039414481f70d9a058c0e785c70d2217a437e8557062216c412186df09461bfc2cd89970092014c02b85710db2259c2cc850103a2133407581b48b37073c0b180e301ca0a24147801b0042028433b898502a21604075859b03a116c60e7816304f616c42ba862a8bd303a4071865f01b2127424f86f90daa0c2c4e582450e5e16522e3c0e1039e03a407180850cbe058c11180d90aa209242d8878f04f602843278575009210042a441f781c6055c04280e1008607dc0e581d3039a1b7c37f86d9088e0f9c37e452389c6150a1f3c0e3010a03a432f8223083a270c0ed854b0e02133429983e70c7d128e20e841305062b4c0ed41f782ae021407180e503ee091412182490daa1b7c34885c70946104c14682830a9e06fc26385228b8f0a2420c849b8606150a1f3c4f5132907de0ab80850bd203a4071865f008603640728289083207dc0af81650daa1bf424d84490942127c37a86f90d222a5c18783e70a8215242a5894c83ef055c04285e901d2038c32f822301c203644cc827b0afe15d436286f503ee112c37f45c38a661c020fbc157010a038c3b386d901c203a432f80d90bd2088c4cc857f04f615d436286f508921bf42e385c30f1e190c144841903ee150c27586c70df51d9e06c8157010a17a411189990afe038402b89848d8f01644c241f782ae088c042804301c60394144828f0a961c04304853309a211bc26686d90cee156407781790292042c0fb46c5861e19c64c2862b814201222f4c0e30aae155437e84470dfd16c60b18ab51309055e07281570a561b1a2a3c4f70a8d14ae20c828914bd0c0e209828315a5055e07180e50d12091c074865901c2149c11287670d8a074c1b9852b0a3e055c0af81650d3e127c36141578a4e147c0e9855301ca03a432c80e30d1203643c785c70bd2185c2d8867112521b0c24e849f0d7e1a7c1f4803d0606110c0ab452b81ca038c021841305061e4c2a7869101c6039434483eb0aa603a432c80d915be1b0c0b283110f1e1744315852b0a012b7e07180e50d120fac2a980e90cb203642a486490c9a193c4b3878f0a02057c295869f0ad2128418586be8ecf149c56f851f0ecd2b8627286c08ecf010c07280e30d121d44062876695bf149c20e8413051a0a0c2a7850308be12fc291404388260a0c282854f00852b7607480e30cb6059437646b781c6039437780870d6d293e07180e5149d19a607180e501ce19a4043866e95b7157405080768e17) (ReplayFast.packedGroup 6 0xd74075829308e102b61e585530c1a033c06e4077899a029c074866501ce19cc07186eb0132006c14682890a5a13742a983cb07d209d40b181650e0a1c94223848709521c7c2688373061a008c38880ef036a014c05680dd0b1e03242bf807687d314b426e80e90cca038c375801b01421c94243871f061a008c2748567008a00ec01e83e889d303a4332801b0a5a13740508725090e1c7c01184790902029c0738673083a0a3414484190b2226d44cd805300b21c440d9872313020d6a050c3cb0aa6029c074866501ce19cc07186eb0132006c23580d901ca028418884a90a4612dc30a861709ea15d43c784e903961c1424d844b09461c74348837107d617ea296c0a701d21994073867300360a2420c848508fa123c29f848b0e4a1c7c01183c90a5a164405680530a5e015c388452f851a0a244a281b28a5b03a4332831102ca006c235852b89ea12ca053c099003609cc11580a7045e1c1c39484850e4a03a43328311003611ac02485750c2a12ca28ac537061a289a285c0e501d219643598099003605840b28699090a13f219ec48315ad01b607180e50132006c564850b00ba021c1e08669099a039c27084e300da1b9c36b836f00b2073419e405d8132142c334801b1592133423580e301ca039c02186910a2a1384271806d0d621a841dd836f039a017419ec761072e0cf42fa85851309145607180e50cfa094c1f28a4f15ae0efc28a852e8a17006c56484cd013211ac07180e50112022c02186910a1a0f8c124850b0d1e08942988515948e18da285c0e301ce039433384e109c601b4342867b00ba1d82280c0e301ca026400d8ac900861a44344824701c2133406c81e915b207cc27084e30d821a8c0e6805d0b9216fc0ca44fd81c6039436180850df913a60e78049014e1e3a254c09909521c9a26ec09901c6039452844b5883a0a34144841900a6016402b81b306b61c3a254c0e301ca1c2a24dc09901c6039438986db010e1a9224cc42b09721132244c459091226aa237c42b08b212e44a784490a26124204cc0e301ca02643b5444988ae12e4254430f82ca0c4449381f6855712e400d422788ae253a0fbc165096507460b283110ae503fe2198a2e8147116c17482c88087104c141854e8037038c072809900361daa01fc03f0a161424381403f8de61baa00dc0e901c6039402180a30036022c0448653007e1a2c0b2831101fe0744348824909f9074607f80e50146006c04580e901c60224329803f0d160c442ab80d9051210640e889950c2a15a41df83bb0d1e1a142a085430a2a136a0e8c0e501c6039c33383730b621a3207fc0e50146006c044808b01c60a2420c80ff044a087c347867b0a86055e27484dc81ff006c051808b0112038c07283e30d220f8434184a50cf2091407386670b621a340e980e90ca600fc345831102ca0364494403f8146006c044808b01c6039401f83e307c21a4424e8682807f028c00d808b011203fc01f80e301ca14ac3478225077e154c021841d051a03642b4840b0bf219042ce85850bae14cc26681570cfe0aac14981d10a061a320e8c4cd01c6039c0728667083a10640e984cf130a26243424157899a03fc07180e50a561a3c074865301ce199c1468289088a1124346867503a613440b181d10cf626140758053036903fe07180e701ca199c1b883730cfe1114346403f8036038c051808b01120394295868f044a154c074865301ce199c02180d908020c2c18786830cfe127425084450d2219e4346824902be074c322401b8146010c07480e301b2039414484190cd2055c33e865b093603fc35b81d300361004188830b0dda1b9424e84a114be1a443698a4f04a2057c11786448037028c33480ff0d6e0dcc0e9849b01c603940ab867d078203a432d804301b2006c34883e30ad2102c326854904de11b200dc49b014619a407f86b706e6038c07281570cfa0f0406c8227081616142b585690c52074c074865b03ee1b94237849f0a561b4c2808a4f02be00fc26786c5008a1b9c00d86e088df038c0ab849b014619a407f86b706e6039433e83c101b2089c2b486150dda2b7425a446d8b0a15ac338422782ae038c05183e10dca07de24e815715ba038c37680a30cd203fc35b837303a6039433e83c101d2196c021852b132a293c30a860f045e15d431c82270c12133c268846d08de1b9c36b86e3093219da07fc49b01c6055c05180e50a5a07dc07f83e30b621a4224dc0e302ae039414484190aa2154c348849b0de107de0718157014619a41b783710dce1b8400d844515ba038c376852d01d2196c024857503ed006e07180e90cb6039433e841f0832006c01189a70dc514b607180e90cb6092e188830f0dda111437040ff8146038c07281570cfa0f04074865b0cd203642b485cf081619042ce892b0ad6161407f86ed088e111436586e102c6073c36240ff8146038c07281570cfa0f04074865b0cd2010c144841f083212c40b2824b099a150c527860908da11bc371867701fe1b9c24c86d7039a266c362801b134e1b8224cc0e301d2196c24c801b00911266144841f08320a3c0a882fb086203bc14d845081ff038c072867d05120a3c02c84d30bee1b5c00d815101d603bc36581cf01fd092e07180e50cfa0a2420c8ab30de2150c27084e30dce1b5c0e686c682af03a407280a3010e))) (q (q (ReplayFast.packedGroup 6 0x19b400d828d01b20a0c2aa81d306da09ec0378221043e1aac34c86a3038211f424580a7830610a2052c0e701ca008c33681cd01421a8a02cc04501ca008c074865900b2011c03b80e500461acc26e82250aa6038c344824701ce19b400d846b083a0a3406c856f0aea18e413d853103a6133428184a880b3008c07280e30d1203a432c803d0d7e00ec34f809900b21a4403b80450d66006c23584a10606287c27e405981ca038c011868901d2196405386bf00b200ec252869e80b3008c07284dd00b2038c1ff86b3044a154c0228689048e039c33680e90cb2036405240a781ca008c26e805901c60ffc35982250aa60114344824701ce19b4074865901b200f4052c0d10d56128c25481d30b29016626e805900ef1414209828301c6039404c84dd00461acc284854f0d21016607280230d6608942a9804501c61a2412380e70cda026400d846b083a0a3406c85350c82190c3c781cb03a6073435584a90d46128c34883eb0ad20dbc5708502808b039401186b301c61a2412380e70cda03a432c8099003611ac06c8409080a0c34188830b0da213f435f84870906137411680450a6a190c3c781cf03a61a5402ac4470951011604c80e301ca142401fc49d0d21008e04c801b08d6038c02c80e1010a00fc052807704da07b412184a906e6008c26e854b0c1218f42bf80551309008e04c805901c2021401f80a500ee090c254837301c603941248691048a1b540f580e90cbe088c00d846b01b2127c27e8311014e19dc24786f700460f2405486150aea17942b4804505aa0c0425286f8815303a407184b70cbd029e1888021024616a430784b2814b03a4071809900b2021432f801b01ca155c2a984fd0e02120c24286f70072008c396403f81d2038c04c8059010a197c0af81650daa13f424f80e901c6026402c80850cbe059427e801b01ca058433b84870dee008c242854b09ba120423c822301c211ac14682890a3e00fc30487450c821e0c0a185930f0e26d44cd81ef0852014c36c878b098606d203bc0e301320164042822301c203640728289083201dc201836f06e60dc437d84a90dea16c42e386910f1e170c2828ad909c214fa03bc0e30132016404280e101ca01dc0e581d3039a1b7c25486d909461a440508ad905560f9c27e40a1883a270a03bc0e901c6026402c80850cbe088c00d846b01b2039406d878f0b9216ac2f184f50c8601dc05080a50ba2152c1e486d109060c3c27e40a58132016404280e301d2197c111801b08d60ffc25984fd014a137429a803f093a127c4e586f8814b03a4071809900b2021432f8223003611ac0728485090619dc37b802105ae0492050c0d900b2088c2e4807701b613d42b380e901c60264042865f003611ac07280450042008c33b86d1090e07dc27e407781d2038c04c8059010a197c111801b08d6039418683110da213f4241848709ba19dc01080aa80b3026400d828d01d2038c06c80e50506039c37586730cca029c02c80a1095215541b980ad08662b24021869104a60fac052872508ae01dc39084a10e1210a40af803b098603440df849a80ef036404c80e30dd603a433280e70ce60284254855506e6016405380e5003602b456480430d22094c052872507d601dc235830b007a02a40b08707090a13741e585690c8214da054c0db0ba2159c0548044815b039c33980a109520dcc2aa8059014e03a433280e30dd6026406c80ad0e4a059418880a50196031c1b640ad81c61bac04c80e5078a0284254855500b201dc05380e90cca006c23580d901ca02b43c783e90c861c1c01087430072120c26e83cb0a6d02b60738673014212a41b9855500ee029c074866501c61bac04c801b08d60364072816102be1c1c384852d090e127c26e871f0d220f2c29b830d07d6289a050c05900ee029c074866501ce026400d846b01b2148c0508731061e13ec39240a18132148c02c8077014e03a433280e70ce6038c375801b08d603640728ac900861a442a882ab0e4a0594052878f08060dbc32187230a6e1384394405980ee029c074866501ce19cc07186eb0132006c23580d901ca09dc0e581d3039a126c254871109461a441f580a109c6139426e872307960dbc02c85370c32190401080230ad21c1c3688311090e1c92050c0e70ce6074c25481cb093610740ed407781ce19cc20e84cd00ee072c0e9849b03b612a203bc01b0512106426680a10e5214fc22c80e70ce6107403b805300b21c8c1ae835b086a246203bc0e90cca01dc3838161014e039c339809901b202b4203840306e626cc25485930a4609ea056c0e90cca01dc383802102c2039c33980ad080a265a056c0e90cca039c33980770e0e0084053898a814303a433280770e0e00840b080e70ce6038c375809907960284254837303a602b4029860d018e1632056c0a10952133c39184d10e22039c33981d3015a03a433280770e0e00840b084cd014e026400d846b083a0a341448419036a0d74075829b024a1c7431585ac814303a433280770e0e058405087250aa6029c0738673013203642918447088a1c1438e81cf0c5609ea056c0e90cca01dc383816101421c9438f80ad0952111c2228aaf0e0902b60748665061a01dc383802102c2133405380e70ce6038c3758099083a0a34144841909a2133c1b981d30e221c8c0568053036a) (ReplayFast.packedGroup 6 0xec2aa808901d2194c073866703a6011c33b8373003611ac022868f009312140e8868a808f08840b0878e808b00ec04c80230042022407180e701ca022c33381d306e603a43298555003611ac06c82250a6a1e3c320816502c215a43458677061a121c340403f8076026401180210112038c07380e50116199c0e9837301d2194c2aa801b08d6036428683e3049200fc34783bf044a14d432086430ad21e3c186831102c21a0434584870ced00fe010824900460f8c286803b0132022407180e701ca022c33381d301d2194c2aa801b01b200fc1de86810906123c345867702ca0884322403f8036026401180210112022c01e824907c6143401d80e301ce039433383730aaa03642e6862f0a8d00f607280e901c6194c18683110d02120c34540218046038c0728099003600fc564803d010e010c34883e301d2196c1e084cd007619a41b9855501b2008418685690c520112010c023013200f404380e301ca006c01f84331592010c34883e301d2196c1e0803b0cd2074c1b985550dc6011c24384770cee08ac010898b00ae1b5c309842909be1b9a023c0e301d2196c06c86ed15ba0c4402a404589ee13fa01ec0e301ca026400d803f1592010c34880230cfa0f940748657099a00ec33481d306e6155423580d9008a011c35a803d04e6058434b8487090a1ab428a8a4e807b039406c866901d2195c071867d07ca011c35a8253007a0c3402e833d0d59011e0b28311007901160728099003600fc56480230cd20efc1dd838d0716293c358879109d626c4350805b0ec100fe00d80990046011404380e501d2195c01f86b50622059401d866903a60dcc2358047018a01e42958580808f03a407286570622059402385750c2a12da01fc0e901ca008c04c8045010e195c1f2803b0cd2074c1b985550036038c06c806f007e1a4c02c840b0ad215ac2c2864100a61a5c0b080490d5a120c0368a4f045a141c2e88691049e127c34e405380de039433481d306e611ac1468289090a293c30186a101de06d40298984809303a4072865702c20094024406d80de11ac0728487090608b429a8a4e80b3008c04c8045010e03940748657007619a40e985550036038c186830b0d5a1abc2438697093a0584348825300b2017201fc01b0132008c043806f01d2039432b83e5007619a40e983730aaa038c06c806d061a0c2c35686af0906293c0388507007d01c604380e501d2195c06c866907ca01bc036830d0d5a120c5278487045a058c235805d0a6a031c31e857f00f101be07283bf077a293c24186ac80db058c01ec03d081615ac023405d81d2039432b846b01b2101418686ad090e120c1168a4f0f1e190c29a404581c603a432d8099003603940228add02c2057c33b86d3090e1b8c186849f00b9011601180e301ca19f41e080e90cb600ec04c866903a6155400d846b01b20114348805900ba0c34188830b0dc61bb437284870906128433b8a4f0da608ac29a8251141d017604c802301c60394348805907c619f41e0803b0cd20dcc2aa801b08d61074209828d01b20a2420c828301ce15a43208609149e14fc22c8525098e131425a80df03820d9c038405985121064282853f15ad0156236840a808b008c07180e50cfa0f04074865b0076026433483730aaa006c23580d9008a12e40e886ec808b0264011801b01c610042358045096612e4376404581c60f84372839101ca19f41e0846b0512106430786390c12293c29f8489094a11ba01dc0230132006c23580e901c6036407280e70076021c1e080890cb619bc37780450896111c370824b0dda2b741b88557096e1854315856903960f8c2b8849a808b008c04c803b010e038c04486ef01ce19bc074865b0782006c235828d01b2039414186cb039e058c02284cd1592010c0368691149e154411785370c7a190c2bf85c10f1e01ec12686e70936139436b8057032a05e40de40458132008c01d808901c6021c377841d051a140a01dc023013200ec07180e50d6e022c346403b80461074146805d0a05008e04c80e901ca008c35986590076058c0b2869509fa015400d80230076026407286b301d219640b284fd0a1613740b08699090e1af41e3830d090211e40b1869504ea09e4071868901ce19b423580d905060dcc022807900de032435585690b8a190430180a70d450116011803b0a16137407280e90cb2058434c801b01321acc0b284fd090e1af41e3827308d615f431c80770a6900f606280cd131e01e201dc0e301ca008c34480e70cda1acc04c8059008a03140528271043e1a8c05084a906e601e40728023008a038c34480e90cb200ec34f803d0d7e129435980990d2202a40668247148e15ea052c0e301ca02640118059008a1a24074865900761a7c01e86bf094a1a442a880c50d66091c073866d083a0a3406c80ab095202944cc857f00f20dbc28184e10d8102ae1b981d30b9502a6072802301c61a2404c80590d66091c073866d01b20a2420c80a8808b016407280230d6602640718689048e039c33680d90512106402280a98a0a07a429f84cd00861a442a8850109520dcc0e98564808b016402280e500461acc0718689048e03a432c801b083a0a3406c80470aea02a42548503014a270c56486a30e66087c13d40a981ca03a40118659008a011c2ba80590d66038c344824701ce)) (q (ReplayFast.packedGroup 6 0x77c0d8436988821f221aec3b10c590c8e0aa864684e7056410e422d8a72146a110c2d10f55029e098872a81170bfc1104085810a110c0028009045a10c41918273014e022a191c4310886041c07b80f5031e047c0bd8295887e21f2139c43100160014085846906b908b600581cb887e218a0bdc1ef02fa16dc2d1822c814f041c51883e301ed022e221800b000a022c218810701ea28c409887ad0f6209ac3d7408b90be088417f87d0810b0214002800b0012029c045836303721ba44f2817a814f029c3e4886f0602203a053c36303721ba4220842d1272227a042c273066e029c0bc81c30016021404581cb03de110443b408b913a21bc45d81b7086207bc1e340858016001418f836901060a4c23383cb06c606e40e583230e32079c2f5857900ea022c042871b0d520f341ac840f06fa0ed438a8a77052a180438b43cb90de1f241e4c43105e509ce47d8441113509be16b824c814f09cc137800b014d09ce18f81790996002c13983c588621c32139c3c510e109be1fa88ea82f710b440883c910e1029e00280a704de0f2a053c33704d609342f985bd014e05fc0bd81f3031e0f9c47c80490f95029e0db8273113e029c42e43cb800a21b43e388fd03e6041c51880f5004222e408f83cb11e9101618389328807149c2b14401835e0ffe083897487eb07cc4738337028217cc2de817f036e2252053c1f30282029c2f9818f0b7a01240bf81b707d700143d543e9818a06dc12443e7913e21c406488fc87cb119c17943e3835e1e6213ac46504e90916232824486bb10fc221835c87c3110447443d1887e20a21e5c393059e24121e4c1af13fd0d761ae8862878f252c08389fc84e709cc41a43c590de24ec0dc86e88783041c01043bf88ae125a1dec39711d50eee2208443101d0ede0a1872a8723245c191438f834601221c6c4b908a10e2e22088c086e712fc4a8437185a21eba1b7c3d109210db61ca89df01bd0d9e22f891886bb1e0443e8a9f0f650cf609689ac83970d8c0e589d68623050416bc5ed05ae17ca180c12f0e550bb61768300861f110445f430d825e03e2185c39905750c0e23289448603118c54f42f3953e0bb6097878485af168c2de896884df10c413742d5846206ca15ec41105e90abe4908472843f0bb410f42ab824204320d6c1ad09dd09ee1d880a284f30aec2c5808e849309240bf42778502052213ac3b1059109ce0db889884e307cc45e426f885a21b2136c395120109ae167824e84a704840f7822d0b72242a128c1f10221093e1ca8941049b0cdc51d424b847e046a124c08f0b1216ea123c00b00121fd2122c3b10595040e08181a701e5090e2948a04845b07bc087422b86a2089615782a08447083408d422186c2148205ec031006a0f7405e421f85e60a4210bc0af00cd07de21284230402063412e811c83db07e411c811a83d708e40a441e9813e02320edc37506b9074e16482c707de0eda0e8c3931559073e18e82f4839b14a428741cb921a0c8a0e0c25d0efd06fe22187e6832b110c3f040a985ba02a20c1c2cb15960fd20b2c3f301a5058e0ec808082c3098c06b415f81ce03940324157812a0ee20a2c411077104960a2813d0439048e2d984d681c30e540f7891281bf0e5415d40dd8702019206dc3cd07aa0b2206cc395057903461d1836a819f0c1416e82c6819b083452140cb887e1f5a02bc3ab00ae281c16540c983222902063c20b031502b608f8a388157046c52b821681530b9c14840a783e60e5c48940a5881e0eda050c2cd059102660948159023102260ab89f6810f10ec534407b84ae2a1a03cc4c113d501de1708aba80e3116c566406f8872268a036c2ad157901760988a7880b7115c529405988ae295202bc46514b50156105809c80a711a41644021886e0082024c4371555011e1338ac4808b099c5534043886a296201fc3db14c100f6234811c807710f415140398972113a012c3d10a7d008e0b3815c8043050c07a401b81c6039400d846b0132008c0108089011600fc3488045007a0ffc20083e10d06009434782250a6a18fc27a80e501d2038c329849d03ee1a2a012c0e301ca026401f86910046008404580890036011401e838f08020ffc01d80e70cce074c07486530aaa11ac06c804308b2144c24484290d02122c33b8039004a1d0416a8a770bce1cec0f58046808b1414021403d81c6039404c803f0d2200ec01180210112039c045866706e603a43298555003611ac06c804504d6091433c8053007a1a3c29a86410ad20c4424f868a807b006c01d85550132008c01080890116038c07380e50cce0dcc022826b007e1a4402980550b5e07ac13780e90ca611ac06c803d0bf613d402b868100b2012433b4059804a048a02bc03d08d6038c072805680a7038c072828908320efc1de83bb0d1e1a04342847b0912136c29f404581c6039404c803b0046008404480e70116199c1b980e90ca6155400d846b008a185c02986770442058402a8405077e0ef4347868100af120c259868a80ab190c23580e301b203942058535007a1a3a029c0e501d2038c32980d900a6102c18683110d02121c345405381c6039402940458076026401180210112038c07380e50116199c0e980e90ca6155400d80d9008e19dc0228053877e0ef4347848f0d01011604c80e501c6008c010808b01b2) (ReplayFast.packedGroup 6 0x134c28744a58972264a249c33f01c9086623082e304310e1619f838506f6109415243b586960ed21c6c42b071911fe28881110a8a054c4dd447987060c540724477910e10fc4414433865213ca210c5a70b12023220fc287051606ca20ec34d010d10661f983f71495104e105818c849707f4125440b85fe29fa043c40b065d006e00d80868817006c2054273803609ca1e1c01b0965060e00d8182876b006c23c41c180360702181c01b08ed0bde00d84328583006c252421f8036087a02bc01b00ad02a600d80a8824b006c09242bf803629ca15cc01b154904ee00d813a80bb006c02e42918036281a146c01b15150a2600d8a74843b006c544407b803601ea10cc01b1525084e00d877e82bf006c4e04157803626f20a7c01b12d903a600d82be81cf006c21040e580360a42071c01b043902fe19b8942807702fc218803b090e1142028c05107862992039c2ff0571007e170845b092100761c982ba8037053c25b801b000e0c0c3ac401b803a038c3c2814f003e039407489af08260a34144841901ce11fc03983b5003604540af806706ae06c40c289d481c7053c00e801f0eda0bc455b4073803e11fc0ab401d803e0b0420e8413051a038c0728289029e1ce400080030eae11fc1548777099a0d941ab821306c2057c3a48073018a06c400e8a710ed1053e00f80e901ce0ac410c401d81d20394354801d0cc501ce16080e901c6039407380730cd600740a7421385821074209836106ca03a407180e50cba007434341478972124a00fc01f0426051c20f841905ee1e1417d42f785ee007c174801f0426051c005800509421cda17bc01f0426106420f84d505ed1376264834f034a13ca26dc55900310a0e2628950837b1324113401f837a136c0de801f0002000c3ae89490ee106f6002801f01d20394004800b00661cd44a48736804f1184163401f803e009c26a8738804f001400fc2c1051a03a407282830f1206f43be81b700661cf400f8661003a1a9a00fc0e901ca009c00f865489b71db439e44d58eda051c3c243ab87560b8453142c185821d8a268c4c7041a0632267c20d12fd133639f80030ee512d6218892e891b11844ea447f81ca039c1a6806686570ecc04b42c188861d9214cc2cd1209084e109877c851f131422c8a288427110c3c641578826038c0728419012e025410883b2828f002c149841f0832051c54e84b6828f055c1668147042508660838018842700240028734828f0a3c14481470426039431d4213851e0a240a38949042603a407280e702be019c2ac833505320062109c28f0512051c4a4814d01ca039c0af8067031e156419a8213000a1d0a109c5d50c0a135427c803882af0a4c072828301ce055c0a18ab90582008c109847f0432057c195806684330a4c55c83ad07560a0c1448219051a0a3c3bc8009051a038c144828f05061d1c3ad87610ea61d540aa81f5018a1b4a23fc293051a0a24147828308fe00243ad830388861d7a109c29302862ae42468213098e0a3414181c5060603c40c4448d8036107420980e30512107c14184cc865703c4195842888ff1074072841901ce057c03381af06b10b0620e841301c60a2420f828305821194267415782ae0a24147814905d212d20abc293083e106415b82f505ee04dc23f848d08520adc268841301c6039414484190506084c26d84c5042a055a26dc41301c6039420c83b50766146404a4213883a104c0718289083e0a0c00d80b50425134620e841301c60a2420f84190506131c26483b3099f006c266c0b5043112de3b784430ee512d6005877489670d441aa829086b70f541ad44a9885e114a252c43112ea29d407c44a383be11ea1bdc37b07020cba242c381090912862188986877b128442683bd11c5128625088f30732213a250c3950726215224fc16b0959065e31e85c1032d02fe21e80f4805708fc015849f082e02fa24fc02b0785127609781168937049c247c10101e9122e0b68a18868f060424180630135030611d80c084470d1c1eb41c183aa088c0e08930855f0abc08644898986062a242c061010109ce0ad827289071324198418381b6060a240c4690231092e1258094814b0f34052835a88fb025412f818c833b04b40ce811b084603e223dc4c903110f7e1ef80be83470804106854e810f130c0d18189010e062a23cc4c1065e10e420543d789820cc21bac42b09721254248824107ae14fa0c1c375030511de1e6837507da0a42205c40b054911ce12c821488e30854237c259012d11b614a8876888f02bc04b443394f60b7c4b682ca88170a9c53d833088130b8c1514407820e2aa204cc46101310f8e0f88912813302640db8005088611043e48009010a05fc45d83e30fce055432381e7101e0d7442943e388860f8c0aa8431020e28021f1c7e90862041c0f88a1682ff10c4176409988860264004800b000a06dc04288670f4a20f43fc817f0c8e05543e9417f83ce07c431683b110e102662218009001600140db8085063e0a4c3d2883d0ee61fe404c83e3015e079c0fe820502fe08742dd807d1222019403381a9066a036c19283590712103c06b809687eb06bc4b1405788ca015a111c467044500e6215803880ef116c03b40cf88c2033a06ec0af01ba18721f3c44110dd0f8e057803d0c5a02540ad83a701ad0f2e0578094878f)))) (q (q (q (ReplayFast.packedGroup 6 0x22ba18ac443062902761d8824508ca027218ac321062a000c28a431588ca135412283b1013a0c5226ac321055611944ec88488643002c29d409d898e083c04e83f90a4902764be820f1322027218ac0030f6d0aae221807507cd08a6003880683d30cd419081e880eb110c03a40c982aa0aaa03ac4d50016000c18a82290b56293411484650fba231441780c500ea17fc46d4075819216d42bc807511b916ae3dc87b70a2b14543e3879d019216ec1548911066a28343e4431580160c5423285a90a750c56001800b01061ee428a846513b215dc17083148b530b8c51b82c9085e03a4151453b8882237226ac05707731104478423789ba26c41ad83b9046e2a821dcc4dd1362133429d83b8828f13540a3459d86c2102a1cec39d13e5166e260891e8b070b342c14531821e28b40e644d1855214c42bb41c183821342106c4cf088208322ccc38d13e212622cbc441107d01ce16780728abb110c42741c1898e0702106c44310a5070610681c1031503b60c780ec84c31124130805a892706bc3958357136d12161ff82a9090a041c2bb82b1007615744df8493063a006228cc1a10a3112f62cb884c85670acc25e84548b2f10fc42b451988f61464521457d834e2a0a2a7c43f1001152622188c88a83110c4044531859a0cd415d893f0d35138e0a18582869704c41b2429f958226a20a7c3050af901e621c834b00f2053c14f449183e605f2012c4e3069a053c150401f886a116c00f8071004a1252120c49509220096120802489c70d3429882a686ef0df41bb8a6e87370e6c271433f95a203a40294225867e0892251c461058e0b2418282e489270f54249432d879e0f54196423d8992141a01fc03f0a8208f44ad4271894622bc13888468947152425181f511a5152642481f110a9107e20f823902990b2e21382ca89c32a6c2a742d592b62a1416a44a383e607bc45e434582da2592144c14f0811075e264850703ae07e4100828905190bbe1a284e1068a0bba0f4c1e900d5058e16f85488103058c25180808ae7109422942e5874615ca16dc2e505b603922b3c1f10acd03b6090859701d916561678474891320dc19b883286b70694244423f854a0d6c151414b847e00bc0a586008a1b03d407b811f031e14321b4c59508860da22cac7b3087e1eaa2c9c4410f99164621f87b281db0484076412b8256038a284c1a50a11163e0cf8ad486c706441b144e9884a108c0fb84e889ab095c26a44b383ba12ca2c6c13314f9162e01689fa83af075c0ee847a8b0b016c2c182fd1449160e22b842b138d160621281d903be062214cc0310066047c14c457f95960b2417280e4837703140dd457d860e03921b1c1210a1901d61b181b900e915ee22088c68aeb0b341b6428b85160a140a880aa8ae70e6c072451f82ce05ac05e412383e214a4091422f8502147a02fc22f00bd0dd622b837486cb0d944ad450986ae142223ec20308f9156e1d682f6803f10d400f419d83f206720cbc3cf032d0e1e1be838686cb10f44c6855b077d0c0e1b283028ae310fc448456f888622c22b5c4430ad3110445d4567836e0c8a109c257042515960b580e2899f210c21f88448247048c0be4087869a132404341ed85620aa41ff810700c200620eac46303aa06040f682730239033626781c1019913a61058a2109d2046a058c0b103f6025218ac7a10f8e1edc3e287b504a61e9203bc43505c2286c03b8314884326840fa8420862b0a9c1518315078515762bb82a9056212841ff8107005a155e00c848583be12122a9c11f09411546010800f1545040607182b9020203ca03dc4370f0601ec515417b82f61544412417b8016205425080090fde002c40a85530342206c0d78827034e063c002879b023e04e409788190a1a05ec415881302be18b41ae8389075e20844118555859e02fa2a9c00b07fe20522a8c00500161e6c1e08814848f091c4f6885a8077041c158803a8a9702bc01845398a72269212fc25f01c50d96208841b06c9152616c80e48a8f282c0d0851912e508b625f84590459150e217841c8a2f02bc03243d380660f4c01a44338982145c219453784fe0a140cd82148a6b131420e453387ee12da298c425065d0e4616c83c283770d8c1c881ba8a5f069455843e387260f8a296c0c512c114ae15d85df0399148e3bd80f487730fb41dc452184aa097c04a451f8966098c04a450d83e2071a269c19904250f7e20d895e8453131c2864091846a02441ef412b88ba04aa0cbc3ef0626039202fc4d30452017c0cb451b8706140a28cc25501f203dc0eb82888a2b119435d451385e215da201c43701f2125c0c784028a1b0834283c18b0a0e063217bc34d124a109c21282c905ee0a92285c3f707f62b0a17bc29b06620cb421382f68a1301bc00a80688a0f075401e8a771532084a280ca8509ff09cc54744fd812e12dc04d44fb84ca129a27cc3b1151913d621283ad09ea0cca27bc39f13e502ee05d806689eb109421183ad03060cc2279ca4b0306120a275c18d030e109c073811a89d3062c55f821289cb131c4be81c1018d0996132854e89c70d14153834509c3109419844d5846e038a0a5ca671446052a266c4c1069e0cba24fc177093d0ab6156895c896f096406b438787aa0c6407241e5870e079428144b38462095c0714325920e17bc319817d064a) (ReplayFast.packedGroup 6 0xc1c153893505160fc425784a704e611140d6422b87de08ac1e185d305420abe00a8066854b032415284cb09190a8e21782df05450a9601d80c908d210bc1588577149a0a9416c830700a224d41f884af02b60abc08481c504e607e427542af88a6079400c42ad840a145c03e80e281fb016c1fc84488193110c1dc8443088223a4220839111fd00ee07e803b019109ee22183e081fb03f4064850b06ae0aa207ec0c907b203f40aac00306d103f628483748193032407583ae81930f6406484430882293400187c881db14a423a40c98ad603f41ec8443019223e4472839111d9032606488cb11e60d8c13d40c9856201bc1568577059a03b40aa80c90b4e240c001801d0f950ab646488eb06c6239a0aac7e50fb60d8c3f440fd8a1215ac21780fd056215dc15489bf06a20d54156831b08a227c422640fd87b2110422188f101da23e41c888e481db15dc166812101da1f7c47588e7019214a42af40ed80ea0834076815507221fa2076c1210aee0b34158842f055e12c422880fd01da125a225c06f07ea112c24944b38882230a1c1c1f107260c942d28382875f07b41ec434581f225dc1d783450135129619e8434892f004c28b4479888623ca0dfc441037d03ee07d896a88bb09cc256443584e6118c280811d0867049c1fbc20501c507b62bb84a10b1607b201fc35700de0fd431281af089600fc2774371831e0ffa149c29306e10e7629284b285830b04082c10507390f9e0fa857887b315b41f3404380860bc40578610841f083c4be843313c50e461c984d0846b117411a438382aa0942132c2db04c90dbe0fe858c854f103c18383f6854b0a8c1c882a4846b10d41788783026e0a9c01b849707b208d429f432985fe278216dc307097210ac2308039071a0e0c23c82db06de0ca2132c93504ca0fc425242df85b20b7c156c3c3055a0392036c2a300da0b640b182e508cf0c1c49a401f8972007a103c467040d15ee1a180ba89c3016c224830709c115e6062893c8aeb15b41f3885c8adb110c0e5455d8096152a2a1c3f301ad0dd617883748a17132c11340a18712028423a437586ea2632202c3a7080911be211842708390f5e237862c878f085c1e3861c85df0d5c0378015042d02b616680ac858b11842cd41838982060c1eb429f812e142c27e428985c60eb427a829f05de0a2416245418016000c3dc45398016001c40545338762091404b83fb09f90cfe1cc833e88eb048423a4489891220ba23fc2f10a6505060a0897913410cfe19f847e889f113c2284495886e04ec24a43478992082c20980c7068e0f2c1d28990836b082c0638abf036914d620a840f07650fde5688935074e058a0c1c18306650c0e181836b07ee025a299c35713190b861a6898c80f30b841918078855713241bd8343033601a2095c2730255089611284a280f301e450d4237855608da124c1b70491149600580050f450dc650183708a3f04844d0426580b60994252444f8a36113a28ac25709591376218851889171fcc00488408453122c114886489ab29ac0b289e88967216c00187a88917002c00487f682f705ec40e4409912200143d94249818a07cc1cc824887b710f429a43af81ee122c07c439d834e25d21cdc34f0c390afe294859480ab082c15f8055033a194219fc2fd13990b5621e82d4846f10b411b42a3867e0a8a00fc2e1003d0a1e143851e845f09fc117403f87b600fa194c45b0afd0a7e1d6829e86470b7c1cd432188b214e2181c32906050c5621684dc84eb05a4259402f81d600ba0dac1b5047229f2111c363100506561cf82228217079401c402f888600bc0ca820d02160c5413a8007064202bc22384f90fbe1f643f1835f0fcd0c8622187ce84eb002c13a43158216000c22187968217110c0038003021606541068321062a11042bb82a90f920bac4078839078606dc1d4862106450c560038003032a083422087c9101e111c45d427588861f72086c0af075e282436785330c59042e0868409005e0654106810d04ea001c1ce85410a9213540aa810b0a2615dc15482cd05d60f0c1d4862d03ce246c17f831489f3010c1788610873b001c2a084d5088e0e7226ac00308861eda223c211144618b422383ca821b043400584658882110c46e444787520582219c3cb07522642204c4430fb50e7622188ae862b2334457835f11a10aae4d884cd085a0d6c0d28432832b110c003800b032a131415585430a750aae4fa880a837713141ce41958376065422181bb005e002c3ee80750fbd06ee0dd829188860ee213dc2b100de23ba0ddc44304f606ea103c273040e038a13dc32100eb15dc03a82a884eb002c2bd41bb801600bc46b88e905520cd40dd8830821b10bc4974075866a15d2020c7f9001221a2017c057055600bc221886a805f015c1558195055601d4148855d048a09d413d83b1005e0bf4171800b11c222cc0908155021a16842b68041000e030c223880c85230aac18a83b1048a09d414880030b250c5622182ab00ea015c42742ab88860f9c2218315055609d417183b1013a102400587dd118a20bc0aa81b70c8e001c4ed4409862a0aac017827505c622c4155809d062a1354017c27509f200bc52242ab88120aac2cb4409862a119428a40e981d21022232c4650b51145622182ab0016212a18ac443062a0f9a26ac82d0132)) (q (ReplayFast.packedGroup 6 0x1f40d1845c80a313cc028827105c90426270812b02120992095c15b085604ac09a814714ed09c626481d706ee0dec00c40b3939e0eb44d4830509fa02cc17d425f85520ac424c837f0b3100be00e802e84bb002c2ba424987a2207a11bc571111508960038800840322ac21f889a83ef227c21f88ac833b06740acc00b02b106de05783ad053d02460df80af147200cc02581b680d70d6c0d28315069e26c4048806a83d706941cd8236837f06fc0cd807d0a2d07161718224837f163c057847d01c604942ae41b7829207ac4ac419d88ca05640ccc03b000e0eea0acc01d07b1051e0ac8146831b14a44b8861a80db10c403641698746119a0a7c43d061a17841b781b2829b109c21282f2803b00d400e411b801e00c205ec0e30976125202ac4e900aa0bcc213805880ab126c1058055033a05142138a210236098c2698a8301c502b6097819d017a108c27481f70232057414380ac817b067409782f30bc228c42138059017a05cc0718201093a09740c641458416104c55f825e822f082c04d40fb838a061a060c00106d102e60fa85a30bb618c419f40ad8332038a02cc4e9041606742f08413093a045c12e80e2803b110c220801d11b900e6101818c803b110c220801d0012203a01ac10709420ffc15885770552162c2ab402186460eb41a2841f01820b5404d401d803a137401d84410886237421884430882234402c801d03fa00ec01c80350172041c25083ff0042047c0c780fb0886110441c80ad0fcd03ee22188b5117a22e441688b7036e182c15f40b9854a00ec02c801d006a110c0b4827100c615aa01cc57d007202e425284430882016413d81bf10a620e412488fe8173007419e80fd0afa10d42348a9b04de053a031c4a114220ffa01cc01d020e2a042be81fd00c600740fe803880c71284083814d02e2113a01ac12f020601ec07e833d14620c34179828d001e03ec213861f006a02e403182f5028a0cc20a7c273095e128c183803f029d09be03f84150af507f61a781af07ea004c0344169875a0a9a09dc31b095902b62b388fe803b101c2188443007602b446c80ad003a110c0bf80050f8502b609d84430076231422180590076237c41787dd015a212c0f9839707d1049e2658936815b02b400e4117824e03d40b4811682bb10c4186413b803a10c41768123800a0da2080c12d03fa29f207dc205015e08bc24e40ad867a041421a409984e604742198118803b101c148801d04e9016e21881070a19007600e84010886016402d88af0fb6233c46983ff0942063c08f89d1000a167c3db85fd0aa2090c466405b8886016401d8099105a016c2a88835106e122441d83710245016e2218099000a1e7200ec40108620072014c1a1084a06240c582550b1e145c2c08100803b101c00e8029088623ba014c01d0052110c4654029805209d40ae826f003a016c05680490286016409d40ad888607c41528059015a213c153838911da0b3c29540ad888627e41cc890305760b3c476405b803a110c471401d84de05740148275058203ec00e8443119d00761c981f10886016c42880af158e168c2ed810f015a007202dc05b13f20a5c481801c81f70e4c16b8143088603ec51c82cd017d03ee0a1833701f621242c1824e85af0cdc07d83930aaa110c46642c184ea0574137802905ae01240c782c111aa07c40be85b70b4624743f642c18092063c02c83370a920a940f883110582244a16bc44311ce110c4648275066e05741378029054a01640f88311097a0a9c1c4832512461694294891d0fd509be137805908f109be0ae82750052016416b82d90886234c47e8143150a0084152826f10aa02bc51c854b059a05cc05f80e307120f5a16cc02904ea0b5c02c844311fa0a94221805911f201642aa8389054e110c1de42d780b2110c475415d8716057413a8029061e0b5c0a18049031e110c45c8393066e02fc2b182cd0a4e0efa16bc393088622e42aa88b6858312f41c482a7815e11c431642a5835625ba13ac443088200ec46e420783ea0e644824029880e00a20aec059096500a6221815d005200143db415d8052110c0ae80050f8d0576014844302ba081c3e180050051081e02c8337040e00143e580fb83e20e4c34d83250be616942de80fb04a1081e00287c082bb00143da413b88ae12e453640298076110c46284430076236c2218059007604ec01487bb0f7a1efc1c18794805300ec46c803b02ba07c446b8393064a17742d2801d0052043a0aec03b00b2237a09dc03b11610166218836700b21104221813b11a100e61c6851b007104ee218854681fb0cf424d857d01c501662188059067a041424d820680b3279402c405b85ae28ea02cc4430772110402c803b088614ec04c883880b3110c1dc810502ba016c07e805907be04ea0aec443007614ec2b58441020a10c447488fb11ee09bc2aa8853000a0e241b482a50c5904ee2818107007103f6218813b091e057202dc4b908be112407e805b0a9a0c241898494842704142188257058209d410980f4854b082415c84a0807700ec0f6802f805e0f62151c2f109c50a2e51f843d01f2180448441ad8616189c24840c9864611bc1718025146d00ee01d80a7869a0aa201fc36b065900ee01d80c9054a029c01f40c9819200ec15282a308d201dc3128a9508720d5c48a850900de) (ReplayFast.packedGroup 6 0xe240238029015e0ab403e818f01ce085c19a80cb15a200cc026822b0139032e2c58387003102d61e5820503ce11a412583a70712011c01481130a9628e40b582e30152038c03f82ad0206085c0c78575066a027602c800b0886051c46c40598016013e44689131101011e0db805906860d2401480af021a02d40278033001a013428b80e504720e943168097054e011c08a83fb00c3044c257404f816a013c086805906860d241a6858b01960184022809d026e0bd4189813a813b0434014809d046611ca04ec0af0c5a02541d2827d0502087c0a44061869e0d0c01480af0796025c11983a502ae087c04e8129055a018426d40cb8052032c1e5823304ae044c10a40cb82c2098c2088023026e0bd205ac04f00b20d3c1a18349005202bc2a580f300ee046c008851701ca0e94316830304620ccc0d8842501230784229404f80b20d24057804f147201dc08d8522809f02dc086805906860d2401480af025e032c02783a501ca01340198955063602d41e58161012102d612d8514816304a41fb409d846609dc10a40778a960c7451c4059805201640ae8217099a26c4260837b07da0daa02cc0770c3a02bc097861f0e5606ac0a6807b1472016427b81ce80ef085c0798a150052187411c82a7073e0e9410b80af001a01fc01980e512aa0c6c027822f01220f2c12d84ac809f085404a4029809e049401483ad03d6120a014c0af0052082c08b814507960fcc0b0803c8053013c0928029015e28741748033001e0b6a01cc03b00ee03da014c029016a09f4142819f03f603ea014c04f024a067404e810b005202bc01c83cb0162025c0f38203074e15d4076812b0402063c0cd80e302de0b340b6811f0ab905b60c2800b111e14c444940ed815e069430e818106a602a401940d58c3a2b3c28b4039807204ac057835b0302024c07680308073066c0cf81a501aa085c0b6854b14720b9c1ac840f06fe0df44c8817301c600e4007857282e705b42a580d5042e069451c82e706b20df41bf817282db035410b81a5033e00a40a480ed02de05b40b883a107e606241ac40d58052067c05780f3029203b414080d50129042e1c4862d03f6080c085854b0302066c02580e283130e1c1bf84548217013c0858125833a03da085c389033a03b631681fb005205240b782cd023e02d40f380af012e278c2ba810b024a063c0d28201030a043c2cf86070016223c0768892830b21e443f887b031a21d2092c189080a2642085c4c3030a04aa05ac04f005202bc01d80f705c60992027c029024a0adc0d18145032e02d4027892d047a07ec28b820301c6078c26181e50c3a042c0a48a39053612a2085c04f0a2e0adc0d1892d032e08f40fd81250406038c0f184c3021506fe01889570065065e092804f0a2e02bc2c7847d032e06220d1c125009e145c05784c908f6163c23e819783b2038a092c04f0c3a145c0ce82b7005202bc09284c9068e0d34521824103ce003404b83890532075a092c2b7009e049405a84c30a2e07940b7861d053602bc0c0803102da12a20c0c00d0a2d0496027818b03ce0adc0a2816f059a145c496819d015e0034018811f02ce05c404081250532251c1c482fd0122025a092c87910fe21dc2ce881881230114256404f856e02bc0cd819f0122049423e80e3009e05ba092c4c7030a08f2027c28101220adc057804f081e035c207841512f60caa027c04f00c20adc0928181015e025c31684fd137206fc15e4181802a2572092c04f00c20aa415b809103020fc42088197079e0a040cd82f5024a127c2a54181879e0ecc0c0897c8123013c030819f0336067401480af09920d1c1bd848309ee11f41c483a501c6039406b816f01e60bac1e582cd0aea047c0f389050345013e0cf819b015e085c04884c9068611f4071816f009e087c20c83a5012d013e0cf819b015e0244264847d01c605bc10b8349069a0adc17a804f063209ea048c217033e066c15b8029015e051413a820f047a06141018091037e038c139804b053609ee018816d003109d60a2819f033600a4057835507aa02d451c816f08fa04940a44273834a067c0cd80af016a0d6423e841b01c60bd40b74265806e05bc0a4417382e605dc22a4243882a103c1d984fc8303060431683cb07e626420b7c0af006605bc51c42418312062c01489b9012206fc15e8990816b131c261823d030a080c30e851707020d642068417079a035c05a423d815e18b41e583f3076607e61e683cf03bf085c0068032828b02bc272820b022e0f2c1f983b3079a0f3c10b861d1472077c0cf8129028a038c213822f144107ae1a180af075a0c0c52541d7869a21640d1c00b10e9032e21880ca803f0eac00f418d831a090a079c00d0a9502de05b828504fa0ae40d5811b01e505761e380af0c3a09f41188094819f0ba412080a2815b033c51b82e304560b2203cc0ad0342057200fc079003d061e21f815b82aa217207bc15b112901ae0f5806a805302bc0d0802901ee145c07c81e30572080c290818682b710fc45040958136150c04a41479226231209ac9ef114904ae057861d0a2e0e041ac840d074213f2038c01d010100861d683b50ab601c4144802081970a941534059887a05342f0830d083a01640d9408181961f52028c4f3074608f40fc81d700a2106c18284a302ae0c7418d80190102))) (q (q (ReplayFast.packedGroup 6 0x3e41cb811f0842050404f833509cd016602688990a0a0b3402c8877069601ec110888a80b30b34026889903ea016444582d10f5601240c781a1110605f405c85b680b314141b282e1133e047c44b83350281013602c889b00ee079c0f9804c80ef016444d81fd112e01842d3872b023e06bc2188399021e21dc18687ab05a60c2c1b689e70bba161c0f440619206244413689c9111501661cc8059039a18d4481891105760b34167888b147e272444b405983e6101c441404f8972115c141842b009e033c3d5404f803e0112026c35b1105011e289888b0052003e07b800d10860e54026804706b6003a023c0f7001a210c1ca804d0f0621dc289888b040209342f685f30b4616f4023885d086e01244b481a11105013607b85131116115c027804d040202fc02382cd10ba10dc0a18a85054a02f2027c513001a210c445825b04aa095c4dd82fd01b217742f7824d113614bc007404d801e0e3c023885c801f144c4458883001e012e005885c801f144c445855100f60edc02480f710ee20040c7833901c2210c00783e3113d011e00585131115010e03c885d103e03343ea8047113e1324075804d10860e6410080430095013600681b480971f54066889f108615e40f381d512fd011e10080cd113e13240c580c703ce210c1cc881f0af2010e0058529111608d444c4037806e21744e980a7044900de0a6812f006e010c445843d12b60f942f0841d031e227c0d980230476243a021c12f0012200405b810309fd00de0068801029e00b2018c00b0782072a017c02f006e00c400683c1048d00c6018800f006e00142b840318b22003e021885d008e1eac0078030808f00dc022c0051115010e4e9803793ba097a019c0350ae900c64008035005b0024445402980122002013c54f1009008e44181ad108500560ce8882801b008c018802301e600a40138023001a28e40198077079e039400a83f30796003c29b82310362085c1d3835705ea137c07f400d804e008c51c8047082a103c06e80330a6a0b8c00683cb006e085c1a9802d01ad00de01180f2801b009c01180dd0a96003c00a80290a6e08c40d88353001a085a019c027002a00a43168231054d009e0118077004e0ea4007802900660f0c177815c8067008c51c8047001e009c1d8802f071215d403b83cf0752039406e818f005202bc17a837302ba00b419a800b009e079c04a4027806618b40ff8023004e00dc0078023147200cc0148357053a0a6c0d881dd012100ce011803181e6145a013c023006e18b410481ff015e025c01180771472152c007802907aa009c07181b102ee0d4c19080e505ea0fec1224027804628e41ea804703520d6420780d680470054014802304fa009c3168209054d009e0078015004609f41408149004e0fcc1f783f10796095c0188487095900c6011802707e60f2c0f38389001e005413e8281029202bc13f8047005200cc0188181066a063c4a9847f013a15d2018c0af03bd009e05781f9004e003c00a802304fa0a040a48031041211641e58267008600b425f851c805b09fc13e800f008e00a40d880d4804f003c00a802304fa0a040a4827f005202bc05182e9143a0e841d38033062e003407282170a2e0d4c4a94023802a00a4057809504660854299804d005a0b34023800f005202bc04a8233002a085401781e70046047c07b80450712025c27e83fb009606fc0b88026809702bc0148047002a047c04a81e704660854017804d059a03dc022838909fa103c206809707fa012c17a813d045a0d644c1404d808e003c01480af012a08cc00a8215005e079c2ba803302de0524071800d09f2085c28b83350162063c0d48359081e13f41c480588097011c01480af012a08cc00a8215005e079c08f841109fa0e241d880f7008a0b340268032808b0aec48285db10e62b1c43c4031802a011c01483b3054d009e22f84aa801f00540238029015e07b40078027006200cc0a1813f054e0f3c02282f5074e18ec05480d500fe03bc0658216808b0f3c20882dd076500de0798216804f009c2c584a0804f0054014800f147204fc15381ed008e02bc31d800d042e145c058835901e214d42658027058610a2007c0af006e00cc007804a806f02bc01b840d079e13f201bc0370272050c057863b03da011c06a81a70572057c117862d07960d744aa804502760bd2025c037015e18ec0f68047001a004410b851701620d641bf80f108a500de057854b147201dc0798103001e012c10b80f502be02c41ae877a802b01f405a83cb040a039c03e801506ae00a402380b50796084405780970712079c19a80430076024c2ba80f7040200dc16682bb0bb217742ed85fd0c6601840c88ac709ae228c29488a680c322140e68888806f02bc05a8097012601f400a8355008e0f2c10883b307e20fbc030803681cf10f407e40b58126011c223823d096e0fec0228061002a01f451c829d06ae011c014812680c3011c0498447047a0454030401580fa00a410b801501e60bbc4ce8133078d01f6223807d0a2e085c0498047015e0dbc11e82050162090c1ac81a901c604a42ae40b1881a0f3427e407d8126011c079807d088e0dbc058823c812702bc049862d012e24d412c83fb01ad024e23483a7016a024c0b0811c816b0f2c1028469049602d4240812901c604bc2ba81e7074e) (ReplayFast.packedGroup 6 0x110c0234041888603dc0148041009e10fc217820106ce07dc0f880550b7616dc48185a304a2043c0a9811f0b0a15d41b188a880ab0804485856c809f10fc025c25d1121010621883670081011e0118294804b0924221881f003a205c0ac8007004900e60118046805f10fc4544029805e01ac1da801b005100be01781fd003a0ed401c802f003a012c2f8804180b607da017c02f076a013c12e804110d200342a0404f876a110c02f404b8096013c1da80230451013e2608227005e26c41d284cd069e0654260842d06d60de403c808909d9012e00e8037804611b2017c037005e007402581fd1001012e00e83b5005900de017801d076a008c01b887503fa00243fd4037805e0074025807101ee07f417f801d076a013c0f7817b0a5a00dc0fb404f876a122a025c02f003a07f400d83b50073220400487fc805f0ed41068575007200bc025819d048e002c03588808097110c0f783b5010203dc17f824702f626c406283890ac100be2ba83b5001600ba023c56910ed00e61da825d033a222a01bc42d06cd00be011856f10e900a60ce8246804b1fc401d882e8047004400e8575004a0664232401994d605941994011805200444ee801903ed0046011805f0021008e01a802908760bb4011843f0811006602380188023083400c8023002203dc040808b0491006600c81348053006409a8029005e15b4011402f805e00a4100803508620bb401b8841000a1e7a01bc2ed08c6004407b8395006e0cdc1278005059a00e42018292806f0bb401b805d111d00de00880f70046280c364836102f500be01780290aea10f401b802308c60874096808f087e0414402402f80be00dc0178005012a1ffa01bc001005f008c2c88201005e0cec0148023002203dc2ba812f148a07dc1948080805f00bc02f803700aa041c2188a31012e1e9a017c02f03ee011e0088043872203da017c029004610bc21f886307ca1eca014c023002203dc0758003000e010c02f802901020d8417f840b064e07dc1c4802f148a084404d814b0aed010e00580230022083421f80f700ea224201bc7ff001a1ea2014c7ef001a1e6a011c03700462004014888b0872001c42e82ed00ed00a601480238046222c01b80050f560c040254023806e0044037862506ae0c640218023001a0be41ee82ae8047006444b80370a12220c31282cd002203dc42189dd06da1b2406f81f70bba008c0f98587031e07a2021c019112e00dc008800f0896056a01bc0370f56001402c888a806f080400c8897002200dc445803f10860034014403f81ee09ac0238898806f080401b885d044a006444b801101ee003403a8842806f144c44c8019112e004407b843d025e0c341f2818f03ee074419d8801001a013a00cc01101ee006401f83b500ca1eac021803680cb00fc00c8059800600d442e403f803200fc028c02d100100fe00c888b07d6006400880f7007e00dc028830110b9014600c89d2807f006400880f700d6010a01cc01101ee0b3c01c87a302620a4a01cc12f026e2182015c6070942047c15f4019803210fc4488025800a002c2ba843105da0da200cc43f0032029c4024019802605fc0604013800e15b2008c013002210fc00c8805000201ea00cc011087e2244008843f00260024402401180220064445401180222274526806d030d0066014801388d2004401c802b00b205a4251803f06360c1402b801309f60462009c039002200ac2348059010605a4251803f06320c7402880250c02006400981e50565006600c855900c900fe01f80e4804b0094234807d01650166012840f016609ba015c011058a01fc0088057001a11a402c834300ce01a411d802b0232295c055827105561592015c059002200ac1388559056a006202cc059002101fe008807f00b305a402c408383060344266407d881a10441d38a348023004409a4039802200e409a407989820d042788379065d00f620a833106660d0c0ed403980ae0242008c0790aea002c03e823700f20c7c00880830072082c2674039856e00e40e084690a0e29dc01e842502ce02640a8800d0119026613e8285047203ea041c31f038211a4041842f011a01e4029c1550ae9004600880530f5601e4001857480a701e42ba8011087e000c3d9401183820c7c2348a3705c6014c074843909d20f4c0528011054101e601a823700fa01e4091407d88ee01f404c8035046d026603e8469079201f404bc0050f360214004879f0f3202560808105011d01f62ba8093000601f2049c00b046d01f603e822508d2000c05687aa804b0c8c17b846f069a156c1d180bb070a058c01282c681231184084402189ea0082047c4630131010629c8040811b245417180db03a501f621f807b949a1eca03bc0010f55017e1ce800d048d016605484a2809f210c0248899009a225453b82130901012602e84371086141443b81f500ee220c10d89f9142616244818049031e06bc2ac84910b6e168c318811102a6013c04785110186151402c805f1129016602c830a80bf06bc0d581a7086e116c536817501c60984134404f87320e5c44a88970aa2007c02287aa8093210c0248399072e225444b81fd009d012643b884303ea10dc07c811f021e169431980771106071c4a581c900921eac4fc858908d603ac046850f00be0c4444b828b008901de28c81a1112e)) (q (ReplayFast.packedGroup 5 0x4421f8019110e00dc00a836900c600340f784ce802b004421f800b0095004600080190016222c44b8015002e1eac0068843010a207a007c001001a210c0088877112e03dc010800f0402226421d806113f10086000888b112e00143d5800d007e210a00dc1a10862006c2a380f9040207dc08f8005066e0504010402588ca08da00cc019003f0074005825d08c900660058407012615d200bc045001700d42ba815500760034526820d01ee01d4001c1350003067400b80190002000c21f800a803300dc0008121003203ac00f820d01ee000c445889d059e0d7c10381f6803f000c00080eb00bd006600b801f0006006200fc03700020484230859b0402015c0fb8529003e009c00684cf0a3e07d42cf85310c0e028200fc0070001000e01b842f06ce07dc1da82010002007c012843f0052000c454402986c6221a012c42f06ce07dc1da82010002000c44c83631105007e0008007085e021c01340018aea007400084c9005a15d400e8025006610fc4488575003a000400184b503ee0adc0148201004a007c0408009100601cc01585d8805b0f1407b4025803e15d400e8801006600b2000c0010ae9007e00f85748043210c00687aa80030074000401f803a1374000c00108ed00660918236802f000c0178898800706f40018019002e15d400e801f087e00c4204401f803a15c200cc443087e005c005c00b1121005e1da825e80070054000c19d0002005c02940018072015c0fb80010032007c0018574803f002c0648570803300e402b81f7002e15d412e8019000e091c1da801f0446080200cc023038a21d200bc03900ae07dc000800380b6011a000c0390002000c42e8007100203244e940038072000400180390002015c01181790436210c2a8889910ee07dc0f88025002e20040fe82010a5202dc040853d018a0f9c37883890032034c1fd82ca802f002410c888a8007008c0bc8021001a0142000c023007205e43d5800310ba0004010804480031eac020800310ba008c43b80050002222c4008323087a0d3405d850d002e2672020c057113d00e6020819d009e217401c803d8f56001401a888a807301040ce804f10ba00f401c82a3111600244008049051e227a01ec041033a013c42e800d10020024242888a807301040ce804f10ba00e442181ef007a2004004888b076a08040c98553038d00f601c8041033a210c0f78899009e217407b802502f2013444f84c503760f6c44582cf01021354062827900520e244f4803d113a070c1b581b908220bd436e404f833a00e402080eb04ba001c001888b10021eac1da8513001a080444c8253108500e601c80418082) (q (ReplayFast.packedGroup 2 0x34005801d006a225c44580091002006c0078882801b008c00e887680170adc0054005800a2002005c19d001604940ce8035149a056a005c00500a1000e21f8005088620140018009004a0ac400584a9020e004a005c00105520ac4217837f047e277426c81f7091a010a002c01f001a002c0028024801b) (ReplayFast.packedGroup 0 0xc000819d10ba001c00240018002007401e40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18410 : (runProg 6 (evenMask 217) (s18410,get4 s18410 0) p18410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h68 h116 h119 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s18410 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z7218 u83 83) u99 99),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,Z1503,(R u48 Z2458 48),Z3762⟩,⟨⟨(R Z614 u75 75),(R Z7578 u83 83),(R Z614 u75 75),(R Z614 u75 75)⟩,(R u96 Z1645 96),Z2773,Z5064⟩,⟨(R u68 Z1027 68),Z1992,(R Z3078 u52 52),Z5305⟩,⟨Z1281,(R u112 Z2281 112),Z3436,(R (R Z6442 u83 83) u123 123)⟩⟩,⟨⟨⟨Z261,(R (R Z7324 u75 75) u83 83),Z261,Z261⟩,(R u32 Z1521 32),(R u112 Z2487 112),Z3854⟩,⟨⟨Z676,(R (R Z7610 u83 83) u123 123),Z676,Z676⟩,(R (R Z1760 u66 66) u97 97),(R u119 Z2823 119),Z5116⟩,⟨Z1102,Z2084,Z3155,Z5727⟩,⟨Z1341,Z2330,Z3519,(R Z6937 u99 99)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7413 u83 83),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1560 96),(R u51 (R u49 Z2590 49) 51),Z3878⟩,⟨⟨Z723,(R Z7671 u123 123),Z723,Z723⟩,Z1905,(R u113 Z2927 113),Z5173⟩,⟨Z1139,Z2165,Z3208,Z6070⟩,⟨(R (R Z1409 u75 75) u123 123),(R u48 Z2352 48),Z3566,(R Z7001 u99 99)⟩⟩,⟨⟨⟨Z501,(R Z7496 u83 83),Z501,Z501⟩,(R u96 Z1605 96),(R u119 (R u113 Z2719 113) 119),Z4840⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7749,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1956,Z2984,Z5258⟩,⟨(R u32 Z1215 32),Z2204,Z3324,Z6230⟩,⟨(R u96 Z1452 96),(R u48 Z2403 48),Z3670,(R (R Z7138 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z7239 u99 99),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,Z1508,(R u48 Z2468 48),Z3813⟩,⟨⟨Z628,(R Z7587 u83 83),Z628,Z628⟩,(R u96 Z1650 96),Z2777,Z5068⟩,⟨(R u116 (R u68 Z1035 68) 116),(R (R Z2025 u71 71) u99 99),Z3109,Z5537⟩,⟨(R (R Z1304 u73 73) u81 81),Z2295,Z3447,Z6494⟩⟩,⟨⟨⟨(R u2 Z266 2),(R (R (R Z7330 u75 75) u83 83) u123 123),(R u2 Z266 2),(R u2 Z266 2)⟩,(R u32 Z1532 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3863⟩,⟨⟨Z680,(R (R Z7625 u83 83) u123 123),Z680,Z680⟩,Z1818,(R u119 (R Z2835 u115 115) 119),Z5132⟩,⟨Z1124,Z2110,Z3163,Z5745⟩,⟨Z1349,Z2337,Z3528,(R Z6961 u83 83)⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z7435 u99 99),(R Z379 u4 4),(R Z379 u4 4)⟩,(R u32 Z1576 32),(R u116 Z2673 116),Z3883⟩,⟨⟨Z737,(R Z7697 u99 99),Z737,Z737⟩,(R (R Z1922 u69 69) u97 97),(R u113 Z2939 113),Z5186⟩,⟨Z1143,Z2169,(R Z3235 u55 55),(R Z6114 u71 71)⟩,⟨(R u32 Z1414 32),(R u48 Z2363 48),Z3615,(R (R Z7007 u99 99) u123 123)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R Z7522 u99 99),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1624,(R u113 Z2726 113),Z4910⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7774 u99 99) u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1960,Z2990,Z5262⟩,⟨(R u96 Z1232 96),(R (R (R Z2239 u75 75) u99 99) u123 123),Z3337,Z6294⟩,⟨Z1476,(R u48 Z2410 48),Z3688,(R (R Z7144 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),(R Z7264 u99 99),(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,Z1512,(R u112 Z2474 112),Z3829⟩,⟨⟨Z654,(R (R Z7595 u83 83) u123 123),Z654,Z654⟩,(R u96 Z1658 96),Z2781,Z5072⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u48 Z2050 48),(R (R Z3131 u53 53) u57 57),Z5603⟩,⟨Z1316,Z2311,Z3455,Z6650⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z7362 u75 75) u99 99),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1546 96),(R u116 (R u113 Z2552 113) 116),Z3869⟩,⟨⟨Z703,(R Z7643 u99 99),Z703,Z703⟩,(R u116 (R u68 Z1860 68) 116),Z2840,Z5141⟩,⟨Z1128,(R (R Z2134 u73 73) u97 97),Z3180,Z5943⟩,⟨Z1355,Z2341,Z3536,(R Z6968 u83 83)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z7458 u99 99),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u32 Z1581 32),(R u116 (R Z2677 u115 115) 116),Z4745⟩,⟨⟨Z749,(R (R Z7703 u99 99) u123 123),Z749,Z749⟩,Z1931,Z2959,Z5217⟩,⟨Z1147,Z2177,(R u48 (R u32 Z3274 32) 48),(R Z6166 u71 71)⟩,⟨(R u32 Z1431 32),(R u112 Z2377 112),Z3619,(R (R Z7082 u71 71) u83 83)⟩⟩,⟨⟨⟨Z522,(R Z7538 u99 99),Z522,Z522⟩,(R u32 Z1632 32),Z2754,Z4932⟩,⟨⟨Z927,(R (R Z7780 u99 99) u123 123),Z927,Z927⟩,Z1969,Z2996,Z5266⟩,⟨(R u96 Z1242 96),(R u48 Z2260 48),Z3394,Z6362⟩,⟨Z1484,(R u112 Z2430 112),Z3704,(R (R Z7179 u75 75) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R (R Z7320 u75 75) u83 83),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,Z1516,(R u112 Z2480 112),Z3842⟩,⟨⟨(R Z668 u69 69),(R (R Z7600 u83 83) u99 99),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1733 u33 33) u50 50),(R u119 Z2815 119),Z5097⟩,⟨(R (R Z1091 u69 69) u81 81),(R u112 Z2067 112),Z3150,Z5687⟩,⟨Z1335,Z2315,Z3510,(R Z6904 u83 83)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R (R Z7368 u75 75) u99 99) u123 123),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1556 96),(R u113 Z2556 113),Z3874⟩,⟨⟨Z715,(R Z7657 u99 99),Z715,Z715⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u119 (R u116 Z2867 116) 119),Z5146⟩,⟨Z1133,Z2145,Z3189,(R Z6050 u83 83)⟩,⟨Z1376,Z2345,Z3559,(R Z6992 u99 99)⟩⟩,⟨⟨⟨Z472,(R Z7489 u83 83),Z472,Z472⟩,(R u96 Z1601 96),(R u113 Z2712 113),Z4763⟩,⟨⟨Z777,(R Z7734 u99 99),Z777,Z777⟩,Z1951,Z2975,Z5242⟩,⟨(R u119 Z1178 119),Z2183,(R u112 (R u96 Z3300 96) 112),(R Z6182 u83 83)⟩,⟨(R u96 Z1445 96),(R u112 Z2387 112),Z3661,(R (R Z7109 u71 71) u99 99)⟩⟩,⟨⟨⟨(R Z590 u4 4),(R Z7571 u83 83),(R Z590 u4 4),(R Z590 u4 4)⟩,(R u32 Z1640 32),Z2764,Z5059⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7790 u99 99),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z1974,Z3052,Z5287⟩,⟨Z1254,(R u112 Z2274 112),Z3424,(R Z6402 u83 83)⟩,⟨Z1497,(R u112 Z2435 112),Z3758,(R Z7206 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z7222 u83 83),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,Z1504,(R u48 Z2461 48),Z3763⟩,⟨⟨Z618,(R (R Z7579 u83 83) u99 99),Z618,Z618⟩,(R u96 Z1646 96),Z2774,Z5065⟩,⟨(R u68 Z1029 68),(R Z2002 u55 55),(R Z3101 u123 123),Z5306⟩,⟨Z1284,(R u112 Z2285 112),Z3437,(R (R Z6444 u83 83) u123 123)⟩⟩,⟨⟨⟨Z262,(R (R Z7325 u75 75) u83 83),Z262,Z262⟩,(R u32 Z1522 32),(R u113 Z2507 113),Z3859⟩,⟨⟨Z677,(R Z7613 u83 83),Z677,Z677⟩,(R (R Z1761 u66 66) u97 97),(R u119 Z2828 119),Z5122⟩,⟨Z1119,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3156,Z5733⟩,⟨Z1342,Z2332,Z3521,(R Z6946 u83 83)⟩⟩,⟨⟨⟨(R Z375 u4 4),(R (R Z7414 u83 83) u99 99),(R Z375 u4 4),(R Z375 u4 4)⟩,(R u32 Z1573 32),(R u51 (R u49 Z2591 49) 51),Z3879⟩,⟨⟨Z724,(R Z7687 u123 123),Z724,Z724⟩,Z1911,(R u113 Z2928 113),Z5183⟩,⟨Z1140,Z2166,Z3210,Z6090⟩,⟨(R (R (R Z1410 u75 75) u83 83) u123 123),(R u48 Z2360 48),Z3589,(R Z7002 u99 99)⟩⟩,⟨⟨⟨Z504,(R (R Z7499 u83 83) u123 123),Z504,Z504⟩,(R u96 Z1606 96),(R u119 (R u113 Z2720 113) 119),Z4843⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7769 u99 99),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1957,Z2985,Z5259⟩,⟨(R u32 Z1218 32),Z2205,Z3326,(R (R Z6242 u75 75) u83 83)⟩,⟨(R u96 Z1456 96),(R u48 Z2404 48),Z3675,(R (R Z7140 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z7248 u99 99),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,Z1509,(R u48 Z2471 48),Z3817⟩,⟨⟨Z634,(R (R Z7588 u83 83) u99 99),Z634,Z634⟩,(R u96 Z1652 96),Z2778,Z5069⟩,⟨Z1042,(R u48 Z2039 48),Z3115,Z5540⟩,⟨(R (R Z1305 u73 73) u81 81),Z2302,Z3449,Z6530⟩⟩,⟨⟨⟨Z287,(R (R Z7331 u75 75) u83 83),Z287,Z287⟩,(R u32 Z1533 32),(R u116 (R u113 Z2549 113) 116),Z3864⟩,⟨⟨Z695,(R (R Z7630 u83 83) u123 123),Z695,Z695⟩,(R (R Z1844 u4 4) u52 52),(R u119 (R Z2836 u115 115) 119),Z5133⟩,⟨Z1125,Z2115,Z3175,Z5746⟩,⟨Z1350,Z2338,Z3531,(R (R Z6962 u83 83) u99 99)⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z7444 u99 99),(R u68 Z391 68),(R u68 Z391 68)⟩,(R u32 Z1578 32),(R u116 Z2674 116),Z3884⟩,⟨⟨Z738,(R Z7698 u99 99),Z738,Z738⟩,(R (R Z1923 u69 69) u97 97),(R Z2942 u123 123),Z5197⟩,⟨Z1144,Z2170,(R Z3236 u55 55),(R Z6150 u71 71)⟩,⟨(R u32 Z1419 32),(R u48 Z2364 48),Z3616,(R Z7008 u99 99)⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R Z7532 u99 99),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u32 Z1627 32),Z2734,Z4915⟩,⟨⟨Z883,(R Z7775 u99 99),Z883,Z883⟩,Z1963,Z2991,Z5263⟩,⟨(R u96 Z1235 96),(R (R (R Z2240 u75 75) u99 99) u123 123),Z3339,(R Z6298 u83 83)⟩,⟨Z1480,(R u48 Z2411 48),Z3699,(R Z7147 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),(R (R Z7294 u75 75) u83 83),(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,Z1513,(R u112 Z2476 112),Z3830⟩,⟨⟨Z660,(R Z7596 u83 83),Z660,Z660⟩,Z1712,Z2782,Z5077⟩,⟨Z1070,(R u112 Z2058 112),Z3132,Z5658⟩,⟨Z1317,Z2312,Z3456,Z6686⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7363 u75 75) u99 99),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1547 96),(R u113 Z2553 113),Z3870⟩,⟨⟨Z704,Z7645,Z704,Z704⟩,(R u116 (R u68 Z1863 68) 116),(R Z2864 u55 55),Z5143⟩,⟨Z1129,(R (R Z2135 u73 73) u97 97),Z3181,Z5951⟩,⟨Z1356,Z2342,Z3553,(R (R Z6969 u83 83) u123 123)⟩⟩,⟨⟨⟨Z459,(R (R Z7459 u99 99) u123 123),Z459,Z459⟩,(R u32 Z1582 32),(R u116 (R Z2678 u115 115) 116),Z4751⟩,⟨⟨(R (R Z772 u71 71) u75 75),(R Z7704 u99 99),(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,Z1934,Z2965,Z5224⟩,⟨Z1148,Z2178,(R u48 (R u32 Z3280 32) 48),(R Z6170 u75 75)⟩,⟨(R u32 Z1432 32),(R u112 Z2378 112),Z3620,(R (R Z7086 u71 71) u99 99)⟩⟩,⟨⟨⟨Z531,(R Z7567 u83 83),Z531,Z531⟩,(R u32 Z1633 32),(R (R Z2757 u50 50) u53 53),Z5007⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z7781 u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1970,Z2997,Z5267⟩,⟨(R u96 Z1244 96),(R u48 Z2261 48),Z3395,(R Z6366 u99 99)⟩,⟨Z1485,(R u112 Z2431 112),Z3706,(R Z7189 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z247,(R (R Z7321 u75 75) u83 83),Z247,Z247⟩,Z1517,(R u112 Z2481 112),Z3845⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7602 u83 83) u99 99),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1749,(R u119 Z2817 119),Z5100⟩,⟨(R (R Z1093 u69 69) u81 81),(R u112 Z2070 112),Z3152,Z5693⟩,⟨Z1336,Z2326,Z3512,(R (R Z6919 u75 75) u83 83)⟩⟩,⟨⟨⟨Z308,(R (R Z7369 u75 75) u99 99),Z308,Z308⟩,(R u96 Z1557 96),(R u113 Z2557 113),Z3875⟩,⟨⟨Z719,(R (R Z7658 u99 99) u123 123),Z719,Z719⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u119 Z2870 119),Z5147⟩,⟨Z1134,Z2146,Z3201,Z6054⟩,⟨Z1380,(R u48 Z2349 48),Z3560,Z6993⟩⟩,⟨⟨⟨(R u2 Z473 2),(R Z7491 u83 83),(R u2 Z473 2),(R u2 Z473 2)⟩,(R u96 Z1602 96),(R u113 Z2713 113),Z4773⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7738 u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1953,Z2978,Z5247⟩,⟨(R u119 Z1189 119),Z2185,(R u112 (R u96 Z3306 96) 112),(R Z6184 u83 83)⟩,⟨(R u96 Z1446 96),(R u112 Z2388 112),Z3665,(R (R Z7119 u71 71) u99 99)⟩⟩,⟨⟨⟨(R Z591 u4 4),(R Z7573 u83 83),(R Z591 u4 4),(R Z591 u4 4)⟩,(R u32 Z1642 32),Z2768,Z5060⟩,⟨⟨(R u51 Z954 51),(R (R Z7794 u99 99) u123 123),(R u51 Z954 51),(R u51 Z954 51)⟩,Z1976,Z3055,Z5293⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2275 112),Z3432,(R Z6404 u83 83)⟩,⟨Z1498,(R u112 Z2436 112),Z3759,(R Z7215 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R Z7225 u83 83) u123 123),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,Z1506,(R u48 Z2462 48),Z3764⟩,⟨⟨Z621,(R Z7583 u83 83),Z621,Z621⟩,(R u96 Z1648 96),Z2775,Z5066⟩,⟨(R u116 Z1030 116),(R u119 Z2006 119),Z3105,Z5368⟩,⟨Z1287,(R u112 Z2286 112),Z3439,(R Z6458 u99 99)⟩⟩,⟨⟨⟨Z263,(R (R Z7327 u75 75) u83 83),Z263,Z263⟩,(R u32 Z1523 32),(R u113 Z2508 113),Z3860⟩,⟨⟨Z678,(R (R Z7616 u83 83) u123 123),Z678,Z678⟩,(R (R Z1762 u66 66) u97 97),(R u119 Z2833 119),Z5127⟩,⟨Z1121,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3157,Z5743⟩,⟨Z1343,Z2334,Z3522,(R Z6950 u99 99)⟩⟩,⟨⟨⟨Z377,(R (R Z7421 u83 83) u123 123),Z377,Z377⟩,(R u32 Z1574 32),(R u116 Z2671 116),Z3880⟩,⟨⟨Z735,(R Z7688 u99 99),Z735,Z735⟩,(R (R Z1919 u69 69) u97 97),(R u113 Z2936 113),Z5184⟩,⟨Z1141,Z2167,Z3211,Z6098⟩,⟨(R (R (R Z1411 u75 75) u83 83) u123 123),(R u48 Z2361 48),Z3613,(R Z7004 u99 99)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z7502,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u96 Z1607 96),(R u113 Z2724 113),Z4854⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7771 u99 99),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1958,Z2988,Z5260⟩,⟨(R u32 Z1221 32),(R (R Z2237 u75 75) u99 99),Z3333,(R (R Z6258 u75 75) u99 99)⟩,⟨(R u96 Z1458 96),(R u48 Z2405 48),Z3677,(R (R Z7142 u71 71) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z7250,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,Z1510,(R u112 Z2472 112),Z3823⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7590 u83 83),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u96 Z1653 96),Z2779,Z5070⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u48 Z2045 48),Z3121,Z5541⟩,⟨(R (R Z1306 u73 73) u81 81),Z2305,Z3452,(R Z6534 u99 99)⟩⟩,⟨⟨⟨Z289,(R (R Z7334 u75 75) u99 99),Z289,Z289⟩,(R u32 Z1534 32),(R u116 (R u113 Z2550 113) 116),Z3866⟩,⟨⟨Z697,(R (R Z7632 u83 83) u123 123),Z697,Z697⟩,(R u116 Z1858 116),(R u119 (R Z2838 u115 115) 119),Z5139⟩,⟨Z1126,(R (R Z2131 u73 73) u97 97),Z3176,Z5879⟩,⟨Z1352,Z2339,Z3533,(R Z6963 u83 83)⟩⟩,⟨⟨⟨(R u68 Z392 68),(R Z7453 u99 99),(R u68 Z392 68),(R u68 Z392 68)⟩,(R u32 Z1579 32),(R u116 (R Z2675 u115 115) 116),Z3885⟩,⟨⟨Z739,(R Z7700 u99 99),Z739,Z739⟩,Z1924,Z2946,Z5203⟩,⟨Z1145,Z2171,(R u119 Z3252 119),(R Z6158 u71 71)⟩,⟨(R u32 Z1425 32),(R u112 Z2375 112),Z3617,(R Z7020 u123 123)⟩⟩,⟨⟨⟨(R Z511 u66 66),(R Z7536 u99 99),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u32 Z1628 32),Z2748,Z4916⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7777 u99 99),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1966,Z2993,Z5264⟩,⟨(R u96 Z1238 96),(R (R (R Z2241 u75 75) u99 99) u123 123),Z3384,(R Z6314 u99 99)⟩,⟨Z1482,(R u112 Z2428 112),Z3701,(R Z7149 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),(R (R Z7307 u75 75) u83 83),(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,Z1514,(R u112 Z2477 112),Z3831⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7597 u83 83) u99 99),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u2 Z1725 2),Z2783,Z5083⟩,⟨Z1077,(R u112 Z2061 112),Z3133,Z5666⟩,⟨Z1330,Z2313,Z3465,(R Z6891 u71 71)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z7365 u75 75) u99 99),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1548 96),(R u113 Z2554 113),Z3871⟩,⟨⟨Z706,(R Z7652 u99 99),Z706,Z706⟩,(R u116 (R u68 Z1864 68) 116),(R (R Z2865 u52 52) u55 55),Z5144⟩,⟨Z1130,Z2136,Z3182,Z6034⟩,⟨Z1359,Z2343,Z3555,(R Z6973 u99 99)⟩⟩,⟨⟨⟨(R u2 Z470 2),(R Z7460 u99 99),(R u2 Z470 2),(R u2 Z470 2)⟩,(R u96 Z1599 96),(R u116 (R Z2679 u115 115) 116),Z4756⟩,⟨⟨(R Z774 u71 71),Z7709,(R Z774 u71 71),(R Z774 u71 71)⟩,Z1948,(R (R Z2970 u50 50) u57 57),Z5230⟩,⟨Z1160,Z2180,(R u48 (R u32 Z3283 32) 48),Z6174⟩,⟨(R u96 Z1440 96),(R u112 Z2385 112),Z3637,(R (R (R Z7098 u71 71) u83 83) u99 99)⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R Z7568 u83 83),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u32 Z1636 32),(R (R Z2759 u50 50) u53 53),Z5057⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7788 u99 99),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z1971,Z2998,Z5272⟩,⟨(R u96 Z1245 96),(R u112 Z2269 112),Z3397,Z6370⟩,⟨Z1486,(R u112 Z2432 112),Z3715,(R Z7202 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u2 Z258 2),(R (R Z7322 u75 75) u83 83),(R u2 Z258 2),(R u2 Z258 2)⟩,Z1518,(R u112 Z2483 112),Z3847⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z7603 u83 83) u99 99) u123 123),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1755,(R u119 Z2821 119),Z5104⟩,⟨(R (R Z1094 u69 69) u81 81),(R u112 Z2071 112),Z3153,Z5712⟩,⟨Z1338,Z2327,Z3514,(R (R Z6923 u75 75) u99 99)⟩⟩,⟨⟨⟨Z309,(R Z7402 u99 99),Z309,Z309⟩,(R u96 Z1558 96),(R u113 Z2558 113),Z3876⟩,⟨⟨Z720,(R Z7659 u99 99),Z720,Z720⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u119 (R u116 Z2872 116) 119),Z5160⟩,⟨Z1137,Z2159,Z3206,Z6062⟩,⟨(R (R Z1407 u75 75) u83 83),(R u48 Z2350 48),Z3561,Z6994⟩⟩,⟨⟨⟨Z475,(R (R Z7492 u83 83) u99 99),Z475,Z475⟩,(R u96 Z1603 96),(R u113 Z2714 113),Z4778⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7739 u99 99) u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1954,Z2979,Z5249⟩,⟨(R (R Z1195 u71 71) u83 83),Z2188,(R u112 (R u96 Z3309 96) 112),Z6194⟩,⟨(R u96 Z1450 96),(R u112 Z2389 112),Z3666,(R (R Z7128 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u68 Z605 68),(R (R Z7576 u83 83) u123 123),(R u68 Z605 68),(R u68 Z605 68)⟩,(R u96 Z1643 96),Z2769,Z5062⟩,⟨⟨Z989,(R Z7795 u99 99),Z989,Z989⟩,Z1977,Z3056,Z5303⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2279 112),Z3433,(R Z6410 u83 83)⟩,⟨Z1500,(R u112 Z2437 112),Z3760,(R Z7216 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z7228,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,Z1507,(R u48 Z2466 48),Z3810⟩,⟨⟨Z622,(R (R Z7586 u83 83) u123 123),Z622,Z622⟩,(R u96 Z1649 96),Z2776,Z5067⟩,⟨(R u116 (R u68 Z1031 68) 116),(R u119 Z2017 119),Z3108,Z5459⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2287 112),Z3446,Z6490⟩⟩,⟨⟨⟨(R u2 Z265 2),(R (R Z7329 u75 75) u83 83),(R u2 Z265 2),(R u2 Z265 2)⟩,(R u32 Z1531 32),(R u113 Z2515 113),Z3861⟩,⟨⟨Z679,(R Z7617 u83 83),Z679,Z679⟩,(R (R Z1763 u66 66) u97 97),(R u119 (R Z2834 u115 115) 119),Z5129⟩,⟨Z1122,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3158,Z5744⟩,⟨Z1347,Z2336,Z3524,(R Z6960 u83 83)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z7425 u99 99),(R Z378 u4 4),(R Z378 u4 4)⟩,(R u32 Z1575 32),(R u116 Z2672 116),Z3881⟩,⟨⟨Z736,(R Z7695 u123 123),Z736,Z736⟩,(R (R Z1920 u69 69) u97 97),(R u113 Z2937 113),Z5185⟩,⟨Z1142,Z2168,Z3234,(R Z6102 u71 71)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u123 123),(R u48 Z2362 48),Z3614,(R Z7006 u99 99)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R Z7503 u99 99),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u96 Z1608 96),(R u113 Z2725 113),Z4904⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7773 u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1959,Z2989,Z5261⟩,⟨(R u96 Z1229 96),(R (R Z2238 u75 75) u123 123),Z3335,(R Z6290 u75 75)⟩,⟨Z1466,(R u48 Z2409 48),Z3679,(R (R (R Z7143 u71 71) u99 99) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),(R (R Z7263 u99 99) u123 123),(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,Z1511,(R u112 Z2473 112),Z3827⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7592 u83 83),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u96 Z1655 96),Z2780,Z5071⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u48 Z2048 48),(R (R Z3130 u53 53) u57 57),Z5601⟩,⟨Z1307,Z2310,Z3454,(R (R Z6596 u99 99) u123 123)⟩⟩,⟨⟨⟨Z293,(R (R Z7353 u75 75) u99 99),Z293,Z293⟩,(R u32 Z1535 32),(R u116 (R u113 Z2551 113) 116),Z3868⟩,⟨⟨Z702,(R Z7634 u99 99),Z702,Z702⟩,(R u68 Z1859 68),(R u119 (R Z2839 u115 115) 119),Z5140⟩,⟨Z1127,(R (R Z2133 u73 73) u97 97),Z3179,(R Z5883 u71 71)⟩,⟨Z1353,Z2340,Z3534,(R Z6966 u83 83)⟩⟩,⟨⟨⟨Z395,(R Z7454 u99 99),Z395,Z395⟩,(R u32 Z1580 32),(R u116 (R Z2676 u115 115) 116),Z3886⟩,⟨⟨Z740,(R Z7702 u99 99),Z740,Z740⟩,Z1930,Z2958,Z5211⟩,⟨Z1146,Z2172,(R Z3260 u123 123),(R (R Z6162 u71 71) u123 123)⟩,⟨(R u32 Z1430 32),(R u112 Z2376 112),Z3618,(R (R Z7044 u71 71) u99 99)⟩⟩,⟨⟨⟨Z518,(R (R Z7537 u99 99) u123 123),Z518,Z518⟩,(R u32 Z1629 32),Z2749,Z4926⟩,⟨⟨Z920,(R Z7779 u99 99),Z920,Z920⟩,Z1968,Z2995,Z5265⟩,⟨(R u96 Z1241 96),(R u48 Z2255 48),Z3393,(R Z6350 u83 83)⟩,⟨Z1483,(R u112 Z2429 112),Z3703,(R (R Z7175 u75 75) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R Z7311 u75 75) u99 99),(R u68 Z187 68),(R u68 Z187 68)⟩,Z1515,(R u112 Z2478 112),Z3832⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7598 u83 83) u99 99),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u2 Z1730 2),Z2785,Z5091⟩,⟨(R (R Z1089 u69 69) u81 81),(R u112 Z2065 112),Z3141,Z5674⟩,⟨Z1333,Z2314,Z3488,(R (R Z6892 u71 71) u99 99)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z7367 u75 75) u99 99),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1549 96),(R u113 Z2555 113),Z3873⟩,⟨⟨Z714,(R Z7655 u99 99),Z714,Z714⟩,Z1871,(R Z2866 u52 52),Z5145⟩,⟨Z1131,Z2144,Z3184,Z6046⟩,⟨Z1374,Z2344,Z3557,(R Z6983 u99 99)⟩⟩,⟨⟨⟨Z471,(R Z7466 u123 123),Z471,Z471⟩,(R u96 Z1600 96),(R u119 (R u113 Z2708 113) 119),Z4757⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R Z7733 u99 99),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,Z1950,(R (R Z2971 u50 50) u57 57),Z5236⟩,⟨(R Z1173 u55 55),Z2182,(R u48 (R u32 Z3284 32) 48),Z6178⟩,⟨(R u96 Z1444 96),(R u112 Z2386 112),Z3654,(R (R (R Z7105 u71 71) u83 83) u123 123)⟩⟩,⟨⟨⟨Z588,(R (R Z7569 u83 83) u99 99),Z588,Z588⟩,(R u32 Z1638 32),Z2763,Z5058⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z7789 u99 99) u123 123),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z1972,(R u51 Z3004 51),Z5280⟩,⟨(R u96 Z1247 96),(R u112 Z2273 112),Z3399,Z6374⟩,⟨Z1488,(R u112 Z2434 112),Z3756,Z7203⟩⟩⟩,⟨⟨⟨⟨(R u2 Z260 2),(R (R (R Z7323 u75 75) u83 83) u99 99),(R u2 Z260 2),(R u2 Z260 2)⟩,(R u32 Z1520 32),(R u112 Z2485 112),Z3848⟩,⟨⟨Z671,(R (R Z7604 u83 83) u99 99),Z671,Z671⟩,(R Z1759 u97 97),(R u119 Z2822 119),Z5110⟩,⟨Z1095,Z2083,Z3154,Z5720⟩,⟨Z1339,Z2328,Z3517,(R Z6933 u83 83)⟩⟩,⟨⟨⟨Z310,(R Z7409 u123 123),Z310,Z310⟩,(R u96 Z1559 96),(R u51 (R u49 Z2589 49) 51),Z3877⟩,⟨⟨Z721,(R Z7665 u123 123),Z721,Z721⟩,Z1899,(R u113 Z2924 113),Z5167⟩,⟨Z1138,Z2164,Z3207,(R Z6066 u99 99)⟩,⟨(R (R Z1408 u83 83) u123 123),(R u48 Z2351 48),Z3564,Z7000⟩⟩,⟨⟨⟨Z478,(R Z7493 u83 83),Z478,Z478⟩,(R u96 Z1604 96),(R u119 (R u113 Z2718 113) 119),Z4779⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7740 u99 99),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1955,Z2982,Z5253⟩,⟨(R u32 Z1209 32),Z2203,Z3318,(R Z6198 u99 99)⟩,⟨(R u96 Z1451 96),(R u112 Z2390 112),Z3668,(R (R Z7137 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u68 Z606 68),(R Z7577 u83 83),(R u68 Z606 68),(R u68 Z606 68)⟩,(R u96 Z1644 96),Z2770,Z5063⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R (R Z7796 u99 99) u123 123),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,Z1990,Z3075,Z5304⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2280 112),Z3434,(R (R Z6416 u83 83) u99 99)⟩,⟨Z1502,(R u48 Z2456 48),Z3761,(R Z7217 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18410 ok18410)

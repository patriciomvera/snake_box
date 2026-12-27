import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s34553 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3375385) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 9372062969021915398174) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 1157532865903755278) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587355) (lf 9224281842053018107918) (lf 17114587355) (lf 17114587355))) (node (node (lf 1663115) (lf 3293523) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 9150503890549486485550) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849541) (lf 1157562556342026308) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 7305793448880598712356) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 9150503904843137646664) (lf 3825655861) (lf 3825655861)) (node (lf 7718232147) (lf 7748380183268449107976) (lf 7718232147) (lf 7718232147)) (node (lf 136905641205973) (lf 9224317900536851087428) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 981886983952629915) (lf 9372026936926361485336) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 9298276037806919712880) (lf 12819292319) (lf 12819292319)) (node (lf 16711885013) (lf 9002893890470824935436) (lf 16711885013) (lf 16711885013)) (lf 114248139091603013227069498))) (node (node (node (lf 13221798021) (lf 3260709) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 9371765736944066543656) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 891801247240732698) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827037) (lf 8560027925209495666714) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686383) (lf 9372062977818008420398) (lf 16174686383) (lf 16174686383)) (node (lf 6375989323) (lf 1157559260223012968) (lf 6375989323) (lf 6375989323)) (node (lf 16980517069) (lf 9224281854147646013476) (lf 16980517069) (lf 16980517069))) (node (node (lf 116560313385092) (lf 1144050657881211000) (lf 116560313385092) (lf 116560313385092)) (node (lf 16711622825) (lf 9298239987019668127816) (lf 16711622825) (lf 16711622825)) (node (lf 14564368595) (lf 9076707886164538376200) (lf 14564368595) (lf 14564368595)) (node (lf 65428660084791) (lf 9224416980828165046342) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 86441664369572614550798350) (lf 7600896313666168111132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 1157509775756574728) (lf 2105535) (lf 2105535)) (node (lf 67626072629275) (lf 9003056020057410568204) (lf 67626072629275) (lf 67626072629275)) (lf 14020102025498824769596))) (node (node (node (lf 1188989886728896521) (lf 3424565) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12550791341) (lf 8855392010868080934952) (lf 12550791341) (lf 12550791341)) (node (lf 128107668906181) (lf 1157516374705487908) (lf 128107668906181) (lf 128107668906181)) (node (lf 23757471850) (lf 9002893898167406329882) (lf 23757471850) (lf 23757471850))) (node (node (lf 1216014783430656015) (lf 3260783) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1515701) (lf 7896134305132256542774) (lf 1515701) (lf 1515701)) (node (lf 999913480378728590) (lf 9076428662987640897544) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523751471) (lf 9224254833649393369126) (lf 8523751471) (lf 8523751471))) (node (node (lf 1253401) (lf 7379472327789397770256) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 8855419053356566134862) (lf 16845856923) (lf 16845856923)) (node (lf 65427317907527) (lf 8559928838321111941132) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144050110474928310) (lf 9224471030620763357266) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 29140078370853) (lf 8043537107742221467678) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 1157560353292206088) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675162) (lf 7305649321597894688782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056881))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417381) (lf 8043708252224643252268) (lf 1417381) (lf 1417381)) (node (lf 1486246157188972619) (lf 1157533967026012198) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15638257863) (lf 9076743924857162055706) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3252619) (lf 9346855575561) (lf 9346855575561)) (node (lf 1396149973103861798) (lf 9298086856935755857978) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16174948559) (lf 7305604282303086018568) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 9076843010646034153510) (lf 7852679251) (lf 7852679251))) (node (node (lf 50031738724379) (lf 9150512881256066826256) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 9372026969911710318676) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571270) (lf 7748371178268217606156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854496202495295672)) (node (node (lf 1026919682631073957) (lf 8043681222930297585694) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377182341) (lf 945844441829752844) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832853149) (lf 7453367389375915655182) (lf 14832853149) (lf 14832853149)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 1597575) (lf 1597575)) (node (lf 1035927981128999046) (lf 7600842277067709333544) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486430125394151096454) (lf 945844441963970574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967038111) (lf 9224317870850037137422) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 3539285) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780697969049742) (lf 8855364992568851546158) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13758980237) (lf 1157559257941311558) (lf 13758980237) (lf 13758980237)) (node (lf 132506789159081) (lf 9076680879959936892964) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12147990681) (lf 3539325) (lf 12147990681) (lf 12147990681)) (node (lf 8120639541) (lf 9371873840927309676616) (lf 8120639541) (lf 8120639541)) (node (lf 981902380739748034) (lf 7453367386077380771848) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664330421) (lf 9224480030123436720196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 51129237069837) (lf 6862900449926877265948) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 88520082333708) (lf 17114325151) (lf 17114325151)) (node (lf 16711884953) (lf 7748524300655548481548) (lf 16711884953) (lf 16711884953)) (lf 140204578660539))) (node (node (node (lf 13355786375) (lf 3211559) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 7600959370658021179432) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 945840589646340122) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 7231871359099246788634) (lf 1826977) (lf 1826977))) (node (node (lf 112711552966797) (lf 3228003) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 9371864822732938641460) (lf 11879653521) (lf 11879653521)) (node (lf 5302181903) (lf 1157562559563251828) (lf 5302181903) (lf 5302181903)) (node (lf 16980418733) (lf 9224317882944665042980) (lf 16980418733) (lf 16980418733))) (node (node (lf 14429708441) (lf 6862873421732043227152) (lf 14429708441) (lf 14429708441)) (node (lf 1548475) (lf 9372081006510169096264) (lf 1548475) (lf 1548475)) (node (lf 14295916741) (lf 9076743914961557405704) (lf 14295916741) (lf 14295916741)) (node (lf 13798705064518622036022) (lf 8560235117180634153034) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14966579343) (lf 9371846795140289593372) (lf 14966579343) (lf 14966579343)) (node (lf 2105533) (lf 1157516372826439688) (lf 2105533) (lf 2105533)) (node (lf 121510733439131) (lf 9224479999337111142412) (lf 121510733439131) (lf 121510733439131)) (lf 2089087))) (node (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (node (lf 102266259734666) (lf 9371909852132142661672) (lf 102266259734666) (lf 102266259734666)) (node (lf 8560262142083443769540) (lf 1157533966891794468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15436906690) (lf 7748524308352129875994) (lf 15436906690) (lf 15436906690))) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443220149) (lf 9371927874227233570870) (lf 16443220149) (lf 16443220149)) (node (lf 5436465229) (lf 6124958618387998687240) (lf 5436465229) (lf 5436465229)) (node (lf 8523472943) (lf 9076689888258703278118) (lf 8523472943) (lf 8523472943))) (node (node (lf 1253513) (lf 9371729694952907980816) (lf 1253513) (lf 1253513)) (node (lf 4094074925) (lf 9150666037728258162766) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415315) (lf 6125012663782550487052) (lf 135804250415315) (lf 135804250415315)) (lf 66528440393785)) (node (node (lf 160532187643941) (lf 7600842271570151194654) (lf 160532187643941) (lf 160532187643941)) (node (lf 178125984563269) (lf 1157503178955145228) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810525) (lf 9002749776382260445198) (lf 1810525) (lf 1810525)) (lf 2105585))) (node (node (node (lf 7379454317793297612932) (lf 3260743) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 7600869301964008489006) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982156300482) (lf 1157552658723962918) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15503777959) (lf 9224416956638909235226) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 3424633) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577405111) (lf 9298113878533520130106) (lf 16577405111) (lf 16577405111)) (node (lf 14027432081) (lf 9002704737087451774984) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 9224480013630762303526) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 9372062961325334003728) (lf 6107389979) (lf 6107389979)) (node (lf 4228341807) (lf 9150566962934502342742) (lf 4228341807) (lf 4228341807)) (node (lf 5973401625) (lf 9224110704167666089996) (lf 5973401625) (lf 5973401625)) (lf 69827377979483)) (node (node (lf 1368103) (lf 8043708244528061857822) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1157559254048997388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353229) (lf 9076680867865308987406) (lf 16980353229) (lf 16980353229)) (lf 3326217)))) (node (node (node (node (lf 1122437) (lf 3473693) (lf 1122437) (lf 1122437)) (node (lf 57727112241189) (lf 8855220874082240544808) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 1157559254183215118) (lf 48933166964805) (lf 48933166964805)) (node (lf 778333) (lf 9076897040647423164430) (lf 778333) (lf 778333))) (node (node (lf 1207006484530069517) (lf 3539287) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288702993) (lf 9371900848231422787630) (lf 3288702993) (lf 3288702993)) (node (lf 14832738445) (lf 1157552661139882058) (lf 14832738445) (lf 14832738445)) (node (lf 8855486620552901755048) (lf 8560181053094384680996) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295670937) (lf 981891931754414110) (lf 14295670937) (lf 14295670937)) (node (lf 12416639157) (lf 8043744296414825070664) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 7453376393276635529224) (lf 1744981) (lf 1744981)) (node (lf 1117027413064843444) (lf 9076707920249398837318) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10537361549) (lf 7379454319987958022172) (lf 10537361549) (lf 10537361549)) (node (lf 499769) (lf 725156514947497992) (lf 499769) (lf 499769)) (node (lf 52232909905995) (lf 9224263826554996965388) (lf 52232909905995) (lf 52232909905995)) (lf 1144052860663316666))) (node (node (node (lf 1368199) (lf 3326247) (lf 1368199) (lf 1368199)) (node (lf 128104984289417) (lf 9150485872852442087464) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 1044923634571608090) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810593) (lf 8560036932408750424090) (lf 1810593) (lf 1810593))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12483739828) (lf 9372026952319524274228) (lf 12483739828) (lf 12483739828)) (node (lf 114912858267791) (lf 5682227753418909384712) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554573095084) (lf 9076897052742051069988) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 12282224775) (lf 7600761199080276983824) (lf 12282224775) (lf 12282224775)) (node (lf 16845873339) (lf 9372026965513663807564) (lf 16845873339) (lf 16845873339)) (node (lf 134705007206597) (lf 9224416946743304585224) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 9003056054142271029322) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270365) (lf 8855419025868775440412) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 1157533965012746248) (lf 1450145) (lf 1450145)) (node (lf 122610245066907) (lf 7305604285601620901902) (lf 122610245066907) (lf 122610245066907)) (lf 1153061709118619870))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 92918464454789) (lf 92918464454789)) (node (lf 12483674250) (lf 9150666016837537234984) (lf 12483674250) (lf 12483674250)) (node (lf 8560262142083443769480) (lf 1157552658589745188) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 9224263834251578359834) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955787) (lf 3506545) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622757) (lf 9372080996614564446262) (lf 12416622757) (lf 12416622757)) (node (lf 5436448841) (lf 7748272096877392019464) (lf 5436448841) (lf 5436448841)) (node (lf 1648386739964330030) (lf 9002920926362240368678) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 14563877001) (lf 7527172381168909221904) (lf 14563877001) (lf 14563877001)) (node (lf 8389107741) (lf 9372081009808703979598) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068499) (lf 8559982881516640485388) (lf 135804653068499) (lf 135804653068499)) (lf 113643749955258445950943288)) (node (node (lf 125905692598437) (lf 8043591150937750011934) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 1157515273583230988) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369941) (lf 7305658328797149446158) (lf 8389369941) (lf 8389369941)) (lf 3285391))) (node (node (node (lf 10403029131) (lf 3539273) (lf 10403029131) (lf 10403029131)) (node (lf 11611185293) (lf 9371765740242601426990) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 1125991177113255974) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 7231871364596804927524) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849072136) (lf 3539321) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292327) (lf 9371909862027747311674) (lf 12819292327) (lf 12819292327)) (node (lf 1728595) (lf 7231862342004387381256) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 9076689904751377694788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102814874558603) (lf 6198817661073102192664) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309023) (lf 9372026971011221946454) (lf 4228309023) (lf 4228309023)) (node (lf 8120901705) (lf 7748380185467472363532) (lf 8120901705) (lf 8120901705)) (lf 68727732002875)) (node (node (lf 161631296618535) (lf 8043735266125826129950) (lf 161631296618535) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 1157509776159227918) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087631) (lf 8560181040999756775438) (lf 6376087631) (lf 6376087631)) (lf 3326221)))) (node (node (node (node (lf 11074117765) (lf 3408159) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678565896) (lf 9150395800859894513704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57730333745223) (lf 747686059164614682) (lf 57730333745223) (lf 57730333745223)) (node (lf 761937) (lf 7231862351899992031258) (lf 761937) (lf 761937))) (node (node (lf 112709673787531) (lf 3408225) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703057) (lf 8855419035764380090414) (lf 7583703057) (lf 7583703057)) (node (lf 5436465227) (lf 1157552661676752978) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 7748542328248197529636) (lf 1007723) (lf 1007723))) (node (node (lf 14295670917) (lf 981897981551394894) (lf 14295670917) (lf 14295670917)) (node (lf 12416622761) (lf 9371909869724328706120) (lf 12416622761) (lf 12416622761)) (node (lf 12544200349672429731908) (lf 9076689871766028861448) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827109511223) (lf 9076743949046417866822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14832345229) (lf 7600842270470639566876) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 725157614459142152) (lf 1564861) (lf 1564861)) (node (lf 67626341195803) (lf 8560235083095773691916) (lf 67626341195803) (lf 67626341195803)) (lf 68727732084829))) (node (node (node (lf 22541666230281) (lf 3522857) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 8043708250025619996712) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125705) (lf 1107974029354909722) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 7305793443383040573466) (lf 2105553) (lf 2105553))) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 8855337975369133785142) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 7305541231908302716936) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751531) (lf 7453367402570055188518) (lf 8523751531) (lf 8523751531))) (node (node (lf 117658348617862) (lf 8855148803294062952464) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819325083) (lf 8855401038958056620110) (lf 12819325083) (lf 12819325083)) (node (lf 1761367) (lf 6051171644292049518604) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723990) (lf 9003056058540317540434) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1319069) (lf 9372026939125384740892) (lf 1319069) (lf 1319069)) (node (lf 1614019) (lf 1157540562082611208) (lf 1614019) (lf 1614019)) (node (lf 138003407855771) (lf 9076491716680959082510) (lf 138003407855771) (lf 138003407855771)) (lf 2105473))) (node (node (node (lf 110512261111941) (lf 3195205) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686285) (lf 9372062974519473537064) (lf 11879686285) (lf 11879686285)) (node (lf 58829979623499) (lf 1157562554194542628) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443547845) (lf 9076707896060143026202) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600770206283894702214) (lf 3277173) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443220149) (lf 9371846811632964010042) (lf 16443220149) (lf 16443220149)) (node (lf 5436416017) (lf 9224011622776840503304) (lf 5436416017) (lf 5436416017)) (node (lf 16175145137) (lf 9002956955159259398182) (lf 16175145137) (lf 16175145137))) (node (node (lf 32437673631771) (lf 9371846788543219826704) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 9298140914424935563348) (lf 16980091067) (lf 16980091067)) (node (lf 16577650899) (lf 6125057699778824273932) (lf 16577650899) (lf 16577650899)) (lf 136905775554793)) (node (node (lf 99517413499013) (lf 8043618172535514284062) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 882794047046451212) (lf 125907571875973) (lf 125907571875973)) (node (lf 8389369885) (lf 9002758783581515202574) (lf 8389369885) (lf 8389369885)) (lf 3449251))) (node (node (node (lf 1171595) (lf 3260747) (lf 1171595) (lf 1171595)) (node (lf 3154436111) (lf 7600959373956556062766) (lf 3154436111) (lf 3154436111)) (node (lf 12249052440094493458444) (lf 1157540566109143108) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621357445551554600) (lf 8560036937906308562980) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316510998665) (lf 3244411) (lf 97316510998665) (lf 97316510998665)) (node (lf 2023607) (lf 9150666026733141884986) (lf 2023607) (lf 2023607)) (node (lf 6107603027) (lf 9224110701968642834440) (lf 6107603027) (lf 6107603027)) (node (lf 13724936103172250681396) (lf 9224281871739832057924) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 120407194820747) (lf 9371765728147973521432) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325103) (lf 9150666044325327929434) (lf 12819325103) (lf 12819325103)) (node (lf 14564384969) (lf 9224119711366920847372) (lf 14564384969) (lf 14564384969)) (lf 69827243630651)) (node (node (lf 96218610196615) (lf 9150566932148176764958) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167328839) (lf 1157515273717448718) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376054815) (lf 7748542316153569624078) (lf 6376054815) (lf 6376054815)) (lf 3326223))))) (node (node (node (node (node (lf 1138821) (lf 3408153) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 9372080983420424912926) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023109831) (lf 891801246435426318) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070879) (lf 8560235084195285319694) (lf 14967070879) (lf 14967070879))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 9298077843139431333934) (lf 11745419407) (lf 11745419407)) (node (lf 13758980293) (lf 1157536168196784198) (lf 13758980293) (lf 13758980293)) (node (lf 128108474212521) (lf 7453367401470543560740) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 9371864833728054919240) (lf 3825655833) (lf 3825655833)) (node (lf 7718264915) (lf 9076545756577952743432) (lf 7718264915) (lf 7718264915)) (node (lf 136905641205941) (lf 9003056050843736145988) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 981886983818403978) (lf 9372062965723380514840) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325175) (lf 9372063014101892137072) (lf 17114325175) (lf 17114325175)) (node (lf 14564368537) (lf 9076680866765797359628) (lf 14564368537) (lf 14564368537)) (lf 114248065300118170422165562))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 7379535391378320605224) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 1157533966220705818) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 9002749782979330211866) (lf 1827033) (lf 1827033))) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686313) (lf 9372080992216517935150) (lf 11879686313) (lf 11879686313)) (node (lf 5302214671) (lf 1157560359734657128) (lf 5302214671) (lf 5302214671)) (node (lf 16980517037) (lf 8560235096289913225252) (lf 16980517037) (lf 16980517037))) (node (node (lf 116560313417860) (lf 1144052856904466556) (lf 116560313417860) (lf 116560313417860)) (node (lf 16711622809) (lf 9372026963314640552008) (lf 16711622809) (lf 16711622809)) (node (lf 121510330785989) (lf 9224281838754483224584) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 9076897071433748742214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613844549646) (lf 8043618171436002656284) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548473) (lf 738678858701897736) (lf 1548473) (lf 1548473)) (node (lf 104575551798932480008470554) (lf 9076842996352382992396) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16980599029))) (node (node (node (lf 1188989886728962057) (lf 3506485) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11745468555) (lf 9150539916047970631720) (lf 11745468555) (lf 11745468555)) (node (lf 119310502109321) (lf 882795697723179044) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892581) (lf 9076680874462378754074) (lf 1892581) (lf 1892581))) (node (node (lf 1216014783430770703) (lf 3285391) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443187381) (lf 9150512902146787754038) (lf 16443187381) (lf 16443187381)) (node (lf 999913480378695822) (lf 9224002615577585745928) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7583948847) (lf 7453376409769309945894) (lf 7583948847) (lf 7583948847))) (node (node (lf 1261056277933719577) (lf 7379481334988652527632) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16845856923) (lf 9150566958536455831630) (lf 16845856923) (lf 16845856923)) (node (lf 12617996333166656897094) (lf 9002650696090946486284) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2039929) (lf 9224480037820018114642) (lf 2039929) (lf 2039929))) (node (node (lf 1315079681447624741) (lf 6862963501421172195358) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 46734412161093) (lf 1125988426656464904) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029609626) (lf 7453223274187839537166) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105599))) (node (node (node (lf 6198790635083801870468) (lf 3162439) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992653) (lf 9372026947921477763116) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 1157536166049300518) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257831) (lf 9224317877447106904090) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3277175) (lf 26939175854093) (lf 26939175854093)) (node (lf 1396180759832100919) (lf 9371873833230728282170) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027448465) (lf 7453178234893030866952) (lf 14027448465) (lf 14027448465)) (node (lf 8255365235) (lf 9224416963235979001894) (lf 8255365235) (lf 8255365235))) (node (node (lf 3959676955) (lf 9371873810140984098832) (lf 3959676955) (lf 3959676955)) (node (lf 16980091053) (lf 9298276022413756923988) (lf 16980091053) (lf 16980091053)) (node (lf 5973401685) (lf 8560027917512914272268) (lf 5973401685) (lf 5973401685)) (lf 2056315)) (node (node (lf 1026915284316102788) (lf 9371846796239801221150) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172896167502018) (lf 1157540562351046668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 7748515294555805351950) (lf 14832804045) (lf 14832804045)) (lf 3178761)))) (node (node (node (node (lf 1597579) (lf 3522841) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 7822203205952626606120) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 945833995731091470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587343) (lf 9003056021156922195982) (lf 17114587343) (lf 17114587343))) (node (node (lf 42334217805837) (lf 3359063) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 9150512897748741242926) (lf 3288719405) (lf 3288719405)) (node (lf 14027432133) (lf 1157560357452955718) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 9224254832549881741348) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295474329) (lf 3359103) (lf 14295474329) (lf 14295474329)) (node (lf 3825541145) (lf 8043735289215570313288) (lf 3825541145) (lf 3825541145)) (node (lf 117661972979906) (lf 7748515291257270468616) (lf 117661972979906) (lf 117661972979906)) (node (lf 1135043461982748884) (lf 7748542346939895201862) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10478020867438799962124) (lf 7600770212876601507868) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516157) (lf 141296773898254) (lf 516157) (lf 516157)) (node (lf 1794139) (lf 8560181039900245147660) (lf 1794139) (lf 1794139)) (lf 139654890217690))) (node (node (node (lf 1171591) (lf 3227943) (lf 1171591) (lf 1171591)) (node (lf 97318121808009) (lf 7896107275837910876200) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 945844442769276954) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810649) (lf 7305658335394219212826) (lf 1810649) (lf 1810649))) (node (node (lf 6346382602072256233604) (lf 3260771) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686377) (lf 9371873829932193398836) (lf 16174686377) (lf 16174686377)) (node (lf 6375989263) (lf 1126035157578367094) (lf 6375989263) (lf 6375989263)) (node (lf 15369609389) (lf 9003056033251550101540) (lf 15369609389) (lf 15369609389))) (node (node (lf 12282175623) (lf 8043465042451602014224) (lf 12282175623) (lf 12282175623)) (node (lf 12685107355) (lf 8043708269816829296716) (lf 12685107355) (lf 12685107355)) (node (lf 16443416787) (lf 9224317867551502254088) (lf 16443416787) (lf 16443416787)) (node (lf 13798732086116386258998) (lf 9002956974950468698186) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 8191210140627843104910) (lf 8043699236229295472668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 882794046778015752) (lf 1515697) (lf 1515697)) (node (lf 121510733373595) (lf 6051225688587089690638) (lf 121510733373595) (lf 121510733373595)) (lf 8523833463))) (node (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (node (lf 12483674284) (lf 8855419032465845207080) (lf 12483674284) (lf 12483674284)) (node (lf 7969930299079227113608) (lf 1157536165915082788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908965) (lf 8560181047596826542106) (lf 1908965) (lf 1908965))) (node (node (lf 96216999387271) (lf 3441009) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482917) (lf 9150666024534118629430) (lf 1482917) (lf 1482917)) (node (lf 5436465225) (lf 7231763262812585050120) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740367212622) (lf 9224263840848648126502) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 1515673) (lf 7379517363785671557136) (lf 1515673) (lf 1515673)) (node (lf 8389107765) (lf 9298239990318203011150) (lf 8389107765) (lf 8389107765)) (node (lf 14564384979) (lf 7231817308207136849932) (lf 14564384979) (lf 14564384979)) (lf 66528440295513)) (node (node (lf 160532187676709) (lf 8043564129339985739806) (lf 160532187676709) (lf 160532187676709)) (node (lf 178126521434181) (lf 725164211797442572) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241869909) (lf 9076536752677232869390) (lf 6241869909) (lf 6241869909)) (lf 3187075))) (node (node (node (lf 7379454317793767399558) (lf 3293511) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 7600878309163263246382) (lf 11879686309) (lf 11879686309)) (node (lf 927853687049044106) (lf 1157559255793827878) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1108013067185733798) (lf 9076897047244492931098) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 44533509398537) (lf 3449251) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639143) (lf 8043744288718243676218) (lf 12416639143) (lf 12416639143)) (node (lf 16174948553) (lf 9076491713382424199176) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867123) (lf 7453376426261984362564) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 87421711769739) (lf 9372080975723843518480) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341791) (lf 9298140915524447191126) (lf 4228341791) (lf 4228341791)) (node (lf 5973385289) (lf 7231871351402665394188) (lf 5973385289) (lf 5973385289)) (lf 69827377979451)) (node (node (lf 30239724216359) (lf 8855364983772758523934) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 1157560353560641548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832738461) (lf 9224254820455253835790) (lf 14832738461) (lf 14832738461)) (lf 3178765)))) (node (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 9150368779262130241576) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 1157560353694859278) (lf 57729259987013) (lf 57729259987013)) (node (lf 778329) (lf 9224470993237368012814) (lf 778329) (lf 778329))) (node (node (lf 1207006484530167821) (lf 3539291) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703085) (lf 8855401021365870575662) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 1157559258209747018) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150634525732254580904) (lf 9002902910864219226148) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12147990661) (lf 1144021519950659638) (lf 12147990661) (lf 12147990661)) (node (lf 12416639145) (lf 8855401035659521736776) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610195) (lf 7748524298456525225992) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041811574325428) (lf 9224281872839343685702) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12684861595) (lf 8043537106642709839900) (lf 12684861595) (lf 12684861595)) (node (lf 499745) (lf 630578723279699976) (lf 499745) (lf 499745)) (node (lf 67626341195859) (lf 7748542315054057996300) (lf 67626341195859) (lf 67626341195859)) (lf 138555311210682))) (node (node (node (lf 1630343) (lf 3424553) (lf 1630343) (lf 1630343)) (node (lf 128105521160329) (lf 9371846801737359360040) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 1157552657918656538) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777873) (lf 9002758790178584969242) (lf 1777873) (lf 1777873))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1491124) (lf 9372062981116543303732) (lf 1491124) (lf 1491124)) (node (lf 122609439695047) (lf 6051162634893771505672) (lf 122609439695047) (lf 122609439695047)) (node (lf 131956697825452) (lf 9224471005331995918372) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14429905055) (lf 6198817656675055681552) (lf 14429905055) (lf 14429905055)) (node (lf 1564859) (lf 9372062994310682837068) (lf 1564859) (lf 1564859)) (node (lf 14832804037) (lf 9076897037348888281096) (lf 14832804037) (lf 14832804037)) (node (lf 140204310323383) (lf 9076897073632771997770) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 270361) (lf 9150566931048665137180) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 909815644542287880) (lf 2105521) (lf 2105521)) (node (lf 138003676356811) (lf 7453178238191565750286) (lf 138003676356811) (lf 138003676356811)) (lf 9445881521099733975230))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 1157559255659610148) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2007269) (lf 7748542322750639390746) (lf 2007269) (lf 2007269))) (node (node (lf 113810124955783) (lf 3539313) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025317) (lf 8855337977568157040698) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965261) (lf 8559928836122088685576) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 9076707902657212792870) (lf 1974385) (lf 1974385))) (node (node (lf 12416393353) (lf 7600959357463881646096) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 9371909876321398472788) (lf 12685107381) (lf 12685107381)) (node (lf 14967038163) (lf 9002704739286475030540) (lf 14967038163) (lf 14967038163)) (lf 113643749955258445950812216)) (node (node (lf 99517145063557) (lf 8043600158137004769310) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 747686058225090572) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 7453232281387094294542) (lf 6241820701) (lf 6241820701)) (lf 3318163))) (node (node (node (lf 1155211) (lf 3162443) (lf 1155211) (lf 1155211)) (node (lf 12684992653) (lf 7600896323561772761134) (lf 12684992653) (lf 12684992653)) (node (lf 44535388921925) (lf 1157562554328760358) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 7305658340891777351716) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564855) (lf 9150566947541339553850) (lf 1564855) (lf 1564855)) (node (lf 50033618231379) (lf 7453223270889304653832) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 9224263857341322543172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407060603019) (lf 8043492068447412797464) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341879) (lf 9298276023513268551766) (lf 8523341879) (lf 8523341879)) (node (lf 5973286937) (lf 8560036924712169029644) (lf 5973286937) (lf 5973286937)) (lf 68727731871803)) (node (node (lf 161631833489447) (lf 9371900839435329765406) (lf 161631833489447) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 738668406630522894) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087583) (lf 9002902898769591320590) (lf 6376087583) (lf 6376087583)) (lf 3211535)))) (node (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 7379517376979811090472) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964745) (lf 1157516374034399258) (lf 48933166964745) (lf 48933166964745)) (node (lf 729169) (lf 7305649328194964455450) (lf 729169) (lf 729169))) (node (node (lf 95118293049483) (lf 3440993) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702701) (lf 9371927869829187059758) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534087) (lf 1157559258746617938) (lf 52232104534087) (lf 52232104534087)) (node (lf 876619) (lf 8560199067492894195748) (lf 876619) (lf 876619))) (node (node (lf 98966516727940) (lf 981902379597906006) (lf 98966516727940) (lf 98966516727940)) (node (lf 12416622745) (lf 8855419050058031251528) (lf 12416622745) (lf 12416622745)) (node (lf 12544308438262711230546) (lf 9224263824355973709832) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440148023) (lf 9224317901636362715206) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117414157133615939724) (lf 8855220867485170778140) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 639585922534457352) (lf 1564857) (lf 1564857)) (node (lf 67626072694859) (lf 9002956940865608237068) (lf 67626072694859) (lf 67626072694859)) (lf 14020102025499227619420))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 8855364989270316662824) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 1157560354500165658) (lf 128106595147913) (lf 128106595147913)) (node (lf 1712289) (lf 7453367395972985421850) (lf 1712289) (lf 1712289))) (node (node (lf 43433863553039) (lf 3162479) (lf 43433863553039) (lf 43433863553039)) (node (lf 1387172460931514421) (lf 9150485880549023481910) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 999913480378728646) (lf 7748263089678137262088) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7584178255) (lf 7748515307749944885286) (lf 7584178255) (lf 7584178255))) (node (node (lf 117659959279768) (lf 9371657637358869921808) (lf 117659959279768) (lf 117659959279768)) (node (lf 16845889723) (lf 9150548944137946316878) (lf 16845889723) (lf 16845889723)) (node (lf 65426915254343) (lf 6124958620587021942796) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050661371723958) (lf 9076843034835289964626) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1319065) (lf 9372062967922403770396) (lf 1319065) (lf 1319065)) (node (lf 1630403) (lf 1157552656710696968) (lf 1630403) (lf 1630403)) (node (lf 138003407790235) (lf 9224065669270903930894) (lf 138003407790235) (lf 138003407790235)) (lf 1056895))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450157) (lf 9372080988917983051816) (lf 1450157) (lf 1450157)) (node (lf 1486237360290627659) (lf 882796797234806822) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547813) (lf 9224281848650087874586) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154597) (lf 8043699252721969889338) (lf 16443154597) (lf 16443154597)) (node (lf 7583965201) (lf 6051225685288554807304) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011328954544) (lf 9076743931454231822374) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50029859676187) (lf 7896134284241535614992) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 9371927890719907987540) (lf 12685058221) (lf 12685058221)) (node (lf 14967038151) (lf 7231862344203410636812) (lf 14967038151) (lf 14967038151)) (lf 9445854497302812360920)) (node (node (lf 125906229502117) (lf 9371783745845017919518) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 882782501436162060) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853205) (lf 9076545759876487626766) (lf 14832853205) (lf 14832853205)) (lf 3482023))) (node (node (node (lf 13624270987) (lf 3293515) (lf 13624270987) (lf 13624270987)) (node (lf 11879702695) (lf 8855337970971087274030) (lf 11879702695) (lf 11879702695)) (node (lf 12249052440094493409292) (lf 1157552660737228868) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621361843598065704) (lf 9002758795676143108132) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 114910844559497) (lf 3277179) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819292327) (lf 9372026955618059157562) (lf 12819292327) (lf 12819292327)) (node (lf 7718215763) (lf 7231871349203642138632) (lf 7718215763) (lf 7718215763)) (node (lf 13724918087124272185396) (lf 8560235113882099269700) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 120409073901723) (lf 9371846792941266337816) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9372026973210245202010) (lf 12819325087) (lf 12819325087)) (node (lf 16711885015) (lf 7305793435686459179020) (lf 16711885015) (lf 16711885015)) (lf 69827243499579)) (node (node (lf 127005338443943) (lf 9298140884738121613342) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393167559) (lf 747686058359308302) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 8560199055398266290190) (lf 6375989279) (lf 6375989279)) (lf 3440913))))) (node (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 819750800968704134) (lf 9150359772062875484200) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127007486173319) (lf 1157533965415399438) (lf 127007486173319) (lf 127007486173319)) (node (lf 14967038159) (lf 9002956941965119864846) (lf 14967038159) (lf 14967038159))) (node (node (lf 24740957921293) (lf 3424597) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226767) (lf 7896134300734210031662) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 1157540566243360838) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 7748515306650433257508) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 679963) (lf 3473789) (lf 679963) (lf 679963)) (node (lf 8120639543) (lf 8855365006862502707272) (lf 8120639543) (lf 8120639543)) (node (lf 12470512453668972429395) (lf 9224119709167897591816) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 136905641074869) (lf 9076897070334237114436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981886983952621706) (lf 9372080980121890029592) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819226783) (lf 9372081028500401651824) (lf 12819226783) (lf 12819226783)) (node (lf 16711885001) (lf 9224254819355742208012) (lf 16711885001) (lf 16711885001)) (lf 114248139087094465260372026))) (node (node (node (lf 1122439) (lf 3326245) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 8855274917277769089064) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 909815645750247450) (lf 57729796874249) (lf 57729796874249)) (node (lf 1827025) (lf 9076536759274302636058) (lf 1827025) (lf 1827025))) (node (node (lf 112710479126669) (lf 3162467) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 9371765743541136310324) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 1157562558757945448) (lf 6375989319) (lf 6375989319)) (node (lf 16174915757) (lf 9002956954059747770404) (lf 16174915757) (lf 16174915757))) (node (node (lf 10671562887) (lf 5756068777307456864272) (lf 10671562887) (lf 10671562887)) (node (lf 1531963) (lf 9298276015816687157320) (lf 1531963) (lf 1531963)) (node (lf 14832804051) (lf 8560235080896750436360) (lf 14832804051) (lf 14832804051)) (node (lf 13798732086666477846614) (lf 9224471024023693590598) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 10671579279) (lf 9371783744745506291740) (lf 10671579279) (lf 10671579279)) (node (lf 1548465) (lf 1157515273314795528) (lf 1548465) (lf 1548465)) (node (lf 121510733439179) (lf 9224416948942327840780) (lf 121510733439179) (lf 121510733439179)) (lf 16980549853))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550774923) (lf 8855401018067335692328) (lf 12550774923) (lf 12550774923)) (node (lf 128106595131529) (lf 1157532867380150308) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876163) (lf 9224254827052323602458) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365067) (lf 3309935) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685058213) (lf 9371900852629469298742) (lf 12685058213) (lf 12685058213)) (node (lf 999912930287337614) (lf 5682236760618164142088) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8523702351) (lf 7748524314949199642662) (lf 8523702351) (lf 8523702351))) (node (node (lf 10330573028833030774792) (lf 7600842263873569800208) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124061) (lf 9298140911126400680014) (lf 4094124061) (lf 4094124061)) (node (lf 12618104422856315822162) (lf 9224011624975863758860) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528440393833) (lf 9224471042715391262824) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1315079681447624741) (lf 8043555122140730982430) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857270853) (lf 1157562552315494408) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9224362949183415074970) (lf 7748371179367729233934) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105597))) (node (node (node (lf 7379382255801213173892) (lf 3211591) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1548461) (lf 9372062976718496792620) (lf 1548461) (lf 1548461)) (node (lf 113813212455051) (lf 945847192018108454) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577781959) (lf 9003056027753991962650) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 3309943) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639143) (lf 8043735281518988918842) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 7748326140072920563720) (lf 14027432137) (lf 14027432137)) (node (lf 7986896979) (lf 9076897053841562697766) (lf 7986896979) (lf 7986896979))) (node (node (lf 6107160603) (lf 9371900831738748370960) (lf 6107160603) (lf 6107160603)) (node (lf 16980091037) (lf 9372062998708729348180) (lf 16980091037) (lf 16980091037)) (node (lf 5973401673) (lf 9002749775282748817420) (lf 5973401673) (lf 5973401673)) (lf 69827377979507)) (node (node (lf 1026919682362613892) (lf 8043699237328807100446) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7822338331541218279556) (lf 1157552656979132428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353237) (lf 8560172033800502018062) (lf 16980353237) (lf 16980353237)) (lf 3211529)))) (node (node (node (node (lf 106661890015364) (lf 3391773) (lf 106661890015364) (lf 106661890015364)) (node (lf 1384489) (lf 7895990182247599030312) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1157540562485264398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14966972575) (lf 9076842997451894620174) (lf 14966972575) (lf 14966972575))) (node (node (lf 1206988891270283277) (lf 3424599) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288719377) (lf 9298086850338686091310) (lf 3288719377) (lf 3288719377)) (node (lf 14832738501) (lf 1157562556476244038) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063176) (lf 7453376408669798318116) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12147957893) (lf 3383707) (lf 12147957893) (lf 12147957893)) (node (lf 8120639529) (lf 8855392028460266979400) (lf 8120639529) (lf 8120639529)) (node (lf 119860996235458) (lf 9076680864566774104072) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135043461982748852) (lf 8560199086184591867974) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10478164998020239958042) (lf 8043492070646436053020) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 141302814277665) (lf 516153) (lf 516153)) (node (lf 67626206978123) (lf 9002902897670079692812) (lf 67626206978123) (lf 67626206978123)) (lf 139654890217658))) (node (node (node (lf 11208351879) (lf 3260711) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 8043681228427855724584) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 945840592800858138) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 7453232287984164061210) (lf 1810641) (lf 1810641))) (node (node (lf 7527046280383705464964) (lf 3309923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 9371900851529957670964) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300615) (lf 1157562559697469558) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980222125) (lf 9076843009546522525732) (lf 16980222125) (lf 16980222125))) (node (node (lf 14429659271) (lf 6198808649475800924176) (lf 14429659271) (lf 14429659271)) (node (lf 16845873339) (lf 9298086866831360507980) (lf 16845873339) (lf 16845873339)) (node (lf 134704738771141) (lf 9003056017858387312648) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672215) (lf 9076743951245441122378) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1318945) (lf 8043708243428550230044) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 1157532865501102088) (lf 1515681) (lf 1515681)) (node (lf 122610245066955) (lf 6125012664882062114830) (lf 122610245066955) (lf 122610245066955)) (lf 8523800671))) (node (node (node (lf 110512261111943) (lf 3440961) (lf 110512261111943) (lf 110512261111943)) (node (lf 11678351498) (lf 9150566937645734903848) (lf 11678351498) (lf 11678351498)) (node (lf 8560226109437932765320) (lf 945846092506480676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 9002902905366661087258) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431687) (lf 3457393) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154597) (lf 9372026953419035902006) (lf 16443154597) (lf 16443154597)) (node (lf 7583965263) (lf 7305550239107557474312) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740367212590) (lf 7748542329347709157414) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 1777817) (lf 9371765723749927010320) (lf 1777817) (lf 1777817)) (node (lf 4094009373) (lf 9372026966613175435342) (lf 4094009373) (lf 4094009373)) (node (lf 14564384967) (lf 7305604284502109274124) (lf 14564384967) (lf 14564384967)) (lf 66528440295481)) (node (node (lf 99517413531813) (lf 8855220868584682405918) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521466949) (lf 1157509776025010188) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369947) (lf 9224110705267177717774) (lf 8389369947) (lf 8389369947)) (lf 3219847))) (node (node (node (lf 7379454317793767399556) (lf 3342663) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686285) (lf 7896026214343152943150) (lf 11879686285) (lf 11879686285)) (node (lf 981896882577490058) (lf 1107976778603741222) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1908841) (lf 9224470999834437779482) (lf 1908841) (lf 1908841))) (node (node (lf 82208726765350394861289480) (lf 3473785) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802102669479) (lf 9150548933142830039098) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027399313) (lf 9224065665972369047560) (lf 14027399313) (lf 14027399313)) (node (lf 68727329415253) (lf 7748524331441874059332) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 102815008792731) (lf 6198808653873847435288) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 9371927891819419615318) (lf 8523341883) (lf 8523341883)) (node (lf 8120901717) (lf 7305658327697637818380) (lf 8120901717) (lf 8120901717)) (lf 68727732068443)) (node (node (lf 1324087980348211239) (lf 9150512888952648220702) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630279) (lf 1157562552583929868) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 7453376396575170412558) (lf 16980353181) (lf 16980353181)) (lf 3244301)))) (node (node (node (node (lf 13221568645) (lf 3522845) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 9297942731852075089960) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 1157562552718147598) (lf 40136939708425) (lf 40136939708425)) (node (lf 778321) (lf 9224480000436622770190) (lf 778321) (lf 778321))) (node (node (lf 86321394720907) (lf 3318163) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288670225) (lf 9150548926545760272430) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 1157560357721391178) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 9076689887159191650340) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295474309) (lf 981894683016511560) (lf 14295474309) (lf 14295474309)) (node (lf 12416639129) (lf 9150548940839411433544) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045651) (lf 8560181037701221892104) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 8560235114981610897478) (lf 2023543) (lf 2023543))) (node (node (lf 14832345243) (lf 9150341751067296202780) (lf 14832345243) (lf 14832345243)) (node (lf 466993) (lf 1157502079175065608) (lf 466993) (lf 466993)) (node (lf 52232909905947) (lf 8560199054298754662412) (lf 52232909905947) (lf 52232909905947)) (lf 139654822838458))) (node (node (node (lf 13356032135) (lf 3457321) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 9150503887250951602216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614601) (lf 1098966830100152346) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105561) (lf 9076545766473557393434) (lf 2105561) (lf 2105561))) (node (node (lf 1171471) (lf 3260777) (lf 1171471) (lf 1171471)) (node (lf 1523892) (lf 9372080995515052818484) (lf 1523892) (lf 1523892)) (node (lf 113813078204559) (lf 6124949611188743929864) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554572898476) (lf 9224480012531250675748) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14429905031) (lf 7379409277394614468624) (lf 14429905031) (lf 14429905031)) (node (lf 12819325083) (lf 9372081008709192351820) (lf 12819325083) (lf 12819325083)) (node (lf 16443416773) (lf 9224470989938833129480) (lf 16443416773) (lf 16443416773)) (node (lf 140204310192311) (lf 9224471026222716846154) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270353) (lf 9298140883638609985564) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 1157536164036034568) (lf 2105505) (lf 2105505)) (node (lf 138003407855819) (lf 7748326143371455447054) (lf 138003407855819) (lf 138003407855819)) (lf 1153061709118423230))) (node (node (node (lf 92919001325701) (lf 3547567) (lf 92919001325701) (lf 92919001325701)) (node (lf 1351112876781576204) (lf 9372026945722454507560) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1663051) (lf 1157560355171254308) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 8560199061995336056858) (lf 1876165) (lf 1876165))) (node (node (lf 113811198697607) (lf 3178869) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443187381) (lf 9150485882748046737466) (lf 16443187381) (lf 16443187381)) (node (lf 5436448785) (lf 9002650693891923230728) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161131920359472) (lf 9224281855247157641254) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1269787) (lf 7896107262643771342864) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 8855419056655101018196) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164807) (lf 9076491715581447454732) (lf 135804116164807) (lf 135804116164807)) (lf 113643749955258445145505848)) (node (node (lf 125906229469349) (lf 9371765731446508404766) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 1157516373094875148) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369933) (lf 7748380186566983991310) (lf 8389369933) (lf 8389369933)) (lf 3350935))) (node (node (node (lf 13624254603) (lf 3195211) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8855274920576303972398) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 1157533969039278148) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500509225) (lf 7453232293481722200100) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79724190736521) (lf 3195259) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499303) (lf 9298140900131284402234) (lf 1499303) (lf 1499303)) (node (lf 63227757764691) (lf 7748371176069194350600) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528305913909) (lf 7748542345840383574084) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073885339) (lf 7600842268271616311320) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 9372062999808240975958) (lf 4228243487) (lf 4228243487)) (node (lf 8120901657) (lf 9002758782482003574796) (lf 8120901657) (lf 8120901657)) (lf 69827243696219)) (node (node (lf 161631833538599) (lf 8043744273325080887326) (lf 161631833538599) (lf 161631833538599)) (node (lf 179225630408775) (lf 738678859104550926) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376054863) (lf 9076689875064563744782) (lf 6376054863) (lf 6376054863)) (lf 3244303)))) (node (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 8855256902879259574312) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 882794047985975322) (lf 57729259986953) (lf 57729259986953)) (node (lf 663585) (lf 7453223280784909303834) (lf 663585) (lf 663585))) (node (node (lf 112710479093899) (lf 3473761) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702697) (lf 9150666020136072118318) (lf 11879702697) (lf 11879702697)) (node (lf 5302214727) (lf 1157560358258262098) (lf 5302214727) (lf 5302214727)) (node (lf 8255266891) (lf 9002920925262728740900) (lf 8255266891) (lf 8255266891))) (node (node (lf 116558702772356) (lf 1144034165206794330) (lf 116558702772356) (lf 116558702772356)) (node (lf 16711622837) (lf 9150566955237920948296) (lf 16711622837) (lf 16711622837)) (node (lf 12544308438262711230532) (lf 7748542312855034740744) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69826975260759) (lf 9003056051943247773766) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 9371729701549977747484) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 1157503178686709768) (lf 1564849) (lf 1564849)) (node (lf 50033349713947) (lf 9076743917160580661260) (lf 50033349713947) (lf 50033349713947)) (lf 114852675792889672658288700))) (node (node (node (lf 40134926016521) (lf 3506477) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 9150512894450206359592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 1125988427864424474) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 7748515301152875118618) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3211631) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 9371846809433940754486) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191291231262545068174) (lf 8559919828922833928200) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584178223) (lf 9002893904764476096550) (lf 7584178223) (lf 7584178223))) (node (node (lf 117659959230598) (lf 7379454313390888255504) (lf 117659959230598) (lf 117659959230598)) (node (lf 1532059) (lf 9298122896727891165262) (lf 1532059) (lf 1532059)) (node (lf 52232641470535) (lf 7305550241306580729868) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144050661371592886) (lf 9224416987425234813010) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 1157559253780561928) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675210) (lf 6125057700878335901710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056893))) (node (node (node (lf 110511187435657) (lf 3260741) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992677) (lf 9371765739143089799212) (lf 12684992677) (lf 12684992677)) (node (lf 1486246156383649867) (lf 1157532867514368038) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15369543845) (lf 8560235090792355086362) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574514024582) (lf 3162487) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1499191) (lf 7896134307331279798330) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 6125012661583527231496) (lf 14027448525) (lf 14027448525)) (node (lf 7986913395) (lf 9224317884044176670758) (lf 7986913395) (lf 7986913395))) (node (node (lf 3959660571) (lf 8043708236831480463376) (lf 3959660571) (lf 3959660571)) (node (lf 12685058205) (lf 9150666041026793046100) (lf 12685058205) (lf 12685058205)) (node (lf 16577716439) (lf 7305649320498383061004) (lf 16577716439) (lf 16577716439)) (lf 9445854497302812229816)) (node (node (lf 125905692565637) (lf 7600959365160463040542) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 891801246301208588) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853197) (lf 9224119712466432475150) (lf 14832853197) (lf 14832853197)) (lf 3514795))) (node (node (node (lf 1269899) (lf 3457357) (lf 1269899) (lf 1269899)) (node (lf 11879702671) (lf 9150485876150976970798) (lf 11879702671) (lf 11879702671)) (node (lf 114912724082885) (lf 1157559257807093828) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 9076545771971115532324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674566190327676371080) (lf 3375485) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802505322663) (lf 9372062984415078187066) (lf 135802505322663) (lf 135802505322663)) (node (lf 63228026216531) (lf 7305658325498614562824) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028053) (lf 9002956971651933814852) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 837756402579759242) (lf 9371873814539030609944) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325179) (lf 9372063002007264231514) (lf 17114325179) (lf 17114325179)) (node (lf 14564384921) (lf 7748515293456293724172) (lf 14564384921) (lf 14564384921)) (lf 67627683373115)) (node (node (lf 127005875314855) (lf 9371927861033094037534) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486189767) (lf 1157516373229092878) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070935) (lf 9002920913168100835342) (lf 14967070935) (lf 14967070935)) (lf 3457297))))) (node (node (node (node (node (lf 1138823) (lf 3473689) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 7379481348182792060968) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7896134315035445444742) (lf 1157536164438687758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587351) (lf 9076743918260092289038) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143965709) (lf 3490133) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105872015) (lf 8043708253324154880046) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738507) (lf 1157552660871446598) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803241) (lf 8560172045895129923620) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10537345157) (lf 3506557) (lf 10537345157) (lf 10537345157)) (node (lf 3825639449) (lf 9150512912042392404040) (lf 3825639449) (lf 3825639449)) (node (lf 120410953392339) (lf 7305793433487435923464) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461493) (lf 9224471022924181962820) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 6346391615862070296604) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9372081032898448162936) (lf 17114325167) (lf 17114325167)) (node (lf 14564270233) (lf 7453376395475658784780) (lf 14564270233) (lf 14564270233)) (lf 139105067032763))) (node (node (node (lf 11208302727) (lf 3162407) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 9150422822457658785832) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 1157536165243994138) (lf 57730333745161) (lf 57730333745161)) (node (lf 2105567) (lf 9224110711864247484442) (lf 2105567) (lf 2105567))) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 9371846808334429126708) (lf 16174686381) (lf 16174686381)) (node (lf 52232104501263) (lf 1157560360539963508) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980418765) (lf 9076743930354720194596) (lf 16980418765) (lf 16980418765))) (node (node (lf 12282224793) (lf 5829855753602429288464) (lf 12282224793) (lf 12282224793)) (node (lf 67624193450011) (lf 9372062992111659581512) (lf 67624193450011) (lf 67624193450011)) (node (lf 134704470319301) (lf 9002956938666584981512) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086666477846582) (lf 9224480031222948347974) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 122606218076303) (lf 7527172387765978988572) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 747686057956655112) (lf 1548449) (lf 1548449)) (node (lf 138003542139091) (lf 9076897039547911536652) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513900345000124))) (node (node (node (lf 110510650499207) (lf 3522871) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550791307) (lf 9150548923247225389096) (lf 12550791307) (lf 12550791307)) (node (lf 128107132035209) (lf 891802896977936420) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892547) (lf 7453376403172240179226) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431691) (lf 3375473) (lf 113809185431691) (lf 113809185431691)) (node (lf 1548469) (lf 9371909859828724056118) (lf 1548469) (lf 1548469)) (node (lf 1712209) (lf 6051171642093026263048) (lf 1712209) (lf 1712209)) (node (lf 7181295663) (lf 9002902911963730853926) (lf 7181295663) (lf 7181295663))) (node (node (lf 10330573028833030774792) (lf 8855220860888101011472) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107771) (lf 9371927887421373104206) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748167) (lf 6051225687487578062860) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 9224480056511715786868) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 160531650773029) (lf 7379481342685233922078) (lf 160531650773029) (lf 160531650773029)) (node (lf 1459212463857270853) (lf 725157614727577612) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9224371956382669815962) (lf 8560027918612425900046) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105593))) (node (node (node (lf 7379454313395251101828) (lf 3227975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417357) (lf 9372080991117006307372) (lf 1417357) (lf 1417357)) (node (lf 120410282221707) (lf 1157540564095877158) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781927) (lf 9076843004048964386842) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 3408249) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515703) (lf 9150539925943575281722) (lf 1515703) (lf 1515703)) (node (lf 16174948557) (lf 8559982879317617229832) (lf 16174948557) (lf 16174948557)) (node (lf 8255332435) (lf 9224471006431507546150) (lf 8255332435) (lf 8255332435))) (node (node (lf 50031738740763) (lf 9372026932528314974224) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 9372081013107238862932) (lf 4228341815) (lf 4228341815)) (node (lf 8120901719) (lf 9076536751577721241612) (lf 8120901719) (lf 8120901719)) (lf 69827377979499)) (node (node (lf 1026919682631049348) (lf 7896134291938117009438) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412634141899923931268) (lf 1098955282677243916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832803997) (lf 9002893891570336563214) (lf 14832803997) (lf 14832803997)) (lf 3293449)))) (node (node (node (node (lf 9463472261) (lf 3440925) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8043564134837543878696) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1157552657113350158) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 9224416950041839468558) (lf 17114587295) (lf 17114587295))) (node (node (lf 1207006483456327693) (lf 3490135) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703087) (lf 9371873826633658515502) (lf 7583703087) (lf 7583703087)) (node (lf 13758931085) (lf 1157540566511796298) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579048063144) (lf 7748524313849688014884) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295441541) (lf 3539327) (lf 14295441541) (lf 14295441541)) (node (lf 8120639513) (lf 9371900862525073948744) (lf 8120639513) (lf 8120639513)) (node (lf 119861130453186) (lf 9224254817156718952456) (lf 119861130453186) (lf 119861130453186)) (node (lf 1135043461982617780) (lf 9002920943954426413126) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10478164998020239958028) (lf 9371657643955939688476) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516145) (lf 141303619682337) (lf 516145) (lf 516145)) (node (lf 67626206978075) (lf 9076689873965052117004) (lf 67626206978075) (lf 67626206978075)) (lf 1144052860663316666))) (node (node (node (lf 13355835527) (lf 3309863) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 8855337967672552390696) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 1157540563290570778) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 7748380193164053757978) (lf 2105565) (lf 2105565))) (node (node (lf 7527046286980976582794) (lf 3342691) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856885) (lf 9371909858729212428340) (lf 12550856885) (lf 12550856885)) (node (lf 114912858300559) (lf 5239505895649074839560) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554573095116) (lf 9224416962136467374116) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 14429905049) (lf 7379400270195359711248) (lf 14429905049) (lf 14429905049)) (node (lf 12685107355) (lf 9371900864724097204300) (lf 12685107355) (lf 12685107355)) (node (lf 14564368581) (lf 9076842994153359736840) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672183) (lf 9224317903835385970762) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270367) (lf 9371900838335818137628) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 891801246032773128) (lf 2105529) (lf 2105529)) (node (lf 138003676356819) (lf 7231817309306648477710) (lf 138003676356819) (lf 138003676356819)) (lf 115457138711704186634616894))) (node (node (node (lf 84122371432581) (lf 3473729) (lf 84122371432581) (lf 84122371432581)) (node (lf 12483657866) (lf 9371927866530652176424) (lf 12483657866) (lf 12483657866)) (node (lf 8560262138234951729288) (lf 1157540563961659428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 9076689881661633511450) (lf 15638241477) (lf 15638241477))) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (node (lf 2007221) (lf 9372062982216054931510) (lf 2007221) (lf 2007221)) (node (lf 5436465169) (lf 7453124191697502322696) (lf 5436465169) (lf 5436465169)) (node (lf 1648379043382935598) (lf 8560199068592405823526) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 12416393353) (lf 7600896307069098344464) (lf 12416393353) (lf 12416393353)) (node (lf 8389107757) (lf 9372062995410194464846) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 7748326142271943819276) (lf 122609976631495) (lf 122609976631495)) (lf 66528305946681)) (node (node (lf 95119098552453) (lf 9371729702649489375262) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 738678858970333196) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820749) (lf 7231871352502177021966) (lf 6241820749) (lf 6241820749)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 9150404811357684154414) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982089117834) (lf 1157560355305472038) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642313) (lf 9224480007033692536858) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 9298122885732774887482) (lf 16577405111) (lf 16577405111)) (node (lf 16174948497) (lf 6125057697579801018376) (lf 16174948497) (lf 16174948497)) (node (lf 64329148440629) (lf 8560181070686570725444) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 120407194837147) (lf 8043483061248158040088) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 9150666042126304673878) (lf 4228309039) (lf 4228309039)) (node (lf 5973385241) (lf 7453232280287582666764) (lf 5973385241) (lf 5973385241)) (lf 68727732068411)) (node (node (lf 1324087980348211239) (lf 9371873817837565493278) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 47834058006599) (lf 725164211931660302) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 7748524301755060109326) (lf 6376087639) (lf 6376087639)) (lf 3293453)))) (node (node (node (node (lf 1155205) (lf 3359007) (lf 1155205) (lf 1155205)) (node (lf 89464347826477860678582280) (lf 9371729708147047514152) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729796874311) (lf 738678859909857306) (lf 57729796874311) (lf 57729796874311)) (node (lf 761945) (lf 6125057707475405668378) (lf 761945) (lf 761945))) (node (node (lf 95117487743115) (lf 3375457) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703081) (lf 9371909855430677545006) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139655) (lf 1157562556744679498) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052578913616040) (lf 9224263839749136498724) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14295670941) (lf 1144024269602144328) (lf 14295670941) (lf 14295670941)) (node (lf 16711622839) (lf 9298122893429356281928) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158341) (lf 9002902895471056437256) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 9002956972751445442630) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12684861581) (lf 7379472334386467536924) (lf 12684861581) (lf 12684861581)) (node (lf 96718788214909369626001440) (lf 639585916092006408) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626341195851) (lf 9224281840953506480140) (lf 67626341195851) (lf 67626341195851)) (lf 2072701))) (node (node (node (lf 1122313) (lf 3506473) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 7896134297435675148328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 1157559254988521498) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 9224119719063502241818) (lf 1777825) (lf 1777825))) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 1523894) (lf 9371783759039157452854) (lf 1523894) (lf 1523894)) (node (lf 122609439694991) (lf 7231754255613330292744) (lf 122609439694991) (lf 122609439694991)) (node (lf 138553767592108) (lf 7305793449980110340134) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 100066162573446) (lf 8043492064049366286352) (lf 100066162573446) (lf 100066162573446)) (node (lf 16845889723) (lf 8043744299713359953998) (lf 16845889723) (lf 16845889723)) (node (lf 9003002018649834406084) (lf 9224479997138087886856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805189939383) (lf 9224480033421971603530) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1319071) (lf 9371927859933582409756) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 945844441561317384) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 120410684874907) (lf 9002704740385986658318) (lf 120410684874907) (lf 120410684874907)) (lf 1153061708849987774))) (node (node (node (lf 110511187370117) (lf 3178821) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686309) (lf 9298275998224501112872) (lf 11879686309) (lf 11879686309)) (node (lf 58829174317131) (lf 1125990077601628196) (lf 58829174317131) (lf 58829174317131)) (node (lf 1876133) (lf 9002920919765170602010) (lf 1876133) (lf 1876133))) (node (node (lf 6420178585566483398790) (lf 3195253) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058213) (lf 9298059835337991585850) (lf 12685058213) (lf 12685058213)) (node (lf 7583965257) (lf 9076437670186895654920) (lf 7583965257) (lf 7583965257)) (node (lf 16175145169) (lf 8560235097389424853030) (lf 16175145169) (lf 16175145169))) (node (node (lf 2080612379) (lf 8043681215233716191248) (lf 2080612379) (lf 2080612379)) (node (lf 12685107357) (lf 9150566961834990714964) (lf 12685107357) (lf 12685107357)) (node (lf 14430134471) (lf 9224065668171392303116) (lf 14430134471) (lf 14430134471)) (lf 113643749955257345633878072)) (node (node (lf 125905424130181) (lf 7600896314765679738910) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111478853765) (lf 882782497342234636) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241755165) (lf 8560036925811680657422) (lf 6241755165) (lf 6241755165)) (lf 3416479))) (node (node (node (lf 10403045515) (lf 3244363) (lf 10403045515) (lf 10403045515)) (node (lf 3288719399) (lf 9371783754641110941742) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 1157536168062566468) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098088) (lf 7748380198661611896868) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 114910844559503) (lf 3219847) (lf 114910844559503) (lf 114910844559503)) (node (lf 16577388711) (lf 9371927876426256826426) (lf 16577388711) (lf 16577388711)) (node (lf 5839167571) (lf 9076536749378697986056) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 9076707919149887209540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102815008776331) (lf 7379517368183718068248) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325111) (lf 9372081014206750490710) (lf 12819325111) (lf 12819325111)) (node (lf 14564384981) (lf 9076545758776975998988) (lf 14564384981) (lf 14564384981)) (lf 69827243696187)) (node (node (lf 100617059377319) (lf 8855419026968287068190) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167279687) (lf 738668412871671822) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523604055) (lf 9224263827654508593166) (lf 8523604055) (lf 8523604055)) (lf 3293455)))) (node (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 9150404808059149271080) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 1157532866709061658) (lf 57729796874309) (lf 57729796874309)) (node (lf 106390194915959185433296928) (lf 7748371185964799000602) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552835723) (lf 3490145) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 9372026949020989390894) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 1157562557281550418) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517093) (lf 9076707901557701165092) (lf 16980517093) (lf 16980517093))) (node (node (lf 116560313417880) (lf 1144046259834699888) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416524441) (lf 9371927884122838220872) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530437) (lf 8560199052099731406856) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975260727) (lf 9076843028238220197958) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960982613844549658) (lf 9371765730346996776988) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564833) (lf 725164211529007112) (lf 1564833) (lf 1564833)) (node (lf 67626072694811) (lf 9224317869750525509644) (lf 67626072694811) (lf 67626072694811)) (lf 14020102025499227422780))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 9371873823335123632168) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 1157562553523453978) (lf 114912455598217) (lf 114912455598217)) (node (lf 942187) (lf 8560172040397571784730) (lf 942187) (lf 942187))) (node (node (lf 1215997190170869775) (lf 3244399) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416622757) (lf 9371864823832450269238) (lf 12416622757) (lf 12416622757)) (node (lf 936862535504150670) (lf 9002641686692668473352) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523751503) (lf 9076680881059448520742) (lf 8523751503) (lf 8523751503))) (node (node (lf 117659959279750) (lf 8043537100045640073232) (lf 117659959279750) (lf 117659959279750)) (node (lf 2056379) (lf 9371909873022863589454) (lf 2056379) (lf 2056379)) (node (lf 65426781003847) (lf 7748272099076415275020) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117028512710705334) (lf 9076897078030818508882) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1351717) (lf 7379454321087469649950) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 1107974028146950152) (lf 1728707) (lf 1728707)) (node (lf 8191345281055680184474) (lf 7231862345302922264590) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056889))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611185293) (lf 7527172396562072010796) (lf 11611185293) (lf 11611185293)) (node (lf 1486246157188956235) (lf 891803996489564198) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16577798375) (lf 9002956948562189631514) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3211639) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 8043708259921224646714) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448521) (lf 7231817306008113594376) (lf 14027448521) (lf 14027448521)) (node (lf 8255348851) (lf 9003056034351061729318) (lf 8255348851) (lf 8255348851))) (node (node (lf 6107144219) (lf 8855364976076177129488) (lf 6107144219) (lf 6107144219)) (node (lf 16980091061) (lf 9298239993616737894484) (lf 16980091061) (lf 16980091061)) (node (lf 16577650887) (lf 7453223273088327909388) (lf 16577650887) (lf 16577650887)) (lf 9445854497302006923448)) (node (node (lf 810742502202318980) (lf 7896107270340352737310) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907840311429) (lf 1157533965281181708) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353243) (lf 7305793436785970806798) (lf 16980353243) (lf 16980353243)) (lf 3547567))) (node (node (node (lf 13624369291) (lf 3277139) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 9371846805035894243374) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432139) (lf 1157560357318737988) (lf 14027432139) (lf 14027432139)) (node (lf 128108608430249) (lf 9224119724561060380708) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388711) (lf 9372080998813587701818) (lf 16577388711) (lf 16577388711)) (node (lf 6107619411) (lf 7453232278088559411208) (lf 6107619411) (lf 6107619411)) (node (lf 139104933028021) (lf 9076743947946906239044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 981871590655615114) (lf 9371900836136794882072) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819292335) (lf 9372081016405773746266) (lf 12819292335) (lf 12819292335)) (node (lf 14564368585) (lf 8560172032700990390284) (lf 14564368585) (lf 14564368585)) (lf 114248139091603013227069530)) (node (node (lf 127004935774343) (lf 9372026940224896368670) (lf 127004935774343) (lf 127004935774343)) (node (lf 113812943986823) (lf 882794047180668942) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070927) (lf 9076707889463073259534) (lf 14967070927) (lf 14967070927)) (lf 3490065))))))
set_option maxRecDepth 524288 in
private def p34553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c34c8829105a1f343e888f511c61e14395858b0a72143a4eac7c30f8e2b3c55e85710f922b3426b87c50d5e1ac48358ad10f720ecc1d086f306960c2465087570d1a198c47388e918d61f5c3ec88ff11961e8436a85d904ee0a644cf8a71129a02a414480cb13a9418e3e1891320c619fe33f8648a0c71f0c48987c90f8a1ac4357906320d61f1c5678ad119421bcc5529069056d418e3e387c50c7218d43858649079e19fc831506b8f861f2456687c7159e19bc55e8671144219b448986390c6a0ecc1d782b7056641a432186550cae114c11b804d00b2082c123800ca0d31f243e283b3075e1ac40e6823f009a0164122800ca0cf23ac48150658fbe202a831c4490f8e1f141d983af0c921c3433481cd046d4186026905f80b2003282dc0771ed141660b08773187d415e229823f157a00fc5104c37994e31f465486e3157f0f2455bc64110ae297647988a493ab1f0c4898abf13aa01f40068c890f8618e431a8a5c93ab2afc64487c3122618e431a83b513aa40ec03c800d14bb004400f8bbd18fa112c20a8abc93ab30dc5f487c30c5e0ea41da819b133e18e41d989d5026e05640a48ab70206415c4a68079010a035c1208a5c957f2fa43e189130c7218bc1da83b30752416461b819b133e2afc0068079182240ec07f89d5129a056404280b7156e297482ac24114e12afe82c8be90f8618bc1d483b50336267c31c83b30006004400f810320ae25340438abf092612d406d828320a941660aa87c30f8a2b445c787b920b2267c2ec8351031a204c3ee89070f4141663e1819117d2416482f810720b625e282fc7c31226417603e800ca0b72fa43e18639076a0ecc1d78011003a2ef40819057129a00e45108235050640ba82cc029005e415e60887c30c720ed41d98bbd020203844a65055803a31ac3e183b3075e314c0088bbd046a083c510505386820ada828c49d1919413e32d8f90a09b01dc0c2504b85f21cea824c07100193e2e23b8f8aa08f010441387e391e61f8a7ecc8311fb20fda822c557207d410e019903ea0831f243e286ae82e717840b9819aa0430dec0bb81aa909b0a8c0e682348f7f1efc2b385ef0c3d1d562b387bf060a0dbc38d83970eaa4084426503f87761032819c4e52065172e2e5818ea07b189c261503b8742189c0d5503982e2003281bc1b906ae0ddc1db50358ca20792819c3cf089540a61dc84df0bfe40cc814863d08c615fc1f550338bb617741f5503190960e5a814c4df205218f24e3d031017602e44e3503193ba02dc53c502f846a08fc331820aa05b0ee41f4502b839a08fa814c42f0979409e1dd83ff0019409603880aaa0471f7c45150218fb223a22e5c61f101a240444c44f38b9613ca41dc901107513ce2f784f2a03f1e1c2e1501d837217ac054819a89e7158c279861f0a32226480dc9011105227e3ee889f0c3d242e486890aa0333aa42ce8ea0988b311462183b6a02f193c1f44bd1866e0bc415b468b8d161d825e7cbd1179e0eda62bcc5718b20eda80ac18f057a203c4758840a027198c32450118c961922807c35b05460eda806c2d1043a0792805c3b91fe54026165811a8fe71fcc47b88749f7319047dc81f0a00f030c802c7f510cd400e7a688749ff30d447fc500181863ffe41587f591c21fd27fec3bd08dd3fee19f82509ff31ef42ec8397031e212c7fbc90110193fd61cb88cd119e213a7f9c5290a193fc647088f89fdf01cc12f80aa9fdb24344454b4b8f921f143e18b510d822d2a513c6df0c81289631c83b50766029c07f4a238f921f1c5138a230cde28927e9cfd307e93fae44a886a9fd30b2c0f24fe783e207247f2cfa3104d2c0623b8b009fc700542948fe1829204727d6c06f1f592dbe3e487c716dd1f563ea88609fbf3dd41fa4fdd8faa20c27edc83107f23f663ea886c9faf23dc3f94fd58aae00cc09f4fd390d622544174fd1802a00327e7c01d00192b2e3e487c70ce619d45654b6f8ce619d45b74fcd802a3d827c7cf8f0c8121de47088769f971f544124fc9877a19227e3c7c90f8a2ba27e2c65f0cc2329c29f8c889f7f1f243e28fbe9f8704640064fc1804a0032440c895110121fe461887e9f7f09843584fbd806610220f7c1ef1f7719047dcc82911ee229a574c4830d5d2b9e3e387c515ce1bcc5744fb7842207227dac27903e93ece3e287c31f630cfc3c64faf88260fd27d6c01b00193eae00e81229f53190c3e487c70c7218d4330844b0d2d3e9e006824503cd3e96293870a9f4723cc40d4fa191e61faa7cfcf8508bd3e767a788769f371f1c3e2852b0e153e663918aa09f2f0be439e4f958e463e4e38d8b4e9f231f1c3e282cd0e193e3e4568f8708c13e364548f5e9f17117c7c4cf7107913e1e44a887a9f0b21ec32087d311593e0e629821119413e063e487c70f86296452886c114253dfe0378f7d805e00327bdc49d1ef311847bbc3f91eeb3d6443a4f7388be0f347b8c8731edf23cc42b4f6d8f8e1f0c2aa87389ed7156439c4f69805600327b3c7c70f8a3d96167870c9ec701bc7b0c02300193d7e36e86409ebb19041fc8f5b914e3d6647b88648f9f1f3c7abc8a90c8129a63e387c514d22a2c3798a8c9eab1f3441481f49ea72d1c3608b409ea3155c2874f4f91c222a27a6c8f710513d2e24e84609e931f1c3e287c30e7a1ce415786430e19) (ReplayFast.packedGroup 6 0x31f41e18b230892192c82050a98caa2b32853c149130942963e387c30c7218d41e083c308922c9a29ec34f0f4223fc48187d70fb22264442861f0a36129429e83f0a147155c28550a1828e418c0c7509f91ee237a7dec639076a0ecc7de8065012a031c07f50978f8e1f0c84b509d85ea0aca84dc2cf20d14266038903aa12f157c39c5095829204f2480c3b9120141fe82b842320fd424e03a800ca12319d452a508f8cb60792846c0310479422e3388a32a1131f1c3e2810b02121c3a4bdc6390c6a114c3e487c70f8626044c1908112f5421e01e8bbaa10b1f143e187c7170e1f245c286390c6a114c594866f00762eea841c7c70f8a1f0c5c3871b16ed4206337905718f641fe20a8c86a0fb1f243e386350c72112c34a87c3164e260c52c803f20ad41ee3e487c70d2a1f0c5c1898114aa2c8c33a803f17752b3e3e487c70c7218d41d983af046a112c331868c920314d4567483f8de60d2c15d8757107e240447350798fa20f2283bc44507cd1f463e881c8a0eb1f243e3866304521a3a839c10301fe3d8603c8f60a0df083c634501580722eea7cec0271667003c0064b319eb61902597c1b120292c0e2ba814685b7196c16d801d03cd2aa632887c90f8e198c110868e91eb19047ce845c83b7076c329904083b72aa415c87c50f921ad412987c30f8e2ccc59a8b310c7218d431781db0de22cbc83790410c86192c32a853720e61d143378b0308923db463f88f518a941ce628882518f541be3e287c904c21ad20edcaa90f8a1f2435a87c30f8e2ccc598906f03b61aba554c7c50f921ad43e187c716662cd45988aa920d21bcc130906ea0e300b4006506f8f8a1f2435a825318a641043258655194231f4337867120db0f24835c7d1038d41a63e387c50ca61c32831c80d1202200a34bc7db11991a5634b86430d29415e5d88bad08262eea82ac3b3075e08dc11e80131ec1406e3e487c703b6073434b4acf8cb22b3600f83ea959300cc0064ac78c9a1f1c3e2870a958b005c0064abd83362a9603f800c933f03cc3fd89798fb22536402814492270274006474987ee18761e585419ede218a10cc7c30f8e2b3c3e28ad112261f2431c86350c5e41ac10c86430caa192c329873b171a328c65087490de21bcc3a38ac5154a046408b8111133e0adc4bc85d906a218745dd814710061f5c406818f0106150455e844900520034122808109261ad22a0c7c50f862b4410c86550c6a194c31787c7159e192c8358ca10de22b143798aa5022e267c2ec83510f72190c39d8ca30e8e1d245c6811112f218740a388030fae23fc3cf880d031a201c3ed886f100a1f6444d85370f922b3426b84290c3e15042cc8ac70a0e2b2230ec7c30f8a2b443e38acf0432192c835865319421bc456286f3154a195431a811112f2195c31c83b3075e00dc82b4219a0d61f0c3e38acf0f922b343e28ad10f7218d431786b10d5e086430e86170c3615b42b88575158a2af44bc83cf0a6e1ba4085899f06a21e8447f81490fae20cc464894d11db0a6436a461d84321f243e286af0f861f1c5678ad10f7218d431786270c3a1ba437886f3158a2a9429b8111022e120c4bc899f036617641a888ed0fae203447f818d0f3e05542df8ac9186f167c510c5a1191d23b63e187c7159e0c3c0d988030285187683587c30f8e2b3c3e48acd0f8a2b443dc8639076a0ecc30e899f036217641a8828f0f420e54186830f11fe241c51089790fae1f7446488130daa063c26b84db01062af44a68061020518763e487c50d5e1ac483587c30f8e2b3c56687b90c3a1d5c47388e911de1f5c3ec87dd11fe232c40488ed12f206cc0a38037106625344eac29909b61b52476c7c50f862b443dc810b02122b1455285d1106b0d2c3d0461d861e0c244bc810915490a3e1a885d90eae1e84473890111fd08663e187c7159e0a3c510830d09e21f243e286af0d6241ac56887b914e22b144ea88ed20361d5c3798aa504321874419894d007204444bc48338c720ed41d98c368c3b1f243e38bbb0a523ea434742198f861f2456682970f8e2b3c186906b0f7200dc10c8833106a1f643ed88cb100e1b5430e84d709b6051c55e894d00ba25e280dc7b90f8a1f0c56887c7159e41ac278828f14420c3453889d5158a1f2456682970d5e244c31c86350c36159c2b886d5158e2af446583cf0fb219244198401043200dc22548ed8f861f2456682970f8e2b3c18687c50d5e1ac483587b90c720ed41d988e911da1f643ed88cb106a1b5410c84db006e253461bc0a7020529c6378856d0ba21d5c28d901b11cd275614787c90f8a1abc23886b104a641ac3e187c7159e2b4456289d50a5614a46508c7b0de6209641283cc93ab1f0c56287c7159e11c43e28ad10f921a3c32f8697081e0f3c4ea82b90de61c347d98ca90d3230da4eac8f51f363ecc63e8c810d32289c45287cb1036072a47ac3c5104b21847e581ca851f3e6c14747d59fca07ca3e8c8230f9b225442f428f8f861f1c5679063157a15c43e48acd09ae08343e286af08e21ac4129906b15a2244c4ea8aa5039a192415b83250f9a1bc45628529022225e41478c5118f6071441287d507990a3e3e287c30f8e2b3c18781b30f921ac48358acd0f720ebc331884d006e051c40287d911961b5414790548f9b3284331865f18d6329c7d98ca903e6)) (q (ReplayFast.packedGroup 6 0x2c8a1c9c3af076608f431a8639089600043e387c50f861c3c0f28bbd194231f46448c6b18a6083c2098a32852715b437885110f921f1c3e187b9075e19b4563868d0d2a29c47e2884d107e2aba0d0c6350c72112c00087c90f8e04840d0869520362b3a0d0c6350c72112c3e1897b019a41ec8408959009628ca066c3b3075e40aa025c671202901263e487c5019901160cf81c50ba214443e487c70f862e0c1c98045130615bc0248001023a048402581a10106122405480a5032229944b48293092e1f1c3e187b90c72189c1da903b097a28045a785fb0172187c077817f1139068602580070f8e1f0c49087b90c7218bc1da83b30752124c0cd8155092e133407f846f169e25a40b7817514022bf42fd80b906d6187c0d084f3112d133631c903c892f001c3e387c312421f243e283af004600b483e9055109a033632586b080971f0c3e387c9170618e41da83b3099a136c24b8b4f12d2122406680fe80930714025801100921f0c3e389210a2218e4317851989260d3e31783b507522af408e404b8f861f1c4c187c90a221f1431c8635076a0ecc225907d164e012408189690076415c3258ac70d622b3c5de901b069d01263e387c31242071400b89130a220472022c3930f8e1f0c490819f038a174431c862f076a14744dd83510a321bdc559810d008a00340258a0102920124249809f01324094037903a8ad701fc249404b8f8e1f0c31c862f076a0ecc02580370ad6124c03f861508ca01ec5f88b4f01fe02e44b4456b8f861f1c3e48b830106027c04c818f14ca25a4408829309b603cc0bfc7db0ff9012e3e187c70f922e0c3dc86390c6a18bc313844b164e15ac26b80490926020c03785cb097a17ec5a740498f8e1f0c31a863908962c9c03f8615183e308c20a8ba0808b1f1c3e189bb0f922e0c3dc86390c6a0494500804508962c9c096856b09ae2dd42fc85cb0106012402540458f861f1c0928a01000e26ec31c8627004601145a784bd08c612240bf804a809318e43178493000e1f1c3e1819d009205fc2318b4e809718e4317849308aa1f1c3e18125140201245a7846316fa056c2f98c1f031a145c40a85a30fbe224a024c7c70f8618e431a83b5076601142258103164e25a4096802b01722dd41f78c04808b1f0c3e387c917060114011804b009225a45938a590d2a02e43398c0e8a331f1c3e181c5033e14744dd8351072624842e885110f7218e431787a1120e1f74409818f031a020c24985f1021a1854006909b0a3118560aa87c70f860ed4233807b16fa40ec0ad8a008be31f1c3e287c30c7218d43878c7d1912048c008844b177a1054593451d8f8e1f0c49086390c5e0ed41d481072112042455986f70a32003404e849300fe066a28ccc8918fa18e431a85190096112a28cc7c90f8e1f0c593841508262ef465080490d290e4e3e387c3036206cc4dd8983211204245c7834f8dee2aca0cfc1c50a221f1c3e18639076a0ecc1dc801f0caa123c1f48393033e06cc0da898312d20174081419f8f8e1f0c1c9801f0772144432a83e9038a123c1a786130c36158c2b78b75130614640aa87c30f8e1f245c187b90c7218d41da83b3029204bc094810308a2086450089690cda0dc40cf45198f860e4c3e3834f0ac62dd42b789830c36184c3e48b83003e0ee4288865507d2071424784830ba21ee431c86350c5e189c1da83b30752066c4dd83510a3216fc2e187630f3e23fc3eb88c91fc6040c22889690cda23b228cc7c70f862df43e187c70f922e0c3dc86390c6a0ed41d98149025e04a40818451043228044b4866d06e2056c0cfc2990daa067c46384f3921a205a1a7c7c70f860e4c3e48b83038a120c00f83c1077217443dc86390c4e0d3c28e84f30f36187a279c1c507720f0400f848307260d3c288848f0c5e0ed41d486150a32066c27945198f8e1f0c31c86270a322df42f88a010bf6220e25d8b4e8be305e40b7800d024a047228cc7c70f8618e431385f10be62d3c50084bd01a6034400644f38ba21f1c3e187b90c5e189c2798b7d0b7e170c27887630a321e7c833888489e714443e387c30f7213cc2f98b7514021fae094811c8f37133426d8497169e25a425e80c7001914762e887c70f861ee43178627112e226444d87e10fae1f6440b880d110623fc402851d0a321e7c37b84f10ec62acc2de8b7d0ee6167c2cd859315fa063461389bb02da04245008983033e0e340a1434f8f8e1f0c2e887b907520e2c1a88347069e26ec57e8a65203a05540ba816d20722df450085f3092e187c44b87e1102e067a24bc7c30f8e1f245c186390c4e133426d8b4f12d2033425e43938caa07142478483078211c42e887b90de215b428e8883110a1f5c3ec889912061e843cd839306a20d3c7b387b91912324c5f4869d092e117443987cb0fd6024a24bc4970936187a0e2c511038a42961dc90a8838b42ac3e287c90d6a426c0ed87c30c7218d41d983af2082191432b864b089207143788c7d19420f0c3388a33046e08fc01380110f8a1f2435a826717d211dc64986ed810200320e2c6390c6a112412987c70f8a1f0c1d983af07520e848528b2718ea31f463d8c450ce61bb437b841d038a29645d6881b046e00443e58027114a003432082450f1a2bf43b88c80a157426c0ed85110f921f1c3e186390c6a247c5c186f12152) (ReplayFast.packedGroup 6 0x3b40158639076a0ecc012810081db00943e187c912ce03ac4c0803301da2c8c01d802b173a2ec43e487c30c72189c26184a9169903b601580330c6a18e42258125207a03b43e187c912ce1f1c5c180eb130215d40d980830f8a2e143dc8b4d09e62a7c05d828d180a03bc252849d0ffa301c3ed8485113a076c2ea861e89e70ecc1d084cd83f20a22076c7c30f92259c003800101d626040d9808314aa00e414a802520f613343ec87fb01e603b426780b5169a409c09244cd80721f0c3e387c917060c3c2ba81b3129911965b08117156106be3298f9a825b1f7444341258f861f2431c83b3076a04044b386350c4e133c26c84d5169a2c8c0ed84bd090a112a075c0830f8a1f0c3e48b850f8e2e0c3dc8639076a0ecc2328125004a04ac096802b021627fc10c873d16e204044dc81af060a0dc42b385f90e36259c2ec83511ff2172c0758bc088cb020c00b87c90f861f145c2891f0f7200341ba89b9036217641a881a110261f7448387a108371f143e187c9170a1f1c5c186f10de62d840888ab087271f7c423410b8f8a1f0c3e48b850f8e2e0c085908916c21bc43e187c70f922e0c095812d04321cf45b8871b194d0dd63e287c9013a026c35a434b8f921f0c31c862f076a0ecc1d4849308ce01ec03f846516f603fc0cd903b169a259c4dc89ff0172056c5f8419f91de032e45088088193104c63f853f18f1027e3e487c70c7218d404f844b0192192c34a804904c22b3a064c6350c72027c225909b008a1f243e387c3076a0ecc02d891716462c9c587819f171a32843798aa7022e044408c89a912f60c3c1a58a33052e012c4ac81030202020c0378ff9001a032406589e306ea29fa1a5c09f00b618d431c844b0f861f1c593909b033e32843798aa70f921f141d983af047e0334147c6570d61067e317809f213618d43e186390896016c3e38b27122e1f243e283b3075e125c11f823d003a195c0cf86af0d6220cc066827112b22a9c24986f317d20384608807b20e1067e3e387c3164e2ef437982cb154d027e3e487c70f8618e431a83b507660ebc1dc801f0caa027c22883e707d2120c24785290206067c5c18b2712d207ec52c823d051e0d2c5d887c70f8618e4313839311050d2e3e387c30c5e189c20e8bdf190a320c0708031180a003403b85bf184616745be428f875e0ecc3e387c30f922e0c31c863508a22c9c1da810312d207ec52c823d053206d426b87b90c5e189c6438bbb19322f9436a841b01c200ec46488cd181e260c3eb87db005a0444085880d113a003455989bb00ee0d2c2ec818d0b7e187c2ca8b7c83f719cc843419f8caa007c1dc86390c6a027c22883e70906189c25d909b013e18e431a84510caa007c1dc83e907660ed41f3848f02060a3c24187c90f8e1f0c1d7819f047a0e442668b230d8629fc0fd81f709e6127464487450e76322a279c7c70f86324c3a2873b192913363e487c30cde259c1c987c90f8632245d886f300762ac408889808727107424e8bb48723321c24e8c90851f1f243e18b09169a258c3378bbb194200ec379897d02222aaa0cfc6390c6a11443e18497190e2eec648849d161228fc01e8962813f19543e487c707660ebc04f868d0d2a198c7df8234813f195402287c90f8e1f143e18635013e067c5b2409f8cda01143e487c30f7218e431a83b50766027c14781db091e40cc0818b6116a625940da84db05321b5446488cb119a1f5c3ec87db11fe2014474884f07262ab41c884f3099a0c3c182897f025e0862266c7c30f72050c26644f38f861ee42ba874f099b25fc0848129025e26bc4f9821906a20dc41cb43918f861ee41c98aad09e61e841c883510eae26bc2ba84cc89e71f0c3dc86170bb21d5c4d7830f099b04244bf43938de60c2405486170ead0a3e32a87c90f8a11c435741c585fe1cea0d0c351031d027e022866d0caa1f243e28635013e067e81986ae813f14e41dc87c90f8a1f0c3dc86390c5e189c1da83b316c242a4241848f020625940da84db05321b5446488cd0fae1f6c406889d013e2d6c28585bd0b7e1e340aa8175135e17641a8818c81531bcc41a409f8b9a1efa02dd07f20ae31d420e8c7a808b1f1c3e28511038a067c02286f10342016c14786350c72112c3e487c307660ebc5de8c7d19121054591809f015228cc11f828b8c962b3a054c7c90f8e083433886951941027e3e18917003a195c054800c80b70684022856d0de2067c0e284710a221f0c31c86350022027c2248293171e328463e8c89092e104c48b800d00b6314c32b80a9859618e431783a90246079c054856b2039016e3e187c91646083400885d10a221ee41e4885710be1f2c3e98863104607240e382b90a7a048426d805b12b1027e3258f670c96004423887c90f8a18e43178c7d19120a2c32386b10292003404f8518851741d46358b8f0cda1f243e3868d0d1e103c106822f18a60f2442b885f0f961f4c4138863104607cc0f883f70392071c145834b0ea9068601280450de2067c28886390c6a0ecc1d7844b034201241498ca1211a125a149c7c70f8a0a3e329870a834318e41d983b5005604040cf8635089601142b686f1038a14443e187b9075e1aac0d08031025a04ac10c8305052608f41c98109092e321c63d8bbb051e10544d444978f921f0c24b866f2121125e3e487c32116))) (q (q (ReplayFast.packedGroup 6 0x130c266853d8f8a1f0c5a880470d862a8a267c7c30f8a18e41d983b5020225ac02387c7170e0ffc594866f0002248c6078bbb03f6016c070865d07ce12145f243ff87fe1f0c3e284cf16a1146646884d991421ffa267c7c50f86011c1d983a10d862a8c018828887ff18e431383ff0985132e14c84db01dd12960d9814488cb0264006404b92d6012c52d441b861a0c3c52d840d80c226121cac01100190e3e086800c86eb197c32443718172280a0fdc0470f8a1f0c31c863507660ebc11f845114b607ec594436b80e22b121a5c01f00190af62ab8138852b0eec00a843307cd0a4e32c853c833f06cc18785750286067c3ab428d9142204a0d0c3bb0c7218d42068407031b1984229416f8f921f1c330868e82cf069414440cd819a26dc4d28167131d033606689db02b62bda08cc2cf0569042e3e287c30c5e189c3c685c281d71f243e286530d61034e7fa86d4819b05840ac89fc81531f0c4ce87c50f862a8c54d905914ed027e0b08c3e808f426c04f8025075203ac31783b50f861f2402389b9013e0044069819b0f8a2e1448f800d207205cc57d8b7b0ee61e44654409f81a603ac04f80cd17d1027e05480eb0f861f2402389b90f8a2e1448f87c702160464387853506962b2404f41198f861f2402389b9022e0a4a085c7c70f8a044c08a870e819b02a43e187c90c720ecc1da80eb0206259c069862f0752011c4dc819b123e18d45de80e1182201dc066898100762c8c0858001003e124c22584b508de05bc06c410b8f861f241da80eb0c5e0ea402389b9033601dc48f8f68819b1f0c3e480471372247c06640a98f861f2431c83b3076a03ac081896701a618bc1d480471372066c48f909b177a2fa40708c11015201dc52a803913020336083810b001902a607587c30f92426c0698be90f8a2e140548b23019a027a069c7c30f92011c4dc87c5170a1f1c5c186f10de61192066c7c30f9218e41d983b501d6040c4b3862f0752011c4dc819b123e2ef401d80e11302304408380771ef902a63e187c90c720ecc1da80eb0206259c05483a90c5e011c4dc909b03361f145c2891f0f8e2e0c31a80cd15621bcc5de8be901c2304403b809f005e003400f80d308a5038e00e8f68819b0334069c683208102a63e487c50d69011e3e287c30f922e141a885d90362247c3e38b830f7218d431780e30fae203447f82bd01521e843cf8ab10dd21bc45b0841b023206344c081550aea0c3c0a18801100a1f843ec888b1136068453186ab051a003414a8fc70a6e13c406984630a0e2d345b885f50c3e150c26784cb07da259c5918047013d034e15e87c50f861f245c2835101c61f5c47f85d90f721e7c3e38b8301522ac43d086f116c206c4406818d052a046448f81550342298c146800d076a2dec237815b13fe034c81d429582aa1d8c07587c90f8618e431786270926170c2948c3716f50a363b187c50f861f245c2862f0c4e0204122828c83431f143e187c9170a17640d880e30fae20343dc87c7170623fc0548ab106a21e840d086f116c20464075891f0c720ed41d9808505290af60ed80e30fae23fc40687c50f861f245c283510bb206c4075891f0f8e2e0c3dc8639076a0ecc05487a115621bc45b081190342021c14ad07312cd0a3657d85c30519068e32e83e881db01ec00640e986a21764072c1b1031d038e3e187c903621f1c5c1880301c626042ba830f0285038e07587c30f9218e41da83b301c6259c0a4810281c71f0c3e387c917060af45b88567113220643e28b850bb206c407587b901c60e341828219024e05244ff85f90c3e068c07480e51729038e47387c30f92038c55887c717060af45b8856701da212c3e28b8506a206c43dc839708361d4c38d8219024e27fc1b582af15f503b63e487c3072a0a541488a5514c61f0c3e387c917061ee420d814901da1d5a15ec7c30f92038c55888e710961f145c28351036203ac3e38b830f7218e41da83b3025204bc4ff8219060a0dc41cb841b029204440818b6112ce15b414a82910eae295453180ed8cda0332073c2430019038e425881910061f143e187c9170a0d440d880eb0f8e2e0c3dc8639076a0ecc18480ed13020af4309856716e204a409789ff04320dc41cb81a3016a03fc4b380e70f921f0c1c780e3034604a44ff40e78f861f243e38b83057a15c4591856716e2184c40180ed13020c2442588190f8a2e141a881b101d61ee4094812f13fe08641b8839703460a540738a5500c22e5215ec7c30f8e1f245c183090f8a2e1437987b911ce1d5c40180ed130222641ba866d0f861f1c3e48b8306121f145c286f305720d442ec81b1030e03ac48f87b90c7218bc31383b507660ebc0a4810312ce021c0ed85191646125c26c823d047e187c01881bf003a3eac00682bd0696210429487d9101e240c0c6879d02aa166425245198c7218d4229801f079e048a1bac66d0f861f1c3e48b8306121f145c286f306a2176407583b3075e2cbc0a481bf172a08fc10a8a5481db0c240d88575028503ae3e287c30f922e143e38b83010603ac4c081b30aea0c3c28c87c30f92005c076891f06ea00322cac7c70f86199c0e2456b8366428229ec7c70f8a3e9228ec8eb100913ce2798ac48a3326e42ec81a120c6050a279c3b500de4262252c7630b822dea146c77316f50496327868c81db) (ReplayFast.packedGroup 6 0xa2c01d897885171f0c3e2863907660ed40a3810312d60494842866d008e1ee410bc8cb13a9051e02480790f8a1f0c4918017028d07ee7ec81f2824b04943e287c31246007c0a3c00d00560122092c0790091025e32a83e880bb0a0c128404b85964272024c7c50f861f1c5c3804707660ebc024805b0096017404b8c0f0cde19c45948a5b086608fa04bc7c90f8e1984218812480bb012c024909b0f8a1f0c3e38b87076a18e41d9805d022a03c404b896b020200dc21d8216822b19947b6409780962e2c02387b90cda051c08a80970106132c28c89d4822b144402d804b17f230043e287c30022005c0878115173a2f244c289bd007600e4042906b0795051e02e80490f8a1f0c49190a280bb012c600909b18221f143e186350c5e017460640978f8a1f0c04b8a0307fe248c006804b17921f143e183b50c7218bc1d4807d03362fc44de815b010e2dfc59a84670925025e1ff87c50f86248c1da8627074241740d5404b80920ffc3e287c312461f1c1da86390c4e0ecc1d081fb009610ec080896b012e051c0d58129024e2b4439e9083178203841b58bea828f016c02481fb009610ec1d783b3028e08d40b7c64b02dd062e00b816d80e600320a3c7c50f86280c0fd80490c720ecc1da804b087604044b580b916a20fec1ff80a585ea04fa04bc05b075e0ecc02481fb009610ec3e187c5130a18e41da810112d610c405280970072296c11a81e901c21f1c5c38575061e06d41ff862707420bd40a18ad1026e200440281ab121a23ac0aa8845101e0b841c5836703162bfc0b689bc814b1f143e187c7170e26142ba830f009207ec025843b0c720ecc1da810112d606d433083ed07fe189c1d084f10aae41140a18b77027220040d5890d1116150c2f78b7f0b6e130202cc0170241012e0fd87c50f861f1c5c38047009619c452d83ff00b60ecc1d7823f00b21f0c3e28061046e248c1da86270742003417a813700fa06aa025c1fb00b61f143e183b3075e3144025898502922eec11f80a520de296a025c7c50f861f1c5c385750095029602d909b194201241ff87c50f861f1c5c383b3075e19a42ca82f5194608243a3823f081a012e0258037014a051a025c05b0f8a1f0c3e38b87008e0ed431c83b3075e040411f804a828f1f143e187c7170e0c3c5c680470f722eec0a382971012228446886d483f701241f687c50f861f1c5c380471652135c337857103f610a443788cf100e085c5c6828b130a0c3c0a3428b8f861f1402387c7170e2ca433781fb042e05245dd42178f8e1f2402486610d1a193c3e287c312460ffc205909b0c6a18bc2ab80970a6e00440a4811d1f7a00320fdc7c50f862ca402d80490f8e1f241da863907660ebc01b810112d600f452d823f0cc20516325868c81e3304460787451825025e5d6909b177a1f143e186350c5e2ee402ec5370a2e2d9a02dc6571f7d012602e83b30f861f1431c83b5009204044b58627098614f402d81fb0c9e025c1ff89230f92003412186b080bb18e4024863500ba03c4228405d80ba1f0c3e2863907660ed4024810112d61f1c5c38047165219bc0788c0f177603845f2405b8f861f1431c83b3076a0124080896b0c6a112c02f8b2900b603c65548144812f1f0c3e2863907660ed4024810112d6007c00e805f8c6a18e422587c90f8e07ec145869480bb0ffc3e287c3124601742798a0280bb0ffc3e287c31246005c84987c50f8618e41d983b5009204044b58627097a2d4405c8c07093a3012024c7c50f861f1c5c38047006e012433786711652296c14b806100be26144b581b3061e15d426d899f0106011c3e187c50f8e2e1c024866f165219c452d805f12d6136c03089850aea0c3c0d980590c7218d43368449052e00dc1ff8923076a18bc31383a9028e201447587fb01e20174006811d069e066c25e816b06e22d4202ec0830f8a1f0c49183b50c5e0ea41e78b35010e26f482e819a80931f143e187c7170e012420d8049052e02943e187c500ba25ac0da8037012e228421588d310aa20e440487c7170e085c52d806116062612215c0470f721b5210bc21703d20512053c64b0d1d025e3e187c5009210ac14b80370f8e2e1c41b814503d208a452d830d042d0176024803707fe1f143e187c7170e0ed431c83b300a603fc02f805d14b6261418687c30f8a029c59a87c7170e15d40418923001a025404b89bd14ce175c25340a78f8a1f0c4918464814b00dc3e287c30f8e2e1c02383b50c720ecc30d861909b6134c4b58b3501fe017c02e80a7014a020c52d898514ce26f418684a7869a15aa215cc0f0856321a14bc0470f8a1f0c14b829914b6017c4b540498f8a1f0c02490a688571f143e186390c4e12a426741458c72189c1d983a1099901263e287c307fe248c0a080490f8a1f0c3e38b870f720c3c5948571006e06cc0a2804709ae202c42a88710852228c31c8627181e10ac30f84a7099f130c5a8442b808e1f143e18b2909ae00dc3e38b870ae206cc187814510162154438842b02820ffc49183b50c720ecc0088065001a03fc04c8075166a11d4648404980220194006863907660ed407f809700910ffe01283fe899b130c144853c87ff00cc02387c50f861f1c5c383ff165219bc31c8627099a303c64384cf192212f424f8b50899b18e41d983ff0f921f1c31383a10d2a)) (q (ReplayFast.packedGroup 6 0x224e33581db0c8e0ecc1d7802b001a007c00e8011112520de3e1883691a714fc7ae48718f921f0c64a8c9d093a166c43848d1842228b2406c80d1875233664f8105187d232e34c86e30f561f3a463cf4d10b122f637187ab0f0922ae19e85c291472adc1e64893846a3ea2445c2410d61221e2319040910730cc648886f8d3a1684230484583b618e4317862707660e8460a8bfd180a211432f82890986303c128833d17e2220c2c5888710de1702443c3250d32197c60787c90f8e1f0c39e8f4905ba304436f8641114e22a447b88e110ca20a447c81f503e61e1425386c107ea221633a8b4890df190c3e387c50a0e21bc38586df1821220e0ed86470f921f0c2378c07093a1684438cf53150d21be29c81db04a20c9434c87c90f8e162c32088a7115223dc4708865105223e41fc83f70f0a129c35f8a9d0cea07c2422cc05182a1f0c31c862707660e84609884510de303429f828909861eac3b784a7152d186e3e287c30c362baa437cc15108a304c37181db0c8e0ecc1d0850f0b160a2412886990f560c943e7c7850f9e23e2425c111027521166098c0503b6191c3e186390c6a189c1d983a10ac20a2426182510d321eac192884508de301c24e8b47067a16845f848458dc6190c3e387c50b16141c3c2870b11f2304447088a9144d210634c8f5c907f1f243e38b1b16f219d452547ff8f921f1c3ff48398422071a41bcc6718361eac29f859f16d920d647088bf0da120ce0ed86470b16166c2378c0690332d3c54586c116911dbe3e487c30ede2a1240bc5590e79205656087191675201617a88048f231f243c848058c8e076c00683b3075e0acc10281d31009204e64c880f820a30ca406c10519390146323802d03b600341d983af01b60bd4159820503a60144817480b85ea3f0c1594809892e1f243e385ef0ed6288c57c867515a517be3e487c70f8a17ba403c7c90f8a07ac3608a530ed2292a3c8ca4516de2c4a24bc7c70f86011c24b87910ce62c9a402c011205d1f863e487c70fc1200e338867314f920063e287c3142e28543b48a0e8fff2a74508867514f51ff63e387c3008e2dd43388a48820f0694015800d02fa041c09c47fb8dce32723f0ca95141a19c454947df85f20ada3bcc2f5056d1dc63b8877900911f7645586408fb31f243e387d915962ae43388aba8fb731540098bc08fb31f243e38a1d143e19bc50d47d7802a3f023e9cfbb03e51f2e0098fc08be317c415a47bf8c8e076c086c00d0566043409b47a1864a0ada3cdca3b147a19bc51447918f8e1f0c24b8a5888531f1c3e184288eef1f243e38a8b151219bc53c476f967e1b0459c442988521dbc38c871714d91dbe3e187c70852086438d8a968eaf00ac0d280dc8eab21d4368875391ee22f23a7cfdb03e91d1e3378a468c372dac3b58b6c8bf3076c32385f88c333eec0fa4615915e19022fdc8a70c8117e615a85f38056069400685f1822605f22f7cb8114a619d459045d583b6191c31c863508923f3422845d18ef61dcc02445cd83b606940c245a38032078a2b8c7770ede01222b5c519168e1dac5a24567801e3f0229ec47108bd14663e287c315be2b8c3b48ae089e71afc4a380b91399135e35f8a9889a7104c1e444cf843e078a04fc09f094f1b243618046813f1f2405486bf14ea266c3bd809e83b71f0c3e28fb1010218bc03e86270b860ed403c903b075201cc0cd83b30c7203fc3e183a10982076c6138c97180e129c1238289019a199c3d58c94894f1f243e184a7099e318c13c8947128a1afc4a444cf8f8619a43338c83192a12a43d58962894f1f243e184a7017202ec4e686bf139d076e040862f00fa189c2e1807903b6128c266c7c307660e845f88c15093a168460286690cca0a2460987ab0997011c3618a9a83b7020431380790c721304040862f00fa189c2e183b500f240ec1d4807303360ecc31c80ff03b6305461f84cb0486091423384a7129e056449844cb8c861f243e286b0894f119c05b899902b62a1a233c7c90f8627bc4f586c11391076e039808100fa191c23385a10b3630bc7f985a1179a1f1431c862f0926307c23b81db0ed22cb2233c7c90f8a1f0c5a08b45168e1b043b58a87048e2b7a232c6411eb60fd2227ca7916121b04582406d938e254a035c06d000201aa226c2a501fd10ae30087b6885329bc7cc8a9488371b343388726881b0bcc15b837b026d0ffe27782ad02010fa62268633089d0e3e27285dd0c790e2e27680fe86e31c242f287a6869f1f1418e86ff0eb90c261a8879e85c300543279076852f19541f3428b8caa0faa10bc5790c0a137c31e418f8786134423d41478056035a094c01d206904960da80870bae063a02fc3bf0a561432024c04900be008c03c87c50f86248c1ca405f8f8a1f0c3e38b87076a18e41d98147020625ac0da805f130a0c3c2ba828b11d620140a1405f8c7218d4092805f08a619b4024802b0f861f141d983b5028e040c4b580790f8e2e1c49180470f720e3c55a800d0612043c5b3856d0dea1d5c47488eb042d017e024802b0f861f1431c83b3076a051c081896b00f2049484d87c7170e248c02387c9075e2ca43378297130a0e3c55a800d003a043c02f8b670dea328401580790d2a08d43308283081604a406b42978f8a1f0c3e38b870ae218e41d983b5028e040c4b581b5061e) (q (ReplayFast.packedGroup 6 0x285a078c051016a03c433483a107660a2433081db0c8e0ebc126844f046e08f40e7888490631f1c3e184a704f231a46378c730f56011c5a78671147d113e22781db00a202d4078866907420ecc14482510cca198431786271f660cf42e08ffd0bf209e443884a31922325c64a87ab122e224a2fccc6918de319c6318c730b361eac449444f83b6014405a80f10cd20e841d9828904a2093433086470c860ebc1fe8405089e08dc0e681cf1f4d113e0ed8051016a03c433483a107660a24128844f0a72199433086430f8e1f142fc82790ffe328c21482dd055e07d47d9870d1062329465088490d3222bc51345f998d231bc24b87ab1ff631ca227c051016a03c433483a107660a2433081db0c8e190c1d7824d04a2113c11b823d039a073c0148fa6889f113c24a81db00a202d4078866907420ecc14486610c8e20dc20084a709461ffc648846f01e219a47d985f8906f113c02880b501e219a41d083b305121f243e184a7106d113e0ed80f10cd20ecc3308647075e113c4a6c237047a251e009888580520032227c051016a03c433483a107660a2433286610f8625343b78401089e31a46518279128e2a3a227c44f0f921f1c4428496929b014405a866907420ecc14486650cc21f0c1fe8403099a31a46518279152e251e3d58fb3194924c6013800c910b1e6c4428776924712a4643492193ce02dc4ad488b8f921f1c3e287c315ba2ce459f8b3b167a28dc338876b1949205640a8b3e8bab015411f40f181e2076c2ea8fb30c4e03c4333863900a202d426181db0c861f243e2862f067a17047fe88331242222c31a86270ac21f143e1876f151e2a3454387690b992486313862f0b8218d42b087c90f8609d43b785cd122e3d4a3ffc7c70ffd247e05a83a107660a24313863909861f243e38c691006113c24b879b110b1b04442479b8f921f1c3cd49138e3232b22e6cc8d0b9a32b2405c80b18dd237e6438ca30a7e3262401c4a918c11f2e313863900a202d426181db0c8e1f143e1846f10662a3c5468a8714d21da465440f180a202d41d083b301e20a2431386390986197c0ed862f1f66094419e85c11ffa20cc3e5880310e3189c31785c10f921f1c5448a8b150e282448b86711949200e313862f0b8218e405a84c30f921f0c13c8c6118ce31cc25489131ea51ffe3ff8803142619bc50340f181e2322c02880b503b618e4317862707660e847d98cad09860a24128833d0b823ff443848878f8a1f0c3178627167e2cf447f876b0b820cf456e483795261afc54b480b98c214fc63347cb83b6191c1d983af046e1f2c11e44cd8f8e133440540f180b603c2419c4a30952320a40fc2cb0569203616582b281e30ecc02880b507420a24078479183ea20a447b881d03951d1e0c181850262044c00645cd8a7e327a078c6350c4e158402880b503b6191c3e487c7076a0ecc1d782511ff60cf481d80f105ba0abc33585cd081e1a5411a80251f82015409c45cd8c4e18bc2e081db0c72014405a84c31ffa1f1432187c70e1a17346308c83191209e42518a688b9b189c31785c10c6a158402884a9119a20dc13c88ec899b1f1c3c88b6f0e8d03c6313862f03b63fec128833d0b8218d42b08051085209e4630883718e501463e287c31f62133433386630c861f243e387c500a2305460986990dc61eac358805b04a62fe440286410572229c38682b311ee03c416e88df0e4d014626686690c8618e4313828300a212ec44385cc90171e4458a86711455173626681db0c8e1734016880b0a1920160e5864114ba206a2e6c4cd03b618bc31385cd0b820cf42eac25104020ada2e6c4cd0cce19a431a86270ac21f0c31c85cd182a30142618c13181a20cc3d5853f16d917362668283005a2012266c7c50f863ec42ea866103b6191c31c86350c5e189c26685f90b9a170c48f880d103e305248fc4cd0c5e189c2ea85cd0b8617e4332866103b6191c31c86351826207e01784b5001a11ac2ab850b080e0f74407c01108a5203634c84cd0c5e189c2ea85cd0b8617e42c5866103b60ecc1d086e30f5620345fe8289181e09341288253064a1e1402d88f917f22384108881f038d20360ed8647005e12d4006846b0aae142c1ee8011034117360ed83b3074217322fcc1db0c5e189c1d983a10b82173619e82510bf20a22266c5d50c8e3d442ea86650b9a19840ed87c70f8613347fe83fd096a30546078c13181a2fc43d5859f008e2df43378b1e899b173446685d50cca1734266880c8b9b076c1d983a1067a09442e68288899b1eac2ea866103b6191c48b84cd20aa203c4498c98899b1f0c31c86270982301c2668b46901f1eac33081db0c8e4154449880e922f244c5108c2e9227167c2cd8c2691271f1c3e1804716fa19c452748458f8e1f0c3d5871b16f917563e287c31f62211444985d5121b0cf43ef480791d2219a2eac8450baa224c2ac890c9003125c40387d88bab189c31785c11126233432f85d50c8e076c82a86430f921f144868737056e222c400483f8eea1d945a248018f8e204c41f880110061ffa41fc4970fb21b04403883f18ce167c60d490d8f8e1f0c7cb444f8f921f0c22748ff8f8a1f0c59e8b3f0ed22cda477c7c50f862c645888769162d23b67e981f48c371f143e1861b0ba22bc43b48aee906b20d443348e991c222fa473c59d166d) (ReplayFast.packedGroup 6 0x7a4317833d0b86200c286850f014e14e441b88330722127464a8c070f5601e482a8496906f07a41fc886510d623dc44a8875105e220c0d0820d017220c60f9881785ba0aca401c1e90f7e191431787630c4e170c48b880310660e4424e8c95180e1eac03c90551125200e31a86270ac218e425d87630f8a1f0c4438b47168a237c41f8767100515ae1a1856a82cf0ecc1d0807d02cd200e3e487c70f862d1c5a18b410ce21b047dc456b8f8a1f0c3c645198a3217442b547bf8f7e1fe602687c70f86412a3fbc4970d7e20222b5c7c50f8615aa3dfc7bf077e1ee23a3c07d067a0adc3a382b48f7f07a431c86350f720ee4224800b077a18bc31383b307423ecc2de87bf067a059e0c2816704a11efe3178627077a16f43e187bf191632343d5891712391efe3178627077a16f431c84bb0c6a15844668917122a24641f7891a8f730134324479b84a2041c1444777834a4132279c079049d119e07080c087af0f4c22541ff8826076e28b83ca83ab0fe41fa80c9083a1f5c5e041d390921fe20e7d00103e9073644a87f6833f00447e040f18c7218d47e0845107c902e61d983af03aa08da053c6390c6a0f5422440a1809a1f243e380a680ab08f40eb8fc080a318e431a83d10891013605081db0c8e0ecc1d7804d0cc607fc0fe800d0566074c008823e809b02840ed864707660ebc026866112990136313863900a202d426183a107660a240ed8647076a0934128833d20760154026883308d6289402880b507420ecc14487c90f8603c405c84f3129103c63e487c309e6273a026c05500a202d40ed83a107660a241268fb30c4e18e426180a1041a1f243e287c3151e2a3454480f1009a197c6568c6f0d721d947dc404d80a202d41d083b3051202840ed86470c860ebc11b823d1f2207340e78a69001a3284026877681e301547d98051016a0e841d982890e2a067c336866a80ab129c1da8051016a076c1d083b30512094419e903b049a189c31c84c30142191c3e487c7075e0154078865f046e08f412f81cf01fe0034233804d07ae09e463443d787ae02dc4a9866f12bd0f5e4f5866f13b903c613c8c6e80ab0ed402880b503b60e841d9828904a20cf481d824d1f66189c31c84c301e2191c3e387c30c5e0ea41eb85c308d6289480e8055055e119c3a8871712ca24823a8c9ef016e258a233c9ed016e258202ac1db00a202d41d083b3051209343238251067a0ed481d80a1075e0acc42680251f82015409b43d783b6014405a83a107660a2412680f10142191c1d7850f0a1a0f5c09a800d039e113e008823487af0ed402880b503b60e841d9828904a20cf481d824d0142191c1d782b3109a00947e0810f026d08663e387c307ae3e4c10c43d78e2e1c8c561419f8c4e18e402880b509861f1c54587b91062119c41b83d7150a0abc0978a69033e25d21ebc7c50f862a3c5468a73106e1dac639874f19190dce16e87a084071f1c3e28b250ed22c72086c3430f19028605086690c4e18e402880b50986199c33183d7021a328c64584a9034104367d980a10cd2189c31c8051016a130c331810d190e248c65286990f56080c13a82010da208644628feb06e5080e02880b503b60ed4128833d207600c417a87be821b028407883d70cd2189c31c8051016a130c0ed8647076a068441984292076113c10082030219113e1da8051016a191c0ed80f1014219a43138639098606844198429207611ac3e4824d0ffe289405d80bd127224d4339893287af19a433181db0c8e18e431a844908a2009c7e840a180a202d41d083b3051202821b9c7c70f863e541fc430d8e8a1ca20d0c7c90f36068433a8671160906863e487c7169219cc58340a181e2014405a81db0c8e1f243e387c3076a093405081a10cc219946378ca304f21ffc1fe8871094632542358429144a40ec279844e8343028402880b50c72189c1eb81a118de197c261880310e231a20d0cfb300a20f5c05080b50f921f1c3e187b90c72189c26181a10cda197c34a8c8b195a103c254869907ea2a3c5458a0911da21941b9830d05c623dc42388a710aa289c478875087af028402886390c6a0f5c637865f123e1124228801503b6191c7e041a183420be43354405842607ca0d0c0f10f8e1f0c40b866a8143028407885570066076c1288051016a191c1da833d2076068407881db0c8e100c20288af0a151f2e7d98c72885316dc23740a181e23ecc02880a103b6093412880b50c8e190c3e487c70f8a0ed431c862f0c4e0ea419e903b129e1a542618429055e1c343e585c308d640744ad8965825e141c08f495b81e2076c323863512b6142a214c6270c72014405a84c301e23ecc0ed86470c861f1c3e287c3085220c441984a908de323428387ab0e1601245508a910de23222418ca6b08cf1f1c3e18a8f0e322a2a050c8310cc2189c31c8051016a130c0ed8251049a191c3e183b507663ecc19e903b07ae200c63984670f5602dc4b1810101423f024add033004a22ba418c94f0e2a01447d983d718d231cc41887ab07fa125a1ebc27900a1068609c800d080e142c02b83d7034125663e287c30b6a1e2a4a7c7150cd5238e46188e291f7230c47d48af801a043c09c4885842607ea050c3b50c720ecc05080fe90e31f243e38a09151619c454448378f8e1f0c54787171515113e0238aa10ce2))))) (q (q (q (ReplayFast.packedGroup 6 0xf643b740b98172041e1de80790c6a189c2b08045009a1f243e3862f03420ef403c833d020d06862e0846d0056028400681450c7218d483083d682cf1b8c3fd40b9809a04fc31786270b7a014410c80a7867a1dda028c62f0c4e16f431c84bb0c6a15843e287c3034202e434c80a7093a146419e8917168e20fc0288640814f325429f8c8e80a3229c47b882900a2059c28c8917094e12740fa88451929014645488e111f222b444a887b0d320c9419e89170f0a1eac7a58c94808b3ecc022804d0f8e1f0c7b580a703ba301431386390986323434c8045077e321c31a8c8b0dc61eac02d8c4900a220cc040846b08de120c2c58449092e190410688a9114a238447988f910361e140e3832504a6093a028cc870f8e1f0c31c8635169e13343a2805108910a4e452864080a30a4c6444045814e32140288c610c72189c7d98595191a322c34c86e70f56012432088ad112a217c0ee84c3180a0ed41de808108d611c42418c75008a0f321dacc8d190a1f0c3178627190616f4419859b168d077605380510722318202ec07900b9075e03e81d1867a0942053c7f903a202041de80a700a201341da86390c4e0e847d98c7303ba19241c884c3085206ac17a81d7056d077602880a71f6631cc31c86270722130c60a84a903b9075e018804d07660ebc1058209026e091c0eb800c8a1f0efc28745718d363e3a1f0c01508a1077631a86270ac21f243e38cad194a17340ee8b3b0ede2ce433881f7146d086631c86270976325c82883e083a3014405387cb1f6607440538fb3195a01443e586390c4e12ec31a856104320f642e6876f07c207740fb833d11150f86313862f0b7e18d42b08c97193e17344738c3e843318d431385610c7212ec03c82831ff6325c2e690510edd077610c87c70f862052053c1dd07c2020405383bf009a0ed431c862707660ebc1d086490722130c21481ab00620bd40068209026e075e0eb85d4814b00c405244cd8f8e1f0c0238b4f0cde2c221f0c0510c7218d41d983af18d231bc3d5805b046e125c22483d58caa3f1a0eec051014e18e431384bb03ba0f521edc267049d0f66419849d180d0f563e387c30c7218d46348c6f18c61eac24e8047169e1d143378c6b16120a4c2244391809a04fe17a813e83bb1d8c0e8c779077e01343178627067a170c286803105ea082c15982471f85068631786270ec616f431a85611016318c24e88fe814f03c4053413f850600b410540f18c6a189c2b0804d076a00c417a820b027e0a0c81d80c9867a0ada05cc62f0c4e1d8c2de87c311fe186c24e833d192a245c3d58b6c814f18d4313856100a20ecc1d78c6918de202c3d580a70ffa1d1411b904f18d5029e3b187c70f8a1f0c317862716e62dd43b5876915da2da402ac33d0b81014606480511f663232028c7f901921efc32281e907660ebc1d483a11f6632b465280510172020402a80a70a7203c424b81d107ee219443588f7112a229c41781a10fb207ec0fa8135042209d40068c5703ba09320d0c7190e3e068432041d1883a104c5e287d7190103c631c863508920f5407840a783d21efc02880c91f6632b405c808100aa329432283b3075e0ea41d0850b014e133424b87230e2e1c740d08641114e23dc41481f303ea0844109827518ae2f1412681dd1f8106863e487c707660ebc1d483a10d72294402d821118ad02e60648fb3194a07a431c86350c4e0ecc1d784bb192e414434d80b90a720fe443288f7114e3d7c6548293209e112411b81a081731efc7d980c9192e414431c86270976329432281e90c5e142c28780a70b86068419e80b90569014606487bf1f6619140f486350c5e189c1d983a10ac217340e8808100a2094413a8289056e0b743a78107092a17042374051810203243df8fb3194a19140f486390c5e189c19e85c11ffa11b4261805120aa13320e8c62f0c4e16f43a388cc81931f1c02687c30fee1f1c3e1804d20960e4404080c9064a15c43b882b704a2190416e82751eaa229a064c0c903a2162c1ec88cb19450f660f487bf0722020402a80c903a20f6c29c850701e2125c34c87ab07b2190445388f710ca0fdc209865518fd0f6624b87ab0dbe194c65340f18c8a18e431a844900a20f6407843db83d21efc1c8808100aa032432287c90a16029c24b84cd0f560f6c25483ef0d7e304c517802b0422084c3ed800c87b7144432286390c4e0684261802b001a0f8463f841303ab18741fa40558c8a0ecc1d78055046d07461c880810f7e19140f486390c4e3ff4236850d0a1e1254261847100a214441ed853920aa0fe443188f310ae0f3463d8c7f0f56125a064c39101021efc32281e90c6a189c1d983a10ac2032419e879a819318d43138561072202043b187bf0c8a07a431c862f0b823ff42368495098611c4028881303a200ac82a800d092e0f7c3d580c918fe0754401c541079107461fc88ef10da3f740f483b3075e2dbc26681f1046e09d40e8824c87231f1c02687c307221fde8258c870f7e07a431c863507660ebc64587ab00b6195411b8449092d17ce3398a2287231f1c3e1804d20961efc32281e907660e8441b8803056a02e41c8807d04a217cc14443918c72189c25d87630f7e191431785c30a3214341c880a70fed200e3b187bf0c8a18bc31385bd0e8e200a41bc6390c4e12ec3b187bf0c8a) (ReplayFast.packedGroup 6 0xebc130823502de114c33a8c6904f2303a33ac7c90f8e125c3608b5d148219d45864a3d9932145c6504a3b8abe40fa26bc00d123e18e431a880e815332743d58c9e813f1f24253809f09ae02a251bc6b90c8128be3ea81c6945b00547b04a2b8bf61f6c33d4a29893a1a6c7ef845c944f0ee4512c6550c91287610f8a1c8f7319541dc87b89447129c3e487c70f862a7435f8aa0944301d4244846a943f0ef43dc4a1d804e081a401c413100528562a083f49007200c1fa4a138cae1922507ca0f177608445d44a0f841e08546344a0d994206fc1068f83042a31ac5de804d006a081c3e487c508e21ad41218a0780220eec0064a038f921f1435a824308d5280618b861c93ff001c00180ff01fa0aa403449f383360d7409049ed8bce27ae1ab819a93cf176c2e149e380420f9a4eec035041527561c281aa939f2ffc600863c939b1d1433b4691881e1a424e4c0dd01b226f614f8102937714fc1fc49b985ea08124dbc53f116526be24e845c93530bd410449a58a72267e288850a933b18340d5499b804219747f4499986b60a6c1db498f97c62f841db4985985e30ac1db49838e8a19ea37cc7450df12606238829492ff3d5c32088771fd614ea4b5c66312d525f60a4812092f7127c22e49798a7e0fda4b5c221040d25a616682b292cf04146d74965881e14e420549638c8610224b0c66108111c7e222871e8167155c3ae840b09be102c2878437122902be0598003015d0e0e3c9878d070610aa4afc3170c3520de2ab850a8a77127c41b83f48823104429d83f692b701bc562495384ea07d24a7cf570c8221dc3e6845f1293162c4a4494d8a720fda4a4c50d127314441e649238aae143a490c64f08620f9a48fc55708152476292850c9237196429383ea908f103c423491787f2223629c888c922b169c2d7863c91ff006c1f348f98a46143247bc5290a1523ce293850a911b162c28744f99eae190443b87cd11190bae27c83cc844f198c11382eb041123c60828e1891df127447a48eb820a386a473c471115923867f583f691bf186c34748d98062081a46ac42d0811233e33084310811233610781c691872cc4459471f802a1c7a45fc4dd07cd22a633088a8916712741fc48b18b161182456c01f07cd22a6218840a914f2cc41fb48a58af6186a450c1051c5122761dc864f0c91226e0a48899802201a244bcf7108b922561098fb89127083c7dc488f88260fda446c3cd09f2117a445c41d07ed221e0828e3890fb087c0ef46fb8e8a1bea43dc49f1eee1172435c40f07ed0cb619682b4907f197441f42d785ae079a432c0e10121217e20a83f690af0b3c4224847908e102242ac215038d214e0828e4a90a30414710484f864a1de2426cf8908b91ca63a285fb213e1ca2424c1051c55211e24a845c908b0d0415a483f8042079a41bc45d081e11c41f34829877620a2419c4330052019240dc325103520a6019904890370ae415a48158572072a405c49f07f1172e34b861e813f162c04f41b18362172a04bc3b9012d1eee3de8a70831f173c0c743098f7a0c223d7c319201d1a2e3e3868a8dab1eec3d740f3836a03ca077c1b501dd06ce3e086d4828706cc0a1479d8f7a1e723cfc7bd0f3d1ff6450888e8fe321243f847e990921fa23f7c8950fdd1f9e44a87e68ff7233c43e47f791d622323f6c8c311b11f9647087ec8fb723dc45947cb91ee1f923dfc8f311a91ede47988b08c8322b4320461f913a187a3dac89b0c3d1ece44c861e8f63225c30f439790a20e5a3d3c84f072d1e6e3d586990da11dbe1dc8fac88571f0c21543718f8a0dc2226c1bd08990e2e0de838a834700840d1429787720a5a145c3b905151d863e089d48ebf0ee4566475d806641123adc04d212d1d5e2bf903282e706e40b94747836e4082391c0191fdd1c7e1dc90168e3300748064717894e2d2a081c1bd020503f60de80fc820306f408043e787720f9a07fc1bd01fd066e0dc819a88d70ef423546db8f921b6a1f2c3b907c90fae1dc83ea8a170efc2854509877e14221f1c3b907c5102e1dd840a880f0eec203440987761022286c3bf0a1911a61de846888db0ef4236468d8f8e1d82338c7c30f6d18763e3875e8c371f1c3ae45d58f8e1d6a0d5c1b7035517363e187b4899b1f0c3d944cb8f861ec2262c7c50f4d0f6e03983da87ff06f41ff42e187720b8225fc0811ff911be012909488530e5c30f902310a50f661cb885510a50f5e0d280d8876b00bc81f4391842207ca10cc0770ead07be34e853f0b363de20eec6411e9e22fa0d0c4c50c4a12fa083c5110795014634d845c808b0114026805101e30efc80840b980460e52028cfb300a102867ac881c80a31fe402286390c4e028402883bd01020e4426180b880a302840288c8d19161eac64287c30c7218bc31384bb190616f41da859b180a2d1c14184ca814318e4317862707660e8405083bd010203c42618289034103c608380a180a231846468c8b0f5618d43138561190a1b9c34c87c30c7218bc25d8c830b7a166c5b68b47108a129c050820d03dd0286050804480a31fe402840b9817211aa028c0f100a102e602687c90f8e18e431a864b09061a3483a844a80a302e41d083b30512189c31c84c30c5e01441de8081034311bc02ac05504a1014605c83a107660a243138639098618d42b080510b9a)) (q (ReplayFast.packedGroup 6 0x1141dd804900aa1f243e286390c6a18bc12382410d6a1ac41e88453092605be0148b3281531ee40b786df009201543e487c70f8a1f0c0548c77192a1d145928b270ed61d9c56a864104821f3437986b481531ee40b787c70f8607140548c7e838b1a740b786df0ec601243e387c50f8618bc31381c50e8a2c94593876b040622ac56a41c58f921f1432087cd079211c423b86b504ce2faa0b7c0450cda012484d8c93194e1a7437183c50c2a3d5c1498fcb10ee3dbc0b781c518fa195429e9040838b1f243e283c908e2283440c86b482df012464980550f921f142c581c50b36090464d86b50d6211c432a850d02de31f20e2c5d10f8a1f0c0e243c580b6314a0e2cad90ed22b5a0b7c511078902a63a287ab164d01260248044813f104c232404987aa01240548c810d32071436f80550ffe09d450f864b02de1eac04f416f98f617ec84f8753009a1b4424a903f0a72027c3a28724815301241ea80a912b231e2054c3d50f8a1f0c3c585bb020a307a024c0550ffe071402680810a32135c0248409207e11ac25f840f0a7211c42c583c910ba1f3443f82450c823ecc40940498c5e0f5431a81c50dd2135c29b8a1f0cae1464040864b00aa1ffc1de8275009a0ecc1d08495096a0a240f4859504a61aac12086eb08da162c02480a91026145c25388230e2e1a6462c40a9809a1904253816e809301343e387c30eb619042538c4f193232740548745100a012437b8b648eb701344098517094e208c462875b0e2f072c57387710e2d16561d983a100aa12d4144862f07aa18d40e286e909ae14dc50f85190102192c1de87c90f8a1ad423884630d7e16544388ab70d3220e2438c6e907920f3428b8a3d0846067c5dc48398f921f1c3e18c9f194a32b428b8745079a2d945ae87cd146d204e34c8c9e89af287c32580550ffe0f5404083bd009a135a3adcc550f36316238ec6990c811c5e65288550eb600320e2c7170e3a01541d983a11026011425a8289038a1a6424a82751eae23a43cd8595194d20de7f583f49027015440987ff0089204e38b871d0d320f5463e8055009a0ecc1d088130512280c0e2804508e210242078abe9033094c0e348138e2e1c7434c83d518fa013403d846b08e20114204840f07921f3432086e30dce329c08a8c9a838b01343e387c30dc607146534801805a3f3a3ffc3b3074200bc01a82888e2f1c7438b475b80222f1238ec653143d1c5e7d98ca88de711c41e446eb80aa1f243e287c30d6a09043c646bf8f8a1f0c3c545198dbe3ecc525416f8b2a319a04fc75b18fd015604f804507760134317862700b60204324824d0d5611b40b786bf18aa045428c80548d7f162c0408251064a14644658c588a3302047fd430d8dba0c321cac27903e105be022809f01020e5428c810b006618d402283bb013e0134324864b07aa18e422983af0766016c11f8081049a1aac23682070816283c283816e82170eec08545198a2220da1cac09f010201141dd804d0c920934355839508d905be1d9805b075e08d4022809f01020eec0268649049a1aac23584b507aa05bc50544a791021f3428b824512ca0f2a1cac62f0c4e3fec02a42458dc2145c28241678052102a085c0290729027e3e487c5008a0eec02686490caa18e431781d109261ad4329864b00b61f0c31383a902ce129c03e824500f2066c3c6810b0982027c33a851917da320464b8ca908ee292c47a44a7875e0ecc0268035040e08fc1dd86390c4e1afc26084a68d7f0ebc1d987e1047d17e60088f60894f417c20441d184ce01cc12641678d7e129c02d804507760134324864b0ca619543e487c50c7218d4317862709261ad412981670982206438b81d703a209e47d98c15180e273c5f88bc90b86168423b8b2a83a3318c6208c6b0d361bcc375880482cf129c03c871d03a201e47fd804d0f861f1c39c862f0c4e19d42e1850f0c5e189c2e186f107660ebc11b85f902ce0a4c3208fa31f0e071c10888831949059e0b387d9949632a238ec079005e129c1d983af046e1f143e186390c5e189c38e87e10206035c3ff855f0266155c37885bf141e1e2c7c085f91026200424b89130fb11ffe03c802f076618e40818a488fc300bc03c8a068e3b01e401783bb0c7218d422983fb0fc2036a35fc0450776013432486530caa192c02d863907661afc0178079049a094c35582670e3a125406d840902061f86029800c8e3b0ecc1d782370f8e1f1438e8c9118f632845f2869b08ee23d454186eb15011c7602687c70f861ffc438840f07f61ce43f086f10e3a32546318c930e8a08447c0471d8e3a3e8c504883918b91c7634d88bb05261b4438e8ca70dbe3fec5254a099f463dbc0e383c9042211dc5ea46f187660ebc1d483a1188a312c6298bcf18aa1a6c23b86dd11e91afe1d983af046e013431c86270982293c0148409081e1afc6258bf918a2128c43846bf8d7e20643e487c50f8628244388a8f151a2a2463d8ca10d721bc43758a40941328241088c6309462ff2504cc910946303a35fc7c90f86285c50886bf1411293e1d983af046e18e431a84530ffe32446348bbb181e314410784a31411292e36e86e1195a045464f4a49834a035a522c51114832adc1e54a2392ca19ea40cca230f921f1c3e18818947f1c9c360c8e30fb919d634d8699192d05be31c86350766) (ReplayFast.packedGroup 6 0x78c0008208949f00d481f4a4b810211aa524c35303cd28f602a821f1477190c104487d802621f2512c57b0d19287e3f48860942f10541e449dd8cd22772508c8ab0cf5283e2ff86050a1d28362da850e86ab09441aa824c9417238c45a4a098af20e3a503c4a308c118be133862e89031204217863c94070204334803503f2081c12689db86ee273e18989c2938b094412689c385460d541db47858b421e124dac20513570ddc1284999837a06ec01380131331189e0db81bb0c4d26a60db81b9067a05f24ccc21f00c525960de81b712c9265e00e81b9037640224c3c33f0b81259614180d68fb319943ec495988e20f324a0c40f00d5247e00f811c922b06e40dd811c92271ac4359835f0bd317a426248ff89c20a8436d48bb882619e41fa88ab9fd622da441c669081121c635884e789ce1b6a41cc025209120662bb88158c0a18f2409c0011eb21f2c7a683f7008607cc29c814105ba04f238dc5b508d9168e7a68f5907ee1c6c0f940fd820603f414f85a2901f15ec30e48098ab2142a345c3210d151a0e41d82548117120c23540898112021c04589408113265c044892e855b0ab408141af842619ec0d781f28b0f15e42c3813c8cff1a0c33f47ff832e1fe600b811a8fb300cc51d47478c121d1a2c4c5890d191f4632881e08f9316d428647c7891e23fa3e2c073049a0de412747c38bba178c2864045808a2662059c04501651ee60228914871f01141c74217808a085a3d7c04520511e8602287ae8ee3011481b463d808a18f21dbc045076d1da636d82a10ecf096c1264765804e3f3a3adc4710e4b125423546398c7227ea38bc3cd0f9a236a379c7d107951bc625a8ffc8dd726ac4f2815915b505864c389c502c2270a360c5070b7d1afe2cd8f9e8ceb084c0f846738042078a1ebc07707ad19be37186408c732bd40ac89b48c6b01f40c2462f802e17ca313c2f5026d17ce03980ac8bdf3e8c0e445d188ee23d22d1c079049907763cd86e303b9165616e87a1119515ae01a820880931b8c3608048899f1f341e5449780e2064405843f1856a094c40a43d19f763ed21d9c20f03f50ebe03f85b708d90ea63b489da8743020412741f9810209420a2c075090a11aa08ac52b0a15043629c83f081d700d420540a984be168a02dc0270026087c03440558026133a026c033081101263d58724808f1efc14940458f921f1431c862f00aa0124054840f028a016c6488fb3192e011435786b104ce090424981f9092e1654404876b0be5011602d80491f66325c0a28c9101521f1c3e287c30c6a18bc32a865318ee324c0228c8f0a6e145c02680470cde2d8c3b48b64808f1f243e280470ed22d7a026c05b0092195463b86531926011464785170c5e18d429b8fb30c4e16f40a28c9101521f243e38b570cde2d52022c045009a02a4207804900b60514648865518ee108c5da8029123d016e02283bb009a289434d804500b603ac31c856b0092189c26080550506051408a83a101520ecc1d782370b2a103c24b8495021a0ea41e88f57183e21dc7d984610b4232021d4c7651f661f621d0c0a907660ebc1d483a1188a108c2e8410d808a03ac054840f00b605141d983af0c7215ac0248627098201541418237022a125c2ca810d04ea0f4430a8c5d1fba0d0a086c7c50f861d9408687d88ba305141d983af046e0134054840f00aa1ffc205856b0c72012431384c1019e12545d28067001e157c37843d180aa011431c856b0092189c2608283028a0454054805b07660ebc11b8595081e125c24a87c90f8a3d5c43b845d08c211c423b87690d6a1bac1338bec868708440f8411581d601142b58495028a31ec1a18ca107a2045447a4595881e1f1c3e285ef0ce619bc52b456b8152103c02a804d0ffe10220a2c0a9081e01343e487c7028902a63dc80a8822b1b743708ca3022a326226bc6df0c81071636e8640815301243e487c50c7218bc054864b09ae1ac2054c0eb0152071465040eb80921f243e286390c5e194c07584d78d5e099c24941c5815231ec1e883c91ede0d0c0e28ca30dba0a4a1e8c04919221f243e2847108ee1ad41338be48687012434d8c90838b1ba40548c7b0092324402287c50f8618d4317811507a2326451e83430a6e32942cd8b5b16b22c2c3b581c515c907e602d80450092015402686390c4e0ecc1d78237047e0a0c0fc843309ad0f4602281150c5e189c2de856b0b7d02a63fc80a881cf12543a740a980921f143e1862f0c4e039c27883d10151135e2608408878b145c52042039fca07c20d7cfdd117102a60548cad035e32a43a280490cea039c3728055009a011402d87ff18b217ec3ed867b041a08444d48c72835f0124054867501ce32b4372805b01d631641298805057241a2073c0a91f66327c07381af1951039e0548fb3195a1d1464f83bf09ae19b40248055009a0114324865501ce080c03980170789080e64087c70c7218bc5f684931601039e02280550c7218d40e2845307b600a400880e7040514f634d8f9e8a33194c32444d7809202a47d98c96894f0b741eac2b905650f463c6878b068216fa1a1c0490c7218bc31386eb0d7e124c2df834307b502a6054866d00aa18e431a8045038a0f6c101824307a2203c32a83d320810f461dd83c58ffe0032101c0490f921f1431c862f0d6a1ac41e88492838b))) (q (q (ReplayFast.packedGroup 6 0x6e40c080d515ca30d41d683a707620e7c36e86e10f2a1cd461c40d5836e06e40c080d503ba306206ac1b70372060461e80d5187218a41cf84cd037a18ec02e8bef0eda09d40fc84c10f561aac3a8476d80ba06dc0dc818117de1aac0db81b90302035461c876b18791aae24a84a3097e30920eec1b7037206040de86ab17de01e40ee8495157107760db81b9030201e461e80d518721a64128827503b91dae34c81dc8d5706dc0dc8181187a02d43558c250d3a035461c827909460772355c1e9073e0ec414481f881ab06dc0dc81810c6e18a41d6863b07620e7c2e6876d0ed62c141278261182e035461283bd08da2bb43558c1d0c92199c32f8665183230c422482371842104c46840d5836e06e40c08629073e17343b6876b092a30f434c8b0704ea0eb41d3863b07621154260846110ea3e1c06a8753130a1b4436786e7146d1dae0db81b903020f6c5e58c3d037a12fc612876b0eeb128c24e8bef184201e4563476b837a06e44ae8b4715be26b43b58085010e2d1453086ad16551db61cf81b7037206045838275187a0eb40de83a707622c345f780790eda30942cd898515720356314863b0976035415e476d836e06e40c08079049e098460b805d183230f434c8629073e173425f84b508da125461086ad12821db43be877515fd25060de81bb0bf63ee47ac820d041e0fd44a08b9e961b0e7c58383b1016a2c041444b07836e06e40c08c3d075a0e9c1d8839f03f20944612807917de2c142518b070b3626142ac850e960f06f40db89e912ba02dc54347358e6a26124fec6e31f1d26363d5872a921f01d4244846c8ee7149c286468f8c9a1d6434743a987521dcc3b589fc87530ea44ec47058196050a345c0cb0ae62632185c637036e0c2c18389c113a21c1434547ad8c6e0eb40db890f12121b5438a861b0dd21bf4583472d8c520e7c39686708f3b06dc0dc836706da274c39780cc869f06dc0dc81590e5e03340de893709b60d1431b81ad069e257c4b989fb0f1e1ba4655879d120e1eb444f472f8c520e7c3978670961718a41cf8b098f261732583c79d13f5263601d84a48fef058c4c64735856e1cd428747b58f6a1fdc2a249f9a0ca050a4d9c9b302b227e24b9c1590bb227ea4b7c1b7037206ec4b9815912dd1dee0db81b90ef61dac31c4b058c5218ec03c808109812c0e018820896030bdc15b4afd890a006c0a2846d15221ebc1f34afb952a18f257cc32b05692bde19482b495032bac5404af58826229a578c283040d2bbe2f0819a8a630c74382868c854b0a94081452d8a5a14c431e4aed890611b2575c40b09be40fa573c46d09ba3ff2572c7a30f252b8e3ed881c95c3138436d41678866059a56ec33d103d2b6e19e83a095b3145c37d4ad7850a09f41db4ad5856a0c4415b418d8c46189481f818d080d29a632b8a68939f0ddc0f389cf211d2b4e24e88b31eea21ba568c42f2059206626e87c30a1e20642864acf8792115e22b83f48a1314842a5850883470ee40d14acd801e3d8a565c08b0bfe11b244ec65f11392b2614280f5076e054c0314ac7805e0362561c2750f352b0634c8fb8957b14e409c4abb826e04ec0198560957300ac06c4ab3837a06dc4bbc02f096a0362101c20f0406233249ecc21082a2e7a15ec1b703760af20f6c01703d9113e12981ca83db07b4000862683db007c5ec8001075a06f40db83a707620e7c0dd8bd3089e01ac5c8801d179e083c49e89bf12ee2acc55a81ec956706e40dd882f104e1f347d183cb0392144415c811e92ef000400181bd036e2aca4a5c1bd0376286c4bb803912952ad616e8136956709d405b80d7178d113e1d683b1003a113a558c3150411292618c8311041109c6211874507962a4c33d4019803209c40f34129859604a2116c643045a0edc12e8a49049d1b062ed85fd0d812abe21d802908112ab61598353056d2aae03480630af213b431e4aa989523eba4d7c69b135d2a9e1df83bb154715e42b04aa189aa173c3da4a9f86260a740fb823c95372a6c15b8a9d86f606ac54cc55315312a6e1c0813303562a66301850e952f082c10482b3056e0de414e831905920eda54ac57f0aee102a137c6210c5a1302134c26904de0eda1b8c35f06e12a4e3e688b6952301ec25a846a94f30eec1fd8a7913c6178c0d14a8f8af61752546c03105f6082a545c4ed02012a262ff84c2950b087c00980270ca2198c4b581e500aa2a0e104837f0622011251dc0270026016c18d83151476079202dc0630716016a540c453081529ce1c4860f035529461268003000e081c32181e28fa3294413d82410fa1294611086510006001c0f1824312d51f461108651049a093c52887d105020c445394a7f84c2195c3594a7d8ca20dd21c3c38706fa07e253dc37f06ee07e253cc2170c0a068c2bb863c94ef292c25f8409207e28262fe8a0894eb11dc1e44a6b84c2195c35b4a658c122752054c01904be02a45328a6b03cd29ce1a983b694e301f41274a6d84ea0932534c0070002093c12681e303ce29a41a98a6c94d70d4c535489788ee225c1e64a6f87420934536c37914d70a741db4a6983ce0c640f14a6788460f22532c25f003202a418c81e694c718240d54883806a220a52ec0e10081296e27586da94ab004c10f8a5494b3178c31e4a5583c60d6c0f24a538abe04f2528c2210cc6) (ReplayFast.packedGroup 6 0xcfc12747c784a60e823dec073033d1eb603985668d4308440e881c904ea1a823d3c2f920a51e7e0cf8cd489230dfc0224263882a1bca0ccc7970ae502c600b8491033202c20cbc017032e098c055479d8966153c0c64435886a01923c7c3770f1d1e2632187888f1f0de44ee477d8f0e1df23c4c547152a142a3bec35909891dee2d08f9e8eeb3ff457388148edb009c1044761837606e408d4101853e040225ec5590e7d09ce50784bc84db09cc13683b68d031a0439f475185ee0aca3a7c1051b551d1e3e28289001e0a7c2f94731882a0f2a21bc033086e1534205472f8bb6178c236472d8a961484285471b84ea07422a0c3cb0a8225e237fc4150e91159e32285668dfb0cfc15a46fb841e23340f886f984a629b2375c19f19ad1b562da871b0d5b20647fe46ab8b02142a352c5db0c791a8e30a8fdd10611a8640e8f4d06851a7e30a82dd1fba07ca34bc69d0c811a3e0828db68d1700a421d840a8d0f0cf415a46858abe1a0e019840a8cb73fac3e68ace8c73072437a867a8c6b231c1e5461788262bd432087cd09ee0f2a309c33f07b518462098a408bef084420986f28bb3105410786f28baf11c4236405b843e016a116c0130459012634c80488b971f042e540b38cc202ca14cc657053101d603a8afc8ba7087c51d45c7836a2a822e2c65b139d162632e8a788aeb020453740a986f202a2240c42d090115ce36e86f88a631b7437d44db89062b2a26cc00f1071135614089b481fb0a9407e44cd94062772260c65f0d1d08ee0168af0847308ec1d582388957098453444a580f625da24bc017092d115e0138a3c87b301e44b243a9867a18d2184c5d90611021e1be8086872f160429842bd80660af21c6c07b15650db63348a4e86d3198455743678cae0062075c66901d50d3e4cc8a84868b01f44d4432386461622156c4ef05590c9e32a87c6861f19744f142278062089a185c5a30cf50a6613081e103ce000c009824d153e0aca148c4230795095627180fe8367020423641ad877619a4324418994920aca0bfc4a904f21d3a0b0c32915ad04962e7847881e71b8c4c640ef80f2034a06ac5c70c421712069c007029211bc3a38136819b0be415940cb8bbe1312057cdf1093a37ea043c7890c02173201cc0d5007205a401c80d502be035401c81b7037205944c44039837200e44d180d5036e1fda01cc0d5036e1a1c4b7815901a6021c065838d064e1e743558575015e18e44b983091206147425280d50d0e05640db81bd126e25bc069808701960e3419380af12e618e418489070d162784482869706d2272c1b389d3006e00e44e08a9f0cda1a243b08684815f0354343896f02b2034c04380cb036e06e41b680cd06d2272c1b389d3037a24dc1a280af0d0a03bc0b086a9036e2444314839f0ce21ccc32440ef89b6021412a883d1076136446480f3036600dc01c866d153e2702057c1b7122218a431d83b1073e1a7c36d83750ce1021e0de81b701aa1a1c0ac893703721f043de868513f61a8435189e5015e021c5c440d3837a06dc06a868702b224dc31481b9073e0a4414c81610d0a1a8c58481bd036e03543438159126e0a6434281b90522058435289e50d4625cc31c834507520c24483828d0249032e0db80d50d0e05641a2896f035a06e41d386310196184c30b85690ade15d42b989f513e21aac4f0872d061603341ec87ad0ec61dec37e84c4819706dc06a868702b225bc0dc80cb06060c3c18389d30d56274439780cd01a618e44b9878f0ef60c2448388fd121603bc2fb89f50e6213341a7868481df06f40db80d50d0e056449b81ad113e136c36a86850e2a1332069c3a70c621bfc3ca84c4819706f40db80d50d0e056449b834512de18dc0d681b90c761e9c81883970ff6032c34589e109aa03bc0bf842912e6175c2e986eb094a27c43508037079e1a14229866d01a505fe06a868702b206dc4f08611016a06dc06a868702b224440de89370c5206e431d839f095627a426084c308aa0fec1fe89f50bee03342e6879308ae2794043847881df06b43438345206213541ec89090f4e05fc0de81b701aa056449b862903720e7c0c480ef0c22021404381610dd61ab431c879f0ec617341d444d5837a06dc06a868702b224dc1a281b909aa136c37586850d4a0584042868283131e9c214817f031203ba343c0d5036e055c4ec40d38532136c06945cb89b6172c3b04685836e06e44d8815913ed13360db81b901aa18a41cf84cd019a18dc1d6861d12de06f40dd86870d0a01ac3b68751007200fc4ab476d836e06e44c9815913811d465e187ab177d1aae06a86ab15e518e606a81b7037218e239ac26104951aae0db81b9136503560db81b9030203541ed8bca88b306dc0dd80010271077603a846c81ab077406a8795160218a41cf867088af1a9c32441dd81aa077404083a108da1ab4585878e83bb06dc0dc8181184a077431d83b10d5611c423b8c1d0caa115c22c86db0d6511660db81b9030230640ee845718620eb40de83b104a6098460b82370422071c7d1829308b2264c043893e88af11dc60e8c190ea2094c00f847105c22e7c32a83e7081e10c46108735182e233440e8fa31eb2115c149475187620e7c127824b00f20a2239ac26103c61a2435946ab836e06e40c08c2503ba1a6c47a81bd036e12543ba41dd836e)) (q (ReplayFast.packedGroup 6 0xafc15941fd83fa0aca1c2c57d04160e141db4b7d88261d2259bc4771ee528961bd8b368d571804287461d8c3a1d441cb82cd144a142a30ec61d101e1aaa2c1c7ed116915f6104829d041510ae338842b0c0e143a2bdc57d0b06142a1ffc57b07fd2dee154810296f3374c24e8dd096ef15dc2f2863c96eb0e0409e4b7386be13125b8c02b02792dbe0128136961f2db47238b0f1e152db65b68f1b0b4239225b6c59d0b363942552c3bd1549078e32b81e28c4306ac310819a96d705ac0d54b69853a018a5b3c01116b92d9632186ae92230dfc4884b638cba078a57bd03913d925ae14f824c8b8b0b342e248bb8cd225aa0c0c149023504ce157850f0a1a045c0998180825704ac006456d8422104c40188bb07ea0754431886d1eb2173c7d187b71fba072433d81f303e20d24182856d0dea0aec421812d0a361af4572c4fb0bf52a5e3238009152d124618887f709223fea3c6c7a315ca1e3430085db0b7d233603988cd15ed2d8617482c105652d7e3f387cd00860f2c0a08b038a22048217fc2ff16052d7608d81210bce066a5adc6610c91276e15982b503ca276c0f34b59841e3f9a07dc0fb0462111c0354b579b6a37e42d08e0896ab2d545ab859d0b3e3be25abcf010b423bd25aace451c7a166c71d4b5396a6389c70f859b1c392d4e80c85a10b3e3a6257dcafb09852d460408333050209425a7c5530a1d0bc6178820495672acc76e8e2f0b423b32559cab30b3e166c7164ab3956638da3bac72f0ee92d36040824c969717742e14b4985f21d025a2c8090ab20be442580cc918323ec4604b3b967603525a1c2e500622d0659e82b2967f21d43a9879a934701f44d1817c967b0b9c18d8136967717042ee8a4a967305f459bc381056d0b1616282b484af086c12b4b358bda066a4dcc0311371092619e807d0491294603e8fc084af095c13d8a508b8b171415a4b2f86fe0a841db45858b0a1752596c6b30d5e2cae1b18b298bca1312356c6ad08d91dd62bb8774964f176c2bb85fd0c792826504902c964b11dc22f477f8b361a743bf4a0987d628242864b238bfe18f2590c2dd08dd296681683e70aee29622e5c27503ad119e13c8466845f08bc09443b3882a0eca02dc02700b508b6115822c89ab009c26a45ab80fe16aa04ac577012906d60da85ca95b31b7456c40b3806602ca58fc455158525ae013896a886b00a421a45d38756174a016c07900590a1e3288286963b0efc324419780e6065a419c015106510de33084368d17198434546858cca1a12313c0310c4d2b260078ac895e30ef401780ec8ddb0ef43764a5d87763dfa0d6c65303590f66463829085db108c10a8a5c847711c42344091807a0242016c667005a0a0c1ec82ed04751db63298e7a85b7098416d42218ca20882114c66304521db2143c0050012088211dc23b05060a1c4e243b5896a0ed24e9c02f13a52666578899896371e8c35b4aff864a01724cccf591e9a0fd457f81f092ef104c37c8feb0f9a25da26aca551332087c02a825709a92c6634d8e8c962f1a6c76148158572205217ec413042207ea143c2fd050e082a26ac4d5076d2c5634d8e008443198c11046f9904620bc37c4b138cbe3f22588cfdd0df12c3e2cf8f12961b1a647654b0b8d323a82584c7ab0efd2c1e23886b6960b16742304b018c0e132a57fc20d0d212bf61c4867095e70aa411b42d78d320b5a578c6d30d9d1c663d1871284bb097438c83b695bf08340f94acb8d3233e2563c5df0d5d2b0e34d86991cb52ade34c8cec8b5712b4259863d090e16ac2364973857225cc3884ab38b3a3b52557ca010e212a8673786e514052a1641781f29507181c2e64a79892a2b0a537c7970f0529b60cd811e85af1f7447180f284bb097416b496b933225aa534c7590e21298613a832503f1293e13a8fb88ffb1ff44214a3d8b42117a51dcf2f0dc63cb24b5ca55143a087c02a820903ca0a6c1bf8a49076d08864b5822103ca2a0c0f14a3786fa19c250bc7130e160c744074a15881e101a501ce610dc6398a4fdc6430abe1cfa4fbc279018527d63298d9a93e31a6c30a49e98ca6192c70549e58ca6192c78e44b1897212c431e48478f9a3e1c42383c893c71a6c4f0c4a31f1d276634d86408df3084437c49d3896a0e3453b4317862e1a3230fc7fb0c3d25be32a896e93a3195c329864b1d55273e329864b1dbd272e329864b1e7127063258e54936b192c3298f309367195c32a8d5a9363194c32b8ea4935b194c3258da09353192c3298e64930b261414949a386c2093a12ac2a904a90e2e031838b00d1255e32b89569327192c6b9498da00e0fd24c2cf6f09a5257620a895c8e4b11c439283f492ef0fd43ad84d292e71d0c33d496f8ca6192c78146f9838e1be41a142ed85da082a4b2c2b90391257650a8a168c73085431c49578caa192c7434941882a0fd249fc423042a41b249bc211042a3402488c29f076d242e2ff89e6921314e41b64905881e14e407549038422083c66948fd85f204f20b7c64502dd234619982b706fe0942466c32906b6093a464cffd08d617f42ee85c0812b001c00b857d0af2047404a806487ff0c7434640ad8d6a0ffc056489f8d36230a41dc423107520f655b82909077085437940ab837206f405548398da61a52418c7e71045206623585ff0b81205610681c88fef) (q (ReplayFast.packedGroup 6 0x189c1d683b1046a08f433086510c9100f603683450c5206f40db81b90c6206ec01e803f124a249c0ad81591256261c49440b780da0d1431481bd036e06e431881bb028e07b401e803f124a249c0ad8159125624a419f85c1016e265c62340b780da105405b41ed8762189c1d6803703da265c11a41ed815601b20a3c06d041e0ec431383ad006e06fc09ac235015706dc0dc81bb015600ec4b6815712e102ae0de81b7037209ca042c1b703762af2036c06d00e6005c13380aa80db0ec431383ad026a00dc4cb823500da06f40db81b9010a051c0f68bdd18be311c070820f04e724b40ab893283db051c1d683a707620e7c15e81ed020a263a0f6c085026a03840db81bb006604dc16e82bd028e265c313827316fe083c0f64273857a2ae20f6d04703e5051e09a8085132e01b43138345036e06ec60c8c211796305c01980e1041e04dc02082dd0fce2a12042c06d068a051c610808517dd051e1d88627075a04d401b8997046a01b431b8629036e06e431d81bb028e00ac5c38139010a317c6238561041e247c2258990810b01e401583bb0109051e0368c03057a2f22042c085001904d603686370c5206dc0dd8135175e00945c381390ac2247c31b8629004a2e1c0dd81b7027215841df867e826b0af41398003021604d2042c003036e06ec0198139057a0eec0de863b0c62271c0a383fb080607b41c68b8b0482021432483df092509ce0dd81b7006604dc15e83450c5218c437685bf177200e209ac34501cf2e7c0828bb680db039c4a681b7037601b416e8137027614e41fb88631ede000431b862915762dbc48f8915020e2eaa073c1bb129a18dc31481b700da0b7455d8627026e04ec29c83f710c63dbc7d182b3057200044cb891f122a144407383cb17be316a073c3cb188502de4cb891f188501b65c08627129a0fb40de81b700da3194636891f18b602dc5fd8079138e051c25d849504ea07543b585110f9231c205bc3b10c4e0eb455a803700da265c11a83ed0c7618dc5c08c65123e112c4a583bf078e06f40db81b9016e04d40c5892f17a502de03686271702319448f8c5b0a16144425481d480db2ad45c081b7037601b429c8459027200ac05b8c090a1614443b082b9177502de0368539156a2e0405b886d09520fd205bc1bb036e04e4003813b08b20d1431486311fba07d40f98275041e3fec4d3850f0b862ee40fc406d956a00dc5c083ed0c6e18ec1fb81fb10da083c7ee81f500da039c05b844b123e269a05bc1bd036e255405b89de81cf039c1d98c0880db2ad4073894d07da18dc3148561076618dc1f68629129a15841fb886d1fba07d413a8ab503f6039c01b83c7037a06dc0dc863b171a04d448f844b00da09cc37681ed125f0384497815712692e361068ab5006e0fb431b863b1296247c2254ab5970225341f68b8d077e2ad41f6894d17022e3431381b703762e3c5cc8ba7157b00ac55e80e6971f0efc00881bb036e009409c85390c4e3d845ce8bfa971b18dc31481b7037615845c78bb6956b02d40db81bb156a14e409c850b004a144448f8bab1742075255ac627171a009455a4b8d87da2e3448f867f802218dc0de863b03760224031867f08912e363138ab582fe2e9a391c081033d0f1e3138345036e06ec60c83c7173e00945b7813905ba14e455a43c797020d1461581b703761c8c29c813b0272142c16e8007005614445f78b8d105e3fac3e683f5092a127c6128a4b08e20f1c5de4b8d8c4e0d147da8c188e4706dc0dd8b8d05ba1c8c0038136971b0d143138c19156b039c0bf8bee8e470d143138c1901ce2fbc1fb88670fea218c7d187e3036e06ec16e82b3026e0ae400087231796038402081eb09520302073c1b7037600ac03c8ab501cd2e064a683ed0c4e0d1431b8629036e06ec2788561157604e416e8025020a30645cf8c390a7e297c0fd494d868a06dc0dd871505f204ec5b7894d173e04145c6494d836e2d144a68b8110c63e8c0668ba90572265c6268bdf841e07225d4c1b7168a25345c088631f461f8c5c3802b0002001c06682b9068a04145f78723179603840208a5f932e2ea2391c345037a06e439180ab182e094c52f4b818c4e0d145c0494d836e0be40dd894d02752f660408bd5877a067a5e7c3bb179b00cc0c54b058d362c1225dc6290c7601e425d89c6979304146044bc7877e067a5e2c01101112f0643488e306190ece4cb891f17ea0ecc5ff4bbd811630725ddc997123e2fd42ec8bfe97730abc3b04b83864a232a52fc20f0385269e4cb8c4c81cf00ac0de81b7028e039c06c49518caa1ada044c1bd03762e0a042c1bd037202244d38951010a297a48fc1b9037614a448f4bb5893e202c7ba845a9763120c14b43dd87ba14325d6c0c11ffe07c2131c51704c52ea61078c16974b083c0f84ba189522e625cec1bd0376018c0328b95841a103c0fd4b8f804a04e25c6cbbf0ab22eda5c5c0030c5206dc0dc8631007205f42df4b87836e06ec5c34b898dba3e3a5c3c2f9026d2e163a281ae81cf09d40734b83804a01925c0cc1916ff04146324ab9820a31324dfc4a907f126464df81571321271e0de81b71571250e314863b0cc2130a036c1bd036e01b2076c6650c9102f61de80ec80db271c0368943017a24d2036c1bd036e01b2299c52f0a6618f2529c03314a503b601180ec857f) (ReplayFast.packedGroup 6 0x2b7a277c4ef09d21ad24c8c1490a1e089406286030f41263e3d082249137009444d4987841a25d60128011029211224b8c08108f91126034806309da11222dac5b520151a5e4a6869692db2534320449784ce125a4b5c423042a0724571867a897b190c25e47d58faa07224a6cfeb0f9a0fdc401c539133e0f2a19cc49f10050cbe03e824f049a0ce4197894c92cb1054107907892c7127441b89d88eb73fac3e683f50eb60f22392c5fb130a3d6439244cf880a06bc41786f5099d16de10a841d039220747ac87db07ea1aec33c44cd8b6e133428749178c823fac48b8f8e92ab269418642358aae08d24a6c27b04d507b60f6850e9297190420e88e0899b16dc03f84cc81233e8404840bb83e202ec02049458c8a067a11ac2350a1d250e02c8a6c899b133428647018e022a6c5a2493d85ea277249ac07d20a612443434933853e2a2a497c3590bda066c008903880e3169c47c406f80e201bc0d5492d80520a54219896287c30fac1f083e290f70ddc1d8468986b209aa2e2c63f10f512e62e2896888970aac3448a5a831b112c25c818c925700ac4ad49298c0606aa493c55b031913962f184e504e51c1638288428aa31544287492586a60de413546278cc60bd432686270c911afe37386be8c771b9c31d491f800207241e582b916052456045865515da0d145d849118a3e09ca485c6e5166225e245fc4a904f22eb244bc1a5026d1fde283871288f71fec23d47d1842233ec2098cfc8f8f18242b047b98c122dba3d7c1910b16060a3d0cb7503551e460d2817c8f1f007c29485be8b7316e4829813310891e2603e80c90d0e0cf40eb82c1049e0dfc022436d8bfe06321b0c66906da2bac2ff82728137000c0a4811b01360d845b347758bfe176c28f848104e60d1445f47618056069409c4701968a15643ef817b0a1d19c6288853916f90e2633080330eba248c2ab80b3086e17fc3528aeb0b5209ca016c60f071200b433846d5865e268a1e8c69907a11ab634c84a3167e1182112c1490271088e111822504d510f626e843d07cd1a96285890b0a1d19fe29385be8ce72a843738a028c7b0e8c18c8b5c8c77166c7c745bf8b7e142a31bcfdb03e118c615b82b30f1e0d4c1354629842609c2086c10d0a1500e601c89da8b8b00e42e2462780722a5a2dfc039141116ae01c89108b1300e452c4533807214ca2bac03916ed14b601c8b2e899b00e43ba44bb80721ab2248c039092112c601c8b26895700e457d438580720e12143c039050d097601c825c844300e41104493807216aa240c039096111f601c86d484db00e41364459807214b203ac03900e9058601c816084d300e4134422d807208b2226c039095510be01c8aaa880700e456b43fd80722b221efc0390b110f1e01c87d0876f00e44e243b3807215d21d8c039138502a601c80a8875b00e424043a7807229da1cfc0390999011601c8044816700e4059438f80721ee21c6c039071d085e01c8216868b00e43d742bd80721e82139c0390c7909ae01c83b6847b145c7b94235806607b601c8643207e17fc575850b0f121a920f1c7010b020c8c34682ef0279070e23e81c303b3000c23541c3885a11f423583e7000e258a0dec0390906195414583e3000610c4217842d09b62bb431e85df0d5e1adc1538a5a837709ac1558b62834f01dc0d389c8837318fc44b40ff81fe11344b541b7807200542198557080e102c32181b7205a248c3e184dd0a3e2c8a0dbc64307fa0f9a0adc65d0ce5056632a84830116000c1f34147800e019209ac49d10dd039e29582cf0e2502de3298b1a81133f2c4b24085802202f2036c011023900fe13081e2807b199428c403b867e0ada01cc03b068a06dc0dd803905f22d145b780e680730d1401f833f0072021401e80b70112162c01d806d081e0d1431481b70c6206ec003808100e601e409c8bb30b7e1b045c88b990a720af404b8baf175611dc5da40b78c5218c41de83bf0b7d02263138ffb07620e7c006802b051100f601e803b007e021419f82b705ba0ad415c80030fee3fec12981d904ea1e445d1403f807601b420781b7037600fc22c8139011200cc01580b6807f00ec01f80330056009405bcbbf178600f401d8baf17322e84055c2790ed500fe29c803b00da103c01f8bc5177d0216036840f178900fe0db81bb026e0b7401d806d081e00fc41688e301e62f145e1403f836e06ec09b82dd007a00ec036840f037a07cc7da81f5041a09d40358b9900f2035a01ec03b00da103c3138bc5174d00ee313834500763064042803f0079021631383450076306401b806d075a0ec44cb8134807f01b431382bd123e317c20a8c5a80770d1401f803b14be02aa01dc06d0c4e0d1431481bd0c760ec41cf81bb057a30840428bef09860a24254827912ea00ec4a240ab807e00dc03683450c6e18a40db81bb016e308449e841d010a307461883b90c9e051c0558375157502ae1a28c2b05ba0be40f98c39105e209c29f86e511023e8c055414787720d14615858b00720cfc61e859b184a12fc4a19010816f0d14615806d081e06dc0dd80330d0a04e409b8c390a720b7437281f3105e209c41688811f46238c39580ab0b1600e419f87ab187902ae1a28c2b037206ec2828511132e047c48a8c1705720abc0e187c7171500fe01b806d016e0af401e80ab0776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e664f6811a972308d44e54b8f96ee273a5c5c12b05650fce5c5886110da25bc11a89e5082a0f241e584710a2211ac24a83f30a722e3628584f713952e2e4e88b77139e2e041078bd916fd2e1e00886ec97033f747e58afa96ff194c3258d2c96ef00c417a8b6e96eb0ae484e4199857206643f54b6f8c862ad2344c3790d112d9e18c89248acb0c6c02245438bea0fbc2b28542902f0c4c18c82b2899f0ae440b84ce96c7194c38986b70a22256218ac31506360aca51fc3bd212518c61998b6104d515f63a286dd147d062601a857d031218c216cc66905b10d6601a866908120d642054b5b865a09ac588c2c115630b9c1594a2395ce11b42438272896f12dc1394a01846209aa2e6c31f15610ff67e58b10832f0ff407a8196870f0e1c2e6499d84260e5243dc5a504e5160638687130b0228023abc74514460c32306c0290abe1f6411281490c1a1e82185c41d04261f6c18544e5841e1f521e7c0d11339063627283cf0eae00bc0c643618bb62a541b04129803a1944165881f02520acc43d81e6968b08540e4418d8c4a06323c6c78d0e310ff613e83fc9097212c15947298dba1ca259cc69b1ef527e620989f8860f15bc183475589461d5235fc69d0d7d069e31281a680b7004c02d415b82b620fa57ec01d0e1522b634c88ac85b310cc16c41018a6a04021b0c03506c10cd619a8b388c3b0afc30e477f8dce1dfa12ec01d04b9269e00b89a6828715a40a14a5f8dc2297a2a4c64f0a9122ee00988ba889b11343764225804a0892574c65515d106ee01081ba858b0ca41624a698c9a29a243dc31310f528262ee8a0889cb15fc272477d8bbe1df2307c60f15f90ff601183fc85af1b8c16b425d84ae097235dc6dd139a0fe435d8292967f09ec3b3444b889a00320adc15b00420a2c187837108961ad2425c02b0a162a6c4254b2f80620bd409e434b87720d2a53fc02114fe0c3a4c7c2b3022204da05ec011017a263a21ec66108790a7e14f87c505112c2628b8b7c95d702840e34a37871e143a4eecfbb072105ee301837b02f606aa303c607146d23861bc80449083041467342a7854e1b6a3a8c5dd0bfa09ca38cc2cf0e311cf625488408923238433743978fee16c4139408785f21f7c2ac8087072d082e3a882f70cce082a1cbc2b30a1e142c39e87410cbe0e5a195c03b04ff124437e40ed877603b20c9c03315d5035e17a803100ee06945a1817d056e0cd413589dd04fe0aa406b417d83260cac0be42c985860b2413549eb801e29720bac115059e0acc0978059859e0ad408a852b00be047c02c81750bc227aa456c6e316111c9632a84830116136c3af88ad09be14ca134c4130e4908ae13582690456077a054c3db01520742593c47704790cee19d826a906f107441b866e96470cf44674b1b867a0ac2581c8611f9621647a68afb83e62b9625381c894ff00fc2258a7e840f00d43348206934f06448124807900e1e6a48fc7e31f463dbc0218141123d0eb625984ad003e14cc4d383ad07d510f6218843c93f30fd40ea8f5915c9051e0a481469113000c33fc6590cfd0c1e183851b13f222220a3c003028d1f4610a87d095c71e8409c4adf9ce239e42098e7295af001c09e4ac980620bd455a4abd90ea3d6445947198ca61c6255dc2110fa92ae62c0839714020aca39ec2b7010e1cf2506c001000617fc30180dc8eeb1b9c14943b58fb2157c3328a0d101208d4491877507692ad6159820b84160ada541c5ad0975070e25681c29493145c3a4437d8e7e1cec1be8a82841715f41058a491249280e327878e865b0b1c19647f983221fe20bac50702ea047a401c07b08f91fde287850d0a9e1e762918272808f1b7402385308f0f19643c7475d8f0e1fda381c6430e7e1c0c15944ab8826200c447443d8c9e102c204843d0c9e280a1dac033152a2a04575875d0712248c1da879d0b4a12aa0dbc029036d0f7632c852707c60f74816480f8a7211ba3b7c14916dd1c2e16580388af315e4285463b8d3a18ea2b0c02b0edd0e160e482b901990b66014816706b2102216ac32502d7162c465411d8d3a127c31d40cf89c6033a04ac0110292048416c82d5023a11bc5b78609004a08a41c286430c8e199c006880f0ac205ac385809516692aae16780cc9543179c29b4a97859e0aca545c2cb01990d9e1658366950b17f42e14a77882625e2536ca5f1e821b8c79f4a5f8dce1b947a34a5994b23c1c3738efc94b31b7c3708f00900f201c1fc42bf85ca0afa3aac69b0eaa281e34d8a068de301ec3784a0d800219942aa850f0a1640fc57585ff0bb62a5413947b18dc61c720a1c303028500b60168a728a871ec47f68542941317fc26e8272940718142c442878ca20a1c80949df87762d6a47ec00711f9277613f820493b7127c1fa49c5867e233e15a89c5056d152645488cf08620d6630289a682e3143428585a50a9209ca080c6590e260ee400f8121056a0acc0918359166a05c409540cf819e04024e4c6dd0e8a28aa4e3c4a30d3611dc22e49c5862207e41d08a7b00891fae15783828ef71a743bd458385e60ccc158456b8cd215aa0b5c16b0fd515ce3a285730b0619ea426c4771099270e0e680c0934f007c1f3902d09ba14ca441c60d02710f7e44180eb09ba0f7a4c7c149131d268e0198683044a04e40a68452933f1564506499785ba) (ReplayFast.packedGroup 6 0x1bdc15a8a5706ae17b42628845166903a65bb8d6b0c8a139450c82dd0212044c09b8789081a0f3c00640e581ca20441468ff70ff6241c3d9818f146a1a9c5048a57149a164c18440e581d2039452b834d0d5228121a8c0330e8a19b42058a8f0a9a290c29b85c90c5a178c2f385e508a628d44ca8a57146203a4268847b102106c603085670caa194c2ce866d055206fc321851716ee00cc11c83f30e8a09c45c9840b151e153452185370b9218b42f185db0bce17942298a35149a265452b8a3101d20d4420f8421102206c43fd859108f1102e2058a810b0a2a5452143f38d2e35da030c5670caa194c2ce82a907e627d46ce874500c232ec26788fc80c3251403080c7913600a432184090216051c063825480c300a46ce87450cda191420785850cf622dc45c87cd1f960f2c45a81c90a22018415c86f71076295c49782b4928b084447ecb771ae122d60e482b900220c8a31cc7b71f46108c10a863904e101b60a4806c907719ec45c8fcb03920ae40a4811e899f108c267896a8f830a4c30a8fa31fba2bea38ec6e30d3a185237ac21504e11a5e6c18da71982108c267883a89eb12b427a468d85f227ea2cec64b136a0aa22b3c235055115065a280a18142222a157c5170a810aa65bb8116824b085420e8a111115045e09282a9022e19543298d75055e35c46b68d6b0826159c6bb87450d1a167433d468d916e22d43e688e312aa0f2a2cec66d041a08544c78cb48acf194c3368b610e5a1a3425e44f588fe11aa25ec2f909790abe6b68d6b0c8a07fc42c8f59055e35ac6b684130a2e19b40df8cb504720fa410a827114360be46bb42af8826067c0a483f714ee14e447e8d76824b045c1548125055e0e42255c32900f21d9c13542af8422209c4168f4d1f461edc47181c905720abc0668d8e855f194c2b38d8c824b045c1548391105e3fac3e681250956049408b82a9072220b447188270f6e20bc7f58f4d042227a432a82af09ea360c2b3c6dd0e8a273439386b90bf513d629c850b0a421ba4336864316c21a342b342af93d21914445830d196e360c0cf814905f2156456b4125822e0aa409282af07e719546be42af822e0aa455d82b907e614fc15743f387222aec15c89e9105a238c18682af8caa03346c141258722209c3db8fa3105e1f347ee82110ca6104c17e81c9079619e433d87c10dea2f9c6cd812509ea185208bc2a91326192c38e864b055e36546c583f30c9619546bf81170c8a0cac6d289750d2d0fce6c583f3093e01e46a043f38b3a25146d142af8c9619546bf8d8b055e13346a880811afe362c32283f303e620bc3ad8975882a273a1f9c20d041e26a465e42af87e6272c322897510c2067c15749758c8a2e0410789ce8643020425d42a98642264c16e82b30572192c32a8d8b1afe25d4154850b0a2217642378cbc8553192c16e82a900763692154c5590a9614e416e82b70566192c6d186551afe362c15c8353064a0ccc4d685d90e9232f42078025055126b6288816b0a1925d6325871d935a0fca154c2c112ea0524008826b05520192190c2dd06421c746b64a53841a263a38ec2b7067e35e43298d750caa35ac20987891a9204146b886df0d2e35bc040875b0e390c8616e82110642194c529861f103a0f540e44a539b1a0adc1598353067e0ccc15c8d9103921b7c40e8fa305263d3434e8d87010207c413a8767058209aa30fcf4d03e21f6c7ac841307ea1b0c33c432185ba27a419086df0caa00ec6c2432185ba084430f8003000e195415982b903923e8c14983210f12352a190c2b30572072440e87db1eb23e8c6bd89e90dd219b40828d7d0b6e1cb465b832108de12f429c86bb1b05187e32a82111af60acc15c81c91f460a4c32285b7033e32da264c655196d0c8e3218322824b2184436841307ea0fdc2698acf079617d426481250b9e158c30f4765829200940a380690552031411b839b06322dac08d44498c8a1d92191c12102362a54550432186461a34190844893f7294c19189fa96ff103c342497d80220b3c4be4af99136051c579c2e715e52bde1088b81160621b425549e98ca619546c04101859e04024f2c003068221142dd8113030527461638af8939f067c65e45d78b16175c17549cb80fe04146a849b5846a36644d6c1050f1235424d4c1051b32263e396897492df001c00186450596048415a8af7023504ce15b81330569045e08b86dd0dc2368c1f9849d0b39251608b86dd0d36245a39fc25b0495167632a8d7f0c8620242ac851103aa105465e802503c6159e17c873e88b71914321864b1426358a1f9c64b1b310abe08b864b1b3232f420a81da822f045c4d68073172227944e88b770ace273c4a28b7e822f045c1f989b512de11dc5c789e91722279424f802512ba2dfa08bcba7171e27a41f989b512de11dc041849f12ba2dfc5c6845b0b161e244d481690b3a057c0b289cb153614345ce8117131e0abc4c44b8d87e626d45c789e9093e25bc43a88731eb23dbc1fc83cd0a7214445c64ba1833a1dba5c7cb8f17422dfc32285f897432e845d3c9e517232e44082878913512e8e411882f0df52e864e88945841e2e044b7841507e626d44368861159e217c1e586150a72144427a850b13950fce3c489a907e602044a24b9f864a233a1f9cb7f010204141f989ca973b0ad400881490242)) (q (ReplayFast.packedGroup 6 0x395416e8e531c5a03ac72382b3092238ec70e82110142395c3a281250aa6338c1df80151f822ab4294900b1fc21dbc0b98a2500dd028672982b3057203ac72386590a4e16fc00a81c90142338a248c2b9111e218c7d18fb70596387221fca031ca507ae0948e2d1c3a17ac32f8e590a7203ac72381eb02fe0b5c6d987391cb507ae21a8e571cb21b740758e470a720b74159843f0e16396c56187ab092217ec3e0840f0ea608340f588390d991c2e16e803a81f7152c1c78b5b029203ea2f5c0f11ca510d621a865f1cb214e4729852b1ca61c2c16e82d70bd51ce603c832a8e1714342c582b7064a232c2f5c7191cb515562ac8e588a9f280c71d44359ca6193458e43ab85ba2a5a075c0eb1c76394c39d86430f1d07b62aa854f0a8e1964293842d075609ca075c7391ca60f0421a870b0cd200d42f580eb03da22ec540857f0a151c2e21a87391caa394c71685eb06b6190c3328e59022a395c28585110c52338c009870a87b30f6420245eb8aae394a21ace53086a1cec3328e590dc61b7472d8e570aae17ac28547418522231c33a44359ca6387439c8e55077e1cec33486651c5a396410885570066248c28585110e82176c72b86f519c605240cf82250e5a00444c88a99086a09ca3a0c50b0f8217ac56144818902101a39dc35b1ca51ce61c48e528e271964293877311e61c4c2fe875d0e0b177c2e146bd85ea25a2354c9c10c911a9e32689de8c1b149c72b40d18abe1f6430680d10449079e04d81e68d2f22cc24e88348ce3104c57a874914921a742888e230e32389a032c69b0dc217ec7ac86711116336c008880b1b56008c32087cd03fe0fdc17c8e19081e05243b78065069519c629c82f90ce211bc66d46718dc2191620e89628c6b14fc394461f8dc2258a305c4130ca6388c71386df0d3a19043e6860b03b6387a305c4130d3a194c71186df12d917b628786710a19110e13c8ac0855b110c1564087810e143a2f5c6fd067e00ec38483828bcf0cfc3ef45e583e6104c31a409d8bd602740cd40af815e12a42518f0c8bc712742e845dd8c16132a2e4cfdb03e5150e23a8542870310747e9867482f30e040bc89288b630bdc33380311569167601583bb12b5164e088813c862f1ce418b8740897b12f4490459180fe1c921b2c365166916166808d25042233d22bcc6b70af21ad20b8c1710b5a1432275c4e109d605622bcc64b11fd085e32c852711e6085c1f143638caa2ba457683630d6512de32a8b2c895f12bc25b45778d661abc1b1c3630195159e2ab88f68a6f2b840ac45158afe15e2289c5a511f1121e291841f04e6121c28743d780560f5a26ec50f0a1616c448844d18056036a267c02f080d132670487ab1c0d12f600088a880d3009403443b38aee1e721d8c8cf102e0ca419983b1076512c65a8826a885b196450b85df0ee50eae216902d07c600041d5443f863a22921d5c4dd11a90ab621f82728207040c5bd82ad0756237a1fdc1bd0906070c2588aed08d2000c1fd8bb0890f17f4302846888f7122c21f8015052d11e654885dd0de1116e23886be88a7098441f44258caa1e3a1c7c273071e2d3a02cc14900b1031655e89ae80cb031403241098cd2142c084850e88430414722441f8b5a21ea205c48708fe09ca1ffc2130cf10dfe1bf89aa8437086c10e826a87e7038445f43cf93922414394422d86262a7c14e837f046e0a2403c822c86c30ccc135435b846a2c721a8c53f10150d3636e8a6c868709f41428045124a13ca029c05301f90c26371877a851b0ca41ad824a83c7205c50040e584f60ca413540bd81ca19143218a13017a35843c481051a8d063e1ff873a817b03943228643142602f45bb8d58821300d41b040bd81ca19143218a130c9602f46b387011012156425e802b03c502f607289b308b619143218a13046a357420981090782192c3a280bd05ba063c288850b0a72223c43187b70cf60834109898f1965063e07282b3057208d46ae810913660f0422d864b0c5214c465988d714a6187a05ec6450c86284c07289b308b608d46ae841302121b743a281af196605dc29c80bd12c6357a05ec50f004a13342d680bc82ef2f04447410981ca194c322864314263592072c0e50ca61674336868d055103a6572839081cb194c2ce80e5042205dc2ce80e50422085410680610ace0aa40748b77196903a632a80e90a2e063c08487cd03b606c6207889a831f2ddc6bb410991b6004401486550ca614c415c810881d32ddc6b540e580c2159c32a86530b3a0aa407280e9031e360c28b80110052052419182b9051a1bca0c7c0290362063c3e681db051b103c06341b18f1219540828d4a831f190c41188b711ca0724253875681d3039403085670ca603a40bbcb771ae903a615480290caa194c07482dd0faa0ae4089c0110213052419140e98552194c15b810b0ede05dc0828d5281cb0184329859d01ca27a46d38cbf0dca108c5bb8d7501d21d343a5810905ba0acc15c81c9103a3e8c7a687db05260d0c35e86788213108c2028a2f0faa20bc1a487e705761c1402140e58b3a19540d88d830e8a132403085670ca619b415481bf0c862ddc11c8d6b06a203a42078683151e153407240e9835e19ec16e88b90113022415940e58caa145428982a900662f6c5eb86530b3a190c2048a31084a03944ca80e90572) (ReplayFast.packedGroup 6 0x60672b820d1cb2026c0378215061639544e08e470cc6089c34984370c3502560c08e5b035a0254671423185920ad204ac06f0dca026c27887ab0fba3d5c47188e9046239541ae8e470a7e184416b851105ba02521aec20d040e15ac13a82dd083508c604d806f04520b7416b85390a7e1a2c72341ad8302396c106809b042a3954331806f0dca026c7ab88e9035a14e429f8e4711b229e482141ad8f623fac04d82d710be0b742b58e46830301bc372809b035a1c6472385110c22189c72a409b83020ddc04d82f9046206041dc80151f8203bc3ef409d8cb200541dc8149033e14d41f58fe102420d7404e42319c3a026c06682b919c638b4107818100de04ac72b86e103923e8c1188e5505260b342db8e46859b1a340764231813622740c0409b83020b34118801507723f04165809b107d0b367168e1d059a395410881810462005472c83b900de3f040a4837b1c8e14fc1ea8e57088e0ae421f840f15f20aca21fc43f12f1111e0e4881d1f463d643ed86ba87ab14d4167812086f710cc1bd42cd846206042228e59059a38b2118c3d5046110fe4558982886b01e47b443d583020dde165845286af00cc21e408985ba02221a1c34304a10a660b083330955098e25482790c6d08c60c0801f19c63874716820f1cb204ac72b82311caa098c15c8298824b14fc09242999cae396472a874500de1b9471682b305ba07cc3e98827105a1edc47189cd0d721c9a131cb45103a20843ed87ed130614c42078511012d08c670e81811c5a338c107806f1cb21b941178e470a7e08c416e81f30fa6172441688e30d8a1caa118ce5919c638740c0822f1c8e0f54037853f1c5a083c37281c916b220747d18f5905261b1c1fc422f80661522095c01f0772196454b82cf023214d4090812306ae1d7c04e812a830338b41318181151638ec70e80d11c8e08c4066822f05722aec72a422f85f208ba118c06f1556395c28b82dd046239544078b7c84630b7411741b1955a00940a4846f081a14e41358a49046206c2117c65f0cda01bc5558e5716c22ab4012814908de103429c89c104d6292436c82310d21079e15c8fb681a3034408541819cb2098c71d806f0302395c14c822f1caa079c72383238a7e2c220f3c06f002613c41dd8029001a00a400982cb02920c8c0f342998302395c72c8e3b1c5a01bc70e82991caa08441bb84350826391a21ac06f1c76387472a8e2d04220ddc20782630767042c1bdc14711362bcc085801108de1dbc2ad876486ef076c5498982853338ec03781811cae396471682630532391c157840f059b0b3416e806f0dca226c179820d04622d6c56187d2859b226c159876f046608c4163826b06f60ada14cc66d07761984354418184c6060470e80130971060672c8e2d0532395410883ab00de1b940c087d2853339641318e3b053214444be42998c9a2a5c4ef8e4700de14fc3a4840f05ce004416781491136046408d82310ee109c62888a6884c709c471d8e2d0532395c17c8ce304c6203470e426385f2083c037851705660ae413186f316fe391a14ccaab04e3338c7168e591c7609c470e806f0532395c28b86291caa194418582cc853309c416d8e1c84e30a641388e56861710541574271841e01bc28b82711382083c037851704e2395418582b905660b740f9882f0f9a1cc4166430b841e01bc28b82711caa1764166c9df1c8d0a6603786e50252060603784f1158605ce19f878c8253083c2fd82931e9a3e8c075c1f30143129c5ef406f9ca602840c080eb077e004c7e08afd103e11bc112814912de0ddc54c806e81d7394c0508087030239640948e550532395c075804b1c5903ae0758e4719c610740b98b8485330b3414c41298252060672980a1010e06040508e530a160c2c72c83b31cae394c050850b0a2203ac72381771caa104c1e5885d0fda2dd4298430b8a5238ea0c0ce1d1cb238b418580a101d6391c729850b0a22060472a82110a5238ec21a85e48303387472c8e2d061610d421f820d046608c43ea82b905660ad43b88011030110fe72c830b0142394c44d850b0a1e176c223851504e6180c112443581422c821d9ce5301420452185c0eb1c8e02847298ce3041e05cc0f9882f0f9a142c18585111caa0f6420e8e3b170a1832185c0a101d6391c729850b0a221cc42a741738142394c16e884b0a16164c15940a181420bd40b942fd942e143438c870482e70acc165817283d7087c013845711c208120b9ce5305660ae4050853901d6391c70e81731c7610fc72a854119c6009c5b7878e82e7387415982b9014214e40758e4702e6395c0f58e550a82338c013820b1cb21d14024803b1cb507ae05081778cc62b220b9c2b305720adc050853901d6391c21a8e550a82338c0138b6f041603ac7238e550826394c72c860702e61444360870907961e2c3e68e5b158619ba0b9c50d142e17f42ef901e814302840f58e551c5a14e472985551ca603ac72381731c3a0bf425c8e5702ee0c3471d88dd0cba1efc2df80390a220ae429842fd802600846718e3b084622120b9ce5301d6391c10882fd072207ec71d882d083a238c671830d002a19fc72b40a19ca615540f58e551ca638b416e80a112d2395c0758e470a720acc2488e3b0cba00842df8511057214c446b855306160ecc23d8ce28143394c2aa853903d6))) (q (q (ReplayFast.packedGroup 6 0x79e29388f30ee610b4542416f897200ea074c50d0a1602862c5853916710016513800480c307b4479400580de01840028e431c8a3864714869d02de028471f82110eea1c747d18fdd01d102867228e430d3a1dd47d180a119be0dec0c48e3881431b8c050416f800a390c71480611c8a1b8c037869d1c32079c71f821101131c7404487d2800b0184037800509e219cc0b78e6f1c4a1a741d58e4f032e185c733419789e219cc71a8e6f0d3a04a4675859b0c823e1c5928d550fba23ec2fd8f4d0c960f6c0e882670f8a0c9413a878303e21e5c10686b1032e15021d5ce6f0b361a7427886730c823e1c5928d55002e29744f18db8846704a4675416f80c20014278867300de05bc71b8ab30d3a08cc71586411f0e2c946a4801714ba278c6d642338d3a14fc3378881078507ee0c58233033d05be0b78061000a13c4339806f07aa12ac0fd85050d3a392c10887751f460abe7db82b90d4507ee7348e510422104c29f82af03f60eac73644ab80de12ac11ec59b09e219cc34e87dd0a0a19047c38b2511f61dd47b78d4d00e6166c34e864b0a12099c1ed8e4d01620ca411e84c5160d141634e87dd10fe166c29f83c3921614141e186be8a13353408c82cf04ce0c945378b62895701bc72884f10ce62c7c1efc53f11850f560b78061000a13c4339806f07aa1a742cd86411f0e2c943ba8f6f077604a41ef80290812103c0ed85190316354a204c2fd08110f7e1dd8bcd19610f560378b1f07761904019812919da1ef46ab8477108d0dee1b482fd892a18ea154cb8307b50286050809a846705244ff814682df018400284f100de389c5a9816f03df386c0c4c49d03dd05be713869d09e219cc3208f87164a351c00b8a5d13c636aa0b3c69d0a2e059c3ba404d892a01320b3c63b1ede12541e5804d881e0132002c0051c4a38d4730835b1c9e0dec57b8e6680d3143428585fd05f90016030806f000a38dc717869d0dc60efc0348e310bf63d640b38e2b082626144ed84771b5a24ac6a441678dc6385c34e8293077e192425386531a9238cc039816f0c723372034c3df000b0184037800505ba01a470f86731cc61a740b389dd1cb9059e34e871d1fba12ac72481f504ea07442f18d4e80d30184037806901e20b74037835b02ce1a7473483d51ca220bc209865a82cf0d6c1df854905ba17ec04d8f4d03120aa431586230b861422034ce270dc603c4710835b1c36104c4b1400580c201bc00280691c3e39740b38e6280d301a41df806f06b6152458f82328a93146416442a9930e07ca119c6151f960efc15982b90c92129c7db8bdf05521eb467341898722339a034c06f1c420efc324860b06b6386a002c06100de062407886731cc61a7438e8fcb1fba12ac72480050c823e1c2fd8f591b6a127c4bd85d1128211c46a78ce504ce1d1c0e8400580f200ac37d8ce5033e001415b8299029e08cc034813d0f722a9a255c71d1fba3f2c34e864b0c8200cc255884708e211dc6a7826703a21f1435985418db20a22255c3bb00f21bec6728369159a12542e88d4e888f094c125443f85722d7a1eac3911cd1059e38e8fcb02cd0b2636e86e31cd9045e446869680c300ec16e83d500c238fc70c84ab1c5101861ea803b00c2389471a84b91ccd018603083d5007601bc22382c91c6638c428b833f056a0f6c15c81171a910b261648447087e12e616e84ab867e0ad415c8aba887f399428b82dd067e0f3c15a83db057202f423b83cd104a21641298f4d12a6092a164ce2105920eec28c8e230a2e0cfc13f82b500e60ae46a3811795b211dc38b406187aa00ec037843f00c238bc7188b1d067e09fc1ad83db00f238ac08b8dad067311dc19c406180760f54037843f079e0b7419f82b507b60ae4030847709562aec72e44ab867e0ad415c803b07aa0b741ad8abb067e0ad415c82dd1c9625943ea8a5319cd129e23b894e892336c46708acd1a99115e10887c0888f0f3c19f82b50e0e1faa21fce1f1c420cfc19583db00f2351c6d5847706b60ce470d4359881e0d6220dc64b13bd0f7e0788e2e87ab0f5401d43cf879e19221ead011079f002c13f437b81e239821acc20d11350b263728e191c42386c29f867083cf03c471e418981e2387a0b3c1e70565026e10787d280df026c01d8ac300dd026e17a809a824b04dc532813c813b1074485409587be0c3a037c06f0096026a037c37b012a387404d806f1cb2027472b82c91caa1d140b38e470c6a049416e8ce3004e2dbc00a806f09e20524237876f0f721f1c55186330b11059e72c8e1d013a395c1648e55012a026c334818905ba0f3c39482150a72059c6714189813619a40c442c9813601bc04a8e59013a0b247238e57038a007c018853f077200347f583f9095201e46d942c98136048e01a8548813b01bc72c86e5012a048c723853f059239543208feb1116027467141239cb20b2472a8e1d00de025432c809b05b2338c10a86e50c2a3f2c0e482b905261edc1ac801f0a6a103c1f5867b091e1d0c38783650245025671d809506f716c404d435d8c2a0a4c5208fcb0f6e14444b981c885ff199c17f42c98c4e026a04ace591c3a025403786e5013618547e58b750391081e36986b2835b081c2b5827505ba1dac16b84951211060629f885e812b01bc72c80951cae145c10686e51482103c0c0889b19c5) (ReplayFast.packedGroup 6 0x1a6c30384a3105e209c7c387bf08ba271c0cc84711c32246c71143dd8cce17aa1e1c6670cca38aa1aec35d1c9909fe1ae8e3284a3125450a8a4080e301c42df423d8f1e38fa119ce350dba38ca086c4130c82184424e8feb0a2204320f7c41304221f0433d865b116d065e73386dd1cc902de1498fa30f461c642888ab911461c3423882b9089e02da08bc78f1c3101c6038847b0a3e0e3a06ec0050cc6197c33080dd022e38d4715806f1c5e05fe29f86e5113d045e002865f01ba01bc3318661022e05fc3398b1f03de39bc73081971c860f7411941ef8cc6197c330811703de09fc11e8673163e0f7c3398b1f022e191c73182511b6a01e414985fb1f463d3437d8fcd19c9094624e864304f21e6c47488c510ce20ac7c383950a76083c00a8ce4808b0114128427f83de197c3398b1f0c823fac323849d136e17444a08d4f0f7a339211ece45031238f20f7cb1f0cc2197c7278e511c9208f41e18e3882ff198432f806f03de1794730869b00760b7413f80791b723ed40bf8f4d0a0217ea2f2c5e50cbe19840f7806f0bee1b743728e5f067e197c01d82b505ba0e0c15c870909ca1c7c67245f78d360cfc32085fb1fd63d34459853f056e0b7413f8fb500f236d22f2c65f0cc207bc03785e51cc2390c34d849d00760b7413f807900e636e46aa817f0a0217422f2c65f0cc207bc19f806f0bca1b74372878d1cbd179634d86410bf63fac7a688b30a7e0adc71e85f705ba3ed46da41ef80de393c72486e50d3617ec7a6803b05ba09fc7da80791b61045e70b8e251c3e386c0f7853f116621b47ee860681bb0014330865f0cc6190c03785e5163e037471a8e2b1c6e127437187b11fd6045c2f5c78f1c51045e32385d1128235243de8cdc81bb037400285e50c861e3c0378b1f0cbe190c31381171cde017c73586df0abd06e624e85ea822f01bc3138b1f093a045c1648916822f01bc3138b1f0372045c72241b9963e127432380e90bbe14442af86e3037233b43de8d568c4f2c7c330865f0c8e393c7288e390dc6129c7ab8129092223a4251861b84f21e6a08bc65f1c861eac08b8daf0c2f0d0c306c2c31561045e13c81170ea90d0e03c829906860ad206ec5e5000a198432f866300de385c7138e251c3612743d8876b1fd609d413c88b31b5614e403c802b0d4a142c28780dd0352279a02fc0e700be04543d28a848bcb001432185e50f1e198432f8e4f00de390c24e832b0c1201cc0748d550a2206e22f2c0050c861e3c03780050cbe19842f2860d0dba185a050c05f0142045230bc49d067e0cac01d86fd00e60e0c07485110e1239040dc8d528c1b01bc002865f0cc218242f24447888e072a304c69b0abd179632185e50f1e38e22f2c6090bca182e19f803b0f460e0a304c69b065601cc2538d4c8c0f0cac01d807905ba3ed46d543c387ba0f0c67041ef9c4e38940f78e1e8c031b941ef45f7893a191c09486410ba23fac4db8ce5159a353a2f5c1b90a2203a22f2ce4f0dba39322efc41508e9176629587188b9b01cc49845c99b6236ec0c48db4847f173411f431d8c36257c18e82b28b8701cc6a845b78a52142c050900a8b27128c31d40698ca601a22c4c073166515762d3891c8aab1ec42518f870ed6271c13a81d11a8d00165648004807b0b7416b400580de001401e85551c6e15742c485b71c6e0b342c945b78a92164e2b68e2a8b1311cc7158e370adb127431d455f893a245a2aec03d000a021c717447587ea0754433851110ee22c428643858a6a040424790a480cb01940958e2286fb180418b42078dce1b8473641b19fd622ca01eca270079063e6dd820719d9059e1be82b6807b06c42aa803d000a01bc0b38e191c8a38fc34e82110eea3e8c1c24167800a06c401e855500de11d40b3855d0d3a166c37387df031e0c943d487ce8abb39a47368517019a0b3415c85f71ca1059e0378e271c42388c03281671c3511d655580048363155401e800500de06c472286e70d3a38640948cdf16c21f7c17c83330ede11bc2ae8299035506c62aa803d036200121a9c59b0a1106c62af806f08ea192c4ef81b10d3a03343ef83530eea3e8c2c986d90c6106c67288e6d0a2e2d8406682f903620ae42ec8cec8abf13c40378b531c4e1a7437384731c36142423a8e228a1319043e6888103b63e3c1f78244807b00f400280871c79126e0858ce488e70be42af86850d0203b2103cacd1aad00f62aa80050e2a01bc24d85091c3e30a46168e631cba1a7401e8e4908e61624329841304221464581800b09a60ff423884771172353c33c8267040d12e6108856c807b39741dd803d0b6d126e20d80f11c9212e42c484758eb21f7c17c837c88e726143088af5013e11cc23a856309361ed22b6c413093a0fd42b68aea8b6f162422b45938572113c48945899cc61b7c72f45558bce00122a7c2cd0a93157c17c870301d9063e06682f9031e2d222a0c16f1cb9142600280878ab2021a19cc07900e636ac19c8d468973192c34d849d0bf6174422d871b1a9d12ae24e895c879f0f3c01d445b8ea626621bdc56706f510b632c853508b61d7a1f2cfc107572be41d543b388660eca1eec45b05c10f5623882e087871b9409443ab8ede11bc304876486f7007c294900b0a16152c2a985c30c5a1f0c2f083e51fc211420f6c52707ba23cc1f185fd1695)) (q (ReplayFast.packedGroup 6 0x39141088207059213f413188b31b763fac03c86f885931a6c7dc864504f233b45168dba840f12e4722827f0256081a13fc49d0ae107be2b68e6880cb0374002819707da07a4335806f02e60224713869b093a3884373809f00ca38620cbc06f011201a406e8005032e09fc38a81ef1ca22db4335823d909e232a0f7c06f0d3605cc002819704fe1b940f7808900d219a471b8ab31196278c6d6832504fe1b941498fa307e213ca0f7ce1b0cd2385a0cbc17300de01a404480dd000a065c0f786651ca22db4373869b05263e8c2fd8f4d13b23e1c4f18db10c8e01e437d8ce109223d8400a8b251c7107be0f4866b0ce607bc737859b13c636e4017869b05263e8c2fd8f4d13b23e1c32380790df60034675800f002a35545928e4283df07a4335864303de19cc108869b0bf63d341ca82931f4608f419282c90b36232a164cdbb03920ae45588298851b0c9411ec2110d3e0ada100c2790d5907be73486730d3604a4673810b0b861afc2388477052a38fa0cbc06f00d2022406e800516a608f47138e210d361eac5c182b702320b742be8e2282e701bc34d808900d2037400286431c3e3974731817307da12740cb8e2f0cce3984339866f0f5620dc3b58f571fd63e1c672827511d23fc436586d303a2353c2e888f51c7a11c400a8b650a761e5c2e48aff0f01065e1f68e5d1cc607a433582110e2a12746168c290d36033415c81c9103a208c7ac8f8711660fd42308417083216342cb87b482e701a47248e1f01ba39740028201042201bc0448e630cca398438e8fdd072a36d434d867300f204a424d4089811201a406e800500de05cc0f7828d093a1b9437081971c66199c73541978dca0b2431f812b13f2065a164ce310cce399a146c08900de001406e806902e607bc1f681e90cd60cfc01d87330f2a162c2808b3883df387c2a0845d1c5d05ce04480dd000a05cc37286e103dd09fe1e18e4f0cd238d20f7c1ef0cca2aac72641ef8c8607bc735423d9c361994712417380d20014724866500d2022473086dd02e6397a100ce2f0cd239220ccc5350e31065e71486671c850226002803b067e0ad415c80890332037403789f11f96065c1008446811301bc00280891c2e066470d80690cce389406e8e21047a2f4434d8e1f1c46187c31a840f083a0b7466d8aad0446226a11ec06f01ba38840cc8e1b0d360a340958e1883330224002806f0cca19a434d82930f7e0cfc71a80dd1c6201a401d82b503321e347194233802a0f920f7c7a30e322ae47b24089811203740f48005032f179c335408980de1a6c04440b78d3e00ea044c08908ae037403780050c86191c332808900d2397405b8e3f0d3607a409483b319cd02de34d812919ce02dc7328517114611dc3de8d50820f0cfc08c408980de1a6c2fd8f4d0c0d01a6043806f000a065c0348b1f0466037404481070cd207bc7378e4f0dbe127473581e7022e390a0f7c005032e01a404481070cd201bc58f823301ba1b8c1648e5103ce12747228117882611d2083ce350dc638da044c06f032e2c7c04481070abe393a083c08900d208cc08b8197000a190c03782931f46041c3c78e451c5238e424e876b031f09d4086d09d102a26e2083c2930c86043471581070846085431c835c820f129c6a6864719c2003c2e6408980d2045c119819701ba001403786691c6a2c7c044837b1c51022614986690c86022466e8423042a18e413f40898cd200a42f24069800a190c3c78197020e01a472286e31c8501a60448233022e08440cb80dd031e39bc72786df082639ac5818068831f022411981170422065c06e86e305923944581841300d1041e0448233022e08440cb80dd00de115c34e8e6f1ca2391420981ef0b461d1442c8e6d00d3041c0344089800a190c3c7819700de2c7c11981170422063c7228e430dc602220c7c197000a08cc08b82110c8608f40c78e6f0dbe017c735418f800a065c08b8233042208f437182c907ba00dc014806f163e191c49185570b16142c35284070a22279c20783cb1532216442d8fd51e9a21dc16e8fb5164a063a1eec19701ba00cc491855700d20db44f3423d80de2c7c3e04117832e389c71286e300de1a7411980050c8608f470d8117051b127404f423d800a190c08b80050cd2385c0cb8e271c4a1b8c037869d046603741498f571ede21dc2aa8dab07be336c21182130522272428880691c4508ce06e80050c8608f406e8e21032e39a4002806f010e1a743238e670dc608cc7188669089e392a119c64703d219ac09484a719ce35440148588832f01bc002833901ba065c119864307ba00ec37e8311067e190c1c1835f0bd62f44100873f04d508ce11986670cca38ac209869b093a21343098d48846708cc335833f00761bf45e8820105ca092c146825b04d508ce33482328bcb191c25385891a9108ce34d833f065600ec03983831a92129c3d182328673065c037800501ba1bf415c803b05ba2aec19c419780de001406e8643032e08f222ec33f0ef1113e24e869b0c8217447f58d51128201cc7ce8ce6832f065c2278e4b065606e42e1444f832e182472541978c86199411e844f0c16065a227c69b065601cc2538d5086730ce471043df93d6351c23b894916490ce6321832b07be386c19c811687bf0cac0398d4700f236ac00186fd007619943348e251c2e) (q (ReplayFast.packedGroup 6 0x79a1cbc39707ca11543c4837a87cb11543c48a9b07c7155c01989230a16279c24d836c872f11541c442518dc60f42030c57100c1079e3718e1280c301842ab80330b722a6c1f240618e02168c22a82510a5617342dd81e700c2196447985270a8e10041cb848b07c514ae2d184550aae00cc491850b0b16144434d878906f616a2128c5a304a214ac2e642518d36155c28585111246162c01982508a5714ac08a85470ca62a5c1678aae84a309447c741e78b9a079c2dd45cd8b923b943718ee68b931b7c36e8ee88b8739fc3718e7c8b773b043718ebe8b5f09d43b545a985263e3c7b78495080e103c1e589e31b9d168e330835a8aff008421e450588ee1612276c6e50a09121e28f84868327064c4d1405f8ca6017a0f6c65903d912de24184b686c7120c1b1431f865218c2116c31f0c7907de0fb822c81cb0a04072405389da014a29bca5b0a6d06362bf818c86db17f41b644d588921352078c65f01e111ce33084728b2f120c4a8434d8e2a0d322c6c3bf0019161634e8a3c81cf194c0734581853a2d9a22dc1bf08b515f62d086e313c115c63348ac88ac31b747594397872e16a43fb442f926a10ba2afc45b138a1ce46e2832b007624d419f807305ba0224279cfb502d213ca2aec5e70a85155665c85611a0d0f7e03b83de89fb18fc27e45438cd6289a2a0c49d09fd14d61dd8f7c89ff17ec7c78f5909fe0fe227ec4f909f6140c7b944c79e9a3e8c37d447580f20f7a22dc739016d0a8e15180eb841e03aa062c9af145203141b2c875081e14e47a6836488770efc05c44398d36129a217c10501110ed629c840f06c90eae2078a450241095603e810a828f042c1b4843b028e095444d43659136265c237435187721f5a119c3510dca2cc205bc9c5016e24d4044416f893a2c1207dc4a300a1030e20a849d0d3611d205bc365016e05544e28a9b0aba05bc06180fb0466240c21740fb82aa021c2ec8a9b01f6333c66b8cd50dba1822038c0150caa01c20b7c36502dd0c365018dde82df030c05b89c503d205bc6678ccd071208e44818cd30aba2e5c5cd84f10e5a0ed411a89230aae0e3c66b878f0b16142c08a84c71996144466a85d50dba1d1434d88a31456291c2a18f8e82df02dc0aa84b908b6055405b8a9b01860efc0f48df104220eac043876f044a01642078df505ba14e46f9898314160c32061c9c5016e05bc0614365841e10ba151c415129905be0aa808715360fb425481a106561bf419f803b0fd601cc0b2c36502b9030e15180b7138a059421c816f041e030a217c6fd07e200ea0b7c42f02de3c3221cc43902ca13f4217c155085d13f668a8211018510e60aa8d11085f2a6c019855707cb142c09c81110df905961f28164818709e425180c307290f961078395104e3e8c5ef82b90df905961f28279094610bc061c82f039a3e1c0618165140d10be3858fb487cb0e2468843ab80220f92156c53910e6142c7b7893882bb10e44c5815d13ad08ce1df81e9044a0eac119855305590eae00883ed077e07a4112819f0ede263c29c83ab05ba2e5211bc23707150a8e05b815515360cac19f803b0006001c179855d044a05245ad8553085e0a74151824a897300a425c44f3a006281a25cc9230aae052424d85af0f41126e2ab822488b702dc0aa8a9b01f715740128149081a03ec11243d584f21a6c7dc40d387721f7c06987d6816f179c08289c507aa37e405b8e07093a1a6c195833f00e604640b48b891c090f562f380b7138a04141ea849f07da0cfc195807300760b744e281550342073e1c183650872073c13a82f30496096c5ad443982c6055c4d043d5895209e419f803b056a0b7415c88ed0faa1394207820d11363472166c65507c50666254827908b502de30982cd020a0f546f784171c0e066470286dd083602dc70143d5820a0b3421c83d4892309e434d8892888f07a410785848873106c20b8655138a10e4080844709461a6c13c84910dba05bc79d449183d204a47dc88f5130216121eac9c51e1619540808f1707aa05bc78a43d587720dd478c84a30d3609e436e889311ea0f5468944858dca1b8470844178cca289a166c2cd020a3bb420d816f1df50b36166841687e30b7415c87d4859b04144e283f11a7e364c20d84191b320b346cd82111b3a1a6c13c86dd1f710fc64e283f0816f08444e28df90d3602da089c0330225115e4e3869b1f090fc6082843908ee106c20c8447067e00ec15a816905ba0ae455d82cd07e23cea227c2ed143e299a223c16f1e7110e620d816f1e51106620d83bb152e0b3c32985190f4619942c04417938a04146c48f0b08ee0cfc08c87df1e2e3c640b483f18dba14f20b4c1550b1605a40b2815f0f2a1e4c539836513110f9e03f810a87bf00ac1a5413180fe04c21eec0330695061600f86ec826316ec1de89e520a60d04006813103090e3621c838c878712a413c88ed131a0b745d043b3882a1d6a1aec21319e90d160cf8d0a81d7208c41780ea8593051c0cf426385722d62069c2f901a5081e20a875b174507be29587c88177083c4a084150175077600b8a3e828b006c242814503ba193c1a283e6836301ec39241978102042a0b9c19f1a2501960448069000a01bc0b9819700ca15b471b86670ce639bc4ec853f036101960cb817300de022406e80050c8e01940f7856d0972) (ReplayFast.packedGroup 6 0x197c1de901081e72a5c16e80f28bcf14fc28945dd8bba201c74445e5966225022eece850a7e3a222edc49f122d16de2db819b07da280c08a45d9831237322ead00501811746679818919ed03ce29f80f28b4f14a4852455d8dc21b9c7594513895209e440343818952186a1a5c4a91375085e018834a83372ddc3c7415d890622242898216822b04540ae8e8d138a1a6474b4179867a0f6a0aec11507023a6c2ae8e830f1201bc0ae81051d31057625c878900de184c19f832b007617b439c85a702f2370c0d0832d033612a40ae455d870204542ae84b88b87147c51b4381870204522ddc1051646385a2d1c5a307b5158604087248a4315ec29082c112850e061c08699138a39fa1f0c48315da136c2e0862b0c5a1cbc1f04381938a16ec2b08b230d320e0475445bb8d323aba2b0c9c5064216b42d28081077a1a64396819f0a4e15822d4c08106c613ac3b445a3944212240e8890f04ce16563be85788acf01ec7b44557833e33da295c52102e1085e10b808a87d3104c2ab8af4822b045403882c31d1a0fa4232c10500dd0fa674d83e91d06104c485890d1d3d0fa674d893500fa3a8437383e906a233ca1f4c213149e075a161c07116462144591807111d60454591807105860e04373808104d223c21c0c9c507d10b0e1618015077a02047e042c3870214ac1618567092a11922b3c07b0115119620e84648a57271437383e9820a389a1c0c2c305d21d3a161c10519b504ae3ad8640815726f41eb40718f1204540558e8d1d363a640958dc3095209e41c08cf300e20b0c74140719b8612a413c838119e61c0474f876b00e23a82095ce8d1d3604ac741841307d233cc10980871d3e272474e805f8bb2017a1f4c0b5077e0182095ce9b07d233cc20e8213010e04ac74f89c91d390fa61df8a2c8473021c74f40ab81563a3c0c280871d2906164e2810f1d2d02ae08a80ab1d460614742841304723714254827907020f0c67a42399d46104c4e28ea9077a01ec0428cf504263da440985fb0dc61b7c7538aab1d49061675181b1010237142548279070233d400a83bd1f8102ae08a82390156061211cc0ab0a8e271411c852a8587104c1e14239970e271411c83e9058615866e682e919f10b0e4e2870102120b0c67b8cc70dc612a404f8cf08aaf2694520454780f612ec2d285ad0e5a149e03d84af081611aa055c0070002149c055452b9d5e371c25482790ed61c0475640ab805602ac4e28025198e33e438084a904f21dac67b40ab938a00dc11c83e90e0204241618eaf1b8e3ab425480aa858710741098a3305860ba6254827907010b0e6e687ab1b95054617482c2822b39d473983bd022a01fc0988e7f099a39dc3738151001a0d2c7398adf1ce229042fd85171eb239ec0088a9719de0be40c08e7c82a301fc1de8e79000205447388527805624520a8c001013e12a482d8dbc822b045401581151c2e149c03d880306962b7c73880871cfe39f42e18a410a22142c28685390b16165416b41159c2e05442938001000e36f423e89151cfe39cc2548e791ce2027c2e186df1cf6194c08a8a970e6e3f220a8cdbd1c2e05443808527820a39da0a8ce73095239e43358e7d0a4e39dc0a88cef083a0fd44318feb1ede071473d812b19de39c404f82910b8614443e445278dca234a0a8c4a902a239c400a86ec82a339f404f86dd02a23f2227cc07d01b912060828064889f128c43743e380fa0f721adc477089d0a363f980c0836f11dc27c418d88ee1afa0a8c6570ed901862fc8dc280af018401785570a16015c25a8a91051a063420340578aae142c030802f077614ac02b835b0cc2155c285850f0a4e0184017815080af155c287850b0bb6149c03081b700ae0f8a1bdc6991a450a362ab8061005e12d4378828d152105461bd836d13cd015e2ab8061005e0eec82d876102a2015c24043e393ce06a41f1452b834a01dc45745278e720182161c2c3056513ce3718f0689971b8c2b044b98d362c2a24dc69b0d323b52200c6991d810e3658085dd207d0e263d5878486e717a435842d58dc608d623b877a80c308d4030428d880e16b41c642518dc61002030c56700c1043e46782d50641042658086ab0995018603087890066043c376406180c2155c38089230212162c1288dc31d063a7c73a828d1d421b8c465837307a10a360308557021239d41c48e9b0a1614446e182790e8233cc2dc84b884a3248c2c5855702120e24380806104a237fc05b8dd31c0237ec37188cb0d320a32128c7890aae0424380806115360944769845b07c5094654d8fd505ba155c2858511021200cc030825109361a94203840f079621643e68f4d0f623ed476a449b80c20e242ab810915363f5416e82510a16144422d8ecf0972116c2ab806119fe045437a8ed084a33ae422d82511df1100636e8f34821f000c25d85ad0002155c08743d98cc239e2087c50b021e2b8a1cbc03315490ce601986ec85570854211891e816f374c05b8dc283cf079c70a86df1c21018611a8060851f00841308a7f007e0a3c15584e681330eec0148433052a20cc00684e9013227fa11ac23515f902ce78286df1e110186030839708b60ce42dc8a9b0aae02cc2b38fd50a16371c6df82dd0a220f6425c8cc686730e5c2dc845500c20ce401d833f06560b7403984f287cb128c4fb41e78dba))))) (q (q (q (ReplayFast.packedGroup 6 0x9d4129824884f705ec240423f806a19a449e817b05ea2ddc13d81250ad60b6411f4227844e155a1cfc0350cd205ec1cf83a70966275417a8b430aaf039415b454f820a3bb2153cae909d60a9a289c699162913fe03f891488cf1a6c233441d8d3613fa07ec4a90a260fd477a8f011dfe10743b580fd1df5151e176883110a9150624185a68a2712a44a0450f893e21ba00dc3b90035140e1de901289af062c6a144cb8d321a6c6914475894637ba239c3a516b9119e2a085010a062ce2153c597054e2ba2114cd2b04523cf2220c6e51e1110ae34d86991e5d00b60168e8e834f17fc0d343e1820a00121efc2291e510db607a800f00c50d7632a83e086a3041433943278dca1b9c793430b9e761b8c79e42ef9a561b8c69442cd869a29b436f8f42858736743718d9e857b1c0474a421982da3a9a026c76b009a29020bec2dd07a105ee19e877882db11cc2a740758cb201d20b1c079005e12d43788a9111922cec267836d07a62bc209cc797115902ae055821882130cac003833f0076021c17981390856141c3ca4061805a018439c89c50c160cac03983ed034200ec2dc806915361bf419f80c3810e05943f5406187da018422a80c3034212740be802d010e04243c48a9b00d205b409a88751eb21d4c0b1894102f62b4c29c8225198e33bc1c08cf682f7029429c8ad282c704d443c88fb0b42127474487ab053e058c4f7416d9d6a05d42658608818701e4030849d08aa05f401683bf010e3da401580c3058601a409a88751eb21d4c0b6894115a603a429c85570a1e1e6c4f38275141905b609a887911f616841df8e89053e0c940748fc30569030e03c83bf1d1605d405c80c31d6501860bd8061057a3a843058dc31cea09e4016808702d90af601688cf064a0c842c5806102f602040be83bf010e0b3434c82ef11960af2177ce891b7e39c41c088c1053d0b360168321119e02040bd806107da04540be83bf1d1637342548175033e1cb43be8cf9083e2574238864b04731b5c357406182fa08e474184b91d4202d401683bf010e3a7c371860700c233ca161c079077e3da419e81a50be10af60ba85571d621b7c30342398a8e00b20bdc17d00ba00b40bd8e8309723a8430582390dc6027c0bb8e9a82f700b419083b1119e05ec146429f8d3222f2146c9b9168603920e7c0c900c905f62db802c82db1dac74f40f388ee28a2027c15d098500f6040815d15da136c24185a90b4a149c28f84410599006e00d816c805b00f40278e99093a00b407982f900760324754806515a621bc29c887508de3d644a08cf481e700f40278e990d36127475380f3039e05f475441cf809e00f474c8ea701e6019424e83ed0e720cac01d833f0ef206846e2807305ba073a0becb5313f903ce24e89351d5216bc0eb404f807a2714754869901020ef4016804f033e33d44a08feb01e63a9c17c8a9709ae3a92079c081077a067c67a89411fd61ec2027c4950952013c6e2403d81e601c425c810500ca0cf403887df0bda05f427f833d0fbe3a7c29f803c82fb0cf403e84950c16069410c8ad502fa100a01ec33d1d4200f415b40f3805a03cc15e81050952271414f8b23051a389c34c89f8853f03cc15e8105138a1e2414f428d938a2c8c2f98e211c4e14fc14642bd88aa0fb42d885e902290a7e7138e170bce3892079c0f3035304145918daa81e7115401683ed03fa04542f48105138a02041de804f092a085c7138e25017214fc66d83f9061621a471188e301e5013e25f89c5042e013c0d48b3a82571054095428d900e03f613a80a281b3099c24481d1053e18ba051c2270cc6020454683b711b1013e1de8567005601e452588c901b213a409c80a3009e03f2141c2ef04d500b60168e8505063a0c0388e8b03120a347444283805a2714745869908aa0fb41418dbf09520af473882c304f219b42ee895716250af64e28e8b0062082c2ee827503ae17aa141c02d0bd6085e19e81a503ae1b5456a840283fb2d4414182f5169a26e415e82b2805b0fb401681fd0e720cac01d8935138a06843058dc500e6019416e8935067e0bd417c81cf839e39da0fec02d00e32714217402d83fa01c474c849d1d520fb423a81a11b8a00b473b8279042e3a9c17c80cd0fbe03245a980d5150e091c2c0889d06a228e41ae8ea2842f0e0410088c50b162d4c0e68145875206741f2402d9d32127475485b11d4e1eac10b807d00ca2d4c06a8ad3168e14e401680a480e3020422a81fd1d521a641f6835119ea186c0388e770c9e2c4c75381b11b8a051425482790702358446280e1138507f60fe8561051b0be4064848083fb04fc2b084b90a260d442e883df0c160c9c0fe8e9f1d6a39f46e58d670b3609e4070828d140d07f6305853f0bb20fe40fe88671cfe35a43fa84668a2701e430043df87be12020fec53f0312144a09fc5610c3e085a02ec05d050604fc14c89b9063207f230fc07d0901186e04082168be71e24712455f8abe3a62193c01b091e0c9c13381d1126617ca261c08b09b60d8e1b184eb09850e660408399074a0a241aa460b893a12a46e146018c023ad42b68e9e8c0314fc2ec86011d42144e2898e748bb317646e14607882a25b22fcca230b4a149a061c60901861b7c67c45f7877e24aa062c477018917b637386e51d69174667a85d119f117ae4788e848bd3) (ReplayFast.packedGroup 6 0x2047478699021633d444a803302da3a8c753866104521daa0cdc04d015a018401a8e770432046419e819a8433013405680611d521a740808e85006a39dc75286df0946066c22b8f8f00fa0cf43d78d60820302b402681011d3208642418900843302b402680611d1e04040fd8e98820301340568061006a39dc080819b9d1e11547548b5304020862080c04d015a01841f18e8e809b013401a819b0202271473a4101809a1154217404d806a066c111804c80eb01d40804223820a081470b404d833600d473f80611ce608fc73a86991cf604141118e17003e075c7388275009908fe0cd80351cf639fc0308e730b361a740828e1700fa2f3c1ee8d59164e39c2026c5170dce088c008816d19de39f4026883d07b1088e08283971c2d066e0308223033608fc08c834111d508fe74b86e702fb05f454b4223844610640cd42238336046454b833d05ba041471386e707a1066e038819b0446164c2ae8eb30d363a2c28b8455036e19046b487cd020a01941e68471092d088e0cd822308aa063a111c0610336164c74b419b8336088a11dc10502f20192111c1050f1201920cdc0810336018401a8223047609e434c810b1d162b2c75985170e823abc3308033086e04141d384931c4d08ee01a8399047604143c48e22847715743ee887f0c821f3430a8fdd01020414085823b0cc20a2c0ed8517081e0f3423881b30b1608fc122428b8cc2386413dc033086e124c1d3423b810208ec0ed8517081e0f342388a4b036612b42c580cb0ed209145b2823f8a721a0a11dce87133a33c2114c495074d088e0408e931d2e3a0408a85170bd23a5413c876b0f6212543e6895908d507ee0de83fb090612dc25e8537054e0e94594419b80c21584746818f820a0f8c032418585f211ba0bdc02503f505de24f8f8e82cb09142c5823b05d504964a080e10ba902c616e82b0815b109402b8061015a0af402b8184815b1c0402b8061015a16e470d8e8d00760cfc19586fd153601cc0d087eb09460592056c70100c2015c74a805700c23a5c3718e8d0d3a3a041df87891c36129c3bd8d5d08e201cc1ed8267158a0ca4058805f002e131401280ac81cb1a742ed403581ca066c01a410d9b8a015c04ec0611b8100d60728035021a0bd401885b1077e015c7408e95152e3a4c36e809d031600ec7468d5d0972129a086c03500c103f61b58d3881cb00d403085711d1e04140bd8e1a813f1b7c6f94035806a1c040bd809e81bb37d43718df6813f00d404f845d1536027428982f516860adc072810d1f460a4c02f81e6814b3ccc36f8f36813f05ec04f40a38dba176a04fc035013e2a6c0528539137e0374431404f80ae057402786550906000c1458b2d09d6121a04fc0a308ba027c0bd84a3006a03f422a8a9b00d221bc43980dd9f460bd45a185570219028e0bd809f08ba028c01a805715360bd45a182b701ca0ccc146810d076e208c7e580731f0e1c744e38d90814700d406e80a281fb015c3808f2681bb05ec04f869b08ba115401a805700d203742be8ef281bb066c01a40a38e02015c0cd8ef0813f00d402b845d013a063c78986990dc60bd484e8615056e3f2c3c480fc806b027409280351bf2027c2d88e07093a1174704871d01461daa04fc035024a0bd40188def0cd22ad201ac5b1013a049422e809f01ba00d47968f43044604d42d0887504fe3d640bb8aa9061506b607c89a6813f037401a809d024a11740d6842b05ea05ec032809f152e0d3204fc49f0bca278404f85a1045106b6215871514760bd425485e5013e0f7c68e40dd824a06b406e8ac8835b049404e845d047e15c478d86e30d3a06b44f0423f8ae23c2a111c17b00c908161678686831f16c4788412584f60276591809c81fb049408640dd8cd2199c78c409d80620bd4467909d024a027418c820481473f2c0c7409d82f60bd4018808116a204941db8204806b00d406e80a31bc602741f681a10b62117477a849f02f63bfc78087ab1dea38f45aa80d5047d028e13d809d81ba00d404e8de30b6227142548eff1e0211540408b510f621dac7f5827501fa26e41aa82231a1502762d880dd006a2714051809d004e2e1a04ecb23020a337c71f8e45013a390a11ec6e70881027634c809c827f34ac36f8d2681bb04fc01a83ed0b62037411e845d02f613247048df9093a0fb40d0806501aa2d5c11fcad3168e14e430780a4847b05ec1f680dd08ba19542d8842b05ea427415b8333024a26e40868319103a208c7d183b71eb23e1c11e829281bb19544e2850301b908f651d80030a75049617a803101ca0c6c09242318dce1b9470a422799b20624667420b999a34442c98d1a806b00d42b88ddf0b6211746fb8df51bde186c6f6859b0479048e1928ad4806b05dc01a40a385ea089c05140358b6200d422e812304163bcc77585931dd9082e091803508ba082c78d8f0b1e321b8c25189e30ed6172c587420b8246082c1dc8027002a4174240420b806a1174193812304161a6430a8fcb0b263c346888855168a041412982b900ca2c6c172832e84173c4c4f181ad82f62c3a091c0350c363bb4591888681bb02045a884c306ba2cfc19e8230806b00d4105839f047e117409181ad02f6041406e423f806a082c1cf845d047e09ec0d6cf011dea3bfc37181ad13e2128c4f1820d1f961dac5aa81c705b3)) (q (ReplayFast.packedGroup 6 0x8641b187390d3600d405b833f126a184c04483d703422c5c25483d915360ad406182b687b30f4404443d7926a022401a83d580ae0f460828ecc876f018458c4375877e0dd20c2c53903090ed63d38464874f170c285439f841a0ae4239838a82a7054c5ae439781a63c021bec0d31a1d0dee10c8e8108b63bca1b6cf190dc63c6a1b1c45b0e7201321aec2191d22116c79043578bc227ca1aac10506a71e24719434d8f7a34420d2c69d034905c64248ec481eb05c4295852501ea09ca0fdc46d151211aa07ac41f0aa1036640c846c8117067c682403d8102022c26d85b502ba00f41b140cf83a21224510862f01b203d406741c38d323b720dec1c303f6136c22c81bc868f1a6471b43418d3235e219bc19f19f50cd60b6823c84471b8c5558f18839f088c0e742a78bee0132109c2130dce0a9a197c087064f067c13b43159c121b8c70342c385861b9c3728da8814b021c0524313841e105421f8bde8323064416081530ff104fe09f86e70dc234d2186c21900c108f611e8eff0dc63c02136c6e30e0237a20d6c70101b906464e88191066a09ac13681ac855f084415743058e02079a17cc31504d50bae37286e71a6d0ba610c8480835306a42ae8ea8859701ec2fc40b381660b2c279427b84be3c943718f2284ef09dc13d42e5949606cc2d284ae800f001c19542e1867a29c20c1c33d00fa060a153c6e11c25056e32e8483054e0fac595815a85a3344c0b68d2885971ba41654245848a15420ddc0210cba0efc25b8bb10c9206ec33e8a5a859b1a742d08f8a83ef284c01f81f70e690b2e36e80b2845b0cdc11642bd808e37d2145c55309b909ee69a86e31a6509de36e86df1a6d097e36e86df1e4d08b617982b68457198413d41df80fe077c23540ab815613a41eb41df88fe02aa0c9cdeb0dbe379a04fc09f1bed04be20782c8824f127c23b895c80330074165801915ba2bf43218651056a0acc1948b5d025e049c0c940198032097c03988cd0ca2077c3e2824d05660c4c1158a9e83cb0074168822d03c9098e48986db09ce18b45b98a6a848b188c2fe837c844b052c5ae41a78296225a0d2c59b166d06563bb8077005606943c881950b7a17f411281a6844f1a6c47741258952049210cc65715f906be1da89da81a7034c22d8377035d082e00f852f15a108060e181bd090614cc2d9846881a710941bb80d2839f3c6c36f8f1681a715840694199820a39420bdc10519d5034e1c280d2818f0664063416f8422110a069c1af003e0ee421a80d302de10ac79780c71bf209e42218893042234740bd8f2882df034c0b781998dce1b8479a416f81a60ee400f81af051605ba0c7c5110a7201b4310822482df0ee400f843502de09dc1bd8ccf088617ec1088d1f0c9e0d5c688873d0a7e066432f8d2082df09dc69140d382de0ee400f8435035e063c080821301a6033413c8263027d063e0b783b9003e10d40d781e9039e05ec0c741cf8856073c10082110252110c6684201885608046928cd10c9e0d5c4bf8d12840310ac09441cf9c121244695416f84020ee400f8435035e05bc08086e70dc205b406982bd1c260ba469a416f840219b41dc801f086a07a40b7818f8f7a034c04c854282df08040d783b9003e10d410c869d0c823e1c094818f0416277416e816f039d086610883b9003e10d410c83d519b1086632283b9003e10d40c782bc84030ee400f8435035e07a410c820107da089c7e080d300fa19ac1f04227844e1b9c3708f44844f0fb4057863b044d080610c83b9003e10d40d7824504021ef404c80af0c763c82122c1010dce05b479042018d36089c2cd82450252334c1008d2e848b1e240b68852844f383c2488d308433007c0d783b9086a05ec16682190dce1a7444e864f12fe09141138cd68433086408086e1019a384c69a82b904f22d6210cc69b04310b360bd801f06ae0ee421a82bd0d3a1b9c2cd812913c6333215ecdf71e4a346c3708490851b01f4232428b820a2944037427784061192128c78907c10866327824512fe3362101c07d03ae0cf413a824f04a6080a0bdc3b9003e10d422282e1043205ea122c6151fba0a4c7d186fb020a13e211fc40f1215088e37386e11e49086627482c8818f3cbc36f8f2a813310cc0a480c70131084e70286df1c1106be1dc801f086a01320d4c6df0dce3a920cdc0790a6902b634e80ac82c7015c0b141138d36178a086c3a30a41026600a8098814b094405240b7806a02da02dc05b0069040652f82cc8047008c1b640fd8ba600d204ece7700bb017401a407580ae044a038c05706190136026810d00e201840268dc10202013407e809d009a373403a842d1b850276026809d0203370c02681a8813b01346e48dcd0dce166c34e809d1b7e04042848dc08203013404e80fd9b7e373434e859b0dce0eec7ab8877020a2c946d5803301f90276026809d009a373400f804d1b921a742cd86e7006a01346de8bf717e63d5c3ba86151f1e1afc7f887b71fba1254250849908e224b44908cc71b8e19d4202821304ee1b0c1b786c907fe19dc3e7877f084e0c141a38799085102b63738352809b02b402680351cee04044e2855e820300d4056804d1cee01847478ea902023a140cd8e9904f208640408ea5152e0b3c08586a705ba33d47518741084614440d789b10e861c4210cc2790dbe) (q (ReplayFast.packedGroup 6 0x1bc6e74015812a373c00a80891b5a195423d85bf0a3e148c1458272812b00ac02a8ddd0e02376c37180571ba202246d683bf0c0e332426c802b1ba61c046ed80551bba1b8c2538d3a811301546ee8dd30b42015c6e887011bb601546ee86e304fd01be01580551bba015c6e88787140614a46ec8dd70a161b7c29c894a80ab022c01e805500de00f4044899f1ba5022601e80891bae03c403740898056115401e80571ba2045c01e805716f101be01e806f1bb202240f78dd2811300f40378dd900ae02846e8406f807a376c36e80571ba218244b88dd280ab10946e7403f80560fa201ec21908b60132018c379053a0a22015c03100aa116c01e802b0a262c441a1402b8062015422d803d007e1a6c060806f059200ac10781050856015c1f9829880ab00f40188219047212e2018c261007a126c01f8261007a0304015803100aa06fc044869b1ade0cfc39c822d16b6374c12d824b04ea04941ea8b1680ab098401e821905fd00c6018803d0d363ae201fc613007a098424d869b03a209d45e7807306ce005c018803d0056184c1db82990676083c0f888271f460c4c34c8ef8806300f4060865503861234245848f006200fc069869b012a3b3402e81e500a90256060803d0d36119202ac25704ba01541408734807f0e3c2a583a68063034c018803d093500c602e80310042088404a81c3091600ac01b803f051e114c1b8835f0346086c22882fb0b0d025601e80c1012a069c561409581a6070c2458033077200f406081e10336025417f80210afe068c225828f08a6025c088857500f22b8a04ac09500b9066e21881c307a607841dc819b00760cfc0fb804c83c3105c32a81c3091a122c02b803d018200ac0df805d06561bf401d833f0836000c15c87eb0f1a1e5c1058273012e103c34d8ecf1da23b4c10a8572812f156c0198097080e044444141c3884a034c01e80c10d3601bc53f805d07a1022e0258034807b020401e808b03622452045c03d138a07840678081077a030404582f1020a10d41cc82030386089454188cf097605d40de872d019609042058200840702044e2808b00560784067803d089a0c8c06083bd086a0e6411281bd04ea2d6415c8b8b16b906f604081f90ece0d82045c339007b022c0158037000200f44e28081037a03640f080c102c60e6427a80cf029a102c511827315de032c397820104b6080c0d5826b167a052c08f420394f60ccc15b408b805600dc000803d138a02040de80d90182058c27a80570ca61a9c3b48203029a102a01ec9c501020304198803d05e204141a0833b01161a64169408b938a07841cc8001010203040454341938a07841cc8001010203040e1808b95062a6c46784bb02ea022c39683330efa102c135825b04010cee19d802a85e30784040802b068e0bc419dc21917460c8a198cb1104850bc634c802b1c8a0ecc72840d98966249a01ec483010207ec01e862d01b1089616083a30449080e04081b3158e0362100c081049a15e452541df8caa0eb4100414d829a153457140c185e204c4060820303bd035e6e780e11ad5030610c82e104a6035c17881df042e099c19881c7104620747eb83410d3200ac3f78ddd01c221942388a4b092a172c060433183be00ac107821901ae0b8412982f1042e0cc41158b0d04b601fc2c884010766208c0e581d70572160c14443318056083c10a86991dc5077e178802b006e0864170804d0262099c0ef84b506471a6412342f185e2080c03e8219065612e217fc69b1ce90bc610c80d7126a126a06bc0d700690b4e015839707663c6a164c6991b2d0b167688ecf1d723b4c1918ec284c7017412b82c5057e12c2101c20300550986025805c847308641b140bf817e067436a414f86520b1c15a406d82920044286835700d904f61cd802505ce053c09bc13d14c604da10ecbc71de908260698d0883c3017412b82610cae2d341d083c704121a2410e81e105a6098a104c65704c221c4535401d803a113207fc081097603fc20f83b10a2a15ec035413b81a6342a07ec2e7027500ae10c802a8153034c683408b85ce2d02015c0a90d3200ac07e8081077a0b24082820880571a6407e8081077a00ac0cf8057015200f4687402b8056022c34c80a900ae017407e8399010201341788d1b12ee34c432584bb15061cb40ba841f0816032c11c408b81fa02041de805d01521a6404542f197b203f2164c19f1a55082607e80a917b21e2455b40fd8d3603f4054802b00ba126c104807d15861a6428980df034e3c4a06fc00b0786103c164889b01be083445f420981fa004405480250b1a082421542998d323c4a123c0611d2d087e591816280a701e423c84b50de22c8c46485c1099e180c02984a482a700443c483430746054a0d3c057020a10aa015c079015200ac0d3842b0876132a0d3c3bd00561a6403c80a9048602e469584bb099a2a0c2d2810d059500ae10f8243077a1a6403c80a901720414676802b05ce069a121c1610532099420181f882c32d340b083a0843f02a4104c789020a2b0a0a9c2c102a503f605484ca8187067c68040b7820a3b62054c9c5016d0156198833a804f095c10f8027015201cc07e80550c86287410482810486091c135887d06be0bfc1c14055815201cc07e821f004e095c02a8a5504860bc413540a98892135405480fc816f) (ReplayFast.packedGroup 6 0x3b0a044ceb900ae25b4761407f8dc21b7476980871d99003e0048acc801b003c004800c80e30184739406f8056229a022c02b0fa5008e0158fb8801700ac30c400980de002409e82e700460aca004c00b00120adc15a82f3008a093a004c0090016003c199832904d603e412c824d02922da2011c31b0632008a037c00b032101a66f58de1031237a202fc231062901660158640804f00ac55f4017805617ea00ac0951b9e01646e980151baa017c01380691bba005c0568dd080d300546ea8105126a36b202fc0591ba600546ea81051b5a046442b832500de377202cc0151baa017c03f805880bf00ac038804d002a375402f8ddd0dce17ec7ac80971b9e01a46e8808b011217a46ed40698056025c6e78071009a00546ea805f1bba1dd47b783bd128e332404c8dd7020a01a204cc0151baa0a4428b82db004d01c601580151baa017c6ee87751ede025c6e780711bb62aac2f480271bae076c2098423020a374466483e71b5901c601580151baa017c6ee86e7010217ec7ac80971b9e01c40448dd0812f007c04b405f802a017c6ea4097802a025c6ea4095803e00546ea8095012f13fc02c40959ba6025404b80151baa37440828dad0f4e15b46ee4095870a009c117816d1bae376c01580151baa1b8438a8745012e026404a86150526374c6648fcb0f6e027c33d840f06ee01345a282b9014237744228058814300546ea80330812190c47386be813f083410a899b009902660158097003e376c37480991bae02546648bb1081e272410a804d03be056a04cc4311761025e0158ddb002a37546e8823f003e2ec46e9801502fe375204ac02901320ee400a8dd506d60162045c02b1bae00546ea808b0c821f3416d81ff004d022e00a8dd50dc21b940138aab1bb5022600a8dd503022f546644071805600546ea86e5052601c42cf8dad07ce33240448205004d022601580151baa1b9414986390456375a038c0151baa232c1928119004e04146d6822b07ce375c31c8cc8802f00546ea8517034a34ec00b8829002a01646ea406f802a37542cd8aab1196376a034c22b1b59017e0988059820a36b202ac02b04d1013e380805f00de015402c81e7009e1824038405f805601bc22a805500b2079c10c80571eae21dc253878900d2017c6a281351a79017e044805e80df017c0378089877e1ef2037c04f140600ac027805f00de005410c804d00aa01640f38057011237846f687c106b225b2044c04f00b2017c32583bf0c92233c19080ff0efa1b5c23f8b6480df0d3c01a405980b2017e037805f002901be02782870069017e02a805700be079c037802b043201340948ccc80df00ac02a805f03ce0864026812919ae01bc3048cce80df01540878cd880bf00ac10c804d00aa017c0948f5719b2335c43b810f00aa336402b8ccd199e04d43c4806880bf015c10c804d00aa037402f820f054601bc6f486e31bd501be479815d0a7201bc15c87d503920b7440e80c91eb221ac0f6406f8d0e1c4c15a405f99b21b8c66b404f80be0054069804e80bf015401a861d00be199c17b816680bf00d402780210cba00e415c85bf0a22017c013805701120bd4037408980560af46f8406f805600d402780210cba00e42df82b7057e07ac08885110572015c02f802700aa079c149808900de103c1878bb108e237ec05788f4811300ac01a804f0042197401c85bf0222144415c805700be009c02a81e7052617ec7ac806f037602bc1fa406f80561efc2988cd7129614e4597404f809e005401a880d009e0bd400a405f8d7a00d2027c02b00aa015c10c804d009e37c410881ad0f81013e10c804d01123794108806f009e017c01580810112379402a8deb043201341fe826d0c29022610c804d00aa2bdc70780890dc61c0470640898f120864026804f15ee017c0158f571fe20154707804f119e0c84192858b0f061e5c073404f809e0b74015808b0bf63d340f9820d0111022e02a8193004e0864026805500ae1b7c04f8af71c1d02260158219009a015c2fd81291e9a0e444c78cd2809f009c15982b9009e02240158219009a1b7c094808b0056086402686df05263e8c7db83bf0f7a334a045c02b043201341498fa3055e37946a084a71bf5022601580570432013401382b3009e1b7c1498fa305722ab402a83bf0642032c2d181c903960abc48182531be2379407f896d09de04ba037c219009a03241f88686804f0864013803501a63762013c0271be600cc015808b1bb2086402680271be6015c01e82130c2a3f2c7ee806f1bfa020408586fb19a901be01580271be6015c0458dd9007a084c3208f871c26379c70283bb0b362c9426b4027804e01bc2d88dd880df00ac0448e051bce00f410986411fd61f340378cd510be13dc398406f807a01ba013c02b01123814708853f090a379c04a803d1bb200d43208feb10be009c66a40959c2600ac70880891c0a379c48584ed082a37f45ec8cd48113025410c8088812b015418240899bce00ac01a8dd9009a0efc0448dfd0252129c66a87bd1a85022601583bf010204ac3cf406f9c263814347833d00fa1f7c70884ed17aa37f2027c02b00ae086402680551bee37ac57b8e0f01e2079c094896d0f820d6466c40158056005402b8dd10e02376c02a8ddd0dc6013c6e7860717b23322027c055009e005600a8cc9012a)))) (q (q (ReplayFast.packedGroup 6 0x5404b8ed701c20ae407284370cc200cc2c180d9011a040c1c681ab02ae24ea035c17501ae01ac131801d010211f4045803f0dbe01c404b82b901120dd405f825b04ca233c199828305650226035808900ae098c3358fc88113035c131808108fa022c01f86df014600740388097015e23ec07d8a4b097e11c42c580c10dee2e7c04440fb810211f403580e500ae03ec1d781fb05ca04341a140fb88c60c8207cc5770365039623f86d70aee2b9a038c05700e1035e131803f0146020423e808b0dbe094c066847108fe0304288850b0a1a152c3a840cd819a06ca05fc081049e12ec066877d08fe1da4358406b817e1cb403540cd949602041268595049d02fe2d68a0f097d01ae05f84cd0c96098c040847d011600fc36f80a3016e3f2c2a0801d0b46288c165840b0b4a107c02683991496138427184df098a2bbc24a86b504a6096c04b81c7041a098c01f858b010211f404586df00ae033428585110312035c0f3806a81af098c3e882011dc1033615c80810a0e079c08f40bf8c96190c040847d048a0e1c05f8559062d02fe319852a8147098c2a0803f010211f404586df0642233c2c5832501ca021c3d58ebe80cf098c467833d0102019c195808b02b63dbc0518105064a05b471a85d71195028e040832b01161b9c03388cf067a0ef40828e2b033e04ac66e4067843216ec04083bd0656022c373806711420b8419e81d7016e094c13a829b03a63f2c0e582170572005419b817915aa160c06b80bf04d5019e040845501f100f606680358572025a003c035007a00544e28013000e208c7c380fa800f00d401e8015009a020c1e08007065600ec37e833f126a000c18882b91c5e072c0e48253041a092c19685ab0946043c20780670146014c76240a39a023aec0938d708117080c043808b013f05d401f408b8406015c7658ee903b23b0404580130146172400a8439013e35e20ecc4250405022e0458edd020a2c8c71b408b81161504760408b83b20ef40ba80870b9a022c3918d0483b33b2c02b8202832b02ac0ec409f801e027c682411782f2065206cc03301b10436315810c81e70864032405b80b608da04fc4150956127407984711282045c6bc88671dc6074413388e90c9609d435986d3013d080e76e8789040504c621a8014822f04c408b8edc8407041471b42018ed6298446541ff979e004c02b8ebb020a38a449a833d1d8206542c9801483e3086474741ef8bde02b20f6c9c506da081c17741eb8dc21b7c76e41e791a20be20f2c5f71ba200fc039832b1d961b7c0bc8e2b0b42278a0c9c477018105ae3048012808b1b8c02241558dc6064a04acf7501290536238814d14fe3aea0a6c01308ee0d9c6b840539a0205546b88253078205b476d8053002611dc0a680150e720c2476e414d87760d6c76b86612021014e0b68edb006602044e286ed00a60e8406c8edd029a0c940b58a2283bf094c17040c3938a3b740ef80c31d75077e4e281df1db9030e04083bd03c200fc5558edb0dc6030a0f1cebb03c200fc08c833d0ec62acc08c832511962aac76d41e18dbe078400980591f0e044c6b88179026a38ba0f0c6df01020ef4061c0590766030a0efc3b9003e0e1421a803f002a1b7c0ef85610025077e02c8f870a1e076e3c48e2e81f3034c392801280db162c29e4063804a0524206801105820b1c0f1826b1132018c20780f90312144403641c5859e09c20e1c26b04b205820dfc5170dc203020ddc41301cd038e03d83bd01c500ae01582ae82ef00ac0bb41178056045a051c02b014506e601585de836f00ac4bf412b805604aa0d6c02b0bb5069e015896c834b00ac0db41a3805627720cdc02b1f15064e0158388832300ac11941898056290204dc02b013504a60158128830300ac3e04167805625ea0aec02b1125056e0158774826300ac4fc412f80562c92092c02b0389043e015884c81ff00ac4e440e78056242a072c02b0f9d03760158f8c819700ac42340c18056228a05bc02b0c2902be01587dc815b00ac14940a180563d5a04fc02b0d9d0266015845e812b00ac230408980561e0a03fc02b0da101d601586ca801300243de403f86a600ac0448d7500ea3b1c03f8ebd007e004c0828ed90372129a044c0751d8e00fc009807306563b9c0828ed9077e021c49585cd01ca005203fc6550f1e02da03ac057016d00fe01f83551db1011e01585e4807f25c40408a83007e292c396840a807f150475e8081097616941d880571d8e021c39685cd04e60c7401f84df09c21a5476f4013808e004c73a4047808e3ae401c8ecd00ae3b0c0ba8ed100fe01d40448ecc80eb01d404a4089807e022476740959da201fc01580991f96071c10681cb0572025400881490756226a04cc02b1da201fc30a40978056201204ac097012a3b3204bc02b0c0e33fa04ac02b19fe1054278890b1da60ed455580c7078a3b42045c02b0c0d004e57e86510025022601580471d72015c761860719fe00440128149081a0224207889b03c6274416387ff00da2e6415a40898056011c044407584a60b842324047884a3b3401cc78908c9004e1bb801305b63b42009c02b1d723b3c03f80131d9a015c0438ec31da6181c2098cff14a62722009c02b00fe1ba475c8ecf0a2e011c06682c5107a33fc00980750071011e015807f0572011c769816d0c22) (ReplayFast.packedGroup 6 0x6b421c804f00f205d405c892b197d014e0ba8053009e01e403340538042004c24f81b902ea0084001803b08b6021c02980df04ed012600980210c12015c001803b0dd2116c043804880af015c36e86df0dd2021c0318067804200ec00182a300a5018e01d80210006116c009807300f236a4027847700cd015e01086090025014e001803b08b60efc19740458dd602e44958cc080430084043800301a6015c01d8003002601c415c82b305ba01140318053025210e4036406380e20ae415982dd00c600ec0d18002808b000c22d8eef1de23bcc108804480e3015c01d800300c604a40568fa300e23edc77740718076004c001805708723edc036cd150012362a031c0570076000c22d806280a70d743718f1e8043000c043805301a6000c01d845b00ae018c00182190026115401080650076116c02b809b00da0dec68d800908723642036c0591f0e004c02b85a10ef621bc23880711de2128c465806d009d01c60098057087201c468c80091b1d01c601d8013087202bc47d82a900e2094c04b881b119501c605e81390d6d0086001803b0d0e0ae4272807d000600ec22d801300ae0efc0ba81790042067c13d8439197101b6091834280a7021c001803b08b6015c029806382ea09ea029c00305ba032415982b7064a00ec09480af11f6014c001821900261154032803b08b6015c069806d00c634640aa8d1a80db35ec0048d0680a7004c00182dd00ae10e405480ef178d012e06482b905ba072c16c800a8077000c10c804d0026115402b8739048e018406981751d023a4c36f80591f0e00ec6ae8505025e03cc2c5833d026500ee10c82a68027086400980610096005c7ac803b0e5a05d44678333010212ec2d685a5029e1e24009852708162a6c52580cd092a096c1fc81e704d614e407e404b810e05d401d80810026000c0258207138a0efc193404b800600ec4e281750093034c059403b80260864030803b0092000c104803b0026000c1df84f101a6004410e8f6101be013a01dc04b0092000c0098181041a069c207803b08b60b0400b87530686013c380889b1a460e04690403b80060acc16e800b0566000c13c82e70075012e001817508b60292024c1750006116c0528128807f034c001403b8686013a009c78900ae004c00182191d1a116c78981751e1e1b7c05b8fcb01a63bac0948d11077e00440158f0d029e0d340a4806316b9004e0ba803b119e0c9404084bb0b16271402b80131e4a232c0438f228027233c19280810976162c3c489c50026013c54e87010006015c12f801700323d347da803f05ba1dbc68c403f9f6a232c16e876f1a35004e4678325010212ec2c58003138a015c1df80b90026097c0948d1b11963462009c8cf063e004c07a403b919e0c9404084bb0b16000c4e2821903d2015c08a8e97119603c474a40198032000a010c057077e067c683401f800607a41cc89c504820a2406682a106e500764e282e7037a09ac296829b06e603e200dcced0dce339200cc0ad098e005a00ac3290666070a009c6330642169407b808104fa12bc268400d8102000c37180590eb602847f88201115a12541f78a4b05ae012423882df0f760302003c0730019000e003804b0005001e02e800380060b6c0018205000e0054240400780060e1400e80030032005408381e30115000e003801f003a005400380030656022c00d81e30031001e01086470262006c00e8013000e3aea009c0150032007401080130036190c01f81b703d61b7419f87df1db5008600d801d000e289c75d40078782006c00e8021003200540f1808b0e720cfc195807100e6001a010c0190036007401f8015002605344d788731f0e3dbc0108ebb09a6089c0928ed703d63b6c328865f079d008600a80130036007400c814d135e3e1c01f83b90042089c09281eb1db60cfc01d8a7d03ed006e01f86e100320054009841d002a004c24e8019802a00643c48065020a0064036801d013a014c00d84710112007432a80ed1db6007c32a8295087a0a5c76b840f126e03fc1c2803e811300cc036401b80da00cc0298015002601b400e801b011a1ce449a833f1c5e05a40448098811b00740298015002601b404581db0b0a02261c28877007e05b406e8eda800f001c6b84071803a0054009847707b635c2029c06d0066006400e801500da07fc00983bb00a616246b884770f12042c7178079000e022c06882d51db5014e00c801d013a01b400e8d01002a07fc1dd80130f12062c7178d7100a611dc49f8ed70cc2032c41181cb038e0ae437e808b0b0a0b340488872803301b41bb801880db1e240b8801d884a015c00e8eb7002a05d401f80711ada004c23b80871d921b74044851100da1432044c0150326004a038c01d00ae0054009817503c901ae04a83f880cf059c15685c4803b027c00e86df01161ce42dc8015002603a437e8a9b0222042200ec16b002b019c131806b077a01c428c85611d76033c6b8808106562c8c717801d013a030c762810b0cc234040b180531dae151c00a407180ce098c03585611d76033c6b880810656022c00e809d007e07ac03886430c963b5c05b87e903c23b1408589d31a020bb400a40718102019c131806b065600fc0f585611d762c8c71780cf1ae2007404e808b016e02b43f881e11d8a03b40858edb1a02058c02987ab0c72)) (q (ReplayFast.packedGroup 6 0x1600182190062013405088e904720014082803d006e33ac67680150702000a01bc0ad1f4600da01ec0310432013408280ad1f46331401bc00300961a1a002c003006208643c480370cbe04142f48004806f02b47d18219009a00ac4204031800608e410c8031043e0054006806116c20584129803c8063004c001821904720112013ccaf031a3362010c031000608e40138021002a0864020804d005e17b401b833d05c2075c13a8285016e3f740fa82dd0562159444b4037806e0ba40134041802600c40018239004e1e241a88129000500de00980030472009c0108015077600dc10c8081043e013400c8ba30dce1e24020866501da010c28c821280871f9c08285e9008639a2020c01306a1009e0098021002a00dc001802708b60104040801917461f9c10f816d0202017c353830b05da2f3c1614043841e0e5441382ed0556077405e4041804200540b680410026000c013845b020204a2020c0130006009c107845b0dd20104018812901d628ec18587e70f9a108c1488a6714ea010c2e783070d420b0a018c0210061010601086a70029009e0098021002a000c10c804d005e16746b080411d3208e47548477004e103c2118ea312c21254028887310ee3e1c7b780a10f620f340d481c51d4d009e0098021002a08640208e99009a16746b08013000608e410c819b004e2d4c10281a88083008400a8219009a167401b89c500aa058a010c21900c2019c02e84150006083c0208941008e2574431886d0b9e1f8c7d18fdd00862f7c0e381f30ade0c0c377834900410106001806700ba010420a806d0792173c00b881d17be1bbc107830700861f9c3f1882f10c62e940f983f706de0c0439085630bea018a020c41500060174033806d0792083c7ac87cb1e9a0fdc05d8043008207cc29c85630bea050416e80710b8e14740a1407180262dc4605406d841e105442c88610f9a3d643e58f4d1f9601641fb804303e62f7c0e386ef0ac617d41818721069215143fe82ba80cf017420a8003061a1bfc10781890e62075442c85f50f963d340218ba503e615a4181836f0e42018e2a282e30726224202ec41500ba062402e84150a021d2202ec4fb082a13dc0374055896a0654578405385720704090811b03e627b405840498022072c1cf81c6806305b400a402d802a01ec1d9800e804711dc27e81a4802b000c0698013005a014c78c8013005a000c0f880311e160ef422d802300e6233c5b080151bde09e455581cf02ba05ca018c013005a07c401180730092004c01183db03a20de402a8455000607a401681f108b608640e7817902a20ca406a8b0f068609ac23a81a100620a8448c8a3909821ef42234055802600b478c8053802600b400181f108b63c6c371802300e6012600c80091a2500b601686e7009227143c4819880930124011402d8046086411d83bd004624ac01180730432013400c83bd1646014a011c0230f120864240821911d602041de802d0032014e082819f19c100b64e286e70331008e009800303e2116c78d802300a6004c7858081077a000c0f8812902e5008e0098d89004600b4009800303e2116c78d80538446073a016c01308ee115400181f108b63c6c10c8235014214f403287e50b16060c0c381df0125008e01187891c71008e009854e801f000c006c023001a004c007802d0275003e00980530472086402a8f191a263c6c00786e31b1211dc11a853d00ca162c053405580a608e402a8057002608e400780c50585015e00982ee80ab08e410c8013014221dc0168d2b00aa044c65d405582f204d4032405380263474016c00f02a5008e0068039004605fc016805302a600b405440538106003c2aa402d801a00b4024c219047500b6009800d004608640a9802d19e6116c022c10500ca0cf408b402d80f205fc65c832b08ee1afc68d402384320034011802d00ee1202016c02d017100ee11c8f36805b191c10c82508047086400680b51a4201e411c82eb0046191c128402381a634340d28044801b00340118085042e05ea011c01300f60ef405c8d28801b000c01d800d00461b941de89c500f602e468d87ab014223a47f8802d092a080403f859f04ea075c670402d897e292c2c58471053e06fc19281191a2d008e009807b077a02e4689400d8026008c01d8049138a0864336807b077a00b405c8d2b03da00343d887ab0142162c7f587ef11d212fc0d984111256085c24a84711976339403a815f0b32163c0da808e809301ec1de86e50a7e02e402c8feb0f9a220408283f9092a292c0b2892b015633a43068242807700ec0698049002601ec1de804f8172342a024c07b077a02e4082821719bd00ee03d83bd017201ec1de81b119f6200402e4023807607f407180850092008c68680d31a05008e22a8115009e0844009813b0dca02dc7e5802304ea071c1298b4c809f33f467d80131a021b9402c8feb0a7e039c1fc840f092a0562024c013010a00ec0fe807b0092013c67e81bb1a01013e009807b007607f4042845501c60454024804f1a2607b402a404f8422271437281bb016e346c7e58217038e3384129859f17060e82024c0131a3234a44e282eb00a900ee00980851a4a085c42040218576146c0968842802705d40248003004200ec22d801301a6021c05986088093000c010803b0092004c1df80530252) (q (ReplayFast.packedGroup 5 0x400a8005001e08f2002c009002a0864002804d006e0ba2004c015000a000459189670012000c54b82dd04f2002a00ac013002a00040028de3000608e4780817d0011005600980010012000c11c800d955608f2004c013000a000c00a8239000200fc52c800908aa01640e68f87001a3c046f1850f02ee03cc2c58144801b004c0018239000200fc52c801500121154002800d00d20024007c455121a0ba2006c01308aa000c11c800102ee04740c88b55121a3c22004c013000200fc0048ef505d2004c0048001007e00146f08ef5000608e452c801500b23fac486834b1ded00260098003043200140268239000200fc52c808100320ef40198007020a0d12003c001033e337a002c03f0036005430b8013000608e40008a5902520c32000c02100020864002804d000e003c10c800d0099001e10c87e1009900160028001001200540038105021601f40794011851a042a003c013002a05b40148007000608e410c87e1003a019409e8011028e052402d83a516ba0ae4167810103de08447948f3d046a366200ec25500290026002800107da002400dc00d001d002600980030472006c00e801f1e5e3824009849f000600246cf8477021e059c1b285c4803f000c11c801b003a08643c48065003e008c0098a3b0a1e127c2d0887500d63d647a681ae8047004c00d800304321e24032801f04722aac063849f0b420614035401f8026000c11c805f1556084a00ec2190dce1b94082806508ce000c486803a803702dc7ee80ad1f4601643e680370006002401280110292012402981ef041a226c1c5840f073a0e941e5818f00dd00165ec80018026000c11c8001000a1b9c00e8d231646041400d401d8002000c11c800500261b9c0118cc3020a05e400d400580260004001823900ae2aac09f40018026000c11c8219000a33d46958059015a3e1c7d1802719ca0004694801d19a200ac69282d10a1e17a468e401d802600140008d29001b2d841a1400180261c540018005014223a411c8d2b00022f3c00a800d07023342000c013000a009c6728003043233d402c8f87016e08e46958cbb0a0a34740408031005a33441fe8d2502fa192c1998329003a007c0de82250296000409b401f8c96007a016c163005900c61278ad504a6096c132826b012e0ae42c1402780260864002803719e900160028179000600c402c8f87047200e401380231986166c50340398062001401c8033867a01f40018219009a07a456d81f904a60a6c04b828905720dfc58d4005800a05b400280030062028447480b70472041410c804d198a33ac676803300ca000c04083fd19ce09e433082290f35) (ReplayFast.packedGroup 4 0x26002c01f8007000608640008e8504720014685800d0251001600287e10011002e0098005001201e401f8007000608640008e8504720eec52c8129009d00260098005007e001c001821900023a1411c8f011bc609e40048a590886005c02c815d04223f5c7c38d0b1df6065c1b4868b1dea09bc30283e5089e16f40ce83a900c900260098005007e001c001821900023a1411c8f010a921a9c11e816f1df5001e01f80030472000400381050f123912003c6e7000a00240cb803f000608e410f8219009a02041dd800b02520414003400b800600140048197043208e410f804d15b61a1c1298034801300fc00283bb000608e40008219001601e40048e831df21b9c09480b91a1100260098005007e000c11c8001066a002c03c803f000a000c11c80010432042c0078009001600142ce8079021600bc0018219016e04147ee806501920b740fa827504920a9417e80da801f3a2c094837c8017002c01f80050002003c0088d08801f002c001803f000a08e4000800f0216332c2c98d0e801f086430f400b8006086402681290026000c01f80050472000419a40098f1208640048081090100260098003047208643c486250c5a17045738480800b000c06980030472000400a80050dce002477c8b230841002600980030472)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34553 : (runProg 6 (evenMask 217) (s34553,get4 s34553 0) p34553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s34553 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z5311,Z980,Z980⟩,⟨Z1799,Z6132,Z1799,Z1799⟩,⟨(R u112 Z2430 112),Z7151,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3704,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1185 85),Z5556,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1955,Z6568,Z1955,Z1955⟩,⟨Z2668,Z7522,Z2668,Z2668⟩⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,⟨(R u32 Z1414 32),Z5758,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u9 Z2099 9),Z6811,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2986,Z7753,Z2986,Z2986⟩⟩,⟨⟨(R Z667 u73 73),Z5053,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1604 96),Z5869,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2280 112),Z6998,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3127⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,Z5362,Z1019,Z1019⟩,⟨Z1832,Z6314,Z1832,Z1832⟩,⟨(R u112 Z2472 112),Z7405,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨(R u96 Z1236 96),Z5585,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u55 Z1991 55),Z6664,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u118 Z2774 118),Z7545,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4728,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5784,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2166 74),Z6861,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3015,Z7786,Z3015,Z3015⟩⟩,⟨⟨Z748,Z5140,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5972,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2315,Z7024,Z2315,Z2315⟩,(R Z3184 u54 54)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3566,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z5399,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1858,Z6352,Z1858,Z1858⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7450,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3822,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5681,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R Z2027 u119 119),Z6729,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2796 55),Z7596,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z565,Z4803,Z565,Z565⟩,⟨(R u89 Z1511 89),Z5828,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2206,Z6895,Z2206,Z2206⟩,⟨(R Z3051 u121 121),Z7831,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z894,Z5203,Z894,Z894⟩,⟨Z1712,Z6024,Z1712,Z1712⟩,⟨Z2344,Z7086,Z2344,Z2344⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z187,Z3641,Z187,Z187⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5483,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6416,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2604 113),Z7472,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3854,Z354,Z354⟩,⟨(R (R Z1381 u11 11) u25 25),Z5730,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2064 112),Z6784,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2901 49),Z7621,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z628,Z4880,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5849,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2236,Z6952,Z2236,Z2236⟩,Z3104⟩,⟨⟨(R Z931 u81 81),Z5272,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1758,Z6074,Z1758,Z1758⟩,⟨(R u112 Z2378 112),Z7129,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z986 u81 81),Z5332,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1814,Z6142,Z1814,Z1814⟩,⟨(R u112 Z2434 112),Z7157,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z263,Z3715,Z263,Z263⟩,⟨(R Z1199 u119 119),Z5562,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u118 Z1960 118),Z6592,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2673,Z7529,Z2673,Z2673⟩⟩,⟨⟨(R u74 Z497 74),Z3879,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1426 32),Z5767,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2130 u121 121),Z6840,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2991,Z7768,Z2991,Z2991⟩⟩,⟨⟨Z680,Z5062,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5879,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2287 112),Z7002,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3147⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z5374,Z1025,Z1025⟩,⟨Z1843,Z6321,Z1843,Z1843⟩,⟨(R u112 Z2476 112),Z7413,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z293,Z3769,Z293,Z293⟩,⟨(R u96 Z1244 96),Z5624,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u55 Z1996 55),Z6708,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u118 Z2778 118),Z7551,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u75 Z545 75),Z4740,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5788,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u74 Z2171 74),Z6867,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3023 u51 51),Z7797,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 Z768 75),Z5156,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1651 96),Z5980,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2328,Z7036,Z2328,Z2328⟩,Z3211⟩⟩,⟨⟨⟨Z175,Z3613,Z175,Z175⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5407,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1865,Z6368,Z1865,Z1865⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z7454,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,⟨(R u89 Z1340 89),Z5701,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2032 48),Z6735,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2807 55),Z7603,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4825,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1530 32),Z5832,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2218,Z6933,Z2218,Z2218⟩,Z3056⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5227,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6032,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2348,Z7092,Z2348,Z2348⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z191,Z3647,Z191,Z191⟩,⟨Z1133,Z5513,Z1133,Z1133⟩,⟨(R Z1918 u117 117),Z6428,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u113 Z2617 113),Z7478,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z3860,Z360,Z360⟩,⟨(R u89 Z1390 89),Z5736,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2071 112),Z6790,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z7632,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z637 9),Z4902,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1574 32),Z5854,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2249 48),Z6958,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3108⟩,⟨⟨Z936,Z5287,Z936,Z936⟩,⟨Z1762,Z6092,Z1762,Z1762⟩,⟨(R u112 Z2388 112),Z7135,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3455,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z993,Z5336,Z993,Z993⟩,⟨Z1820,Z6160,Z1820,Z1820⟩,⟨(R u48 Z2456 48),Z7170,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3724,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5571,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1970 118),Z6608,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2677,Z7533,Z2677,Z2677⟩⟩,⟨⟨(R u74 Z501 74),Z4236,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1440 96),Z5774,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2136,Z6848,Z2136,Z2136⟩,⟨(R Z2996 u121 121),Z7774,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 Z702 74),Z5078,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1632 32),Z5954,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2306,Z7008,Z2306,Z2306⟩,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3506,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1034,Z5379,Z1034,Z1034⟩,⟨Z1847,Z6326,Z1847,Z1847⟩,⟨(R u112 Z2480 112),Z7417,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z298,Z3793,Z298,Z298⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5649,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2010,Z6716,Z2010,Z2010⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7564,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u75 Z555 75),Z4760,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u85 Z1501 85),Z5813,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2179,Z6873,Z2179,Z2179⟩,⟨Z3035,Z7805,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5183,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5996,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2334,Z7073,Z2334,Z2334⟩,(R Z3258 u119 119)⟩⟩,⟨⟨⟨Z179,Z3618,Z179,Z179⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5412,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1869,Z6380,Z1869,Z1869⟩,⟨(R u113 Z2552 113),Z7460,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z341,Z3831,Z341,Z341⟩,⟨(R u74 Z1347 74),Z5707,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2041 48),Z6741,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7609,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u75 Z600 75),Z4859,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1535 32),Z5837,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2227,Z6940,Z2227,Z2227⟩,Z3074⟩,⟨⟨Z922,Z5242,Z922,Z922⟩,⟨Z1750,Z6048,Z1750,Z1750⟩,⟨(R u48 Z2360 48),Z7098,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3660,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1140 118),Z5531,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1924,Z6446,Z1924,Z1924⟩,⟨Z2646,Z7491,Z2646,Z2646⟩⟩,⟨⟨Z378,Z3864,Z378,Z378⟩,⟨(R u89 Z1397 89),Z5742,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2083,Z6796,Z2083,Z2083⟩,⟨Z2958,Z7739,Z2958,Z2958⟩⟩,⟨⟨Z652,Z4921,Z652,Z652⟩,⟨(R u32 Z1578 32),Z5859,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2259 48),Z6964,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3114⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5293,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6112,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z7139,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3462,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1015,Z5349,Z1015,Z1015⟩,⟨Z1826,Z6298,Z1826,Z1826⟩,⟨(R u48 Z2462 48),Z7401,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z277,Z3759,Z277,Z277⟩,⟨(R u32 Z1221 32),Z5577,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1980 55),Z6632,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7539,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨(R u74 Z505 74),Z4632,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1450 96),Z5778,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2158 u10 10),Z6854,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3006,Z7780,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z715 74),Z5107,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1643 96),Z5958,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2311,Z7016,Z2311,Z2311⟩,Z3164⟩⟩,⟨⟨⟨Z158,Z3515,Z158,Z158⟩,⟨Z1038,Z5392,Z1038,Z1038⟩,⟨Z1853,Z6342,Z1853,Z1853⟩,⟨(R u112 Z2484 112),Z7444,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,⟨Z1307,Z5668,Z1307,Z1307⟩,⟨Z2021,Z6722,Z2021,Z2021⟩,⟨(R u55 Z2789 55),Z7589,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4780,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u85 Z1506 85),Z5824,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2189,Z6887,Z2189,Z2189⟩,⟨(R Z3046 u121 121),Z7820,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5189,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6004,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2340,Z7080,Z2340,Z2340⟩,Z3264⟩⟩,⟨⟨⟨Z183,Z3633,Z183,Z183⟩,⟨(R u85 Z1124 85),Z5416,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1879,Z6400,Z1879,Z1879⟩,⟨(R u113 Z2556 113),Z7466,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z348,Z3847,Z348,Z348⟩,⟨(R u74 Z1352 74),Z5716,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2048 48),Z6747,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2879 118),Z7615,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z621,Z4867,Z621,Z621⟩,⟨(R u96 Z1549 96),Z5845,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2231 75),Z6946,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3080⟩,⟨⟨Z926,Z5263,Z926,Z926⟩,⟨Z1754,Z6062,Z1754,Z1754⟩,⟨(R u48 Z2364 48),Z7104,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3333⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3666,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u55 Z1167 55),Z5543,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z1948 u54 54),Z6544,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7495,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z391,Z3869,Z391,Z391⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5747,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u9 Z2090 9),Z6805,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2968 u50 50),Z7747,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z659,Z5001,Z659,Z659⟩,⟨(R u96 Z1600 96),Z5863,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2273 112),Z6970,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3120⟩,⟨⟨Z968,Z5304,Z968,Z968⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6116,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2408 48),Z7145,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,Z5312,Z981,Z981⟩,⟨Z1808,Z6134,Z1808,Z1808⟩,⟨(R u112 Z2431 112),Z7152,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨(R u85 Z1186 85),Z5557,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1956 118),Z6572,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2670,Z7523,Z2670,Z2670⟩⟩,⟨⟨Z405,Z3876,Z405,Z405⟩,⟨(R u32 Z1419 32),Z5760,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2102 9),Z6816,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2987,Z7756,Z2987,Z2987⟩⟩,⟨⟨(R Z669 u73 73),Z5055,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1605 96),Z5870,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2281 112),Z6999,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3130⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,Z5363,Z1021,Z1021⟩,⟨Z1834,Z6316,Z1834,Z1834⟩,⟨(R u112 Z2473 112),Z7408,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,⟨(R u96 Z1238 96),Z5586,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u55 Z1993 55),Z6668,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u118 Z2775 118),Z7546,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4732,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5785,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2167,Z6862,Z2167,Z2167⟩,⟨Z3018,Z7794,Z3018,Z3018⟩⟩,⟨⟨(R Z749 u11 11),Z5143,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1648 96),Z5974,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2317,Z7025,Z2317,Z2317⟩,(R u118 Z3189 118)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3569,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1071 85),Z5400,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1859,Z6362,Z1859,Z1859⟩,⟨(R u113 Z2506 113),Z7451,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3823,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5684,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2028 u119 119),Z6730,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2797 55),Z7597,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4816,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u85 Z1512 85),Z5829,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2211 u11 11),Z6898,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3052,Z7832,Z3052,Z3052⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5211,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1723,Z6026,Z1723,Z1723⟩,⟨Z2345,Z7087,Z2345,Z2345⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z188,Z3642,Z188,Z188⟩,⟨(R u85 Z1129 85),Z5505,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,Z6420,Z1899,Z1899⟩,⟨(R u113 Z2605 113),Z7473,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3855,Z356,Z356⟩,⟨(R (R Z1383 u11 11) u25 25),Z5731,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2065 112),Z6785,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2904 49),Z7622,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z630 9),Z4882,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1560 96),Z5850,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2243 48),Z6953,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3105⟩,⟨⟨(R Z932 u81 81),Z5276,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1759,Z6076,Z1759,Z1759⟩,⟨(R u112 Z2385 112),Z7130,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3439,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z988 u81 81),Z5333,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1815,Z6143,Z1815,Z1815⟩,⟨(R u112 Z2435 112),Z7160,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z267,Z3716,Z267,Z267⟩,⟨(R u32 Z1203 32),Z5563,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1962 118),Z6596,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2674,Z7530,Z2674,Z2674⟩⟩,⟨⟨(R u74 Z498 74),Z3880,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1430 32),Z5769,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6841,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2993 u121 121),Z7769,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z692 u10 10),Z5065,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1627 32),Z5882,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2295,Z7003,Z2295,Z2295⟩,(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3501,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1027,Z5376,Z1027,Z1027⟩,⟨Z1844,Z6322,Z1844,Z1844⟩,⟨(R u112 Z2477 112),Z7414,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z294,Z3771,Z294,Z294⟩,⟨(R u96 Z1245 96),Z5631,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u55 Z1997 55),Z6710,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u118 Z2779 118),Z7554,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u75 Z546 75),Z4746,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u89 Z1498 89),Z5791,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u74 Z2172 74),Z6868,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3025 u51 51),Z7800,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z774,Z5160,Z774,Z774⟩,⟨(R u96 Z1652 96),Z5990,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2330,Z7068,Z2330,Z2330⟩,(R u55 Z3222 55)⟩⟩,⟨⟨⟨Z176,Z3615,Z176,Z176⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5408,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1866,Z6372,Z1866,Z1866⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7455,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z332,Z3828,Z332,Z332⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5702,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2035 48),Z6738,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7604,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4839,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1532 32),Z5833,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2219 75),Z6936,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3060⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5230,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6042,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2349 48),Z7093,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3318⟩⟩,⟨⟨⟨Z192,Z3649,Z192,Z192⟩,⟨(R u118 Z1134 118),Z5524,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1920 u117 117),Z6440,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2626 u119 119),Z7486,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z372,Z3861,Z372,Z372⟩,⟨(R u75 Z1394 75),Z5738,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2073 112),Z6791,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2947,Z7733,Z2947,Z2947⟩⟩,⟨⟨Z646,Z4903,Z646,Z646⟩,⟨(R u32 Z1575 32),Z5855,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2253 48),Z6961,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3109⟩,⟨⟨Z941,Z5288,Z941,Z941⟩,⟨Z1763,Z6096,Z1763,Z1763⟩,⟨(R u112 Z2389 112),Z7136,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5337,Z999,Z999⟩,⟨Z1821,Z6164,Z1821,Z1821⟩,⟨(R u48 Z2457 48),Z7171,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3741,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z5573,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1972,Z6620,Z1972,Z1972⟩,⟨Z2678,Z7536,Z2678,Z2678⟩⟩,⟨⟨(R u74 Z502 74),Z4512,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1444 96),Z5775,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2139,Z6849,Z2139,Z2139⟩,⟨(R Z2997 u121 121),Z7775,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 Z703 74),Z5083,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1634 32),Z5955,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2307,Z7009,Z2307,Z2307⟩,(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3510,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1035,Z5381,Z1035,Z1035⟩,⟨Z1848,Z6328,Z1848,Z1848⟩,⟨(R u112 Z2481 112),Z7420,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z299,Z3794,Z299,Z299⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5651,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2014,Z6717,Z2014,Z2014⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7565,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u75 Z557 75),Z4768,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5815,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u74 Z2180 74),Z6881,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3043,Z7815,Z3043,Z3043⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5184,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5998,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2335,Z7074,Z2335,Z2335⟩,Z3260⟩⟩,⟨⟨⟨Z180,Z3619,Z180,Z180⟩,⟨Z1095,Z5413,Z1095,Z1095⟩,⟨Z1870,Z6392,Z1870,Z1870⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7461,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z344,Z3832,Z344,Z344⟩,⟨Z1348,Z5713,Z1348,Z1348⟩,⟨(R u48 Z2044 48),Z6742,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,Z7610,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z605 74),Z4860,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1546 96),Z5842,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2228 75),Z6943,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3075⟩,⟨⟨Z923,Z5253,Z923,Z923⟩,⟨Z1751,Z6050,Z1751,Z1751⟩,⟨(R u48 Z2361 48),Z7099,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3326⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3661,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u118 Z1141 118),Z5534,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1925,Z6448,Z1925,Z1925⟩,⟨Z2647,Z7492,Z2647,Z2647⟩⟩,⟨⟨Z379,Z3866,Z379,Z379⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5744,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2084,Z6798,Z2084,Z2084⟩,⟨Z2959,Z7740,Z2959,Z2959⟩⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨(R u32 Z1579 32),Z5860,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2260 48),Z6965,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3115⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5297,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6113,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2405 48),Z7142,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,Z5353,Z1016,Z1016⟩,⟨Z1827,Z6300,Z1827,Z1827⟩,⟨(R u48 Z2465 48),Z7402,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z281,Z3760,Z281,Z281⟩,⟨(R u96 Z1229 96),Z5580,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1988,Z6644,Z1988,Z1988⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7540,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4676,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5779,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2159 u10 10),Z6855,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3009,Z7781,Z3009,Z3009⟩⟩,⟨⟨Z721,Z5111,Z721,Z721⟩,⟨(R u96 Z1644 96),Z5959,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2312,Z7019,Z2312,Z2312⟩,(R Z3179 u54 54)⟩⟩,⟨⟨⟨Z159,Z3528,Z159,Z159⟩,⟨Z1039,Z5393,Z1039,Z1039⟩,⟨Z1854,Z6344,Z1854,Z1854⟩,⟨(R u112 Z2485 112),Z7445,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z310,Z3818,Z310,Z310⟩,⟨(R (R Z1330 u10 10) u25 25),Z5669,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2024 u119 119),Z6724,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2790 55),Z7590,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4783,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u85 Z1507 85),Z5825,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2197,Z6888,Z2197,Z2197⟩,⟨(R Z3047 u121 121),Z7821,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5191,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2341,Z7081,Z2341,Z2341⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨Z184,Z3635,Z184,Z184⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5417,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6410,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2557 113),Z7467,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z349,Z3848,Z349,Z349⟩,⟨(R u74 Z1353 74),Z5720,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2050 48),Z6779,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2891 u119 119),Z7616,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z622,Z4877,Z622,Z622⟩,⟨(R u96 Z1556 96),Z5846,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2233 75),Z6949,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3099⟩,⟨⟨Z927,Z5267,Z927,Z927⟩,⟨Z1755,Z6063,Z1755,Z1755⟩,⟨(R u112 Z2375 112),Z7105,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3668,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1175 85),Z5547,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1950 u54 54),Z6548,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7498,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z398,Z3870,Z398,Z398⟩,⟨(R u75 Z1403 75),Z5749,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u9 Z2093 9),Z6808,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2970 u50 50),Z7748,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z660,Z5020,Z660,Z660⟩,⟨(R u96 Z1601 96),Z5865,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2274 112),Z6992,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3121⟩,⟨⟨Z969,Z5305,Z969,Z969⟩,⟨Z1796,Z6118,Z1796,Z1796⟩,⟨(R u48 Z2410 48),Z7146,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z983 u81 81),Z5324,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1810,Z6136,Z1810,Z1810⟩,⟨(R u112 Z2432 112),Z7155,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z261,Z3710,Z261,Z261⟩,⟨(R u85 Z1188 85),Z5560,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1957,Z6576,Z1957,Z1957⟩,⟨Z2671,Z7524,Z2671,Z2671⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3877,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1420 32),Z5764,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2104 u33 33),Z6817,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2988,Z7766,Z2988,Z2988⟩⟩,⟨⟨(R Z670 u73 73),Z5056,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1606 96),Z5871,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2285 112),Z7000,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3131⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3496,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1023,Z5369,Z1023,Z1023⟩,⟨Z1837,Z6318,Z1837,Z1837⟩,⟨(R u112 Z2474 112),Z7409,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z288,Z3765,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5597,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u55 Z1994 55),Z6672,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u118 Z2776 118),Z7549,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u75 Z543 75),Z4733,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1466,Z5786,Z1466,Z1466⟩,⟨(R u74 Z2169 74),Z6863,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3020 u51 51),Z7795,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 Z761 75),Z5147,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1649 96),Z5976,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2326,Z7026,Z2326,Z2326⟩,(R u118 Z3201 118)⟩⟩,⟨⟨⟨Z172,Z3572,Z172,Z172⟩,⟨(R u85 Z1076 85),Z5404,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1860,Z6364,Z1860,Z1860⟩,⟨(R u113 Z2509 113),Z7452,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z328,Z3824,Z328,Z328⟩,⟨(R u89 Z1338 89),Z5692,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2029 u119 119),Z6733,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u55 Z2801 55),Z7598,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨(R Z590 u11 11),Z4818,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1522 32),Z5830,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2212 u11 11),Z6900,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3054,Z7841,Z3054,Z3054⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5217,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6028,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2346,Z7088,Z2346,Z2346⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z189,Z3644,Z189,Z189⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5507,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1901,Z6422,Z1901,Z1901⟩,⟨(R u113 Z2615 113),Z7476,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z3856,Z357,Z357⟩,⟨(R u89 Z1388 89),Z5733,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2067 112),Z6786,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u49 Z2907 49),Z7630,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u9 Z631 9),Z4888,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1561 96),Z5851,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2247 48),Z6956,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3106⟩,⟨⟨(R Z933 u81 81),Z5280,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1760,Z6080,Z1760,Z1760⟩,⟨(R u112 Z2386 112),Z7131,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3452,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z989,Z5334,Z989,Z989⟩,⟨Z1817,Z6144,Z1817,Z1817⟩,⟨(R u112 Z2436 112),Z7161,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3719,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5564,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1967 118),Z6600,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2675,Z7531,Z2675,Z2675⟩⟩,⟨⟨(R u74 Z499 74),Z3881,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1431 32),Z5770,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6846,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2994 u121 121),Z7770,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z694 u10 10),Z5068,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1628 32),Z5930,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2303,Z7006,Z2303,Z2303⟩,(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z5377,Z1029,Z1029⟩,⟨Z1845,Z6323,Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z7415,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z296,Z3773,Z296,Z296⟩,⟨(R u96 Z1247 96),Z5637,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2004,Z6712,Z2004,Z2004⟩,⟨(R u118 Z2780 118),Z7555,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u75 Z547 75),Z4752,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u89 Z1499 89),Z5794,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2176,Z6871,Z2176,Z2176⟩,⟨Z3031,Z7801,Z3031,Z3031⟩⟩,⟨⟨Z777,Z5167,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5992,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2332,Z7069,Z2332,Z2332⟩,(R u55 Z3228 55)⟩⟩,⟨⟨⟨Z177,Z3616,Z177,Z177⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5409,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1867,Z6374,Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z7458,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z333,Z3829,Z333,Z333⟩,⟨(R u89 Z1342 89),Z5704,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2038 48),Z6739,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7605,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4848,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1533 32),Z5834,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2224 75),Z6937,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3061⟩,⟨⟨Z920,Z5231,Z920,Z920⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6044,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2351 48),Z7094,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3320⟩⟩,⟨⟨⟨Z193,Z3651,Z193,Z193⟩,⟨(R u118 Z1137 118),Z5526,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1922 u117 117),Z6442,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2628,Z7487,Z2628,Z2628⟩⟩,⟨⟨Z374,Z3862,Z374,Z374⟩,⟨Z1395,Z5740,Z1395,Z1395⟩,⟨(R u112 Z2074 112),Z6792,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2952,Z7734,Z2952,Z2952⟩⟩,⟨⟨Z647,Z4905,Z647,Z647⟩,⟨(R u32 Z1576 32),Z5856,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2254 48),Z6962,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3111⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5289,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1765,Z6100,Z1765,Z1765⟩,⟨(R u112 Z2390 112),Z7137,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3458,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5338,Z1005,Z1005⟩,⟨Z1822,Z6168,Z1822,Z1822⟩,⟨(R u48 Z2458 48),Z7172,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z275,Z3756,Z275,Z275⟩,⟨(R u32 Z1218 32),Z5574,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z6624,Z1977,Z1977⟩,⟨Z2679,Z7537,Z2679,Z2679⟩⟩,⟨⟨(R u74 Z503 74),Z4572,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1445 96),Z5776,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2142,Z6850,Z2142,Z2142⟩,⟨Z2999,Z7776,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z704 74),Z5085,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1636 32),Z5956,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2308,Z7010,Z2308,Z2308⟩,(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,Z5387,Z1036,Z1036⟩,⟨Z1851,Z6338,Z1851,Z1851⟩,⟨(R u112 Z2482 112),Z7421,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z300,Z3797,Z300,Z300⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5652,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2016,Z6718,Z2016,Z2016⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7566,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 Z558 75),Z4774,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u89 Z1504 89),Z5816,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u74 Z2182 74),Z6882,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3044,Z7816,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5185,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z6000,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2338,Z7075,Z2338,Z2338⟩,(R Z3261 u119 119)⟩⟩,⟨⟨⟨Z181,Z3620,Z181,Z181⟩,⟨(R (R Z1119 u21 21) u54 54),Z5414,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1871,Z6396,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7462,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z345,Z3842,Z345,Z345⟩,⟨(R u74 Z1349 74),Z5714,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2045 48),Z6745,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2866 u54 54),Z7611,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z618,Z4862,Z618,Z618⟩,⟨(R u96 Z1547 96),Z5843,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2229,Z6944,Z2229,Z2229⟩,Z3077⟩,⟨⟨Z924,Z5257,Z924,Z924⟩,⟨Z1752,Z6052,Z1752,Z1752⟩,⟨(R u48 Z2362 48),Z7100,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3663,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z5538,Z1148,Z1148⟩,⟨Z1929,Z6536,Z1929,Z1929⟩,⟨Z2648,Z7493,Z2648,Z2648⟩⟩,⟨⟨Z380,Z3867,Z380,Z380⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5745,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2086,Z6799,Z2086,Z2086⟩,⟨Z2962,Z7741,Z2962,Z2962⟩⟩,⟨⟨Z654,Z4971,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5861,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2261 48),Z6968,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3117⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5298,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6114,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2406 48),Z7143,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3489,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1017,Z5359,Z1017,Z1017⟩,⟨Z1828,Z6310,Z1828,Z1828⟩,⟨(R u48 Z2469 48),Z7403,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z282,Z3761,Z282,Z282⟩,⟨(R u96 Z1232 96),Z5581,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u55 Z1989 55),Z6648,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u49 Z2698 49),Z7543,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4708,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5780,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2162 u10 10),Z6856,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3011,Z7784,Z3011,Z3011⟩⟩,⟨⟨Z724,Z5114,Z724,Z724⟩,⟨(R u96 Z1645 96),Z5960,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2313,Z7020,Z2313,Z2313⟩,Z3181⟩⟩,⟨⟨⟨Z160,Z3533,Z160,Z160⟩,⟨Z1040,Z5394,Z1040,Z1040⟩,⟨Z1856,Z6346,Z1856,Z1856⟩,⟨(R u112 Z2487 112),Z7446,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3820,Z320,Z320⟩,⟨(R Z1333 u10 10),Z5671,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2025,Z6725,Z2025,Z2025⟩,⟨(R u55 Z2791 55),Z7594,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4789,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5826,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2200,Z6892,Z2200,Z2200⟩,⟨(R Z3048 u121 121),Z7822,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2342,Z7082,Z2342,Z2342⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨Z185,Z3637,Z185,Z185⟩,⟨(R u85 Z1126 85),Z5453,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6412,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),Z7468,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z352,Z3850,Z352,Z352⟩,⟨Z1360,Z5726,Z1360,Z1360⟩,⟨(R u112 Z2058 112),Z6780,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2895 49),Z7617,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 Z624 9),Z4878,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1557 96),Z5847,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u75 Z2234 75),Z6950,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3101⟩,⟨⟨Z928,Z5269,Z928,Z928⟩,⟨Z1756,Z6066,Z1756,Z1756⟩,⟨(R u112 Z2376 112),Z7106,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3675,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1177 85),Z5548,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1951,Z6560,Z1951,Z1951⟩,⟨Z2660,Z7499,Z2660,Z2660⟩⟩,⟨⟨Z401,Z3873,Z401,Z401⟩,⟨Z1404,Z5751,Z1404,Z1404⟩,⟨Z2095,Z6809,Z2095,Z2095⟩,⟨Z2984,Z7751,Z2984,Z2984⟩⟩,⟨⟨(R Z665 u73 73),Z5035,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1602 96),Z5867,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2275 112),Z6994,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3124⟩,⟨⟨Z971,Z5306,Z971,Z971⟩,⟨Z1797,Z6120,Z1797,Z1797⟩,⟨(R u112 Z2428 112),Z7149,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3436,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u81 81),Z5330,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1813,Z6140,Z1813,Z1813⟩,⟨(R u112 Z2433 112),Z7156,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z262,Z3713,Z262,Z262⟩,⟨Z1191,Z5561,Z1191,Z1191⟩,⟨(R u118 Z1958 118),Z6580,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2672,Z7525,Z2672,Z2672⟩⟩,⟨⟨(R u74 Z496 74),Z3878,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1425 32),Z5765,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2110,Z6839,Z2110,Z2110⟩,⟨Z2990,Z7767,Z2990,Z2990⟩⟩,⟨⟨Z671,Z5058,Z671,Z671⟩,⟨(R u96 Z1607 96),Z5872,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2286 112),Z7001,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3141⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1024,Z5370,Z1024,Z1024⟩,⟨Z1838,Z6320,Z1838,Z1838⟩,⟨(R u112 Z2475 112),Z7410,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5616,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1995,Z6704,Z1995,Z1995⟩,⟨(R u118 Z2777 118),Z7550,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u75 Z544 75),Z4734,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1482,Z5787,Z1482,Z1482⟩,⟨Z2170,Z6866,Z2170,Z2170⟩,⟨(R Z3021 u51 51),Z7796,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z765,Z5148,Z765,Z765⟩,⟨(R u96 Z1650 96),Z5978,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2327,Z7034,Z2327,Z2327⟩,Z3207⟩⟩,⟨⟨⟨Z174,Z3579,Z174,Z174⟩,⟨(R u85 Z1082 85),Z5405,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1863,Z6366,Z1863,Z1863⟩,⟨(R u113 Z2513 113),Z7453,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z330,Z3826,Z330,Z330⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5697,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2030,Z6734,Z2030,Z2030⟩,⟨(R u55 Z2803 55),Z7602,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨(R Z591 u10 10),Z4822,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1523 32),Z5831,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2217,Z6932,Z2217,Z2217⟩,⟨Z3055,Z7852,Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5225,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6030,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2347,Z7089,Z2347,Z2347⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z190,Z3645,Z190,Z190⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5508,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1906,Z6424,Z1906,Z1906⟩,⟨(R u113 Z2616 113),Z7477,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z359,Z3859,Z359,Z359⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5735,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2070 112),Z6787,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2910 49),Z7631,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z634,Z4900,Z634,Z634⟩,⟨(R u32 Z1573 32),Z5852,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2248 48),Z6957,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3107⟩,⟨⟨(R Z934 u81 81),Z5286,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1761,Z6089,Z1761,Z1761⟩,⟨(R u112 Z2387 112),Z7134,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3454,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z5335,Z992,Z992⟩,⟨Z1818,Z6148,Z1818,Z1818⟩,⟨(R u112 Z2437 112),Z7162,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3722,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5565,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1969 118),Z6604,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2676,Z7532,Z2676,Z2676⟩⟩,⟨⟨(R u74 Z500 74),Z3886,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1432 32),Z5773,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6847,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2995 u121 121),Z7773,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z697 u10 10),Z5072,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1629 32),Z5942,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2305,Z7007,Z2305,Z2305⟩,(R Z3154 u121 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,Z5378,Z1031,Z1031⟩,⟨Z1846,Z6324,Z1846,Z1846⟩,⟨(R u112 Z2479 112),Z7416,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z297,Z3774,Z297,Z297⟩,⟨(R u89 Z1281 89),Z5642,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2007,Z6713,Z2007,Z2007⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7556,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u75 Z548 75),Z4758,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u85 Z1500 85),Z5801,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u74 Z2177 74),Z6872,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3032,Z7802,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5177,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5994,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2333,Z7072,Z2333,Z2333⟩,Z3234⟩⟩,⟨⟨⟨Z178,Z3617,Z178,Z178⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5411,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1868,Z6376,Z1868,Z1868⟩,⟨(R u113 Z2551 113),Z7459,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z336,Z3830,Z336,Z336⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5706,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2039 48),Z6740,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7606,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u75 Z599 75),Z4851,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1534 32),Z5836,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2226,Z6939,Z2226,Z2226⟩,Z3068⟩,⟨⟨Z921,Z5234,Z921,Z921⟩,⟨Z1749,Z6046,Z1749,Z1749⟩,⟨(R u48 Z2359 48),Z7097,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z5529,Z1138,Z1138⟩,⟨(R Z1923 u117 117),Z6444,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2645,Z7488,Z2645,Z2645⟩⟩,⟨⟨Z377,Z3863,Z377,Z377⟩,⟨(R u75 Z1396 75),Z5741,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2076 112),Z6793,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2956,Z7735,Z2956,Z2956⟩⟩,⟨⟨Z648,Z4916,Z648,Z648⟩,⟨(R u32 Z1577 32),Z5857,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2255 48),Z6963,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3112⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5291,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1770,Z6110,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z7138,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3460,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1014,Z5339,Z1014,Z1014⟩,⟨Z1824,Z6294,Z1824,Z1824⟩,⟨(R u48 Z2461 48),Z7398,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z276,Z3758,Z276,Z276⟩,⟨(R u32 Z1219 32),Z5576,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1978,Z6628,Z1978,Z1978⟩,⟨Z2680,Z7538,Z2680,Z2680⟩⟩,⟨⟨(R u74 Z504 74),Z4588,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1446 96),Z5777,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2144,Z6853,Z2144,Z2144⟩,⟨Z3005,Z7779,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z714 74),Z5092,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1642 32),Z5957,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2309,Z7015,Z2309,Z2309⟩,Z3158⟩⟩,⟨⟨⟨Z141,Z3514,Z141,Z141⟩,⟨Z1037,Z5391,Z1037,Z1037⟩,⟨Z1852,Z6340,Z1852,Z1852⟩,⟨(R u112 Z2483 112),Z7422,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5662,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2018,Z6721,Z2018,Z2018⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7588,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4779,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 Z1505 89),Z5823,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2183,Z6883,Z2183,Z2183⟩,⟨Z3045,Z7817,Z3045,Z3045⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5186,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z6002,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2339,Z7079,Z2339,Z2339⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨Z182,Z3632,Z182,Z182⟩,⟨(R u85 Z1122 85),Z5415,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1874,Z6398,Z1874,Z1874⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7465,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z347,Z3843,Z347,Z347⟩,⟨(R u74 Z1350 74),Z5715,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2047 48),Z6746,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2878 118),Z7612,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u9 Z619 9),Z4863,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1548 96),Z5844,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2230 75),Z6945,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3078⟩,⟨⟨Z925,Z5260,Z925,Z925⟩,⟨Z1753,Z6061,Z1753,Z1753⟩,⟨(R u48 Z2363 48),Z7101,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3665,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u55 Z1155 55),Z5541,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1931,Z6540,Z1931,Z1931⟩,⟨(R (R Z2650 u50 50) u51 51),Z7494,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z389,Z3868,Z389,Z389⟩,⟨(R u89 Z1401 89),Z5746,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u9 Z2087 9),Z6804,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2965,Z7746,Z2965,Z2965⟩⟩,⟨⟨Z658,Z4992,Z658,Z658⟩,⟨(R u96 Z1599 96),Z5862,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2269 112),Z6969,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3118⟩,⟨⟨Z967,Z5303,Z967,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6115,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2407 48),Z7144,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3491,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1018,Z5360,Z1018,Z1018⟩,⟨Z1830,Z6312,Z1830,Z1830⟩,⟨(R u48 Z2471 48),Z7404,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z283,Z3762,Z283,Z283⟩,⟨(R u96 Z1235 96),Z5583,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,Z6652,Z1990,Z1990⟩,⟨(R u118 Z2771 118),Z7544,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4720,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1456 96),Z5782,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2164,Z6857,Z2164,Z2164⟩,⟨Z3012,Z7785,Z3012,Z3012⟩⟩,⟨⟨(R Z747 u11 11),Z5137,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1646 96),Z5970,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2314,Z7021,Z2314,Z2314⟩,(R Z3182 u54 54)⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨Z1041,Z5396,Z1041,Z1041⟩,⟨Z1857,Z6348,Z1857,Z1857⟩,⟨(R u49 Z2499 49),Z7447,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3821,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5679,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2026 u119 119),Z6728,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 Z2795 55),Z7595,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4794,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5827,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2203,Z6894,Z2203,Z2203⟩,⟨(R Z3049 u121 121),Z7830,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z883,Z5198,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6022,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2343,Z7085,Z2343,Z2343⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z186,Z3639,Z186,Z186⟩,⟨(R u85 Z1127 85),Z5464,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6414,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2603 113),Z7471,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3852,Z353,Z353⟩,⟨Z1369,Z5727,Z1369,Z1369⟩,⟨(R u112 Z2061 112),Z6783,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u49 Z2898 49),Z7620,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u9 Z625 9),Z4879,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1558 96),Z5848,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2235 75),Z6951,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3103⟩,⟨⟨(R Z930 u81 81),Z5271,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1757,Z6068,Z1757,Z1757⟩,⟨(R u112 Z2377 112),Z7128,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3703,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1180,Z5550,Z1180,Z1180⟩,⟨(R u118 Z1953 118),Z6564,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2664,Z7500,Z2664,Z2664⟩⟩,⟨⟨Z403,Z3874,Z403,Z403⟩,⟨(R u75 Z1406 75),Z5752,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u9 Z2096 9),Z6810,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2985,Z7752,Z2985,Z2985⟩⟩,⟨⟨(R Z666 u73 73),Z5041,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1603 96),Z5868,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2279 112),Z6995,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3126⟩,⟨⟨Z972,Z5309,Z972,Z972⟩,⟨Z1798,Z6130,Z1798,Z1798⟩,⟨(R u112 Z2429 112),Z7150,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3397⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34553 ok34553)

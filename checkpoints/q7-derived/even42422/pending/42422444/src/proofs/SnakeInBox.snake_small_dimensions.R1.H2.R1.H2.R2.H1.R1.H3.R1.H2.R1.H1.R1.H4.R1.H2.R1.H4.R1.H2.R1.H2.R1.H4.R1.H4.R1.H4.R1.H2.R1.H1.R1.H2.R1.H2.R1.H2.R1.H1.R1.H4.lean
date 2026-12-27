import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 1098987168515031110) (lf 57349)) (node (lf 11879702671) (lf 9297996782744185028662) (lf 11879702671) (lf 11879702671)) (node (lf 14027432139) (lf 1157540566511796298) (lf 14027432139) (lf 14027432139)) (node (lf 1639378441600868396) (lf 8707745989688981749780) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 13758734469) (lf 878287699444989976) (lf 13758734469) (lf 13758734469)) (node (lf 12819292339) (lf 9298276037806919712880) (lf 12819292339) (lf 12819292339)) (node (lf 64327135158341) (lf 9076473698983914684424) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 7453376400973216923670) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 17044108140551) (lf 7379400274593406222360) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058221) (lf 1157559254585868308) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 9224434961141814099976) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 1098993765584617508) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960982613844549646) (lf 8043708244528061857822) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125907571875973) (lf 1157562554597195818) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587295) (lf 9076689875064563744782) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 8707755013380910923826) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1220741) (lf 3490145) (lf 1126010965705162826) (lf 1220741)) (node (lf 7583703081) (lf 9298059835337991585850) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 1108000967859552338) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007367613317292) (lf 9224281845351552991252) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 25840603750411) (lf 878297595452440606) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120639529) (lf 801715509120090120) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 7453250292487068925960) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775308983) (lf 1107967979624923158) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782161559) (lf 7379508360984463310872) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 1157562553255018518) (lf 12819325087) (lf 12819325087)) (node (lf 12765696389844770185290) (lf 7231799294908138962958) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056895) (lf 9002812842170206535722) (lf 1056895) (lf 1056895))) (node (node (lf 10773132750418941878276) (lf 9371864816135868874792) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 5302181895) (lf 141299190399026) (lf 5302181895) (lf 5302181895)) (node (lf 1810641) (lf 9076897040647423164430) (lf 1810641) (lf 1810641)) (node (lf 3162411) (lf 1098976173398753330) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 1126029657402867816) (lf 40134926016521)) (node (lf 168229171789875) (lf 9150539933640156676168) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448785) (lf 5460875831733246869512) (lf 5436448785) (lf 5436448785)) (node (lf 16175177937) (lf 765694402843934742) (lf 16175177937) (lf 16175177937))) (node (node (lf 10035244966473436872712) (lf 1144046259834699888) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 67624193450035) (lf 765700456868823054) (lf 67624193450035) (lf 67624193450035)) (node (lf 48934106587159) (lf 7305793433487435923464) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315284664) (lf 1125993373518610468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6789122479188201341064) (lf 9298275989428408090648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 401441) (lf 129749620129825) (lf 401441) (lf 401441)) (node (lf 6241869901) (lf 1098956382188896270) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 9076689890457726533674) (lf 3350935) (lf 3350935))) (node (node (lf 11879653513) (lf 7896125292435443646508) (lf 11879653513) (lf 11879653513)) (node (lf 114912455614661) (lf 1157554859760517188) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 882786895388770324) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 7748542345840383574084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 756688309946753156) (lf 3416479) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134702322573461) (lf 9150566957436944203852) (lf 134702322573461) (lf 134702322573461)) (node (lf 185823237144659) (lf 6272559592575707807752) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867061) (lf 7305712376390724501526) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645284720644) (lf 7379454313390888255504) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12550824107) (lf 141297176576020) (lf 12550824107) (lf 12550824107)) (node (lf 135804116164759) (lf 909801898499457032) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501134042) (lf 1107993268392067108) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1279072873855819796) (lf 7379454321087469649950) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 9445588753034933305504) (lf 891806195512819754) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 8707664921597154050062) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 9076861027243566923818) (lf 3457297) (lf 3457297))) (node (node (lf 128655344124075) (lf 7822320306140008218676) (lf 128655344124075) (lf 128655344124075)) (node (lf 120410416455883) (lf 1157540566243360838) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 9002776801278559600660) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260741) (lf 9076861041537218084932) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 9076861042636729712710) (lf 1597573)) (node (lf 11745452175) (lf 7896125297933001785398) (lf 11745452175) (lf 11745452175)) (node (lf 15906480331) (lf 1157559258209747018) (lf 15906480331) (lf 15906480331)) (node (lf 130307900154029) (lf 7453376399873705295892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112161729937540) (lf 878300893584719896) (lf 112161729937540) (lf 112161729937540)) (node (lf 12819292311) (lf 17247830049) (lf 12819292311) (lf 12819292311)) (node (lf 48933972254741) (lf 882780298319003656) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827109511255) (lf 9002902903167637831702) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830433718279) (lf 7379409281792660979736) (lf 47830433718279) (lf 47830433718279)) (node (lf 16980091053) (lf 765694402843910166) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 666610812592488462) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 134148204068900) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966579343) (lf 9371765736944066543656) (lf 14966579343) (lf 14966579343)) (node (lf 8412670172896167502018) (lf 891810593559330866) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761937) (lf 9076707889463073259534) (lf 761937) (lf 761937)) (node (lf 3408159) (lf 7748542335944778924082) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 9224471026222716846154) (lf 1543577607)) (node (lf 11879702673) (lf 7896161328929044070458) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 141303082745960) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174932143) (lf 9076743921558627172372) (lf 16174932143) (lf 16174932143))) (node (node (lf 81605370723237347941498886) (lf 963877534318641198) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416639129) (lf 1157533965012746248) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771093) (lf 9002776794681489833992) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117028513516011702) (lf 9076897045045469675542) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 117659959230615) (lf 9371765728147973521432) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325175) (lf 97867339808804) (lf 17114325175) (lf 17114325175)) (node (lf 16846135515) (lf 8707538820807587446798) (lf 16846135515) (lf 16846135515)) (node (lf 2105599) (lf 7453367404769078444074) (lf 2105599) (lf 2105599))) (node (node (lf 1315079681447600132) (lf 9150666016837537234984) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 963883583378350274) (lf 1107983375673507890) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105561) (lf 6272568606372032331796) (lf 2105561) (lf 2105561)) (node (lf 3309867) (lf 9076861031641613434930) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 9224480052113669275756) (lf 79791760605864921497911300)) (node (lf 133053122248883) (lf 9371927884122838220872) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448521) (lf 6567680476157833232392) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 909809593067274262) (lf 16577896691) (lf 16577896691))) (node (node (lf 11879456911) (lf 6420151563962208682000) (lf 11879456911) (lf 11879456911)) (node (lf 11585104751533025091634) (lf 891790796242821134) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 47834326425623) (lf 8707745983091911983112) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 945853783786012708) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161560200) (lf 7895918118056491204636) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564849) (lf 141303619682340) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 7231889366900686536718) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 9002920928561263624234) (lf 3514795) (lf 3514795))) (node (node (lf 32438747504683) (lf 8855401020266358947884) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125705) (lf 1157560357318737988) (lf 119310502125705) (lf 119310502125705)) (node (lf 974953) (lf 81370840072212) (lf 974953) (lf 974953)) (node (lf 3359035) (lf 9076707919149887209540) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294652559497) (lf 3408255) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9002857885867424759956) (lf 9372026965513663807564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 133605092925651) (lf 7453151213295266594824) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675405039931916340) (lf 8707664925995200561174) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 99516071190661) (lf 7822230214356251344912) (lf 99516071190661) (lf 99516071190661)) (node (lf 9224227824150620029098) (lf 801729254290505748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191327264458147414166) (lf 9224281838754483224584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372076526007534436538) (lf 108858631045156) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1286293) (lf 7379508364282998194206) (lf 1286293) (lf 1286293)) (node (lf 1728707) (lf 1157536166317735978) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 7305793436785970806798) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 9224480015829785559082) (lf 3277077) (lf 3277077))) (node (node (lf 59926403964965) (lf 9371864822732938641460) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053955576194228418) (lf 1062958370958917665) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906726091) (lf 7305712375291212873748) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 7748542346939895201862) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 2483101701) (lf 3359063) (lf 9224480031222948347974) (lf 2483101701)) (node (lf 1564847) (lf 9298140897932261146678) (lf 1564847) (lf 1564847)) (node (lf 15906480325) (lf 115459526295634) (lf 15906480325) (lf 15906480325)) (node (lf 132507057627309) (lf 9002902902068126203924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 900827138327379996) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 725160912994074632) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 74773770305544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800663) (lf 909809595080851478) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447049751) (lf 9150296712871999160344) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 891801246972297238) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 7453151216593801478158) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893577470014) (lf 1108019656671526948) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 270365) (lf 9150422822457658785832) (lf 270365) (lf 270365)) (node (lf 8412670172895966150788) (lf 909824992068845618) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 663585) (lf 9002956941965119864846) (lf 663585) (lf 663585)) (node (lf 3195173) (lf 9076707909254282559538) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3408241) (lf 1108000964973756498) (lf 4764917767)) (node (lf 16174686381) (lf 9150666026733141884986) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 141303753916520) (lf 14966972615) (lf 14966972615)) (node (lf 139654084772014) (lf 1107966880113295380) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 113811198713999) (lf 1080973874818842696) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622837) (lf 141296371826696) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 7305712368694143107080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440393833) (lf 882798990016725028) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301641) (lf 7896107267041817853976) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 108862456250404) (lf 516157) (lf 516157)) (node (lf 138003676356811) (lf 765690004797423630) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162371) (lf 9002893906963499352106) (lf 3162371) (lf 3162371))) (node (node (lf 1491112) (lf 7822230229749414133804) (lf 1491112) (lf 1491112)) (node (lf 1646665) (lf 909834887673495620) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 7453160227091591118868) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457327) (lf 9224480020227832070194) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499205) (lf 3539321) (lf 110510650499205) (lf 110510650499205)) (node (lf 29140480991253) (lf 9298276015816687157320) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 7748272096877392019464) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 1125982378402283542) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850312) (lf 5829873768000938803216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107371) (lf 1157536164438687758) (lf 12685107371) (lf 12685107371)) (node (lf 119311441748167) (lf 7453376393276635529224) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 1107983372787269668) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14698373279) (lf 7379454319987958022172) (lf 14698373279) (lf 14698373279)) (node (lf 1548465) (lf 801734195516096545) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 9002776797980024717326) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 8707809052178392956970) (lf 3178761) (lf 3178761))) (node (node (lf 1342097980676988938) (lf 9298239971626505338924) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 972891882211803272) (lf 1157562556342026308) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584161865) (lf 1125981278890655764) (lf 7584161865) (lf 7584161865)) (node (lf 3408193) (lf 9002956971651933814852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10537279621) (lf 878285499884830736) (lf 10537279621) (lf 10537279621)) (node (lf 1499191) (lf 9298276019115222040654) (lf 1499191) (lf 1499191)) (node (lf 981902380739748034) (lf 9076464691784659927048) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641205941) (lf 7305793441184017317910) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136348821) (lf 7896107262643771342864) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 909815645347594260) (lf 4094074909) (lf 4094074909)) (node (lf 9076798001593970114710) (lf 9076743914961557405704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 1126008766681628708) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1810589) (lf 7379517371482252951582) (lf 1810589) (lf 1810589)) (node (lf 1459208065542299652) (lf 93465468026913) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070927) (lf 9002893891570336563214) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 882803390479368242) (lf 3211543) (lf 3211543))) (node (node (lf 15906218155) (lf 9298113875234985246772) (lf 15906218155) (lf 15906218155)) (node (lf 44535388921925) (lf 1157559257941311558) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925291) (lf 8707664924895688933396) (lf 1925291) (lf 1925291)) (node (lf 3490121) (lf 9076707920249398837318) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 4630814725) (lf 3375457) (lf 9076743951245441122378) (lf 4630814725)) (node (lf 3288703017) (lf 9372080996614564446262) (lf 3288703017) (lf 3288703017)) (node (lf 44535523139599) (lf 1157554860700041298) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007368016167084) (lf 909808495569223700) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 17043571204103) (lf 981891931620196380) (lf 17043571204103) (lf 17043571204103)) (node (lf 8120639543) (lf 765686712101060616) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 1125974681820889096) (lf 121510330785989) (lf 121510330785989)) (node (lf 13798732086666477617206) (lf 9076743922658138800150) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 10256777044239291973655) (lf 7379472332187444281368) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8523341871) (lf 88520753217558) (lf 8523341871) (lf 8523341871)) (node (lf 51133398278219) (lf 9076464695083194810382) (lf 51133398278219) (lf 51133398278219)) (node (lf 17114816703) (lf 7453286339975785627690) (lf 17114816703) (lf 17114816703))) (node (node (lf 1319069) (lf 9150485872852442087464) (lf 1319069) (lf 1319069)) (node (lf 5839069255) (lf 945853789087875122) (lf 5839069255) (lf 5839069255)) (node (lf 1827025) (lf 1107963581578412046) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 9002956961756329164850) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541129293831) (lf 3506545) (lf 9076897078030818508882) (lf 22541129293831)) (node (lf 1466419) (lf 7600977402648716738632) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 1157562559026380908) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 9224434967738883866644) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354318991) (lf 1135023667417153620) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 1157562552315494408) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 8707664918298619166728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445145505848) (lf 93465468026916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715094462613) (lf 9298077831044803428376) (lf 101715094462613) (lf 101715094462613)) (node (lf 499745) (lf 115454224138273) (lf 499745) (lf 499745)) (node (lf 16846119123) (lf 909805195020763150) (lf 16846119123) (lf 16846119123)) (node (lf 3260675) (lf 7748524317148222898218) (lf 3260675) (lf 3260675))) (node (node (lf 31338833158153) (lf 8855274919476792344620) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 107762944901188) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 9076473705580984451092) (lf 1990891) (lf 1990891)) (node (lf 3227955) (lf 8707755023276515573828) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92919001391241) (lf 3277179) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987297813) (lf 7896161338824648720460) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 9076437670186895654920) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 9002776802378071228438) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801155093) (lf 7895909104260166680592) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325107) (lf 141296774479886) (lf 12819325107) (lf 12819325107)) (node (lf 122609976631495) (lf 9002902895471056437256) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 945863679390810148) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14631256220) (lf 9371765730346996776988) (lf 14631256220) (lf 14631256220)) (node (lf 2105529) (lf 882798996258062378) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 7305712371992677990414) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 1098971775352242218) (lf 3211535) (lf 3211535))) (node (node (lf 129205167038635) (lf 8043708253324154880046) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175256455500821782538) (lf 1157536168196784198) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7047028777) (lf 7453250299084138692628) (lf 7047028777) (lf 7047028777)) (node (lf 3547567) (lf 1098986069003403332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13758603409) (lf 878297594512916496) (lf 13758603409) (lf 13758603409)) (node (lf 12416639155) (lf 9150666044325327929434) (lf 12416639155) (lf 12416639155)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 8707745990788493377558) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087519273109) (lf 9298077826646756917264) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107381) (lf 88520618999828) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 1107960283043528712) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245805) (lf 1107996566926999588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1302559) (lf 7896107270340352737310) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1098971775351734305) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 7748524301755060109326) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 9224254840246463135794) (lf 3424537) (lf 3424537))) (node (node (lf 1433647) (lf 9298140896832749518900) (lf 1433647) (lf 1433647)) (node (lf 59929625469003) (lf 1126008766681628705) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 7305793440084505690132) (lf 1941613) (lf 1941613)) (node (lf 3260747) (lf 9002956972751445442630) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90117) (lf 3195219) (lf 1107994367903989830) (lf 90117)) (node (lf 1450159) (lf 9371783759039157452854) (lf 1450159) (lf 1450159)) (node (lf 130305886871749) (lf 111061479784522) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639371844329504812) (lf 9002893894868871446548) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 13758734493) (lf 878288798956634136) (lf 13758734493) (lf 13758734493)) (node (lf 12282388631) (lf 9372063014101892137072) (lf 12282388631) (lf 12282388631)) (node (lf 46734814781461) (lf 9224047651573859532808) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040562678857908) (lf 7748524306153106620438) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650343447) (lf 6198817661073102192664) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 1125988427461771284) (lf 12685058205) (lf 12685058205)) (node (lf 14564384981) (lf 9076897037348888281096) (lf 14564384981) (lf 14564384981)) (node (lf 139104664527037) (lf 1108000964973576228) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671546511) (lf 9150666011339979096094) (lf 10671546511) (lf 10671546511)) (node (lf 125908377247941) (lf 882803394304573490) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 9224263827654508593166) (lf 778329) (lf 778329)) (node (lf 3473693) (lf 9002902918560800620594) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1613957) (lf 3514795) (lf 9076861044835752968266) (lf 1613957)) (node (lf 7583703057) (lf 9371846811632964010042) (lf 7583703057) (lf 7583703057)) (node (lf 14027448519) (lf 1108000965712068690) (lf 14027448519) (lf 14027448519)) (node (lf 16175161551) (lf 945837292588253204) (lf 16175161551) (lf 16175161551))) (node (node (lf 43433863536651) (lf 878304192522305566) (lf 43433863536651) (lf 43433863536651)) (node (lf 8120639513) (lf 882794046778015752) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319253) (lf 7748398197666958622728) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310192311) (lf 1125982378402840598) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782210711) (lf 7822230218754297856024) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 93461307228193) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 7305586271203111387150) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 9076599818465178959914) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681447624741) (lf 9150566937645734903848) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5839052807) (lf 1062947379399721010) (lf 5839052807) (lf 5839052807)) (node (lf 2105565) (lf 9224470993237368012814) (lf 2105565) (lf 2105565)) (node (lf 3195179) (lf 1107983372787712050) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40134926082057) (lf 3211639) (lf 1108019656671527016) (lf 40134926082057)) (node (lf 168229171806259) (lf 8855419050058031251528) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965257) (lf 5534662808028219293704) (lf 7583965257) (lf 7583965257)) (node (lf 16175177905) (lf 801723200399769622) (lf 16175177905) (lf 16175177905))) (node (node (lf 10035389090458612408334) (lf 1144052856904466556) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 67624193450027) (lf 801729253887852558) (lf 67624193450027) (lf 67624193450027)) (node (lf 52232641470535) (lf 7453367386077380771848) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812229816) (lf 882803388063301668) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969714099905612644488) (lf 9372080980121890029592) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 96718788214909369626001440) (lf 129753177489444) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 1107963581577854990) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 9224263843047671382058) (lf 3416479) (lf 3416479))) (node (node (lf 12416524425) (lf 9150503889449974857772) (lf 12416524425) (lf 12416524425)) (node (lf 119310502125765) (lf 1098986072023400516) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 891794094777729044) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 909834883848290372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900803498022609028) (lf 3506557) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134702859460757) (lf 9298140910026889052236) (lf 134702859460757) (lf 134702859460757)) (node (lf 185823505580115) (lf 6567707497755597504520) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528305913909) (lf 7453286328980669349910) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645553156100) (lf 7527046280379342618640) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001260109995) (lf 765693303332282388) (lf 138001260109995) (lf 138001260109995)) (node (lf 135804653068487) (lf 8707773004689676255240) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134010) (lf 1126007667169984548) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10478164998020239958036) (lf 7379481342685233922078) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1614019) (lf 891806193365336106) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 9002812826777043746830) (lf 6376087639) (lf 6376087639)) (node (lf 3490065) (lf 9224434979833511772202) (lf 3490065) (lf 3490065))) (node (node (lf 1417261) (lf 8855337974269622157364) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 108858631045153) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605859799080) (lf 9076563777573532024852) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3293509) (lf 9076897070334237114436) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1589380) (lf 3342675) (lf 9224434995226674561094) (lf 1589380)) (node (lf 1433771) (lf 9371864823832450269238) (lf 1433771) (lf 1433771)) (node (lf 14027432133) (lf 1157560357721391178) (lf 14027432133) (lf 14027432133)) (node (lf 139104396091621) (lf 7748524305053594992660) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112161730035856) (lf 963877532842246168) (lf 112161730035856) (lf 112161730035856)) (node (lf 16577454263) (lf 141303753916449) (lf 16577454263) (lf 16577454263)) (node (lf 64327672045637) (lf 891787497707962376) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511223) (lf 9076689879462610255894) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 7526983234382605828120) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 765700457405693974) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 6272559595874242691086) (lf 14564368585) (lf 14564368585)) (node (lf 9445872510601273245884) (lf 135247849914404) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843072142) (lf 7379535391378320605224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7822338331541218279556) (lf 891810591411847218) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761889) (lf 9224281842053018107918) (lf 761889) (lf 761889)) (node (lf 3440927) (lf 909824988243640370) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 9224480033421971603530) (lf 4764803079)) (node (lf 16174686383) (lf 8855419042361449857082) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 134151224066152) (lf 14966972619) (lf 14966972619)) (node (lf 17114685647) (lf 9224317874148572020756) (lf 17114685647) (lf 17114685647))) (node (node (lf 81605370723245044522893318) (lf 1144021519950659638) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16711622839) (lf 909815644542287880) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 9076563770976462258184) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050661371592886) (lf 9224470997635414523926) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 117659959279767) (lf 7527172385566955733016) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819226783) (lf 107762944606244) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 9002686725987477143566) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105597) (lf 7748515309948968140842) (lf 2105597) (lf 2105597))) (node (node (lf 12282355881) (lf 9372026945722454507560) (lf 12282355881) (lf 12282355881)) (node (lf 113263121064130) (lf 1157562555134066738) (lf 113263121064130) (lf 113263121064130)) (node (lf 1777825) (lf 6567716511551922028564) (lf 1777825) (lf 1777825)) (node (lf 3326251) (lf 9224434984231558283314) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 9224480056511715786868) (lf 79791760605869319544422404)) (node (lf 133053390684339) (lf 9150666034429723279432) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948559) (lf 7231763262812585050120) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 945838390623109142) (lf 16846332147) (lf 16846332147))) (node (node (lf 14026940559) (lf 6862873421732043227152) (lf 14026940559) (lf 14026940559)) (node (lf 103916399648939) (lf 891801246435426318) (lf 103916399648939) (lf 103916399648939)) (node (lf 65426781003799) (lf 9002893888271801679880) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 97863514603556) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12550660253) (lf 8855148809891132719132) (lf 12550660253) (lf 12550660253)) (node (lf 1564833) (lf 141303753916452) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 7305676343195658960910) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 9076707904856236048426) (lf 3547567) (lf 3547567))) (node (node (lf 32438613270539) (lf 9298122878036193493036) (lf 32438613270539) (lf 32438613270539)) (node (lf 972891882211819716) (lf 1126007667169984545) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 860231) (lf 1062930883167944724) (lf 860231) (lf 860231)) (node (lf 3473723) (lf 9224281871739832057924) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (node (lf 1098979476296319124) (lf 9298276018015710412876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 133605361361107) (lf 7748299118475156291592) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675407238955171892) (lf 9002812831175090257942) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 117108257235077) (lf 7379517363785671557136) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548349) (lf 882794047583322132) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 945830695518486536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1062958370958917668) (lf 2072701) (lf 2072701))) (node (node (lf 12684861589) (lf 7822230222052832739358) (lf 12684861589) (lf 12684861589)) (node (lf 1613893) (lf 945849385739436065) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 7453367389375915655182) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 7305793456577180106802) (lf 3293461) (lf 3293461))) (node (node (lf 90673421238059478307651620) (lf 7822347327737772490804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1053962173263995074) (lf 1157554859894734918) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906726059) (lf 7453286327881157722132) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 909835983359918150) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 4630585349) (lf 3359067) (lf 945866979402203210) (lf 4630585349)) (node (lf 1433743) (lf 9150666024534118629430) (lf 1433743) (lf 1433743)) (node (lf 15906611405) (lf 141301337882706) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590573) (lf 9076689878363098628116) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17043571204107) (lf 927848736091652124) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825655861) (lf 725162012505718792) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 1062924286098178056) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 9076707893861119770646) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832446984199) (lf 9297870665461944008728) (lf 47832446984199) (lf 47832446984199)) (node (lf 8523341883) (lf 909815645481811990) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 7748299121773691174926) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893308837950) (lf 1126035154961088548) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270361) (lf 9297996775047603634216) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 909824989921361970) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 9076743918260092289038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227941) (lf 9224281861844227407922) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9666409158693288476679) (lf 3441009) (lf 1126015363751673938) (lf 9666409158693288476679)) (node (lf 11879653521) (lf 9298239979323086733370) (lf 11879653521) (lf 11879653521)) (node (lf 13893165199) (lf 141304022384744) (lf 13893165199) (lf 13893165199)) (node (lf 131957100495022) (lf 1125981278891212820) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 95668115996815) (lf 1135017070347386952) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416524441) (lf 1157554855733985288) (lf 12416524441) (lf 12416524441)) (node (lf 8117540287063797563540) (lf 7453286321284087955464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528440393817) (lf 891806189405683748) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252200188107210772) (lf 9298059816646293913624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516153) (lf 141300532297764) (lf 516153) (lf 516153)) (node (lf 16846151899) (lf 801718802353258510) (lf 16846151899) (lf 16846151899)) (node (lf 3195139) (lf 9076680883258471776298) (lf 3195139) (lf 3195139))) (node (node (lf 1491118) (lf 9371765739143089799212) (lf 1491118) (lf 1491118)) (node (lf 57729259987013) (lf 1157536168062566468) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 7748308132271480815636) (lf 1925349) (lf 1925349)) (node (lf 3522863) (lf 7453376426261984362564) (lf 3522863) (lf 3522863)))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987412517) (lf 9372062992111659581512) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 639585920856735752) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 6567806584643981230102) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 6198808649475800924176) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 945844441963970574) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804250415315) (lf 7748524298456525225992) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104218) (lf 1125997771565187108) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 12483543196) (lf 7379481341585722294300) (lf 12483543196) (lf 12483543196)) (node (lf 1548449) (lf 801734202965245994) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 9076563774274997141518) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 9002956957358282653738) (lf 3211529) (lf 3211529))) (node (node (lf 1342104577746755594) (lf 9298276000423524368428) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1663051) (lf 909835981346619425) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 6567806583544469602324) (lf 7584161833) (lf 7584161833)) (node (lf 3440961) (lf 9076743947946906239044) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11611021445) (lf 878287698908119056) (lf 11611021445) (lf 11611021445)) (node (lf 65424633258007) (lf 9150666041026793046100) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089988771796639938) (lf 675614713312362504) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664461525) (lf 7453367393773962166294) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283269) (lf 9298059812248247402512) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 1157536164841340948) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 9224317867551502254088) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 945866977925742628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861589) (lf 7379535385880762466334) (lf 12684861589) (lf 12684861589)) (node (lf 1459212463588810756) (lf 93469293740074) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587355) (lf 9076680867865308987406) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 8707746006181656166450) (lf 3277079) (lf 3277079))) (node (node (lf 15906250925) (lf 9371900851529957670964) (lf 15906250925) (lf 15906250925)) (node (lf 59928820162635) (lf 1107994367903711265) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 9002812830075578630164) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 9224281872839343685702) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1122437) (lf 3408225) (lf 1062960569982451786) (lf 1122437)) (node (lf 3288702993) (lf 8043681238323460374586) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 1098993765584617505) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 8707773011286746021908) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603766799) (lf 1135014318951071772) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 1157518571849728008) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206611) (lf 6567806576947399835656) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538359) (lf 9224317875248083648534) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10256777044238889312262) (lf 7527046284777389129752) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8523341855) (lf 141297311350806) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905995) (lf 675618011847245838) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114783935) (lf 7748434245155675324458) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319065) (lf 9298059825442386935848) (lf 1319065) (lf 1319065)) (node (lf 4899528711) (lf 945853786940391474) (lf 4899528711) (lf 4899528711)) (node (lf 2105567) (lf 1125977980356329486) (lf 2105567) (lf 2105567)) (node (lf 3424553) (lf 9076743938051301589042) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852209159) (lf 3178869) (lf 9224471030620763357266) (lf 40133852209159)) (node (lf 32439284441139) (lf 8855355999663247949896) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 1157560360539963508) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161132188794928) (lf 9076897043945958047764) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113261375897743) (lf 1080981571400237142) (lf 113261375897743) (lf 113261375897743)) (node (lf 33539064487979) (lf 725160913396727822) (lf 33539064487979) (lf 33539064487979)) (node (lf 9003002018649834291348) (lf 9002812823478508863496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955257345633878072) (lf 1062942977795899428) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119307280507017) (lf 9371864807339775852568) (lf 119307280507017) (lf 119307280507017)) (node (lf 466993) (lf 115459526115364) (lf 466993) (lf 466993)) (node (lf 16846119115) (lf 945833992576598030) (lf 16846119115) (lf 16846119115)) (node (lf 3293443) (lf 891806191687614506) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 9371783753541599313964) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 141300398358596) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 9224047658170929299476) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 9002902928456405270596) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110511187435657) (lf 3309947) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702591025331) (lf 9150539935839179931724) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 9224011622776840503304) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 9076563778673043652630) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 9150287701274697891856) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610995) (lf 1157560353694859278) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804653068499) (lf 9076689871766028861448) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578660539) (lf 107759119400996) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14631256222) (lf 7896107269240841109532) (lf 14631256222) (lf 14631256222)) (node (lf 1450145) (lf 882798994110578730) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 7453286324582622838798) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 1107978974741200938) (lf 3375377) (lf 3375377))) (node (node (lf 1053944579064430763) (lf 7896161322331974303790) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1486230763086635018) (lf 945864778902454305) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 66528037642313) (lf 7748398204264028389396) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 1107993268392362052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13758734481) (lf 878304191582781456) (lf 13758734481) (lf 13758734481)) (node (lf 12416639127) (lf 9298239996915272777818) (lf 12416639127) (lf 12416639127)) (node (lf 48933972369477) (lf 7748308125674411048968) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040563618513108) (lf 9002893895968383074326) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087250813060) (lf 9371864802941729341456) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685107373) (lf 141297177133076) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 1125974681821446152) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245789) (lf 1126010965704917028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696838159) (lf 8043681222930297585694) (lf 34636696838159) (lf 34636696838159)) (node (lf 112713432342661) (lf 1157559256062263338) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 891790798524825614) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 7453376416366379712562) (lf 3490073) (lf 3490073))) (node (node (lf 1360121175547961358) (lf 9371927873127721943092) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12249124504285802504266) (lf 1126008767151816774) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930637) (lf 7453367392674450538516) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293515) (lf 9076743949046417866822) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 1126008766681907270) (lf 90119)) (node (lf 11879702671) (lf 9371846809433940754486) (lf 11879702671) (lf 11879702671)) (node (lf 13758980293) (lf 141300801011786) (lf 13758980293) (lf 13758980293)) (node (lf 1639378441399271468) (lf 9076680871163843870740) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 94568470151300) (lf 878294296514854936) (lf 94568470151300) (lf 94568470151300)) (node (lf 16577388723) (lf 9372081032898448162936) (lf 16577388723) (lf 16577388723)) (node (lf 64327135158293) (lf 765686706262540296) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 891795196571336726) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 6346391613663047041048) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 1157562553120800788) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 9224470989938833129480) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 1126015363751493668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966579351) (lf 7379508369780556333096) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1157532868319674418) (lf 125907840311429) (lf 125907840311429)) (node (lf 778321) (lf 7748542316153569624078) (lf 778321) (lf 778321)) (node (lf 3490077) (lf 9076689894855773044786) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 9224434997425697816650) (lf 13221666949)) (node (lf 11879702701) (lf 8043699252721969889338) (lf 11879702701) (lf 11879702701)) (node (lf 14027448463) (lf 1157560358258262098) (lf 14027448463) (lf 14027448463)) (node (lf 17114734799) (lf 8707809040083765051412) (lf 17114734799) (lf 17114734799))) (node (node (lf 43433863536647) (lf 900827138461597726) (lf 43433863536647) (lf 43433863536647)) (node (lf 12416639157) (lf 1157532865501102088) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 765686710423339016) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371822294) (lf 9076861016248450646038) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 100066162573463) (lf 7896017195049270280216) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819292335) (lf 93469293232164) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 7453160223793056235534) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 9224173771055123808298) (lf 1056889) (lf 1056889))) (node (node (lf 1315075283132653572) (lf 9298140890235679752232) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12027664488512367419398) (lf 1098976176418750514) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1810593) (lf 9224480000436622770190) (lf 1810593) (lf 1810593)) (node (lf 3244331) (lf 1125997771565629490) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 1126034055449444456) (lf 79790579942186610048679940)) (node (lf 102816619602099) (lf 9150566955237920948296) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 639585916293333000) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 882787994900398102) (lf 16174948529) (lf 16174948529))) (node (node (lf 10035389090458612408328) (lf 5829855753602429288464) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 67623924949035) (lf 882794047180668942) (lf 67623924949035) (lf 67623924949035)) (node (lf 52232641470487) (lf 7748515291257270468616) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315055288) (lf 891810587452260388) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7969822190145161576596) (lf 6198817663272125448220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564861) (lf 141303082745892) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1125977980355772430) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 7748542331546732412970) (lf 3449251) (lf 3449251))) (node (node (lf 101166882300040) (lf 9371864818334892130348) (lf 101166882300040) (lf 101166882300040)) (node (lf 110514274869385) (lf 1157559257807093828) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 909808493555646484) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 8707773037675025088580) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900812294115631236) (lf 3359103) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 846777897163571348) (lf 9150666036628746534988) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 185823505596499) (lf 7231790284410349322248) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727329169461) (lf 7748434234160559046678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339658901) (lf 7379481334988652527632) (lf 99516339658901) (lf 99516339658901)) (node (lf 16845856947) (lf 765700457271476244) (lf 16845856947) (lf 16845856947)) (node (lf 135804116066455) (lf 9002920909869565952008) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034554964132026) (lf 909835981346619428) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1279072875734892573) (lf 8043564129339985739806) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1630403) (lf 1157533967294447658) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 9076599803072016171022) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 9076897056040585953322) (lf 3178773) (lf 3178773))) (node (node (lf 26941055131685) (lf 9150485879449511854132) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 108862456528966) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941739) (lf 9224137730163476873236) (lf 1941739) (lf 1941739)) (node (lf 3342661) (lf 9224471022924181962820) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 9076897071433748742214) (lf 1089541)) (node (lf 11745452175) (lf 9371900852629469298742) (lf 11745452175) (lf 11745452175)) (node (lf 15906513101) (lf 1157562556744679498) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823917) (lf 891794097059708948) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112161730035844) (lf 1135014318682636312) (lf 112161730035844) (lf 112161730035844)) (node (lf 16577388695) (lf 141304022384673) (lf 16577388695) (lf 16577388695)) (node (lf 64327135043605) (lf 909801896485879816) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 9224263832052555104278) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238650327047) (lf 7822131139562495524888) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228341815) (lf 801729254424723478) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 6567707501054132387854) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 137447141605412) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 8043618178033072422952) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1157533967831318578) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729169) (lf 945833994053369870) (lf 729169) (lf 729169)) (node (lf 3490079) (lf 8707773027779420438578) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1062964968028962898) (lf 1543626759)) (node (lf 11879686313) (lf 9150566947541339553850) (lf 11879686313) (lf 11879686313)) (node (lf 122609439694991) (lf 141303619682408) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114456239) (lf 1062930883168501780) (lf 17114456239) (lf 17114456239))) (node (node (lf 96217938927759) (lf 963877535123947578) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622761) (lf 945844441561317384) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 9224137723566407106568) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050111280234678) (lf 9224480004834669281302) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1253401) (lf 7600959361861928157208) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 141300398063652) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 9076473702282449567758) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105593) (lf 882798992432857130) (lf 2105593) (lf 2105593))) (node (node (lf 12215238824) (lf 9372062974519473537064) (lf 12215238824) (lf 12215238824)) (node (lf 117661167575234) (lf 891820489163980868) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105553) (lf 7231799298206673846292) (lf 2105553) (lf 2105553)) (node (lf 3440941) (lf 9076897060438632464434) (lf 3440941) (lf 3440941)))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (node (lf 133053390700723) (lf 9298239987019668127816) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 7305550239107557474312) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 82470351699990) (lf 16443662547) (lf 16443662547))) (node (node (lf 11879456905) (lf 7379382255796850196496) (lf 11879456905) (lf 11879456905)) (node (lf 12685107379) (lf 891790800202547214) (lf 12685107379) (lf 12685107379)) (node (lf 65426780905495) (lf 9076680864566774104072) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979451) (lf 1062947375842476068) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14698143901) (lf 9150296715071022415900) (lf 14698143901) (lf 14698143901)) (node (lf 2105535) (lf 137449758998564) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 7748398200965493506062) (lf 8389369885) (lf 8389369885)) (node (lf 3358983) (lf 9224281857446180896810) (lf 3358983) (lf 3358983))) (node (node (lf 10994520702001000833034) (lf 9371909854331165917228) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7969930299079227113608) (lf 1126007669787672644) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974919) (lf 1098959680723779604) (lf 974919) (lf 974919)) (node (lf 3350935) (lf 945863680867319876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (node (lf 1098981675319574676) (lf 9372062994310682837068) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 133605361377491) (lf 666607518621007880) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 9076599807470062682134) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136316053) (lf 9371765723749927010320) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124077) (lf 1157532866306408468) (lf 4094124077) (lf 4094124077)) (node (lf 9076770979996205891734) (lf 8707809033486695284744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084845) (lf 1098987168514752548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832345237) (lf 7896017198347805163550) (lf 14832345237) (lf 14832345237)) (node (lf 46734412161093) (lf 945849391041364010) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 882783599270068238) (lf 8523603999) (lf 8523603999)) (node (lf 3326229) (lf 7453367409167124955186) (lf 3326229) (lf 3326229))) (node (node (lf 11068532865974057410602) (lf 8855392017465150701620) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1053962173398212802) (lf 1098987168514752545) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2056427) (lf 7748434233061047418900) (lf 2056427) (lf 2056427)) (node (lf 3408201) (lf 8707773038774536716358) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 2483200005) (lf 3391835) (lf 8707809069770579001418) (lf 2483200005)) (node (lf 3288719405) (lf 9372026953419035902006) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 1062964968028782625) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 9224263830953043476500) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25839664226315) (lf 954870333855924252) (lf 25839664226315) (lf 25839664226315)) (node (lf 3825655849) (lf 88519813136392) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771155) (lf 1098953083654012936) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 9224281846451064619030) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256632915856673923078) (lf 6641584554839210524696) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228309023) (lf 945838393777602582) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 666610817155891214) (lf 16711884953) (lf 16711884953)) (node (lf 17114816759) (lf 7231925411090868355114) (lf 17114816759) (lf 17114816759))) (node (node (lf 270353) (lf 9371783751342576058408) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 1157536166854606898) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 1062927584633618446) (lf 1827037) (lf 1827037)) (node (lf 3260709) (lf 945853785262669874) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3457393) (lf 9003074072938827055186) (lf 1122313)) (node (lf 16174686377) (lf 9298276008120105762874) (lf 16174686377) (lf 16174686377)) (node (lf 14966972559) (lf 1157559260491448428) (lf 14966972559) (lf 14966972559)) (node (lf 139654084542638) (lf 9003074038853966594068) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113260302041231) (lf 1144026468625399884) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622825) (lf 1098966828892192776) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406036) (lf 7748434226463977652232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440393785) (lf 909820588183601188) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84628054252200188107194376) (lf 7822338305145354944536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516145) (lf 111061479538724) (lf 516145) (lf 516145)) (node (lf 138003407855819) (lf 882783596853886990) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227907) (lf 9224254835848416624682) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 7527109346167288709164) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 945863684692525124) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 675621314945531924) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 7748524331441874059332) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987412501) (lf 9372081006510169096264) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 8707502788712033533960) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 7305676347593705472022) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 7379400270195359711248) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845873339) (lf 945833995731091470) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415303) (lf 891787499989942280) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 891820483057057828) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14631026844) (lf 7379508363183486566428) (lf 14631026844) (lf 14631026844)) (node (lf 2105533) (lf 1157522972178006058) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 9224137726864941989902) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 9076743933653255077930) (lf 3293449) (lf 3293449))) (node (node (lf 1342104577880973322) (lf 9372062976718496792620) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 50033081294923) (lf 909835987185123398) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032777) (lf 7231889370199221420052) (lf 8121032777) (lf 8121032777)) (node (lf 3473729) (lf 9224317900536851087428) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13758505093) (lf 878288798419763216) (lf 13758505093) (lf 13758505093)) (node (lf 11437260579666835947542) (lf 9150666042126304673878) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1089990970819895490) (lf 6567716504954852261896) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664461493) (lf 7748515298953851863062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733705035423876) (lf 9371846788543219826704) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4094009373) (lf 945844442366623764) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 1062924286098735112) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672121417788) (lf 111057654333476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832345237) (lf 7600959365160463040542) (lf 14832345237) (lf 14832345237)) (node (lf 1459212463857246212) (lf 141298653528106) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070879) (lf 9224254820455253835790) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 9002893911361545863218) (lf 3326231) (lf 3326231))) (node (node (lf 15906349229) (lf 8855401024664405458996) (lf 15906349229) (lf 15906349229)) (node (lf 51132458688581) (lf 1107994370789785670) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 9076599806370551054356) (lf 16846250155) (lf 16846250155)) (node (lf 3195211) (lf 945864780378947654) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 10000343173) (lf 3440993) (lf 1098989367538286666) (lf 10000343173)) (node (lf 7583703085) (lf 8855337977568157040698) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534031) (lf 1098993766457311314) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298240007368015970476) (lf 9002920916466635718676) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43432789811215) (lf 1144021518205829148) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 801715503818350600) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785941) (lf 7231889363602151653384) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204444672215) (lf 1062931982680129558) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256777044239291965446) (lf 7379481339386699038744) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325111) (lf 1062938032812687382) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 6272568603073497448462) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099733975230) (lf 801734199140040746) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 9371846801737359360040) (lf 1319057) (lf 1319057)) (node (lf 5839118407) (lf 1157540564901183538) (lf 5839118407) (lf 5839118407)) (node (lf 1826977) (lf 9003074035555431710734) (lf 1826977) (lf 1826977)) (node (lf 3506473) (lf 9224317890641246437426) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 1099008059235991656) (lf 22541666230281)) (node (lf 1378133375436881971) (lf 9298077857433082495048) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 1157562559563251828) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161131920359472) (lf 9224470996535902896148) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1187857) (lf 1135024766928781398) (lf 1187857) (lf 1187857)) (node (lf 67624059232299) (lf 725162012908371982) (lf 67624059232299) (lf 67624059232299)) (node (lf 1761367) (lf 9076599799773481287688) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 1098971775351734308) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101715094446217) (lf 9150666008041444212760) (lf 101715094446217) (lf 101715094446217)) (node (lf 466977) (lf 10805379108) (lf 466977) (lf 466977)) (node (lf 9224371956933029675210) (lf 78072305188878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 8707755008982864412714) (lf 3318163) (lf 3318163))) (node (node (lf 10920940896786848227336) (lf 7527172396562072010796) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 99135754527527676485877828) (lf 1062957271447273505) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 765693303332306964) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 9076689904751377694788) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110512261177481) (lf 3342715) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915996995733) (lf 9298113888429124780108) (lf 103915996995733) (lf 103915996995733)) (node (lf 50033618231379) (lf 5534689829625983565832) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 9224137731262988501014) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331460) (lf 7379409277394614468624) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819325099) (lf 725162013311025172) (lf 12819325099) (lf 12819325099)) (node (lf 135804116164807) (lf 9224263824355973709832) (lf 135804116164807) (lf 135804116164807)) (node (lf 138005018534075) (lf 1062957271447273508) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 2105521) (lf 1157532867782803498) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 7748434229762512535566) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 1125993373519118378) (lf 3408145) (lf 3408145))) (node (node (lf 128654538801323) (lf 7896026217641687826484) (lf 128654538801323) (lf 128654538801323)) (node (lf 1486237360156401674) (lf 945864784204152902) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 66528037642281) (lf 765693307493105684) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 1126007667170279492) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11611119749) (lf 900827137522073616) (lf 11611119749) (lf 11611119749)) (node (lf 16577405111) (lf 9298276025712291807322) (lf 16577405111) (lf 16577405111)) (node (lf 48933972369429) (lf 675614717875765256) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298276040563618513076) (lf 9076680872263355498518) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954862087519248516) (lf 8043708236831480463376) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685107357) (lf 1062938032678469652) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 9003074032256896827400) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 115455700910116) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551816850933027094542) (lf 9298059819944828796958) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 125908377215173) (lf 1107978974740693025) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587343) (lf 8707754993589701623822) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 7748524321546269409330) (lf 3375389) (lf 3375389))) (node (node (lf 1360121175480811534) (lf 9150666023434607001652) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 12249124504285601153092) (lf 1157562556476244038) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930605) (lf 7748515297854340235284) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342667) (lf 9224317901636362715206) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 141837671120900) (lf 3277139) (lf 9003074066341757288518) (lf 141837671120900)) (node (lf 12819226795) (lf 7822338321638029361206) (lf 12819226795) (lf 12819226795)) (node (lf 14832738507) (lf 1098989370558283850) (lf 14832738507) (lf 14832738507)) (node (lf 139104127639725) (lf 9224254823753788719124) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112160656195716) (lf 878296495538143256) (lf 112160656195716) (lf 112160656195716)) (node (lf 135801968418967) (lf 88520619204628) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327403610181) (lf 801715503818375176) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523817079) (lf 8707754997987748134934) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238247673863) (lf 6641539518842936737816) (lf 30238247673863) (lf 30238247673863)) (node (lf 12684992669) (lf 88520752660502) (lf 12684992669) (lf 12684992669)) (node (lf 16711885015) (lf 5534689832924518449166) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 129749620686884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12819095695) (lf 7822230227550390878248) (lf 12819095695) (lf 12819095695)) (node (lf 125908377182341) (lf 891810587452260385) (lf 125908377182341) (lf 125908377182341)) (node (lf 761945) (lf 909805197034340366) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 9224263847445717893170) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 9076897073632771997770) (lf 1006706695)) (node (lf 11879702697) (lf 9298077849736501100602) (lf 11879702697) (lf 11879702697)) (node (lf 13893198023) (lf 1157562557281550418) (lf 13893198023) (lf 13893198023)) (node (lf 17114734767) (lf 9002956945263654748180) (lf 17114734767) (lf 17114734767))) (node (node (lf 43433863667727) (lf 963877534184423468) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 891801246032773128) (lf 12416639145) (lf 12416639145)) (node (lf 119311307415701) (lf 8707628889501600137224) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050661371822262) (lf 9224434968838395494422) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 117658348617879) (lf 7379517368183718068248) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819292319) (lf 141298653020196) (lf 12819292319) (lf 12819292319)) (node (lf 14832853203) (lf 675618016410648590) (lf 14832853203) (lf 14832853203)) (node (lf 1056881) (lf 7305793452179133595690) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681179164676) (lf 9371927866530652176424) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 118211393167559) (lf 1157559256599134258) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 675621310382129172) (lf 1777873) (lf 1777873)) (node (lf 3260715) (lf 9003074055346641010738) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79791760533807327459983364) (lf 3277175) (lf 9076897092324469669996) (lf 79791760533807327459983364)) (node (lf 102266796671155) (lf 9298140907827865796680) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 6272532570977943535624) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597390000) (lf 891795194289356822) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 9731956873) (lf 6346364587667236257808) (lf 9731956873) (lf 9731956873)) (node (lf 11584834534455804051498) (lf 1157532865903755278) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 65426781003847) (lf 882780300735184904) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410180837560) (lf 909824986230177828) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7969822190145161576584) (lf 7379409283991684235292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564857) (lf 134151224066084) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 6567806580245934718990) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 909820590197129258) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 8043744281021662281772) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1107993271278157892) (lf 114912455614601) (lf 114912455614601)) (node (lf 134156258156740) (lf 945837291111481364) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522871) (lf 9002920942854914785348) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900812294652502148) (lf 3383707) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1098981675520925874) (lf 9298239989218691383372) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120410953392339) (lf 7305577260705321746440) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768852) (lf 801723204023762966) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 117108525703317) (lf 8043564121643404345360) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845856939) (lf 1157518572655034388) (lf 16845856939) (lf 16845856939)) (node (lf 9076798002144061571270) (lf 9076707886164538376200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 945864778902454308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164998020239958036) (lf 6715425577628246376478) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1663171) (lf 909820594022334506) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 9224173755661961019406) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 9224471008630530801706) (lf 3195157) (lf 3195157))) (node (node (lf 33538124898341) (lf 7822338320538517733428) (lf 33538124898341) (lf 33538124898341)) (node (lf 981897982156300482) (lf 141300532576326) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16846266603) (lf 7231925398996240449556) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 9224480030123436720196) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1409359877) (lf 3424597) (lf 9224471024023693590598) (lf 1409359877)) (node (lf 12819226767) (lf 9371909859828724056118) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 115455700910113) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091565) (lf 8707754996888236507156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828892453732484) (lf 878288799225069596) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 9076653869361651925142) (lf 725157614459142152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 945830694041714696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 7748542320551616135190) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830836371463) (lf 8855148807692109463576) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228341807) (lf 882794047717539862) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 7305577264003856629774) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577470046) (lf 1108015258624950308) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 270367) (lf 8855274917277769089064) (lf 270367) (lf 270367)) (node (lf 8412670170696942895236) (lf 909824986230177825) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729121) (lf 8707809036785230168078) (lf 729121) (lf 729121)) (node (lf 3178789) (lf 9002920932959310135346) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3375473) (lf 1098993765584797778) (lf 4764852231)) (node (lf 11879686289) (lf 9298140900131284402234) (lf 11879686289) (lf 11879686289)) (node (lf 13893197967) (lf 135250735710312) (lf 13893197967) (lf 13893197967)) (node (lf 139654084772046) (lf 1098959680724336660) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 113810124972175) (lf 927851487487967304) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622745) (lf 88519813693448) (lf 12416622745) (lf 12416622745)) (node (lf 134704470204565) (lf 7231925392399170682888) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 801734195516096548) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 7822320290746845429784) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 108856349065249) (lf 17114325151) (lf 17114325151)) (node (lf 14967070931) (lf 9224047654872394416142) (lf 14967070931) (lf 14967070931)) (node (lf 2105585) (lf 8707746001783609655338) (lf 2105585) (lf 2105585))) (node (node (lf 1425576) (lf 9372080988917983051816) (lf 1425576) (lf 1425576)) (node (lf 117661570228418) (lf 1157533969039278148) (lf 117661570228418) (lf 117661570228418)) (node (lf 1712289) (lf 7305586274501646270484) (lf 1712289) (lf 1712289)) (node (lf 3457325) (lf 9224471013028577312818) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 9372026963314640552008) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 7453124191697502322696) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 1107967979624366102) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940553) (lf 7822104113566684741648) (lf 14026940553) (lf 14026940553)) (node (lf 138001394393267) (lf 909815644944941070) (lf 138001394393267) (lf 138001394393267)) (node (lf 103367511432038939215052822) (lf 9224254817156718952456) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727731871803) (lf 1098976173398310948) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14698373277) (lf 6641584557038233780252) (lf 14698373277) (lf 14698373277)) (node (lf 1548473) (lf 141304022384676) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 765690008958222350) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 945849387216158762) (lf 3383707) (lf 3383707))) (node (node (lf 1342104577880981547) (lf 9150666019036560490540) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211819656) (lf 1126007667640188996) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098345) (lf 1107966880112738324) (lf 8121098345) (lf 8121098345)) (node (lf 3375425) (lf 8707809066472044118084) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675520925844) (lf 9372081008709192351820) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8929206034056162730178) (lf 9002677715489687502856) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 9224173760060007530518) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670533) (lf 7822320286348798918672) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107771) (lf 891801246838079508) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061472918) (lf 9002956938666584981512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084829) (lf 1107994367903711268) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1548445) (lf 9371756724247253647390) (lf 1548445) (lf 1548445)) (node (lf 1459212463857270853) (lf 1157540564364312618) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 8707745986390446866446) (lf 14967070935) (lf 14967070935)) (node (lf 3162391) (lf 7748515314347014651954) (lf 3162391) (lf 3162391))) (node (node (lf 12684992683) (lf 9150539922645040398388) (lf 12684992683) (lf 12684992683)) (node (lf 1679437) (lf 1098987169387544646) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 801722104512135188) (lf 1925323) (lf 1925323)) (node (lf 3457353) (lf 9002920943954426413126) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 4630683653) (lf 3318163) (lf 9002956974950468698186) (lf 4630683653)) (node (lf 3288719401) (lf 9372062982216054931510) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 1062964969438281810) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 7748542319452104507412) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43431850270731) (lf 963877533110681628) (lf 43431850270731) (lf 43431850270731)) (node (lf 3825655833) (lf 765700456466169864) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530389) (lf 1107960283042971656) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 945838392099880982) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777031044749778950) (lf 7379454317788934766616) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8523341879) (lf 82470351675414) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 9002677718788222386190) (lf 1794139) (lf 1794139)) (node (lf 17114816735) (lf 7305712387385840779306) (lf 17114816735) (lf 17114816735))) (node (node (lf 1319071) (lf 8043681228427855724584) (lf 1319071) (lf 1319071)) (node (lf 5302198343) (lf 945853783786012705) (lf 5302198343) (lf 5302198343)) (node (lf 1827033) (lf 1098956382189453326) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 8707809056576439468082) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 9076861049233799479378) (lf 13745036271623)) (node (lf 16174686353) (lf 9372062984415078187066) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 1157560360003092588) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139653681889454) (lf 9076861015148939018260) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 113261375783055) (lf 1135020368882270286) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622809) (lf 1157559253780561928) (lf 16711622809) (lf 16711622809)) (node (lf 9002984002601856041108) (lf 801715507442368520) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950812216) (lf 945849385739436068) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84122774184073) (lf 8855355973274968883224) (lf 84122774184073) (lf 84122774184073)) (node (lf 499769) (lf 141300800765988) (lf 499769) (lf 499769)) (node (lf 14698569931) (lf 891790796242845710) (lf 14698569931) (lf 14698569931)) (node (lf 3252619) (lf 7453376411968333201450) (lf 3252619) (lf 3252619))) (node (node (lf 26940786647049) (lf 8043618180232095678508) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 1157540566109143108) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 9002686729286012026900) (lf 1876163) (lf 1876163)) (node (lf 3195187) (lf 891820485338775620) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110512261111941) (lf 3244411) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325524299813) (lf 8043708269816829296716) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 9002650693891923230728) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 765694407004733462) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 7822122127965194256400) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 88520216346638) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804250415255) (lf 8707754990291166740488) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702429936633724986) (lf 909834881834975268) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 119859250970780) (lf 7379517370382741323804) (lf 119859250970780) (lf 119859250970780)) (node (lf 1515681) (lf 882798990016725025) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 7231925395697705566222) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 1062942977796407338) (lf 3326217) (lf 3326217))) (node (node (lf 102816082665643) (lf 7379508373079091216430) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486237360290627659) (lf 909835985037639750) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8121032745) (lf 7305676346494193844244) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 1062957271447568452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11611119761) (lf 878296495001272336) (lf 11611119761) (lf 11611119761)) (node (lf 11437512784544570728470) (lf 9298276023513268551766) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1089990970954113218) (lf 7231799291609604079624) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664330421) (lf 882787997316579350) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954848893111279748) (lf 8855355968876922372112) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8389107741) (lf 1157540562887917588) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 1098953083654569992) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792886373586534460) (lf 1098989367538040868) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730837) (lf 7822320294045380313118) (lf 121508719730837) (lf 121508719730837)) (node (lf 117111747322053) (lf 1157554858015686698) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 7453376396575170412558) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 9076680887656518287410) (lf 3408153) (lf 3408153))) (node (node (lf 1062952877965025450) (lf 9150566944242804670516) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 59928551710789) (lf 1157560357452955718) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 9224173758960495902740) (lf 15772246187) (lf 15772246187)) (node (lf 3244363) (lf 8707809067571555745862) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 13221568645) (lf 3473761) (lf 1107996566927245386) (lf 13221568645)) (node (lf 3288670225) (lf 9150485882748046737466) (lf 3288670225) (lf 3288670225)) (node (lf 14027448523) (lf 1157559258746617938) (lf 14027448523) (lf 14027448523)) (node (lf 9298226494919463764140) (lf 9076707892761608142868) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863553039) (lf 878296495940796446) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 801729253485199368) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 7305676339897124077576) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 1098960780235964438) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615985504407) (lf 6715425574329711493144) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 1098966829831716886) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844770185298) (lf 6567716508253387145230) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105473) (lf 8707664936990316838954) (lf 2105473) (lf 2105473))) (node (node (lf 29140078370853) (lf 9298077839840896450600) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834057990151) (lf 97867340251186) (lf 47834057990151) (lf 47834057990151)) (node (lf 1810649) (lf 9076861011850404134926) (lf 1810649) (lf 1810649)) (node (lf 3522857) (lf 1062947375842918450) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 1108015258624950376) (lf 40133852274697)) (node (lf 168228903354419) (lf 9371864833728054919240) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 1157562559697469558) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279994892218925104) (lf 9224480003735157653524) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 44531361898505) (lf 1117024662070427760) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638576115755) (lf 88520215789582) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106587207) (lf 9224173752363426136072) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 1107978974740693028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 119307280490633) (lf 9372026936926361485336) (lf 119307280490633) (lf 119307280490633)) (node (lf 1056825) (lf 17247830052) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 1062927584633061390) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 9002902914162754109482) (lf 3326211) (lf 3326211))) (node (node (lf 89464347826477860678565896) (lf 9298059827641410191404) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 1062957272856887364) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 133056612303042) (lf 801722100888141844) (lf 133056612303042) (lf 133056612303042)) (node (lf 3326259) (lf 9224263857341322543172) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460787) (lf 8855419052257054507084) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846528083) (lf 666607514057605128) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867093) (lf 7231925400095752077334) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187332) (lf 8043492064049366286352) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16845889723) (lf 88520618442772) (lf 16845889723) (lf 16845889723)) (node (lf 118211661586583) (lf 7748542312855034740744) (lf 118211661586583) (lf 118211661586583)) (node (lf 138004481663163) (lf 1098986069003108388) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1279055281669775380) (lf 9371864809538799108124) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 2105505) (lf 891806189405683745) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 801718805977251854) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 9003074050948594499626) (lf 3440913) (lf 3440913))) (node (node (lf 128655344107691) (lf 9371765743541136310324) (lf 128655344107691) (lf 128655344107691)) (node (lf 1486237360290619402) (lf 945864782056669254) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129453998121) (lf 8707628896098669903892) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227973) (lf 9003074065242245660740) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13758603397) (lf 963877532305375248) (lf 13758603397) (lf 13758603397)) (node (lf 135802102669463) (lf 9372063002007264231514) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995624981) (lf 9002686722688942260232) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618382004) (lf 9224254824853300346902) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1237015) (lf 5829873772398985314328) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 1098966829697499156) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 9076861008551869251592) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180253) (lf 1062964968028782628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10551960982613844549654) (lf 7822338308443889827870) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 117111478853765) (lf 1157560355573907498) (lf 117111478853765) (lf 117111478853765)) (node (lf 14966972575) (lf 9002902898769591320590) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 891810589734125618) (lf 3391773) (lf 3391773))) (node (node (lf 11879702699) (lf 8043618185729653817398) (lf 11879702699) (lf 11879702699)) (node (lf 12249124504285802504260) (lf 945866983227408458) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68726792233005) (lf 882786897804951572) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 1062958370959196230) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p32536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d162c3803506ba0d640e245878e521cb450b872f142a0d741ac85870bba26240e287290e5e28543968a170b0e17744c480570d6b1ca4455800a8d671cac3948a190a9a0bdc0b245878e521cbc50a872b14320cec2fe85fb1366282c03d808311da25640ca82230a9a0bdc062875d077b1d0c3bf8164818b01ec476819501890cee02f8c2882cf282c2fd8c28818b1114062405f8e521cb450b872b143216a42d1913500be16d42e185c10d4e2a246188c2d0d6a197c33086b3141a277c25d80f101a603b44ac89290a9a0bdc0b38135826a0ef43bb41678e521cac50c872d142e017c89a85c1185a197c506866113be170c2d485a3097603b449485ad06ba0d6401a913280bf44d42f285f90e521cb450b872f142a1cac50c871f0b52168c30c86171406017c2c3858d09f613fc2808a0d140a24a41bb84b109661974073895905ee1bdc42f874300f620c447682230c7d017e501872f0e56179430b91350e521cb450b8a190b52168c02f80d302ce197432f8661141a277c25880ed01e20dac1bb892912b228140c9854d05ee0cec1dec7430efe058a19dc7290e5e2854221872d142e0a8c0c9871f0b52166c3bb87ed109204cc1de86b901fe133434284eb141d059e02f80d30bf21ca43958a190e3e0cec4ac81910a9a0bdc37b88630e921e140b3433b80be1cbc39585e50c2e186489a85f90e521cb450b8a150e3e0cec35d884b0e8a20cc03d88ed0446111431f513d85e61bda19dc2a3053a24a407289de80bf280c397872b0bca185c30c8729227a017c041895880bf44d42fc87290e5a285c3978a150e56286438f85a906be0d642a682f70dee44ec42f833b05420a8c3a18989125220c40a4863f00be110c502513d8e521cb450b872b143216a42d1865d0cbe12d4506513b85ee153435d86f72273212489bc86110bd1e6600c83750fca42440d441a1967e2eec57d80150f32068284bc7970fc7205c3f147998f32425c1ba4a038e5e1cac2f286190e521cb450b8a1911560d641aa834d226e16fc32d8657219e277c33091392262280a89cc5e50e5e1cac0f88618a26f19342df51358e521cb450b872f0b9e2852501c2e9140544ce1e881c5140a010c4c45131987a2dec1628ba6a25f17b4372512d8cb20b94126512b80da0f6a894c2c520fd449e397872b0bca185a892c465100f001c403882d0e71448e1728152a1f71cbc396872921f618ba890c5ad0b52008c00d83d0a23f04bc88ec00700961cc43a8c8530ea1446e2e48c28a233137c1d7505584b2415288bc51d08c544561628240a22717641b951118e5215f42d8510f86861ae487487d2a21b439c0b350ef8b361ca487750e58b26439424850df8b261c4c86f8818a20b220c005486583321554882474f8e9e2194389510b83320bf418e8360a2130a940d85107801a002a882c5710b61440e1b184490ae2440487885b107c2142c1c850db8e5e436a323c72f0c8d44062a78551072143fe32890ae95c32b8456f8360a1fb0f8421b47d18fa20d0a87dc5b90d4943e6125865b0c9e12d2878c44921e216c287bc227038943d61b1838ea1e7192435350f1878610da877c4370bde18c2876c6510d4943ae1628242a0f315d40ac4771a0f21dc2874c7451095439e2c9877f10c2206a872c81b101b218440648218e9220842c950e38b2e10da870c22d0389437e4338864a1bb21543b850db88aa191a86cc5e70c3d435e16d828121ab196412650d3922619844884b4d969a2d3c1b050d18ca216fa867c30104cd181e30385bea19b0c0411683608283066c0a04b5396aa2d4c1b050cb86ca002a864c5bd0015428e1b190a2a18f1194849d0930ee1431641687a6a1873be42e48ef4a183143c85d4ae795ca2b9c1b0506387b6418c0e950bf8b8616fa85ec6590b7d051e0cd8513028d42ee0cd8146a173118c1ee90b78fee201285ac5f50b7d42a617b90a8a167196485747c990ce1f22858c5f105c60782857c5ed0b7d42b638a86ac87530d941d450ab8e2a17b431747138e421c4a854c7230a9a0d0c0b387d1214f21843bf50a58e4e18f41a18835106e1f52851c4a108e942864028857908a215a409c5931026219c40c48118caa16fa404c86710210ebe1b283ae8e7b118c404866b0e7a20fa4c8c7a1104f214c4134773905a1dca4c7c01b0015262e397872d1322262c2ed898e8fd3205c3f4509fa0d60f7a39ac735000d4276037909b87be426683181d494831cb42d485a30cba12ec2468a408e831d043d550978e821f9284ac7a90e77001c39e873a8eb321543ac509390aa200a3fbc8450fed1e9600c81a88e6f1e940d287370f2542463a08798a1031cbc3959080a11f0d9c0118405072142363c787a0a1171f6c4005057800e415c0d4476590a61d92844c6610cbe421e120907d08c5421640b8808a10720b440350818806185a83fc465048641f640488170f7941ee61d8481179141e642a87b6a0ef008c00550758f6a1e3e429878ea0e7094c12050718e5a1cac251867aa0df20b43dd506d87ba41ae00387f7108a1cd2834c06f07b9419e00c81a4a0cb41841b850638f521fee40b87faa0c31fcc3edc8530fb5417e396872909ba1a9282ec0c7016d416e0d39059800e415e3c788530e61415600a81a88fcf21543f35053908a1e92828c4df08ed413e0638062a09b1cbc394820b0c61) (ReplayFast.packedGroup 6 0x21664168858933b19844ce498b8e5a287c4c549a397ce30c42638c12932f268c2ed899691cf1cb4394844314fe17744d3405f91ce1b44395805f11ce1b345084a2b8e5e1cac2218a7b0d9a28aa50fc5dd143d289e259867a935b0a0c09546b58e5a1ca422186b5135a177c5294a258dae42842324a01830604aa3d5c7ab0dae1f3442e49ff8d9a1b2c84d49ad8e5a1ca435a89ac92cb060c05d48e78e56017c4ff86cb14011b4636886cf0779237e3958041144e1b2c51240a780de418a04fc09f11be029c473409f813a027c4b2466d8cda19cc2df4c358af2139a5f8c13d01f5116622c823701a12e9e18587089693111c87e4aa9889e15442d8463d8e4e18f252ac2f70de9048609082a914a92a962e1838c9513170c1c84a858a0a15dc22485b09507179431b43ff86da10fc1ff4a6f8e46151c33286f694db094c12c8de894d319341b484a308e929562848144949f19443714a3f841207824a1c025001513fe27f837291870074865484b8ca6417a41cc405010d04d606b854902691d8e41c88230ec50dfe1bd837f10950ef6394872b11861cac394872d150a110c1ae83592242257c00d8a55128607141de48c39186002a51bc1e9167d286626f8126942b0d9400f83c5071923062e288c0941f218c3c2c8230f09283632485be941717142df4a0586ca19348284a038e5e1cac4f4c5c10c31277e397872b0b8217ac30c499588861cb43948a370bba26524d9c72f0e5218ba4d7c3c500c526ae23384b293430bdc2a68165832205920b1c19102c501ee3968729050a01ea09ac19302692566396872921e52306396872b093e193433d4779909a1de21afc5ad06be0d7405880d088872564397872911820d741ac800b003644840e28442933b2d245808251174d262621986348f8f1cbc39485ad21de18d23a5c85104ee1d2c3e3495992be25623e0c8670f81257e2d4835f06b2008400d814892b31cbc39488c10015213e87381648ef7213c411877a927f1cbc39482130c611dde39787290bca18ba341c661227903b634180ed175e0edc5dd47618b962fc235ac72f0e521ad42ed87768d6b1cbc39486b5149d1d1e3a387608f0f219c3c3493b8bca18c247dc36311f524a65f885cb185923ee2e188ed804a0e4245ac5cb17d5210e42a884291571cb439587290c921a94353867d097a09c4127885f88c241f411f4835a23630da3f7c13702511fb600e800a8d0703b41dd86828f3f1cb4395864f04c219f23bfc51d22511dde2f089aa877b26bc2ed83bc8e872f241fb8c0a8d6b17744ce46b389d21a92341c3b517cd110e397872d0e522a0c49f89ab149e17841dec0431561059e1ba8073a12e069a020c72d0e5229b43978a6902ce0ef44d085dd0886448400d8073147e2ac402088fa877b1ca41ae8359038a006c1de416782ce1ca43968a6d0e5629bc3978a6906ba0d644e285fd1852176c2ee8a3f1342071402e8057011119fe138823e8c431cb439585a90b4619f4062864d096518762f8904c8b0f0dc427fd0970349059e0b384438e520ef645a800a871f1dfc430877686771d1c41a41678e561cbc0d085f90e5a1ca45368a6f0e3e16a41af835906aa01f4010895f0676006c0a48167127627a428082a322761974137433b8e5a1ca4536872f14d2176c8908a3e834318842d9861c82cf1cb43948a6d053a1cac53786610bf21c7c2d4835f06b201f4010895f029244ec280893a81db2aa455283b31561039e41b87ee818b1a0c2da867e80f71954353405f8e521cbc50a833b140a110c3968a170bb61cac50c807b136617f438f821d0c7e20c43a1877f0342017c61a866113be039c4948193071e0d641aa826f01e21acc4ac407b8e521cbc50a872d142e0cec50285db00be1cac50c81670e52039c49481930e5e2854076808300f625644768223018a1d743a1877f0d650a863a5879e81db1ca407389290676281401f807b11d9039e1c787290e5a285c1de84ff0b0e03b407389df12b20a7415045878e5206841c788ab0b52168c83b84ba89ff06841c787290e5a285c3958a1906b20d5433089df01da09ba1dec7290e5e28543968a17067628142ed805f0e561ad450c42a18e521cbc50a872d142e0cec50285db09fe1cac50c871f22760ef42fd88ed00f6282a0d0c65d071e11e4394872f142a1cb450b833b140a176c27f805f0e56286461485fd0bf626cc505858700f6020c4768959077a0a84151829d1252277c07681a08b0f1ca43978a150e56286402f872d142e0cec50285db185217ec50585fd136619741c784ff115616a41af8359095e01ec04188ed12b20ef41518929131e05221c7c7290e5e28543968a17067628142ed872b143222ac506865f0b0e008c1c746b5936617f4614438f871e171461645878e52283402f87290e5628643978a15067628142c38a0b0e5a285c2ed88ab0fda30a22c3c5fb06da2f0219dc05f0e521cb450b872f142a1cac50c88ab0b5a16a42c380350676282c2fd86b5141a197c61a83d110971cb4395835906aa1714341867b0722193c01282648d6b212c1bf86b49097161c01a85a90b5a0f42424c02100150cee394872f142a1cac50c88ab06761fb62fe89b30e8b0204005433b8e521cb450b872f142a1d144c485dd06751d260098370877b1cac3948a1905ee15340ca872d142e1c7c35d83bd1091)) (q (ReplayFast.packedGroup 6 0x17b42e4806f07a6116c34281e922660ae48a7915f22c2450c1ee83db0a2e105c1d783ab1086141434384eb0b2a166438b84150dd21b944e2864b06121c2a8b0c01922b9457e1fb915d909237fa8a7c251002a454232fc36502da09cc07f8a410bda1724505865f1e121fd489ec8491b911fd6242825510bd197e2f68a0b0b9201bc22d868503d244cc15c913d0cbe450c8a883dd04a6094428b883d1c5d197e342845b0b9217b450581e9227a01bc89982b906ca00548a783c50756105c1ed87f30ff21fd441390830c0a1184424865f1c5d44f61b283ef227a4544129825122b32124717513d86ca00348a783c507560eb41c584310a0613aa0b6c5ed0b921734037816d1dd207a489e8fb707ee00648a183dd0a2e45648adc27112cb06cc0d881f9036a25928accee91f6e006489991510572094441e8e0ca27b0d8c505900104a6441c89dd151035209c43c981b320a6211e0fc81d082db0d9452085c900de05b413881b3036207e40da90a9108e21825f8c3b1082e0eaa4b2c73703a1211e0f481d10f421e3c89d81a482db0d9452085c90b9a42a40b6886100de07a442385ed00de0ec41d38bf112c943ce32586fb0dcd2fc603783f7227a1f7c829881b03a2180c0fc86390c65259673b8bf104262592430cedb07ee21246e488538906214a421c5ed00de44cc42182b907561fd443048478756105c21990cd17e1210e1d385050d32115432383d1040607040d746998c6618bc0fc870d03a21a6442387a682db01bc1d7816d08660fdc5f847f58fea1fcc3fc87fd1086209c84187410d3211940e8870d0a2e07e4879515784a6454611f9147a0ea06a2520c5c90b9a1a5c265868d1482451a8a5c2830365451e8a38f7f228a3a128a3d153097a17b40378365075e0eb420b84330762452c8a483c5141645448a351539c9a4514765515183d2105c037914f22860f7c28b845d22a2001c8a98d27004e31f28a8c78f22a241541729155909237ba8a9c7a1000e07440fc81b30506357c0138cb6a2a317b43c78819034a199c0da86eb035e18b4372514f802a00448a6c84918d9452e1fb83db20c244f28a4cf71228a39da8a3cfa11d3e4516141912ca19b07a403783f70032450c1ed4a41897a17b403790cd02da3ba40f49133057245148008253047e1ef43da87fb103229028a2c1e900de192c5058fb70032450c834851708ba1b9c1ba86eb0fbe206c30251438fe61ff43c787412283069489fc1d1221b06d40fc81ae82db01bc1e983af075a105c218843307620f6c3f987f90fb641bc11f824f227a44341298255167e2cf476d8dc921e200940b684ad01f944f61b8913b801a432a866c3f7219a41dc7db50cd897a01bc866510d8bda43347db900114170d8c50550cd875e10cc5f890a98046432a505c64b14152fc61b28edb1ada07a48658849001a006c6ff8cc704a2009c82b4a5589021182520c66908ba41a2433c01706e9218620b83da90ab1964172824a90a7005c426c46121160dd2422c665048120f60b481589077093c125483782d2008407e433b8c760cec2c9482d895e1714476482983224432411c0d3148104d627e8134903f06448544817803a2fc21ffc54507fd1fc63918a548d071c9434147d9855a433235dc7250d751ae639286b882bf06440af416183220582387c7210e1d1c4639087108183065406046b78e4a1ada061c195018518fe393863e8267064c09946f38e461bca37bc7230ded1bc639186f08deb1c8c37a463b8e4e18ea3d9c7d90f651f3641187f08f1b208c3c6473f8f9a1cfa3dfc7cd0f7d1dd63e687748edb1f343b647578f9a1d5a3b5c8170ed51d5640b87548fff20dc3ff47b1906e1ec23d7c8370f5d203e426880e8f8721343e1481590c22052019c86700652076416883c8ed320b43b4481b908a20a23a9c8550ea52066429883a8b27207c2c947d7903a164a3eac81b0b251d3640c859286871f5c1a147318faa0d0a019c74d0065001e39880068e7f1cfc00347338e66001a83bc36320ed05fe0c7817e8303063c0c0417d831e05f2826c5f320992d262b88b48974f1cac5d34839804620e2552c36315490dfe1b1837e94df0bcc5374a8986c62a22476c36311d944061b19100a26b0ab486740d1833a03421c6c36307190fa61b383e88317065c0c5438b86c60e2a1c8c363072111ce1b4847288e30da4238446f86d211ba1c4c36307110eb61b283ac87570d941d5447586d211d223bc36908ed0fb61b383ec8293066c0a441438336050a0a2c19b028941c6326907087cf0d9c1f343eb86ce0faa840c5e921011c2e395870a8d8f1cb436346c58e5a1b12361c72d0d851b0639686c08e3b1ca438e47098e561c22383c72b0e0d1c16395870488b3067422c4121833604825b2c61d16c91f4e0de83430fa61e6e426879aa267090c3dd81d28f9f1bac37347c98c72105c31942c986860b243e487cea2371f3c1a150c5848607543ddd0c50f7543f621983aea1e717b437286eb0c0218e431850ef8306056a873c2710485426e35386b3851a1aca83ec5cd187d418e00f83cea0bf17ac0f881de8e731ce40035051841206ca527c72b0e52293a826c72b0e5214ec32886e094f7145c15c907e94a716b42d4837d07952946396872b14a21b2c5224a1f8bba266a508c53707d9269e39587290a6a1b82423c82d108d) (ReplayFast.packedGroup 6 0x39341d883c7238600a4648438787ee2cf459f865708ea27d428b842307ba0eac3f983b1078e1f6c3a48c9086fb172459e8b3f138a45241c1838706fa47528a4c5c9167a2cfc4fac65708ea11cc268852c938b108c8d646e58a5a16c426c91ca88171ba437082ff0e150de600d806684430c1438541a385561b0a047c08f02da195c2f681e900de17342e483791f6e068c1fb8019138a0f743ef837508f214fc23984bd04410de62e485cd011e17b40f4816d0cae01bc505900106f2102c3728cd500222594011914908f21284706905504b21e4c3ca9053138a20740e981d10cd219ac15c81f90d1a1bac2fd81af0dce0a9c0e2846706a208d413789f48dcb17242e685ed03d2195c037801f0dca452423c84670942383482a82590f261e54829881d03a64664335514980de0e2c1f783dd1563145c23a46e58b9a17242f681e90cae01bc23984790942383482a82590f261e54829881d03a619ac15c86eb0a721b9a205c5ed0cae0da42df837d079314e432b8474870309cc12143798fe61fe43fe878f20de1d040e981d1057207e40d79165036a47bc7bf408f82da195c1b485ed0b7e07a42fc806f0b92023c2e381a307920ec41bc8381006a102c88c83af1cee13441e884550c6607e40e891ab0f51102e20b8423074e0f7c1e885170a1611ba1e4c06f0cae07a40d183ab075a105c211843109a243341ef8bbb1772145c1e443798cae0da42f685bf0bf2023c2e383b106f226cc1d784d109b20e045dc8cc7078e14b41e4c5b1093611d21c0c1e923410de603781e90346105c2118431074e43341ef8bbb1772331c28b83c923c611ba0d1c3692292450a047c65706d217b42df81e90bf201bc0e3840b0346023c1d583ad082e13441ed83df07de145c23a83870dc9023e2f686570bf201bc0e391dd07020f0c1e0837906fa26cc23a808f0a591b9624c808f084617b432b91d522221cac37041a38cae0da42f685bf0fe61fe43fe91430f1e41bc3a0800d002a00440e981d1057207e40d79165036a068c12786e507560eb4211843109a2092c5cf8ba123be4752372c3c506f22ac455791d318d9102e2f68a0b0cae0da42df81e900de30b4615840b2286259413886e5082e44641d583af1d3e0f141c08379097a33dc8e991911c5d1b966158c2d07b60f7c1f78517004647548e983c523ba472c7178cf7223212f48c88e9e881730ac6168657001a005471784a123a611cc207840b09a247820b6c16d0dca05b48f8c5c91df947be125824f03451b962e690770bda17240f48ff50dca3f328b2c25322ca08fa8f6c5c91fe947ae0e987bb8f7609028f4c5c9205d479e1e283aca3cb145c1f79068a3c7126c2d851e189b216c28efc40f0b61477620b83a707be145c8e551db88f247668ce8374a3af127423a51d5875610c41c583ab0932124c21185b0a3a7195c250847308ea0e2c26883c10a592fc65f883daa3a3115428583ca8a5b149429685b0811f0d6c1a98199033a07dc04751cf80460e328e6c49f08e5472e32b8476a3930324042416d8bf205b28e3c461100a20043fb87db07b62fc41b751c587620eaa8a9d15308c9470e8ce8370a38305bc0a951bf8052003c39c51bd804e34da8ddc2e5107946e61ef90b708c520c62f68a0a8d33118421ec027100d088603781e922860f6c20b896504e21b242f689c50f2606940d481b5035e07e40e887a1104e180c3028639044210f417986990c7a19844184d21804e34828dbc155033205c42d851b5890a11828d9c273233d46c64038460a35f1d040e851ad87820eaa8d5c01122c146a60e48242a34f145c232468f8d1e19a28d2c1e900de44f2418c6f3226e20c28d1c01d00cd46861fb801906e227143ef519f84a608fa8cec7db000d466e0f481a8a3330ae43e7519784e246560da81b0a3271ac43345181a2f646028c8c12f001e00a48c7c11b0ee61ce28c6c0270e75462e39d87bd047d46260c180b2a30f06cc0d78187230b0a9c147518382de02128bdc2d522f5460632585ed0dd21b9c38c86fd06c1039e07383bea2ff095411f517d88a603428bdc2df06c1429622290a4a2f30ae40e9517790321ed28bac40f072145ce10181aea2e3003c39d474987ee1d228b7c1e922d145b626384cb1c8d45ae22582350c8d219e1fb848310cd45a60dd80110349459e13881b2a2cb09c411d81ad036a068a8b1c3df0ceb12f420b83ae82db17242e685ed02da19d47bf8ee903d241dc7db83f7003227143c981a9049e215233ac16d0b9219d28a9d0b720d144f639a800720a61e3c520c1d3035220ee15c883a908706d40d7467586ca17b403790a914823b6c765915307ee210c32c82e510aa44f42df87f70b8e0f7433a85170dcd29061b285ed00de07a452091492286458c4e283db0f261f7c20b81a90756093c1d8885506e23dc28b1d14907ee3dc442a800b049e006c0d48cc70f2e4586014873aa29300548b04a4183d217b437291488cbf42143cb416d8bda17242e6806f02da09cc32f8ee903d229047db83f7003227143c98735034a00b40da8d7b22bf084c0d74a41a29e3834430c36310911b961fb90cd0032271420b87df07560ec41b8465f86ca05b413980ff1482172432f86e510c144f63ef873506e200b41d88d3d08660eaa4e2c06f20a61fdc40d81d107b6180c0fc87c89087005c89e46e586ca))) (q (q (ReplayFast.packedGroup 6 0x12f4397872b0fea453c61381e310961864529847493cb293c5a7872f0e5616d430c861703c6455c8a78411107a006457649e384721cbc396835906aa099c5a7825313ca26142ee89e2943b174c2f28a03171a293c494893b0e5a1cac39485ad0b52168c2cd853d06d2212c32986a50d4e0a3425e8271035616fc2e183cb240a212400d86b5131628745c08b2715361b340dd899a943b0b140378b21160a464455c498b8e5e262c50e4b8d847224a449d81f90e5a1cac3948355069a0ae417486510dc21a9435385170a7212f4138907f18022dbc5aac06f2189280e2f285d306aa0d34501922f0e561ca432886e105ca145c15c8929127607e41ae835906aa0d345ca8b5300de07543d487fb07be1dde20b8776946724ec396872906aa0d3403d82e90ca2286e0d586a69407174c2f28a4f1466280c494893b0e5a1ca42d1859b0eee264c42581ab00f614f45ce86ab172a14741d38a1a93271ddc494893b0b5a166c4c94af38b962e32519c07b1755280e5278929127616b42d1859b11ce14f442587771327084c21b48ab8bca1cb42e0872b0c9219ec23c8959125224ec0fc872f0b46166c579861707de01ec4c981ab1466145c29e8a4f0572280c4558b9500de42648344a039252280c6004a338e5a1cac324867b08f21ca41aa834d0dc20ba44738c2711562eaa4c9c72d0e56192433d847916de22ac5aa45d394662ecc2e986b10bce116c494893b03f21cac394806f17ee28ac3bb85b50b86170420b86e30dc20ae428b81d513261ea22e9c5d320c9269603789a49767174c5d990658b9230fa5d9cbb30b923092501c5e7127607e4397872b0e5217043258a030c2e1b8c37081e303ae0fbc28b8b6f20d201bc8d74bb38bce1cac39486570a721b8259bc01920c92bce1b48a7d8b8216fa525c2e50dc528ce494922a8ba71ac42e985c3145724a449d81f90e5e1cac39485c90bca18bc8938c0b0c32105c4efc3ef00de078c4d2d1af07b5174e4d285d2931b28ac2e789de91cf263447349a58b5216b41e5899586ca448400549938ff60f7c59b8c091766300400c924e91cf265436888e6931b1cbc396872b131a1b443658a33146a17744c9498d8e5628ac4ef85dd134a1b344c649df8e5a1cac53e86cd1459174e2e986b18b9218745bf45d398762fdc397872b0756105c35885c917922d2c00c85d32486078c0d083ef10470dc483092408ba71cbc39685d70ba6292a358cbf71876277c1b289291766302c358882310922bca915c5c9181530ee20880231549277e4ef85c918754206397872b00320dc41f7922b0342078c0d249df97ee0d944ef8a498c9a291e2e08a2293bf2fdc1b289df0b821b2449485a30b360d541a6853d1492291c50d4a4993be17043648355069a2884523c2e90c9e288e2f285be94431b4439587291441277e2e086c9125224ec39587290b46166c2f589df0b7e075c326853d14361b445104a1b8e561ca450d8a490d9a291a510ca230d9628825fbc5c90b962fda826d08117ce30cc2e6904d186142062e485cb17ee41345fe49299252420492a85e90e5e1cb439587290812068430b81e30b6a49642e485cb17ee2ccc353807b003209c48ab8b8ca4b31cb43948be7167e173400c8c310d4e01ec13891571741425684a81d4a4af18745b285cb16e942068409255175e172c5dd52558bd248a24d3c657134d494e00c8166a4531cbc39484270c5d24a6914842724a624a23d5c7ab03a9494e2f4872b0e5e17042048616a4a31ef4121524fa10a1f8c927445f8902117a927c48106e6477c22f524d8bd607c40ee524b882e4172921c06f20ce1e5c921879293ff01bc4ff5249909614f2918c1e32461491e89b87d480e3054c03880b2a48b147423252438ff6414c1ef86d103a5490603783daa47f0b9c0f0523d87c214f291dcaf7183e120c5804af78902123457b523985c2078291bc36b00320df291acc01014e2dba919c35906aa0994310482f89ca1aaa3a7c74f105d42263669088a2a714748a9523187de0682917c07b05d148b62f4840907d142062e1908092771cbc394893aa45730b41b281bb131e2ada914c5e91365489e2f483e8a44b0aac3624ac7958a2b1c2d8522383f2459a910c59909d5487e1d883ac96372c6c58c8360a43b061c10780baa437132c8c85219824a14240a447d1a26e1f4290bc4cb08c14856829816c95630fdc1ba83dd08f22ac2909c2710361484684a81d2a41f11e48d0520d83f209c4862520b88f211ca8b8c02922e1482626f92078a72472a902c36900150896180822506c1480e0139148a4031ba43718553044147fe32586770dcd47f6240866aa3f7114432351c789ce049a1b7c36f0fbe1fdc1ed8417238e0eba409d0e90d75147e409851ea3f3112c1d551f787761d228fac7f707b947ce11b80b690cf005c8ce8866a3df11e428b8462a3c7005c24691a086df0dbc1d883ad238f12f48e351e188c2477e1d884bd075946be8d787fca1cf439c0d951dd8fc60dd20b6c01300521cd2047c16d011e47528dec02b237947562e691d38b923ba28d0c3f706e945960fc81d4a2931cd48e187f717e11b961218387a0de1ce21bec37d0026003c6e0437d9912005c62f416d8b9205b432b83690bda16fc04785f900de2cfc59e837d1db6171c1fb83870946126c24a8dc90dca005c21191190756) (ReplayFast.packedGroup 6 0x7e4054863d0e5e1ca4317842f082e22d426384c909862b6c035802f03a21e8c3ac80ab12860c6c221494380fe1cb4394831b13aa173c4d1431b86361c4c436878d02fd22d639485b30e5e18bc2da872b1392273445a85fb13820f8437089c70d9641f245ac05f10d7173461b40a98b661cbc39486310e561cbc43589d10e5a274c1de807f0b6a16cc39485a90b3607e443484e713961a24317842f15b6105c054486b8b961d3a434c72d0e5216a42cd909a8e9f017c51b8c288c7b01fc2d9922917c2172c60940a9877a00bc035872d0e5607444e987a30eb202ac05485cd0b9e0c6c2b68223088a1d3c31e47c3849e20da3b0c4430bf60ef203fc5b300fe0f3e29b83ea80ff1d84217876107c20f3c2db859b069a062c0aa807f00151d862d989b28d6717ec4da4679880a0fa21e7c5b7001619e430e8355069a16cc4d383cf05d21acc23383eb0e2301fc0ac46b38b6a1d8233cc5b50a6e11da1e7c711079e1c442da86b30cf21d8629b84748e2316cc2db85b50492048c29b8155001601fc1f546b380be171a1e7c5b706b20d542e2894304dd0aee0fb80848477172c38880230c3a017c2d685a90b360d741aa823b07de0e341e782bb086e031c0fb80888577008c15d423b8e22008c11d82bb8e521cbc31785b90e5a16a42cd8bf721f61a9c146920509d108ee5b2823b05761acc2d6859b082e10dc92087f3104e1d845fe86ed0c0a07a459947618bda24fa11dc23b0ec11c4607286b30b5a168c02f84150b520f2c15d861d0e220fdc2e58bae8e23017c1ae83550ba207dc4de46b380be22d22e8c72f0e5628ec2fe8a3c847708ec3248bf6847708ec83888c117ee01ec919423b8e5a1ca42d4859b17ee1acc4ac40e58e5e1ca42d6859b01ca08ec2f6862f08d724fc21b42bb8b962f62149c6590e561ca4525423b81ca11ac2e58bfc81cb11ac14980e510962872072c29308d6039403d8a1c81cb11ac1498c270b46166c29e8c0d0baa2eac1b283b10e5e1cb4395859b06aa0d342e485d1143a110c5408a790a3614641d5861d0e1e10cc1d68b8105d221a425e84e5146244dc590818b0576260c0ab86f30cba03943fa884916090396397872d06b20d5411d810313fa24f407282688527175423583b10e5e1cb439485a90b3627ec2f689f70c6219643258651075a13ac2e485d10bb20a4c4d481ab14250a4e07f872f0e5a0d641aa85d108860c5c388886b0f8609dc149826713f927ee32b89f786ca42ba4f1c3ef142a22fa4efc05f06ba0d641aa834d18722d340f48b80939f19442754993804a0e3245fcc0d07ee2f42235c5d108d6175445f4929804643d245fc05f0e5e1cb42d685a314ca41dc20a446b9252264c37685d108861b2c36686c907621cbc39683ef0bfe175453c8a31139e473c2d1859b0a7a1cb439788bf00be0d741aa846b0b7e07640fb446b8e5e1cb4235864d14e60db45e249938ba21cbc396872b1325213e0c882f5109d24a62e8872f0e5a1cac49489938baa2a02494c5d108861b243658928927712f4232492980be1cbc39685a30b36172c2e485d517d630dc9248a7880bf18744948993180a017c49d872f0e5a1ca42e485d50ba217644f189df1815278e2da85b91252264c5b48c0500be1cbc39685d50ba2176451589a90caa19245198b9513c630224c9c99313ee27e630e8b7493ef264c02f872f0e5a1ac42ea85d10bb226a44c9893b0e5e1cb41ae835906aa0d340d5861d00f625645938b7b16a6099c12989fc93bf1a9c0d589a89327264c501841706ca1cbc39589f70f261f7c4ef85c30b8228bc5dd8b3f185a00644fd837507de06840f1905513f128be4c98a03082e277c49d81f90bca16d450d805f0e5e1cb439587290b9217542e885d9088626a454081ab13fe1a9c61f4a2d80320dd250ed0651865277e2f289931406105c49d81f90e5e1cac89389df0c31286e39587290dc21b8c28b82b92139280e8e2805e8eef09640d3405f80be170c208912680bf1ddc494805f180a18745ba89f70fbe1e4c4c98bbb0e5e1cb43958b3f00320dc41b983ef08f206840f181a9049e27ec062908093f70d9424689f990922bea4fbc06f127607e4397872b20a61fdc0e892312481161e00c858693cb2a6c59380130b0d262e8458460915748ec5e285d395ee2edc2428aec80bf18742e989290b5a16a42d1859b115617945018b8d149e017c6068b6918120b144f188e7131614f41b4884b0ca642fc1e549e3925224ec396872913c630043298a1a93c7293c4948c0d058a24ec0fc872f0e5a1cac39489e30d4e1aac2da84bd0c32078c0e787a90f4e42148378461048219943318a3493c706ac49d405f8ba617945018b8d149e24ec0fc8a1d00be278c4f281ab11cd27961388b551701278e5c68a4f11561cbc396872b0e521a9c35585b50ca612f430c861703c60fbc4f281e30472239c89a89e3183e454c5bd49e39252278c3bb923493c71cb4395851d13ee28b43308a2e80bf28742e985e514062e34527823911561cbc396872b0e5244c44f186a70b6a194c30c861703c60fbc4f282c50da2017c5b7823b13ee44d447349f78e5a1cac39489f713f242244fd49e5927607e45c0806f03a21ea43fd877707b5278e49d82710356280c2e985e5171a293c4558239226228744738b4f13c62794529883d1609294e394872d0d4a)) (q (ReplayFast.packedGroup 6 0x173e11d841488d71cac394853905ca44ba221c1f921cd039602f883500f6017c61c82bd015101063b0804080f702a403d80e510961ac422140e581ca110e03d89f881cb176c01f80e50b461b242cd853d0586017c2d6835d06b2008c00d85cf0d6a10540e2851d0d9617f43d140eda10a118a03dc44301da1b241aa834d038e0b0c28e846b0b92309403d82e9007e0394510899501511b360078029223d11ae1ae8359240a006c0e2846a8bfb017c60c83f7176d176e86580a888d703b42218517007e039405483650e5e1cac00591210d6a29443658a1f1499110e07686c90152168c2cd84430a7a212c235805f0b9230dc83b874288d702a4425803f01ca0b0c03783dd0fe61f6c2e4846b20ee2f22235c0a91096250c5a5444381da017c397872d0b5a168c83b8415134641dc07681c705861cb439485db08d6110a2eec3df082e24ec1d745db838e1d841fb86c906aa0d342e4898d245e2f222e7c72f0e5a0d741ac91210036291452181c50bba265a221c4430b9e29fa235c6c900be0d541a685c9131a48bc61b438390ae414c0e985ff0da903b611d8383015203b420b83ab0762017c61482c300de2eec1fb83dd0fe61f6c4a18b3e870702a4076841707560b0c2d685a90a2e0f5428e8c1310960e0c1e883bd803648121c1cc3100be30a4397872d0e561ca44608c2d0dda0ef431785b908ea0ddc3438a6a81db017c61482c300de03b492083df07ee14745dd8c1300464812076c2c300de1b242d1859b0ffa1d04076853d08d608ec02f8c29058616b42d1841517760fdc1c1446b8e9e074a11dd0a9015103b63fe87410fe6206402f8c2901521cb4395884b186208ec46080ed185a1bb41de868714e108ee02f8c29058601bc397872d0e5616b42d1841517760fdc020868714d6299436685fd03a503b6054884b1862017c614803f0e5a1cac4608c2d0dda0ef4343869114ee199c1d38479125102a6076803f047618745ba874f007e08ec2d6859b086e24fc2f68c33058618745ba8be7082e11ac05382c5174201ec054446b80be30a416183f720ee2eea076c46b0bb641dc02f803f047630a430e8b75058616b42d485a3082a0f2c5dd83f7134a28e40fc80ed20ba1f1a2edc03f04762f9c161872f0e52106c31a821315b111ae01f823b0c3a1d3c5ba438580222592161c2c3007e08ec60242c3980a1cbc39482c30c6217b460685b9036609c431a861d16d200fc3968355069a03942e48c0b109601ec3528c01172a0ba425e83a7144244a2161c03f0c3a2da41098ad100d6301407281f90e5a1ca42d1859b06aa0d342e48c0b109601ec6008b95057a303429e82e9058a239c0ea81ab0f521aac3539085097a16e423289b3074e288215ec03f0ca227da149c72f0e52262210ec5f5247d01fe3968729105d00fe03f803f043a18745b4421d807e01fc394872b0b6616d414986e3181a087460582bd0e5e18bc2198ad10e5a1a9c138863103f201ac03d8b95058a431215ec07f0b661cbc394862f0b5a166c2354293807e16cc03f838500fe00fc16187290b661cbc31785ad0b36024421b82930579087603f803f04390e1649f8ad086bf07a489e42c3807e01fc1aa834d0c3a0ba403d82bd981608762e48c048157137c23b403f8c3a01fc02f85ad0b4600fc20a8385015500fe01f806f0b661ca4397862f082e16d431881f914361cb439585db134a490402089df0ffa27fc3a08a6714d6075410e82bd058602ac00d895f0b9e0d7c49c88f903260a8c85245db807e16cc394872f0c5e105c2da863103f2286c03f85db134e17422edc35506ba017c0fb803f0b661cbc394863103f218bc20b872d0e561b442e288bf07ee1d845dd8b2d13fe02ac0f4912113a2274c2ed89be917f171439485b30e5e18bc20b863103f200fc02f872b06ba0d645e08c29168a02ac00d91210d6a2acc0e289ff03760eec4cd46b586ba0d6400d9121038a1ad2368c05f134e171a2e8c05f117e30e21c1c2b90da2237a01fc38316ba16b403f85a300be10544d48b770b661cbc39486310c5e16a4055801b12be0d7c54d88e30ba217f449b803f11ed174639485b30e5e18bc318835f0b5a01fc2d1805f082a1cac2d4893911f200fe01f83d10ba1238e54d835506ba017c0fb88e3123600fc01e89e487070d641aa835d069a16dc4248ae700be2ddc397872b0b8a008c4d38b2703ee2dec1379205070609645b7848513da27c42fe89b091bf1cac0208a630d9a237a4d4c05f16ee0fbc1fb8b5d134f0d541ae805f03ee008c2e285b30e5e1ca4318862f00fe16b42d485a30b3602241af80b1011a10dc0b483c5240a12d41c549a394c2173c52f499f83d20fdc2c34983850604924acc72d0e5629ac2fe89c28eef00543bb42938e521cac2d985b50dc60ae4370851700fe1cb435286a7109612f41388c01052641fc5ca494380320dc245ad0e90fad21ae240837290d341bc11f47a38e5e1cb43958a67133e1774535475982d2023203fc61d00fd18f6914904c80ff01fc1aa835d00be07da261cc310b9a2f9a054c5cd186101fe03f85b50b6602a4914861d16ca21a42e68b7e815316cc91480a886370084055c5b7001502a605485b500fe21a45fb8be6815316cc39787290c6216d403f886900be21ac054807f0b6a21a40f485cd169502a62cd85a900fe16d42d9886909ce) (q (ReplayFast.packedGroup 6 0x5624d9c3bb06e126c628184ee9353084c0d949a78aae09b24d1c4e50251267635386ad0a0e1b1a3abc7570fc9266e1da8370932f026c0224995856604924c6c12f009524fe28e893e931315c42bb847693070ecc1b9497f841217c448dc91b147d257e0ff8235035d256610581dc929f17c40ef49418db618821c2c505070924fe1ef893da16e119249dc5eb0b7d24e62fa820b247d1a6e15592250d8e1a6c53e42d385a6077a49bc7df12531fdc8954915835e24540f0414f83e2417c0a7808a923706bc48ac1dd063a0a9c47148f983c2238c0ee4123864e048c2bd818a91ef17c410588f711f20c840c581dd036606bc13d88e291f317c410581e091ef15fc2c0863691cf17dc0ef48e3845a0bec13548df891a0dca460c1970336260a45fc197033222ae170815290db212c1ba4865841202ca426c06b0e7d210e0f1819703321fd4561884303ae054a425d08b08c5210e594819d033201b45c8883917060d9c0cb81550a2e14dc5cc800b00060084574848308c620043c78843034920d617481528feb08340ce819701651f661f780868f47009407b479f848a054a3b0c65b08e51d3e10581b28e87140c397c57704d91cb638a86a48e5718c431b916b035d1ca629a83ea8e3f1964125470f87ee490227fc01909fd1b4632c82488d430aac36341a38d42068a359c5070d89119e281846709d51a2e18082fb069e0d14125828e8d13138432984728cc30ad4363463d823e0512310c57906521a8c38e461d8806489a306c515056e05222fec5050a2604a22fdc5150289176e30686468ba705cc2e8c02101e9173e27283ae871f0e3c09945b18a2a1b1a2d6c915130e035c4a745a9841649322d1c5510aae11d22cdc08d010e08bc068422584fa06c201fc03f044914b601f9180898700fc8db446b807e27d21fcc03f0a590fce01f917a870b00fc554437f807e2a121b0c03f22050d7601f886486b300fc3ec4355807e442a1a6c03f21e109b601f85b084d700fc1b0404184da0d3c135403f808200fc2f986c90c790b0e8ce837280bf4244833403f808200fc2dc922900be495a03dc1e90709017e02f807b058a010401f85b924520b0c5798ba0858700fc2dc8041245219545fb84c280bf00fc2dc80412452017c1618beb0b9630a2161c041007e16e49149257007e16e402092290c3a017c1ae835503ee0b0c0f4874f0b962cca161c03f0b721cbc394863103f201044d9842f2452187403d8355069a073c3d087a7104e216416183ef16921814376835905d226ec36589b686b300fc2dc804124520d62161c03f0b720104914861d00f61cbc1aa834d07d6145c36a86ed05860ba41acc64f0caa2fdc61642c38d6626e201fc04106ce00fc15ec5ef0b7d0a4e3f1883e847706a4072c65f08c502a63df824080ff0064039c07306e501ee03d8bfd008217bc914407b8b9630ca020c0e500f6010459080a9143a0a3403f40e58bb608ec15e80e48477017c2d685a301e7008c20a40e58bb6008c2d485a3004212cc07282c3007e1cbc395846b10aa188445580f307ee2bb45e28b8504aa27b42fd89f081e71cb43958a5d14b626744f34041808203cc396872b015203fc11d835914ee00fc14940f384760d6407280f3008203fc054803f0e5e1cb42fd8a7505270a4c4fb423b81e601ec11d85d086b303cc1f7804101fe039403d80a9007e1cbc396872b0b520d641bf84cb07e617444f18c27004642ec55c839109422c14097893d0bf625021f9c0f306fe132c16182bd20ee17f21bfc4bd00f602a41f984c106fe212c15e8c3e86ff309c1bf8c2487e701ec25e859b01ca03cc3b0856905860fe41f9871f104221b4387459b951a2a2c1bfc72d0e5243b215ec0a9007e27ea149c5a90b36195c4e74269a37e1dcc08a40f38b5a168c02f85cf06aa0d7402f80e500821cbc3968a6512b218740fb40418bb6008c13482930bb6003402080f30152212c32a87290e5a1a9425e82bd00f630f45e885d1184e12044264293808209a403d87a30cb220d2079c0a9007e1e7c327862101e6212c23588be84d3176c02080ff00f6017c2d685a90b46166c1ac834d118209a4149841501e6192432584eb051e30fc2e8868881e700fc396872b0b52168c33d867d01e612ca149c0a9007e1cb439585a90b360d641aa802506fe09941d6867d0c9213aa134c2930bb6008c2ed88c10cc21944394872d0d4a12f4353827101ca0b0c13483f70bfa2e145e280210fea2bb2134c5db1182198432887290e5a1a9425e803f01520d9485a800d058609a460f8bc516f6214c0378b01229200740148ab684d3168c2d484b10b5a017c20a872b06b20d5401082690ba61b4452e466180f6017c39585ad0b52168c1ac8355187a309c011841509622f442e8848114ba19844f3802104d10a4e2ed8023069a0d6407f828f11820a4c02080e500be16b42d184150d161a1c3a1468b8b4616a425880ff0b3613ac3448c2520f625fc52c8111140d1a26344868b14112306020807b0152212c46086570f452306054884b008201ec41a87a2917f01ec3d14835807e27dc054482f8a720552149c0ff0b360d340c580a904260a4a3e3c5f505ce077a235c03f0e5a1cac2d485a306b20d5413782650c9611ac51347a38d0e30fa368c66113cd1ad61b288488d631d1c3c140418b5a168c02f80e50082) (ReplayFast.packedGroup 6 0x69204cc09b157500e60ce8409029d00ce0cd8199120200840028023001a065c0aa80330a6e2bc404c8549007102660cd819712122bac497837313561f6c093893115ba043c003809300de2aec3fa8ae48073065c0cc802102aa00cc29c835706a616940cd80390cba09bc38389210cca24ca01cc0050336066448081610f061d1c3c0880f0efa1e1c019845b0042065c484800d091e160c2c6803903020cd40614039832e06640aa853715e2145c0cd89090132024c04e909e806706640cb8021000a054c0aa819b121224040118aeb0b5616740ce85a515ea12cc4978549090205843c2886301b614f4019803901360274572891d125a05960eb83e10115036e36486d9126602fe17b86f2807300140cd81991202008c01085ab0b4a12cc497854902c2429c57a8aeb08f6065c0a982b902aa145c4848a8700362a440c6853b160600cc04d8093017e1eac2b687d48067065c0108005033a2aec21780b4800b008401185ab0b3a06740cb85af0b4a066c01989090072024c00280c101b22b1c0be8865016a2c3c5ac806f176214dc2148bb5175a13a42648930800b066c0cb80331212066448080230072024c0108357033a0d4c0028abf02aa054c05a80b30a2e0ae420b81f902ca24bc06d848312422cec132853705c22cd484e8b2482cb06740cb80b303f202d420b819902a60ae40aa85170b5616942598537166a42743fa8b24800b066c0cb80331212066401180390126006c010800d0b5606742d28005151e0a5c05a815502a6105c28b82b902ca24bc1b984b30fca14dc3b68aab01c242741288a97117e2a7a0b2c2b90a2e066c0cc890106ae0d4c06d848312422ab4132853705c22aac84e8a96800b066c0cb80331212066448080230072024c002802106ae0d4c0a9821f0a92036c4908265048a249c18a827505ea086c0b2877d0f061e1c3a381810b0a030a13ac19b00662484010835706a6099412280230072001400681a90f221d4c8ca804a843f00341b987dd0fca1d4c3b6804b01c2087c178819f12320204495854b0882059435880c28073065c0cc8153001a008400d81970332055413a819b032e24240cc890102fa19dc06d892f135624c43ad89170586043c01c8a928eb70d5c1ad81c48cef0d5c1a9835b033624841328245038a06c2266c0070f1e06740cc91c303520fbc14fc1e3011509d65518b2b0182036415c817d161e45c401487bd000e1d4402581b5036209c48c884bd075a2eb42668bc7050a2e0c128823c82fb066c0cc890106ae065c1a98127024a26ac49780db142a248206cc1970332054a060c197143500ce00d8021004600343cf8033154600dc0978b0f0182230406c8251170503660cd8197024a09c4460918b170503060cd81970066008c00d8aa3025e2c3c092803d00421e7c2d5859d06ae06741a985af0b4a23045c1826504a225a44c28093035602cc56340338042006c3cf800d033a06640be803d04ea035c06a83730fca42440d481e3011619dc019878d01b100ce0cb803d00362a4c010835706a600cc04c896911820992019c03d043e0a7c060875b0ebe1e6c01985cb037919de0ce81990042006c3cf827501aa003406b83730fca42440d481e301160bd40be821f007a008c2d58357032e0d4c2d2878d01b2040450f802d021225dc4b48971018225e425d867704ca09143ae89ab0cba25f44b9913712f6153436786f28f1b06740cb81990f1a2a3c05a8865152e01bc55583e102a91e360028357032e06641a98093109a25a454b88ab04c90a5e0ce819703f202540598a8e84eb0034010801b02fa00f43cf8297118209d214bc35703320d4c4eb8a9e84eb06640cb89470b5616740ce8a93020204144ad80d901262a3c05a8865152e01bc55583e502a903660ce81990e7e001c8e187e50f1e0fbc1b9808b01b2078c0d4417d8f3e0d5c0cb819906a6066c50e8a2b128e254451781ab024a255c0818297062a2a4c01b895504ca08e413a80070f8a1e34049817c92ab06644aa825904a22c7c5868a318c9e0922517c199032e251c3cf8357033a0d4c059895301362a3c0978abd11822b0c4ebc26504a225523cfc19d032e06640cd8a95025e00f458381250f3e251c4a881ab016628bc4a9479f8336065c54a812f160e049401e819d01aa1e7c4c28969035602cc4eb8a2f81362afa3cfc19b032e04941ab819906a61e7c1324a2b8fb61e3c1b980d9034d289e0cb819914430ae40a94a1f832e066c08681071211287606b80d500e526ae2d585a51355286e0cc815487cb0f9429b83e113ca13a250ac24504c9284e1dd83b3154d282632c82cf0dc5281e156910880771dac3f1873b01c200ec1b9492984d60b3414744f1805e106c494873489db13c42cb84ec94070d8c1b285af0b560f2a4ffc3f107ea1f5a4fec581031527ee0d981b10492093418f8227055a097c13549f98a16140c1d649f787560ebc4ea8505244127d623089eda1160dca4f2c42907d1278e1d786330c6a17b431049dfa1b647e432349d587560ebc28283d093a717cc86849d18bde10bc1f449cf851206ca4e6c4c908c1272e15481b093930f441d649c78aa61c2236dc48110d915ce2b986db0e3915f62be89c386521c724e0c62f137f18dc1158646937b0eac1d783858ade0e124ddc6ed0cd526e628e91b8936f17c40ee49b585ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6e142912c8e8f080c13542bb86b60d4c0cc819d05751d0e2a890f28db70eac1d783b1097a27d236cc6d91b9a120c76f46d9890212146e046b1859a092a33bc3d108aa113c0d046658596092a2c6c543139116260c88195031e234402d89468b0b15bc2744583841206ba255c5f707d1129625284ab04d915ce20183ea821f07a408781d28adb0a344d44543875a11241d744ffa11a06a227ec64914f913361f5844707d911062f3864b0df21b9a079c08b010a154407943fb8026266a1f2c7b9100a090423183e3849e11e407e438f8b021c721a1c48123250cd62dc84768667008c8ba433184960a941264315880a0f9a188c251035209040f182b903bd0bd62f9840a85e30f0c87a42c3888e195c2d1865723961d0c23a42978906118a11dc5ef07d9086e3b48794841b118c85086d483db18742b883ea812b04c404a41818bea083491f4131833a065c04cc2130165025604a845b0b4a167404c853d032e0664098817b85ce054a04cc19d033220e411d821b072602641f080950b5606740cb81990b5e145c04580870042006c0f183cd000a07b40c08b2b15d6054c45f82b902f62e0a0f6c1e307260ed45478a95152201ac241803303da22fc421423b885e026210dc099085e026410d8427159507b600181ec843702641f08199033a021c0108839012a065c28b806b084e2eb45988aef16c2120c0a988bf05722e24128908683db094411d4099833a065c05a821b03da16bc1ad809907d2087c105861103b909d62d285af0b3a16ac563801b07a22a3c1dd8004843f082c319421b833a06641a9835b245a0aec0ce8199107206042d585af00360f4400283ab0066284c0358ad683db06740cc835306b617a42fb83e303ee022a0e6c4bd024d06062d5859d0b5e1694563806b16b105fe00186da82fb065c0cd8161851a04920a7c19d032e02d205cc19d032e083421780b8814306740cb84290169025604a8537033206740a7801b010a078c04383ef02c202840cd8003167622fc5cc817d03521e5c3f183710762018a0bec1990336093c12880f515e905ee128810e82cb1bb424682590cd5053e04a8161029e109c0ce8199107216ac2d783d10755058e21383e882c302540ce8199107205920a7c14f0b5602540ce8199107216bc1e6816116762ab41da8005010e02141f781e30b0e06ec60841618a6e02520a7c0950a6e2f72050c095029e02842d5819d03320d4c2d7835b107205840fb84090bd2021c4f2801b079a00140b181658a6e2ed20b1c53717ba0ed45564161833a065c0cc808b02bf0f8405a414f812a01ac29b8b6c8143025429b8ad2812b02540508131826201bc0368ac082632d9c0358ace821f000c8a3824081430254050810f00da22fc5618abf06ca17c410581b303ba212413881e3229e2aea087c0a106ca17c459a88bf1722082c0d981dd109209c40f1914f15e1036e0108086814302542ce85af086e17c42d7835b0b52026610586470c6502562d5819d032e16bc05a87f5086602540378b6d16c2481483b801b079a2d640398a96812b16ac2d78bff17aa481483b801b17620f345558073876a001201cc251048100de0cb819b143100ce5b083b5152d00160ce81970332066c00680230042006c00288d5119a00cc06b88ef006e26ac0aa4037833a065c46e819b119a066446a835706a60d6c1a5812711e204145838a93161e28740dd8b1a806706740cb800511ba066c466819911aa0084011834b006603044d5803711de2b742a484fd024a00e404a817f0ada054c03988f4812b1e243c590a70ef2058c19b813280e71a8c2b9403986620ccc1c78162806f0d5c010835306960d6c570801b15220034002802315d600dc0da81af03f206dc0ce819711ba066c4668101026200cc543819911aa06344d588ef0a9200e439a84cd20a60bc40cf81630f0a0d0c0bd8311157607344328ae4807300140118021001a2bac01b81b5035e00e41098aba807306640cb8021033a001446e88d502a6006c548835306ae0d6c1a58ae1001a008c5758037036e066c46681310b4a01ac036817b15ca2bc440f82e700721c244794037833a065c46e819b119a040c475810106a60d5c1ad834b15c2238406d81ab016623940508aba806706740cb88dd0336233409388f1020a2b72002c01b0042008c006835706a60d6c1a5800515222bac5708033006e00f404c810f0b12150c2a4807309fe0bc410d809501b6024c06186b102bd0256548803d006e0d4c1ab835b06962b84575819712c202544bd410f8042006c00280330132065c0cc810f02a90266548803d032e06640cd894712a202640d5812512ae040c56e40998332065c4a3819d016602644a9410f8042006c0028a91006600f401b835306ae0d6c1a58ae100462bac0068197021e258404ac0db0b5616741ab819d032e0d4c1ad834b033602540d5812512e22b740858979029e2aec05a886515ce01bc1f28af0829f06740cb819900d601b404b8ae515e225d40b28152812b06740cb80b312c6025455d410f95d60d4c1ab835b06962b840ce8197033216bc2d280db01262aec0b080b50166054c3c187af0ffe043c2c381e305ea086c04583e1082a2bc42fc806f03d9043e1ab819d03320d4c1ad834b07de110404581d715ce07dc03785f907f5036e0ce8199000e470c3c783ef053e) (ReplayFast.packedGroup 6 0xec435780190d4e0dcc03f87e50fc206d43df881d036209c411f8d6312d2357a357c5b51a823424699801712ae09543f287e10f7e207411f86af0cd11de611480d08d4f28dc68b82511ac519863b088fd0b9f153c25d416386d616dc2da863b0492002c138801b02c610042d185cf0ec227e425d45cf86d612f426c84d1097609b423a8abd151e2aec04a919082c716cc0b142f786360bdc4eb437984a2286a17bc5cf0d4e16d44a88a11146a26f45228a350d0a096400c8379047e090413882b9061a06c40d9905f036a07e40d3807f0f2e1e4c3ca876b20a6207407080e30cd619a417b87230baa361c6a7877900de07940e8437984b200643de87b50ed61f8c3c7885301c20dcc0d38d7b025a0ec40da83790cc129166ac8a438b96357a51ec16f04d528ee0d38a3990d21e522e7c11312a210242e74a3594563604517c5c91af528ae2e685cb1b3119fe0fa81f304d519862e583b518a5173e2d983ce8227044c33f85cf0b6e212433048e783c60ae447346619b2200641b58d13096e09646c685c91b2619841b9807f0fc2175c40e8668930f1f944a9d0910f7e158233fc5b7109219fc2e7801906d612dc68b89531ac609446cb85c91b42198451783728cc30ec42ec85d5075a261c4f784d50cc1286e00c91a107ee1f94515816692a716d46cb85c9137a368233fc5b710920dac2e385cf0032254c51b8a1b0fca1f8484887bf103a069c33481b50bae06c433f8d5e943728dc00c8a2d06e60fbc1d883ad075612f44b8880108c125c63c78819034e06a433581b503c61bac0d786290341254e00c85b50c76254c3f287e12122420c40e8a35143625c46934a358b6a11842658a3504b21ddc33489bd0bae36624a9c0190b6a28b41b983ef07620eb425e8a390032118440087650f1e254a51ccd150b9228d251bc25304b2343251ac9bd1a3128ce12985608ebf1d7c03f4a2f8fca01fc515c7bf0ebd287e14b8801143b1e3c3ed8819034e0dcc2f08668943716d412982591a1a18ec6834113822635e450cc5cb1b1928568bb866a822716dc424811293d71e5c497c7bd0ac31d7c0d3454b8fc2420c4e641138b9e0dac25b8a151422275c1b585c70b6a0964089863b0ac235646bd85c910a636043da85a909ae09046a582c51b05044e12c80190b6a152c6bb8d231af617246c085a91a9601bc42987b51002001c2308113137a08fc6ac485380321e3c3ed91130eed152e12c80190b9626ac6939091099241540f1854a8ebf06d4909823e8ac309642e689ab21221efc3bb81b5036209c4146892e8a9726ac3b680e302ba03842e6885308c20fbc2a5880101161f6c40c83730cd20e5c21f875f13d615842268436942b173c1b585c708121e1428b89d993ae2764508cd0f13fb172c68a49d980320a5c40087650f1e1f6c4a9837293af35fc4e4c5cb1b2d254e12c877720aa038c07085d903c60574021808d0036314a497c23f1ac9173e2db88490d4e272469c8d3b0b6a254c69e85c91a860a343d784e5125e173a4a9cd09002e35041b58d1b0b8e34f42d48d3100de275c3da8801000e11844a9811322fe34ca4ebc5c91a86005c2da87db10320dcc2ea866904aa26f469949c98b662afc48e86a7903e34da26bc5b5051a1c5447981b10d4e135c33042f58e2a0bd24dec285049126ae00b899b90161f94230839906e526061e383aa896312c428780f492ff153c2ab83ea92fb1a34334497b825a25e601080fa883f107c20083e892ef04b40254975882e469c1f647298b6e263a29ac2591a310b0e29a872905860fb24b9c54f04d925c60d389698bae19a24b1c06f0e7d25863c787b520e5256e3fe83dc92af487c1b9495585c2092a25cd1171b0512de25c859f096d254e231851d10aa35124a8c36b0b8d251e0f18758927b20743ca44ff858a07a427f810e926712f4357c2710d5e1aa217ac78505e924c61f78a2c85eb16d42d982f507d524be31686ac85a707bc169492d880e09b21d4cd13091a364217ac40705e9051e85d81470a120ea2495c427245924a607a90c101f9249e24084831a2d248628b8916923b109c1f48919937a0fb248bc3ef07d50cee0ca833a8ef3064c3bc4915863a24a2278c06d09e1213e2a5884e8ebf064c3af4275804609d2480c0191455111648a81b28447111c22240c38446030a0ecc2fb03b107b620181ec8f3f006c827454d8a021e7a05fc54d017d15ce2f4857291fb196c23b421f8be2087a3acc0210eb118f6154863c91ef25fc4d444678ade119a394c5f30e5123d60cb88f691e71944856472d8ca21cb22edc4550bb523c61b48a108fe315343f848ef8bee0faa1c7c32f071d23ae19789fc8b630adc2d841a38a0e068a2fdc2b70bf523862fb81e091bb196c12648cd8cb6092a45ac55f174d22ae00983bb06e5210e1b285be85a717d4169481f8b9634f231dc2830c761d8e50382488c770a0c124824d05f209ba222c5a10b4e11241c6838b0b8a12d2061c44501861d8c31d47c5840606ca3d7c28d03651b7e28686c683b31b7c0ec82e88f3f0a8c35c478d89ca0eb23c5c5e509f91e2638a86e88f0f18b4897409b833a065c4c088fd0136276231dc2230c750cee111844506751e162f4840907d51e0e0cb819902ad1e0610581ae8efb24f41ee477985461404887475f8e4a0a8c28088b50d711d762d7835b0c8d)) (q (ReplayFast.packedGroup 6 0x9c43a74b9d890237825cac20b0f5d2e3624189aa970b00546fe4b818b963cb25bfc5cb1e392dee2e58f9496ef172c6ee4b758b963a5a5b7c5cb1e9d2da61f791da96cf172c76d4b658a760fb235ec01504a2069a352c5b50d7a1a92538c01114e12b6e0158ada96bb17348184b5584a2415a5a9c5cb1df92d3e0f487970f522d3689f906696971ea40e94b4583f21eba59fc5170f9f1f3c3354b339fb217047eb4b2d802a094427f4b27802a09444f54b2184b2415a586c01504a2466a188c01506212c160d982a7035d2c0e1198ae4960338bc2e28dfe95f70a344b14af7836248340d7498b931628b2579c27d036525d64ba83a495db16cc4e0491b8b66082448d905095cb06bc570c1b3054e071256dc03118e92b6676d85c31e0d2b4e0318ad180c20ec40da8586958f180c2ef9066925b24b43014ab9851a06c255bc5cb1f992ace2e58fd89553172c7b84a9b8b9a35ca42ec7bf10b92a3632f8776843700540978259090a06ec070821b0eed2a2e00783b511bd2a1e2e58cc6950b172c7e1454b876a12042a54a818b96407253fc3b50906152e2a5837294fb123481a4a7985c6077a53bc5cb1c3129d62e58c9094e700ac0188c7a94e300a4535d05922dd299e114826a8eaf120c00c81bb005204bc1dd88ab0eae012a532c011002a3192531c5c1137f16cc38a89bf215529860188015076e06ec4c64a5f836a457a52ec4810906384252dc8ab00524672529c5c914a63bba52cc51707de21b2529c2851351201e0188807139925468fa87de8d830a144b246658b9635b225cc27903650516142874e828305040a2851300c90d162da8664828716542cf84e88203040425c85b71092254450383450e5e0dac2da826f02860d4418281f509b21b02528c41304d927de2e48da48d831cbc3948677038a0eac0d786290846068420986c08c7736342e48d92868b281c1b585b70b6a1ca40058021008218ec137834506060be4126828513ee10c40c58152949f1f8c3fd8bf1128529363f19085149747841b94a4589be0eb251bc16901ed287e1fb9148943b16d42d982d7049a0c940f04a1b85960c040ef4a11810a45f404649f3860207da4f6c267060603da25cc4b9020127868a190688a130abc28490ba92df0fdc8e1407f877601fa25cc96f097101fe0dd807e93bb06640ce808492df16dc4248a3512de01024b1c1e912c91e8618183010f42258a4b8c29302c925be14288dd05f225ba4b1c35106060c040688084924b140c25d44b9924a12e23aac7550f2d214e018873a8973093c4b889631a6e35fc6bc8d771af6214c4eb8801146a118c25c84610a2e12f4479875b02d2056415289d985f2099a4ebc0191439214e69b8d771afe01046878d7b146a214c400875b0971258e18d895112e216d4020863b103e286400c85cb1422361c69389ab0b5200c44b18d4e932b0a140d64971863625443c285170812093c4b88d371afe35e46bd8d0f0032287a4b8c81f13b228624b7ca0704dd25b64e68013076a27b2496c81b0f252066192803e8cc30ed403f4101820211e449688370cc105d60ba808c8cc311e42da83a908e6137440c8661091a172468a4925924a286424089d6925b11e441b892c92cf0e1c120492d93ae12345084927876a470a492cd7f090235e248fc28b042206ca40ccda1091a34623d0c08d08a602123afc31d04d51006200892c8e8f06cc8c281ae8753249c1d445cf863a173a397c5b50e5d1b062db85b500161b04136872f89a227e423946c184ea2b5a357d0f703651a1e1f684cd0e5d176613d89950361173e18f81b28a6b16542cb84ba893b16842d384ba85ef1c543704167838606c2088c5b50b6618bc30586e0820b27744b38105123d042e2d98643040618ca081c10b12da040c492410b8222042c483414388e6173c23b41138286248a080c11305ee0404010816709ba1364268835d12a2255c00c849d04da108c1d583b106e61f943df85d902c61d7c0b1853504a619862e48d968bb316d44668249063a09e42d984230c82175c31782030c420b3c135449d804212740ba80fc8baf108c32089e286bb066c1ae45359b42094c6b2435d833203d20b3c5b508e60ebc2a18477093a27e42b8835d04da066c07a410185ee044c1b585b512a21abc4ab85350202058c0b385d709be02ac23989f90b9d175e29a8019047e09c40d881b5034e01fc3ca881d0d0e365c69391b31b31059e00c87bd0f6a1f8c40c8a2d06e60fbc1d88687075625c46cb41639abe17246b2410192a2044c17b86af12ae0dac2da863b02c604043b089f90cc104062da824904f21b04466853500320dac268810107de104c0b384bb0bad04062da8249024609e4466831d057214d400c836b0e8e1f94420837307620eac2d486871b2e361c6a7897100de1e840e981e30bb204040d346878b9217543348da082031e5c3b5878f1b2e34546938d991b0e353c33586690d0e01bc37580e1000e0684080862512dd1d1e26885b5049209e436088cd063a14d42db90910352069c0f181b5035e17643a385d7097616844c789d492d3353c4a0c5c91aa5175e4f784750bae25046cc868713e51d1e1d3862913c206842ac84ba8bb306d40d783b10bb20eac56b862903420bfc3a345358a6a17246cb82591a2914d629a8da092af34f42e48d428d5f16d426e89bd075a) (ReplayFast.packedGroup 6 0x1d9450d80df08f2120c2428b5716f2007c2e290f5078a434a461c8c321a72d7c2e58b70a163064c0c790d3120d03c6122927301e2056250dc015164527ee24d926e82eb2774136840102e91d7e152875e9033193c4fd45f5854a17d440c90b0868b16cc50d8344a4eb08444e746038c060742082c64f0495040e0818104a4e7196c23a468792fe1a1a863d0c7023913ae27684eb0a0a0eaa938c153064e0932437c65b04911ece3d9886e85af0b5c171871ca4df193423a526d864a08ac135526b825e003c07046a18e5a1a8447946878a061a1a17bc5ed05ed49a6436911187de1d621c2c38521e91b4e28e86d2899b133488883ec8d8b145415b86c4870b0e441c28474a4cf12044fa5265836a28ea4d3d0f5071a140c4d35079a0f2054a931c405071941c62409070a4c3098441b52598572496292fc48118651f660b487d8942305a45084a7f802e29fa529c5cb14a50cee393833a93a70d9c4e9498d801e2632161c5f3058529e632989bc8beb17d453c41ed8bd207b24d7c01f135d473632691cc883f17bc20f403b802e00ea92ec16902a548ce28b815a8237046c919823ea4b711e441b52598a7620f28c2d0510b0628fc8a8831d2309175e86d915f0bae495e11a89de9087192c2f385c11085495610585f10e9e188439548f78fea23da927cfeb0b923fc2924c6f90dc1490e15c820b11c148fe2e48f40a47707e4572515184121fd45799150a46b1734655491b8fea246a8b2d165016548ce1279231825a03ea473c4810bee239a917c953187148ae127856092671204129866908c224cc11f51518b0608248dc88f89867202c3f28c32986f006411f91510f7a078c3f189310c3d239e00c825311ce202c3f28c36a4530d9c00550d98df24362913c3b31f45488626389f4a43f17347a552138b9a172c7ad520d9e8247e62e48f3aa3eb203c14b51f18dd647c24fac01913e947c60f1861e9bc317cc6f04b658be62d928edc5cd1f59473e23c8680a38b1cec5a740df8322064c06f51b98516083c0d951b7831e064c08a484b8a3a212c8d051b3898e11828d7d005115633728d3c5cb1eb9466e2e68f68a32f17bc50650c18b92383242ec6970d2221741214859a0de216412090c10da943f62e48d868db7120436d4c3f846603422ebc43321fa26a41098c3f075614142eb83d0a32b115c1e851818b923e2a42ec85d0dad45f6016917b80da1cea832c01720c945de2e48f4e9e0747c4781517598f6363285ac64b216945ae016806d223d458e162802d00d60e061c38380a2c33afc8adc5c91d7141ee00c848120f630e28abc6f90d01451e28686c4a27f00a4097811aa26b00b439f51318b923a72089c113155944be12889528ee31dc411f512984a208fc3df908a8227034c07f8035025e044a893c01322c144263de8ba104851b6e88486daa243120461c511f8a3a444e39f91250ffa458a525c4811495443e03782c50dc9202628e82c52139133e40484cea21701bc1ef51098a3a105c8dc492d925a0692881c7e3169d239e84887bf0352239c1204a3994721af2356c6ad0e71413e037904e8d5b1dcc08e462b8d5a18ac1d750fb8996449252dc01314b543de10585f1088943ce426908aa1e305c42cd50ed8cae42ba4ddc25513752636014898ca1cf01bc0368d4ca1b710cc10989e3135143160369148a0cb00a483246b38d0219ec15886b2923b17bc48e50c18dd6093c34050b7a42a074a856c2551dd9429e0f187c6a14b139487e50a18b923e6a84dc5b509ca1aa284cc27b02cd422e00b84831871422600983bb0052470a576d2230479264657689bf0af213aa301c9910c0529462e48ffa881b1034528504fa09e2d3a840c1e903a141f626e90fca0f742443df8a329a2731ec6895071891a376a832c3bb13192f1e7ab85c11eb12bde128824115ee1ed40da8bc69b2f36542e08d96a0bf06ec35e504f87ee293a826ca0704c92c9e39d8b2689133ffc2e0900087730ee42448372a07b14ec3c24d8f98f6363a81ac1f90c6529365268b2692a325441ba4fa782de0232423c1e3108d3c262718edf88620eba6f0c53b07d537362da85b30e2a0444370843108461bfc1364dc18baa19a26b1cf810b823e0a5a6c1e91699345e0148c4486df0fdc1b74ac78b923e12413c7db1286209c3c78ac69a1b031c0434c7b8866084c8af8c3f16072c0c05b4c3f8866084c8af80b700ba0eaa61ec02918a530ce6198374885302842144c3990161f945254a4d8906005c5264c37945a30ce49084629863070c0334c2d897a44924f2c02d1099246626a83ac885327942148918985312142314065846e08d40324c27802e12348ec4c258b963e2a60fc5cb1de930662e58dfe9827456c8a74b33966617142e1903c981b465c11e46398c7242aa605cf070b823c22604c2c503a9301674e85c11d3d30060c8819301b9072e0e58240901f42144f5448f901e123a5ffd02d0b8240ba5fece2d0b8238ba5fbc5cb20352fc670e85c11c352fae80d85c120392f9e2e58f4697c312041cd4bd98b963b2a5e8c48d13ad2c8600a8b2097933e7c2e08fa0978f1e3c35e4bc584b23e9a5e0c28d12c926ae241839b0e7e26aa5ddc48113990e6e1d1839b13e92e762418b9c976f120c2408e3497671c543954bafa0ea09025d5c25313d52e9e12982511bc1260e24089829743))) (q (q (ReplayFast.packedGroup 6 0x9642468923008616b21a0c35706a609bc0cc819b07762a5455a8a91068209644f785e10b59157e5b983bb152d1486013905922d10d062468a9103760eec4c2866313310206031835b06a607dc0ce8199010e002400d8021064a288c5758aa3165616ac1ab819906a616941ad819b0b822f0c25d826f038a2ee412c81bb0b59018e19e835b06a607dc2088081033a066c1a08aa300c6280c00543bf802a304a1a0c3bf067a0d6c1a981f708222cac0088340896b16740cb81990b4a05540a982e70a79129e008873b2356009c55e4341867a078c1f7835306b607dc2088b0f17622d64014806f0e7e1cec3fe87a906810efe040800b0b5616740cb819b06ca0da40928127051a139a19ec33d06ce1d1219ec03306d60bde2d785a503e21052155c65105ed0a860e98ac082630d5c1a9835b06962d8454b8b0b14fe2b9a04eca13155e0ed45f240998026005c5484033810200cc1f7835306b607dc20482aa80670dac0f183ef0b3a16bc2d283d3082a17e40f886090c2a184404090cb00662c945988131157e10dc20d9035134900ce865819d032e0cf415080990b5e0dac2d583cd07a616740ce8197086e18cc0fc8033114a21f445888af013a030a019c0331426269456b841b17c90d0683481d30a2e0ae43c1433d8b7e0f4c19243398056249a192c325032e06641a9834b01820ce432b8834867316740cb81990b4a14f436e8152864b16ac2ce81970b5e169432c865b0a7a130a178c06f20d64902155c1e3166a0a8459a90cb15562f541da85870376300a150c19d03362b4a117d0850ff61772114c1eb06660bc413641eb894e12b413641bf8e961ae20dec655049106ae3e281b3065609aa0c8c8fd24e6140c2bb84ee831b1c1438585250ab249ca0a5c50d08e505060e08201035d048610181af046a278a08fc705138e27ec38440cf8c6210c438e40798caa26f203bc5030ab209b202dc2cf0e3d01563ea88150a41014603c8141023e0aa40ca8191067a0d042c78051064e0484147868500aa016c067800a80ab00d400e805300aa01342fd88d311aa236c2f080770d7104860ca819100a201e402d8141019e047c005801d00a6015402681210c7a17ec46988d511b20eb428788db0ec2299a067c87300b202b40d7405b80f2016c0678327023e15fc0c540cf80b601e40288191032a063c468888f0b12016406780cd128a052c2ef85e11296253432385150c461a6a0a5c19100a2063c03c819511a201642c4814b006a06440c789450b22163c1a0833d037a1e743e68399077d016e02d814b8322063c028807902962524090818f0322223c424414b864e047c091818b112e165c424863c80b7016c0a0c051031e0644447898e80b712f41d78079055201440c8818d032a0c9c08f818b11d6165c2ba863d107a212444e88731132224c02d80cd112209ac1f9839505fe2fe4365889a80f301440c88193037d01de0de82a110a101460f58327031a01dc1548051019a28f2028c1eb00ee047c154801b064e01440c68195029605bc0b4898f10f609ac0a0822d044e21dc0e4887880ef006c0c9819500ee031c438800a80ef07ac193818d00f2033451e81eb00f201dc091801b03260a94153800b240a0d944458887110a22240cf8b2f167209f413d84c922da393a03cc01b03d60c9c0288193031a065403c8061118e06ac46481c90296232a0f5c19303d6063c00d910483d7006c46182a9045207ac0b78051031a063c066835504d60c944c788a3039222820f5c01b031e07aa114c195031e01dc43a898e83d7227c00540518322064c50d8051037f22044c740df845218d2028c1bf00a2037c0a58ae2837f037c02881bf0296253a0dfc051064e286c0c6801b00f3018415384b480a3286c06f8193032a063c4628b0900f217ac11785f90326286c0c8818f11fe0bf40ca88c51106037c0c683550ebe0aac15389071222240c0df890503ae01440c9818f1222241c2fc858f0b160cf40f5891321621a0c89c86ba83d717e40c98191031e23fc2c8858f06820cf42af860f121e087431f87071066197440941bf8326063c0ca88c511060d0419e8339006a067c0f587ad0f3606fc028c5e11212014400540798326286c0c8818f11fe2c2406f807905ce22d203cc1931436063c5848913032606440c788ff05fa0654462818d019a01e403b83550ebe242c48282a7120e17fc481819f16812c260c9818f1436037c0c888ff032a2314571c5f100ee077a51fc55f0e15286e06f8a1b147e0c9418e8b0903c1299e2f08ae2845f08bc11481dc947f037c50d801d0016286c0c68a3f055206440ca818f0b76223c43a8b1702d6299a51fc137003a0aa41938a3f031615d400585bb162e07fc135816b05a2056258bc8f9035d28fe1938137055228fc584c01d0b76002a50dc2a914360c9c31e811f0b2e062c2f88a3f947e4544170828e94370aa40c8818f0036230c50d80cd00ee002c1aa85bb03bd2b8e5f18b170992303a50dc88f0015230e0ca818f10ea002a3b3c363003e002a25ac30704d608b43b341198ab612d206fc0df16120a3408c8b7c8ecf08bc03041198b922dc206fc3bd16d609c44618ae314362de413883bd16d6230c5718a1b00622d7c0008193031e007c5ab8b23090644a406f8b510ece0a1486e8b7d099604625bcc03121962d7a50dd1b70ede) (ReplayFast.packedGroup 6 0x18f2039c611007a0fbc01b819d0332021c341808b10722c1c54981e300e62c4405084a70f2e45a458c4591841626da2c5c02f0e750fb62e0893a807b00dc01e8b13033a066441c8b0f160e006404d8a93053e01cc58880a1157a009c30883ed23850a7e0ce81990e09026e00d86dd0d0500f601b8033163e06740cc83d3007a027c04d808b03b217b432585af0b4a16fc50585c10829076600489dc82f7179c1b190be8137030401e83d3006e00cc58f859d0b4a14f432685ad013e00dc0198b1f033a06642d78a4701e500f61e980370b3a16bc01e87f5157a162c5888437083644ac3f9829f02f60d7404d803707a616742d288bf032e066429e815300662c7c32685ad033a16bc1a580f303b216fa04dc5af0b4a1e0c04d8a5703ae18fc20a417b832e06640bd458b86ba0f4c3fa858b007a0f743f98591053f00dc58e83d300662c7c1ab819d03320d4c2d785a506b60d2c2e28b1b160e2c3c20a829f104d16461b2803700662c7c1ab834b0be228342df864f051e1d3a01ec03d07a616b401b8033163e17041e984b50c9a24ea1aec517018100f601b8033163e17043fa8abd007a44ac20d8b1106ca42d201ec037160e00f4587801900662c7c37c864b0b821fcc3c787db145a11e4340824f214e06a201ec03700662c7c2f58a0a80670d5c1a9865d007a00cc45f82668067197401e803301f30d5c1a9802104dd00ce01b819d033200cc4ee8661161d03560f190568127065c0cc86ca80c7010c1b9403d80c600f41f780370b222af407c8b0f0cba16ac0ce8197033216941ae808b15ba12ec34181e30d762c1c549825920aa25ac3cb8093007502061fb8b1d011607c4040403d86ba03e401b8063161e19742d585a503362b7425d80170d7603541ba833d0fca42444ee801b160e2a4c12c8777007a248a06ac1990336279c4ae80d5126903e601b8063161e06640cd8479091a03e456e4591806e018c587819d03320d7456e8b0704b216440508b1100e61c1604386dd867a2772039c037161e006c0398a928b2300dc32e806306ba2b742d585a509762c3c24686bb033a06640cd89230fea027c019808b00360fbc5838a93007a494a031c037033a06642c88abd1072008c04389dd0fea018a2c8c0370b222b7436e80370b222b7458380150332067401180910e0a1c1c82b81e301091c1e01b819d0336009c0178a93135e2c42382c19d033220e42c546dd84b22c1a365c53702a91aee0ce8199033623a446b80d5119d198641c809e8b2306640cd802501e90d76010835c8b1700dc55e806d16250fb601b835706a60d6c1a58a9316360eec587437b86ce0da425a41cd806e2c448d58b3082fb16240244161890627d201bc8c1006d01a623c8760806f073401b8b89032e066c2e68161175100de2c58427039a00dc5c185910b1612ac1b3800b06f60eaa01bc1cd006e2e642c8858b0bee0fb404a851700d22a7c0508ac3004e065c0cd8013185a049a034c5910b1617dc4ac81cd1652162c0e680691706007c91440698b1616442fb81cd0cc20fa447783670fda2ba400a81e3033a065c0cd812702fa0e9c01b8069173206d4241805f186505f60be85370b151a0e0ce81990036021a330c33d080a2e0a2c5c591032e066c2c584b48b2316bc2ce85910b56065c261459191821642311c019034d162e2c581268b23188c0e685911706027c31fc02313b9188e29d85fa8b2307341e6458b839a00dc270859117110f3604a8517033a065c0cc83530696054c2af803305d22e6400680210a762ba404f8b910906022c1f7895080e716ac2d7839300e500ce0ce819913ba00cc0434073879a01ca0e6c623039a00dc0cb819b024a0a342c5446d832e066423681548c4707340cb819b024e1384311463d813e022a311c5cb0b9a30ba30ac251147118460cb81990c1f02540aa46098332066c25087a28bff100c552458f890219821c3d07300220e1a0e6c1cd072605f60be85ab0b3a065c0cd91c6839b163c13881cc8b1f065c0cd8124839b163c0cb819b039a17fa303caeb04a22caa2ffc1970332054c53d81548bbb145c0aa458f97ba17742c745fb832e06641a9834b1069178602180e08bbf301c5788c27176116b62ce8197033216941b485ac8bbb065c0cd84e5024d16b629e81548b2317345d4458f98421724608458b97ea17245f243d587aa44922c4c7530e65161e1b290b28abf065c0cc8353069620bc41a44678b3a1694172853c813f06740cc80630102008c043408180c606740cc8081010d026e0ce8197013e026a13ac0090b7d02061ad8353064a008400d8009001a162404081f703c616ac2d785a507a2001404e855f0b0e0eec54a8aab152209d4127825904a22ad454f858b049212cc01b8285075a119c060427580de00340ce819703521e5c3c987fb20a6074c0e882b903f21e0c059851704ea0f7c05290568b0f02741ab835b038a078c1a9834b167a300c5578af900de161c2d681a90b221e5c24191710b1d16b657c81e30b56169412782510b162e7c25990f9006e0ae485b8b188b2306a401d87968b1f2c6c01b8c108b17181c340458795f22cf42d5835703320d4c2d2819b097609bc2c38c2a8b130204031835b06a607dc2d58357033a06642d785a5033617043638087003600840e283d1097609bc0028341167a30ac5578af90b0f)) (q (ReplayFast.packedGroup 6 0x1a1a15dc00509990ad600285f4855300143af41ab800a06aa150c00508190a7e00290f684ff00146e6426d800a0b0a135c00508010996002891c83ef001433f41f1800a12920ecc0051229075e00288f8839b0014471419d800a111201fc005007d066e002852c833300142354197800a0fe20bfc00507e505d6002837e82db00141b0414f800a0d620a4c00506990456002826c82270014135410d82fe12044a8410782fe120485c4103800a0ebc2b8854308e61cbc4b940c18cde14342d886c704fe04a204fc28d03621aa415a866f0dbd0276009854a812714743be4073824e0aa40a44033878a2912002c5af0332065c0ce859d0b56001404986110046021c1f780330986145c39f87fd07ba06740cc80050046021c1f78839010a027c45f8197012600cc308873f0ffa030439d87bd02a60ae4039809c806700140cc819d1072008c042809f032e219401940c18c22030207cc3630b8a283206ec5e721a103062d68b90813b0434578409b8e7e1fac1d24081932e0452019c005006606740cd8031005a02044d78aca813313749034095883644aa049c00d000a0d8c0054073800a182425a40378bde2042002c00500e6065c0cc8155012a0f84002807301260cf41f785ab0b3a16bc01b809b029e02041e8809923860eac04e40b9825e46fc3b480dc806f00840ba40058c22001432e80b90126073404c807307de030428b803703ae1cfc4ad85de806f065c0cc85a500e603040a982b9000a19740ce8093067a021407c8517039a16ac25d80b901320fbc01983250206119c3b08249097a09c40839191152e2aac01b9068820f07340cb819900e603040a980b90572145c1f7835706a60d6c1a58ae715e241a43fe874124760752081c1970332054c15c851700660f342af810315222b7c0148386820700cc2d58107091a0954089400580e60304049809501720fbc01980051556422460140058182025428b807307de0f740608005032e06640a982b90126025405c81cd013200de3fe87410fee00cc0ce819702da1cd454b91650101001600285a50b5e01cc20a8093067a07340ec88bf096a24ec1ab835304ca00cc01b81970696066c326865308da2bfc5a38ba5051e094408140058b4a16bc039819d0332024c19e8085039a02e420a85ab06ae0d6c2e083d1038a1b1c61584bb068200120ebc19d032e219404041cd80e606740cc8093067a0084042415f87de4762040c081006502e604d809386ba01cc1f7803303e2024c56280b91762075c0a789dd082e006c5518029018202540e640b98182024c5628073033a065c0af409381722ed40498033005a07c403983ef176201b483641f181722ed4039819d0332003404981d7010902e62d5859d032e16bc05c84c283af0bdc04f41cda0d60f6205cc5a500e602e45d8845b07de16740cb81990a7a448c5c18153096a0ae45ac809f20d227743fc802120de181c12040b9832e06640aa80b9001a01cc20482bb00e60f84204875d043d02e603983e10172053c56240b980e60f8404a8033005a449425e84c9075e2eb2039c0731bc202e2098c4c90062449205cc073094e065c0cc882f096902862e090d8810300a40168a8e80e7028403980b9006e06740cc835306b6073445f809316da022c04d8081026224ac0fb41cd817222fc25340a180e602e445f8b5880e7289c019819d033201cc04580c103c6025434181d301022a8c3d4917115d501ce51381f103ae071c0f88033033a066404580c103c6027c04a809b00e602845479215054101ce060809b012a00cc0398aa7039a2d2a0f8c19d033218f20ebc033005a01ac513819d0332022c06dc1e32421036600e80f68173065c0cc8a21017217ec06c80c1012a036c0498b9103ae00cc1bd80950fda2aac893910883af00cc5c8819d032e2bc400b8865159e00b439d87bd021b09041288b3481b717ec05c80c1012a145c019819d032e036c086808115d2005c14b880b0e7e00b44328ac2821b12d425580810b561694259810715be00cc0ce819710ca2aec0168019224a13242138aee820f00cc0cb819b002e0a5c241880b0f7e1cfc1218107021a243206dc0b901820254019819d03322e64045809b0102078c59d9237155a036c57a40d9832e066430780b901b2003414f40d98bf602e42ee83f701b206740cc808b03e2021c0f18b43174600848a78afc81b317ec0eb80d88bbb03642ee81d784e206740cc808b03ae06ca2eec19d032e219401985dd005a1b9431f45dd833a065c43281991586090c3de87fb0bba0f7231fc0330b5a2b0c89a87fc8b5b0d741ee40b98bf6082c05c8bb1033a17ec0cb8865158a01b45e685ad170600dc2ce83570b4a0d2c31f81b304e20a3c35d853d176a1e0c28e82b9045e494235dc033005a01b426e80c100160ebc28b800d082e427a31fc033033a17ec0cb8865158a00b405c8bb100da16b45d6841b0182145c1ef87fd220e1cfa05cc5fb11de145c255853701720254213863e8cc30054892463f80662b140168bb5033a06645d684c9224a18f6006808681b700a45aa4081833a066406d407390a62d2a01ed22321d500ce01e83ef006e00cc58f80810b8a01cc2f5c023072101ce2f58037010200cc58f8073093e12d22f5c0730bd5020601b8073162600f41f7819d0332020458745eb807a0fbc253c19d0332) (q (ReplayFast.packedGroup 6 0xc7437142a98c96170437c867b0142179c30c84510a020d941b4850702960ac4154862705ee1b8c194831d8d3e153414742f785f20c7417b85ad035d0aa62f386f90c9604ac09385150d3a1b8c32182a88d3b1a7c91245078a0e1dec3ae869d18691dee2a8856f0229189e2f385c10df21864325814b0e1a06cc31386e28e33044c38c817f0dc51536321825a89f30be427c45018bce170432585be82671534280877b02651a6e50a82408c571cdc30ec52f0229117632d87fd0e821fcc3c781e914810d5e53c82850d350b861709239007e077a0d6c365050e195431585be81d30a0c0c185d9024a117407482d9022606b41008233016503a612380e906ad11760b582cd02a50a2e39f87eb0ffa11744cd427d851609f408945098a1211ca12dc25b04be044a224c01b2195100e29c83c910aa0b942f691fe83db170c201861d03da11223d6c7e3210a292a3d1c65308ed1c6e38d91f101c911264768993089207aa072c0e520a90b4654590970eed02e600780b883df0d3c0f782d08f4305a4042479d80d642023cdc6f913d11e261b4865314450cf62e2833c8f07135c87f477d8022463203ec36900fa002a2cbc5970b3e48f23bcc5cb1c6115a62b4848e8e430b5437144f98c86044a247c72121bd08de21f8545046d0ffe2a284f90b261ffc1ff446d891e11b47a9476f9bda37cc2408de68ebf371c71382531bd902fe05f89a08cf3196c141869b049113a62cc85a709d118363b6884082c30ecc0b041f18be619e4931908f089207c20a5c64b0b82455a075c3690e5a1e2c511814b11e5034614686a9025203ac30640b181a202c411981ae8ebb192c2f392488e9721bc34dc70d11b9068e24f926e829716dc2da85b30346052c34d470d85f2173c3e2870c8e8b097402d45d182d2174239bc47708ea1cc626c849902291c6e24282590e791c4e1fb8b3707b91c3650381128e1319040cb47078dd6420c83785ed0ca21c5415586e30a2e0ae442284628e0b16d42d9885505ca093c3e746718b6a1aa433882488b130ed4009802b074a0f7c25e851706e611e423844b5826e0492023c589008d12b62da8472889b14bc2b9438d886212d20c9d1e7071a0eaa07dc025095a03ea0c7c557022905de0bb81128163113405841178326063c01884c90e66437408b46e98ea21dba372c01d24511b7e2e48cbc8dbb1c6c145899c8db3098403c42678f42099a365c27912511b1e00c8013246e1ad453a8c8a841f083c4e746c38b9632da35dc2110e560ca40d946b78b96314a355c003058a47aa351cc710b9231b2229c45901a2114c30d46878cae0da485746839e9619fe2e48f468cdf3da42e48f5c8cc717347aa46458b4e438a102c183040a044c0bf91c0840b081431fc0c9016511761d2845d07bd18f626e862d88ee15c623983af0a8615c42a789f9022918ae2dc862a85530be415445318ae2111c08a43258aee0c9208dc77320de046a1f5c2510ac107c62f981f106ee14c41f541ad840206b2308c01711bd0e362bb838c8bff194c23a84730a46134c08a40b181621de22aec785245a15c420480230bfe170c1118a890a16440408a441586ce183c22384150a521574155460f8e2a17b485589c10c8a47ea1c6c025071a43d422381ea879717f42c6432b939e0a24195812480cf019c0308457079518264f680fa831705540c581588beb00840b48837077a14222d7c47907910b763f185ae80fb14e43e382e700fa0562168c1df03ba0b7416885f48c0f14ec4da46019dce094c7fc43318b6a14dc19884768bf740142e49010813f16d4270809f0d1117d60ff81128bbf12841e445dd89460f222d7c7fb1561142628480f6866316d42d98537058611d2081c5b5020611da01fc24b066200fa15ac659225a0ad44aa45ad846a0a9c08945a58e2a17b431841fb8e261ecc0fd42db85b61ba4194824c8af712642d284710b42167c1d3857b093216722d5c9a904261a8c39545a5871216762da84748af70e448318388839b0c740e644fb85fe044a258c36906c6002425880fc846f13e41b690e481bf08dc06f44cd9f7e0b14793432189f613320c5c32103150ade28a82b70d8515ce32984db08ed05b630e85c30ae605b42ff45758dae075438681f91505157e28884490229152e7368e4f04a63aa2296ccaf076632c21dbc3b707763daa266c663053a1ada261c1e90c0112d62118114895710441c844a78db23b64780848d1b8d129600c91a0891f41c479584851ba911b65ce8f3088d738741288f8e88cf08b430c44018802094412c8fa08803100471744459c022edc7124427884e09445e244279be2094c71a440d9bee094c71e440184a637ba1fcc6430c3102fe50780be87e71ffc39843e18ac6117427a848f0fad03c629c912d01e221521ecc183024d0f362ba857b11f9015e14684e506ca0ebc1d681b30362002c02b858d0a2218b43554385826e049a1bfc1c10386044a1bdc361190e325412a8c5e86c30d8465d825918c50d86129825118dd0d7632885ed0f110d6e2bb838d088e0c9219ec64d093e0cf21acc73703a50d5e864824c86a701b420d893e867b0cf4239434d88921154855434b849a09242e782f902250d062da80ab09be040a002c00510310cf60028384864b00144d341eb800a07aa03bc00500ed0bde002926c8453001411442c3800a) (ReplayFast.packedGroup 6 0x2a45f5803b1b2e01b439f872905c207740cf40818e520b840cf80a917d600ec6cb806d18162ccc00c85b701022f2439f884917fa0776845825117fe011c1a0408181021ca417085b70ffe30140ef80a917d6067c01d8d9700da302c59980190b6a011c41d909481031ca417080a917d600ec6cb806d18162ccc00c85b703f206cc0d78271036a07745e487ff180a21245fe812f237e001c3b98751010107760fc81af036a06cc13880a917d600ec6cb806d18162ccc00c873b0f2e1ef48d49066833f02a45f5803b1b2e01b46058b33003216dc4c7920305c102e60548beb0076365c605831d166500ee01d85b7001600845fe872905c202a45f5891b178e01bc6058b3300320ce42448429229200a4602403b8b6e002c0108bfd00761ef43cb8c0b166600640ee872905c202e4244802b16660ed42db800b00422ff40548beb12362f1c0378c0b003216d43ff8c05008e001c89e8751033e263205cc5b7001600845fe872905c202a45f5891b178e01bc6058b33003216d42148c050052001c3a8804704a22f24111913d04e2067c8c891df1319011e01483ef0032415c29880b903c60db40ae8047017a022a214c03b0f7a1e5c6058b33003210a201dc72905c202a45f5891b178e01bc6058b33003216dc005802117fa45c460287ff1792094439d803b0056120c40a848886830d0460244298ffe07761f58bc881532ccc605801901520cc45ff842903b920561a08bfe9023006c91444298b66120c61940a98b6e02a418dc98f05c102a62d980a91b2e10a4244831b17921ffc6029229166600845fe8a7f06622ffa18dd2290f7e42446058b33003200841f58bfc81531efc8488c0b166600640548027005a0b8460287ff1792158412886e517f90b8667b85c119e9077e4248bfc8153302c5998019212202a40f181a910222f1c1708bc904a2077618d8bfc815320445e38091181616dc2d981dd03be07fc15c82e1179202a45fe87ed10270084508481198162ccc00c884c8fff0a0c11142e18b6a16cc50e82e08ff316d400c84fb8e6a1cfc3fb84f38fca2ac2124c4f304910c7e18f84fa8feb1704340861f08f224c23f9c9610a0d1f5e1bf81ae85af16d42d9828505ae1d8e0ed814f0495191e4af86468b4f128425185c6881716d42d9840a869717144df85a70d41088e3e285b50ec60d2a0c9c19304451f4602d86d10f9f09e408947cd8cb20934373824b060a0a94089442d885a0452237c49509a611ba3ddc3c309a20eb23d9c06f0a3a08bc3d487bd0f4300f4296477b8f221d4c4c6474d94e2347a3a1cf9f0e3317247d4465f8eee197c8da46f387862462378cc3d1a4d0ace15989ca869306cc5828ae506920a3a2edc0270bb516c6272909b0b6204a2355c5b50b662cfc231469f80da1a7601384ea86170c2c51f463d84e2499231bc4051bc1189e1288015161a258c3ca827110d113fe0f486ab09fd15e62e48e7c8a0b17247de44eb802a2c9a13fc3ab075e14142bc84eb069a09fc4c846258b923cca2ccc251175e1af22bcc5990af215bc08889908c3314b416287ba8bb7001c39d878f125d02a612880a88b2f2a346144109821203822c0c4d523561e5a2a6c4d50efa1e5a2a4d16721d5151e2e48dfe8a7f0ae428b835c8a6346fc3b4926a8a5b01bc60445098a1203f2291c5230229144623c800908d9141e12984d489f319f4340850d244913ce386824c864b0a340954223803e479c1e28223064a0eaa111c223235913560dd8011034d07ee18c81fa882b0d8c20a40478052011a158c65d05610ce60098338876f0edc2964229804208a20c9c3c50325039624280e4899f01bc84042db8cb20b6a22bc367232d0b6616c927088a70ab487042c98b2e0b22228c0210f4100de1b3803687c300641b943b98046498a153c0170771073615381cc867f194c31e42c98aa214c214dc8f711e908c611885da84af01bc84f405d88ae017461f4217850604a2023c017025e011a0e8c01903d21e5c3d490670352074c0e8829b042e094c12b830f05910cbe00c83f703d201bc4a891a10a321f7c3f29053103642440e981d10c0a419c0d4830f042e0bbc379829b0fa10cb62e58eb886530c0c0a94323889618da18ec01909e10bde26a811485631dbc242848d1edd0aa61158f8314da3b12151c6fd0e4104ce1518132845708ac12882531c2108ae8568dc2829701b40358f18826b09448c540d7899e1d3205fc32d063e1b8a028c53f07c1002632585c10df219ec0a582b100120c042f380510c2e02fc0fb8323065e020c0a940bf8bce1be432586e305be07da028c5e70df2192c11887188013192c2e086f90cf6052c15885e70bf2197436480a10c321144280800906ca0da428382a904560bdc3128581065e0c743738743022a13cc28a851107b2053409480850c86114c089803500a20bac19480bf116622e445b88bd111a04d42a485670876035c19f88288653225444d88971122224c39185470de2159c21d9246863b0aa417b832f0bce170437c86190c9619ec0a582b109f10bde2f386f90c960bda115c2a90bce1be4325822b05ef1b8c0a8875c84570aa42f385c10df21864325867b02960ac431288eb05ee05fc11591f285ef052c154864b0b821be433d88eb0bce186428080090dce053417b8085015a06ca17bc2b10bce1be432582f7064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13721a6c34d07162d2430748d9993a13ec65343238bda1c5419185a481830da487f84e10d12030439648d78a0a3eda46ac5870e5e040c26c881891a713ec7c048658cae21921a5c5ed06c643fc07c86a10c8a0d2a468c41d01ad233e2e68f9087ff10fc1ff48cb8ca205ea464c5e7141518963128f2c918f120c2408e1c918b00247f748c39b86005c76a47c79092375a303cde10c0e020c3e34799890609443cc41df86ce077c00548c188f2002425348bf84ca3aca45ec98f18c922e600c8a648623120c1888c328a2314446ef48b78b9a3dda459c481236522c60109228915f25840d448a5a12230ca451c48100fd22863fd910a8b070d6c8f385c324a90a26450887084130a0c3a741d78b064614828820904f60a240eb48a18416170c1ad8348913f170c1ad438780560e1a44ec1b513292216162888491371e5c3d481a5221a133a44cc5172145225e1b188310f0521ee162801110f52256015887491270a0c124489184b214c2447c9c50e620662446c36514450f6e1fb83da91170ae41ae4889876a0a2a0edc5e703b5221e013806d22252216013801110e9220e12980110bb5220624188aa8e3f0fdc8624453a1b6495c8af42e38a3a132c014912485970eec01391c283b70b8c86b871f041606bc0ed82cb06fe114a43ed17b13d521ee014887490f30b1443a4877897a145c3d1487580de443c439d223212921c62f887810e9e082c92b81dd0c610cde140827904161e0419b80ce90d301bc5a748658a4a475a422c20b10320d2216ec2dd169d1b861c681208c7b094c3c0863d0e9d0a1e129828713d519c68be89ea8cd71e5c3de8c0d0c45182e129827300da462a2bbc24f048d08f600c82c50aee09c411e87b50f721e3c82981a7221a14b22bbc1b1036606d40fc8623211a14b22b2c273005a462a28fc3691491129632983c4862342443df831085270a4c335448b84a61204843423f84a208fa243c3b513190a1e036858a835b139414386710359112e2408576832f16cc305844b032e1b8205cc651017110ee1fb88450fc61fec25289430e1e41a4243848b0876159428f442d805e10b21e2c3630b86288a1adc01f23ce0f141ad83aa893f127c8e6485f8c9e291a42ec2b903c6076a428c4df0ae115f60f4806f07ee006422e857d07ba11e428b927280bf07a402f84f2908b01bc0e8483b80de13ea41cc223217920d623c8008823711e408d4833825206d44bb482f804e43ca414c2c500d60e1a103d0d7040d1ace32a82850491041612d8104837f13940df81ac8d530944241885e8a2b13944d1858d0a2a1aa21a7c34f12510a761da829c89c7467445544dd876a0f8224fc4dd09b213442e2849f0d66138c08a45718c9a15c450240ab8cb6137c2b880aa892b11e428b861c8697170c1a543a7892a0e9a413c52513f5206608a838d130119d67d48ea5228a4122223c06f001a095c33a9124831f111c0c7479d819a0704030461d89be11c22ffc25108730b144b34319858a147492285b1084241a436b8319087215a2295c347069e0ba2256c65308ea0b0c3d1442d80da106c04d442180de0752039c4df00e50f063ce908d22dd0ee61dc83ce874f194c2ff852b08e90cd619a83ce871310842164147804a1284256838b078a00941c484a109b2137c1c5839107820e9c2da8737022a15540a344ad804a128425683908aaf196c316416d804605b21c4c49307861cbc1c4407380e604aa1bbc557089e0ddc1e1861d08e1155e2a8855708e120567078e150dda38421dcc5b908e905d60ba83b88fe3008c91446b38b8a193435985530345167624c859d0667126419946e9a27e1ba44c6435983d20d62271c3c10712111c8d642f789c60bda3b8d13f04a21dc20f8c5c5004607c21edc7fd0fca0f6c1cb837089e71ff427947cf890a095439e4773805a00a4623476388ca424c89f47519fce17247ee414781fa051c07b45238a56148a2a3c5471c091c467eb87098b923f8237fc5c91f991bee66385c91999111622286fb1f9e12147ef46fb890629f237ac2030bb2044a35cc0190026323a0a3c2af028d1a66013911c8d27120434c462180de004453545b18a3a0b1442e82c50a3a1dfc3498a248afb0dd43cc87df049e414c8bc88cc8aef2f8439f899a89131fc450789a08853144c1e843458dfe1bec2e343418b6a2622165c2cb0602076a19bc5b50b660b2c3b1431d8aee02d218dc7e3210a0c368f083e081b304dc06c42f383960dfa0d0c1cd03410b8624084cb23610a76240922080d312f403442998cba172401d425d8b9600ea103c25b0fa107fe32c85ed0dcd06360c6830500b5077e1728de10a761c420eec62103b9033e2d981130242080c0d785ad019d07762be83ae8397097435841bf850e16c20cec01921221efc39f81cb0f49044612984fe817303ac38a90ab09a61c2408840a98cd20c3414c81be810302041f889ff0faa43a489b80a90d720cdc14e86f50cd502a6334866705e61bd2040c7230e4a199a01dc0a917d600ec6cb8081091200bc20d806d18162ccc00c80b90e7e06745ff819f85160db44cd419d81522fac01d8d970102122420d802f18162ccc00c806d0e7e1f943fe87eb0b120ef417040818076365c2db8081004e0c6a040c5b301022f1c0ce820703fe067c5e483450f9e088a0cfc5b710922ff46058b330032) (ReplayFast.packedGroup 6 0x1cbc01d882709b220641998edb1cee182c796433380da0ccc22784fa8b0748241b290b502061cbc413854b89b2211224ac03307db48241b290ed02061cbc44783c910920d6e4858924866701b482784fb005a3932019c33f066600fc0b18033093e17246a18d7307da354c827851f1b3d00ce4fb80330b92350c6d08c5904a60a7c6a98111047a367c44f8d72806712541ad9119148a0f4c2e480331ae5137e2e48d72892b00d41b5835b09be291414f858d0bfa07744a0861d058a27da1adc03506920d6c01484698b921bc21adc9f710f2082c4a0433386660d6c01f8027077a1b7a1adc33308d200fc013835b06ca17244c79119148a0f4c0198ccc86b700b4317802d06b6127c2bc435b892a172473e8e4f0a96396c378835b09fe170c75244958b9239f42c186f088d30ccc013802d007e1254234462f8b923ab224ac8510c9a0d941f685c91c9e396c523904f1d490fb6326836507da21c2234c06d08d21c7c3f187fb0b923c4c24a8eac88d30a7c1b583650b9211a488c862f058a49d421889128c5f0ef465544699c9e396c2a5823c866718bc36e803f22f617247688f77053e27143dd8f230b2a1c641e285c3004610441998391022a11a476f46dd8c5e00fc8bd871b0bf21b7424f85c91fce21c443c8f328dbb17e43de87970b921b74438871c8e371c6c8bd87bd0f2e0a7c38e871f8b921b7238ec8790b923d945198ebe8c5f01b401f862f0c9a13ec38e864d06ca17245238fa88e3b01b432684fb0e37172432683650e3621e452390488e37147c4388f608c5f18bc036800706ca17247688fad0a2621246fa462fa2f601b431746dd9e262eac825462fa2920fdc2e4862f0dba2eac2d48f1310f23afa36ed04b10f216a47b2462fa08e2eac7874371926e0dc22b2c2510ac9125626f83ad22320ec420b83e1092a0f7a315c48d24d5182e037904f0b2a1cec8d5802d189516560f4889a86f30f2403e8539240e026423c84d90b2a01b40c58d4902d20de4685459580fa1dcc90384bd0cae116c27d88d91e6609cc8c887ca8ae30e3431741978cae065a2b5c02710510116014804485630dac158455386ca20e22a4c56b03f50b6e16d87cc8a2709645e8439b80020e6a058c5950161124e249873088df435c3e843358a6e0cd222ac01b0f390f46329846e878f179c3cd4347802626ca194c4850e350a261a386dc81d7194c075403f807e0ca41e883d30512137c1d7803307590a2614483c71e390a2619f8288878f127c14f833f078d0f46194803f07a2137c2b8829f1a9e3d6478e806d1d72220c1de8ca487a30ca401f836907a2292422a833f10e111566a78f2d089e1c7c7ab43c7889e0f1a1e8c33f07a23c74105924d10e10f461e8829f089f353c0168e5687a30a7c1e3cd4f1d72395c7ad860b1eb10ca601f865b0aae13440a48328866f17c419b85be86531d2c14082790aae048c19f865b06d20a7c6a78f2d078e3d5c51180cf059a0ca435843c78cf2395c016806d00e7196c27d403f807e01ca1bbc65b234902c62a9807724e500fe058803e829327140a440b18aae134433c890b071900fe19f874b0aae134433c865b075602c41bb83d1232a113c22a803e84973a8c67d91911c65022e73b8cc7232237fa01fc28104f204844f181d9022600fc125830301150dde2ab84d10cb646b40a4c62b0a4e1cda058c55709b2134433c83c7022a149c939855b031501ce05880730a25051e0fc906f0a9101ce26f83af075a0cfc1e98369006601cc93a8edf0e3a3c34162891080e70f4c26f83ad075e00cc2b8806f06d224546cd9045131e220c67d403389be00cc3dd8377028e01cc2bf8148922b0b1426f833f06d249d476f89138e3a24464c7861d89be18b42dc83af082e16344fc861d0a2e42740fc81af15c208d4318490d8efa1ef2289c0b10a263c3469e8e4d058a00b443a4823805a345a289c51301611bc664080271a59144e83b88230a2600b41de86f090470da473b8ea3209e08f474e825314923a7a289c06f06d21cec43c87970f7a3f74289904f149241022bdcd2118ed144e1b485611092094420641278a4e27ea058cecb121a0da44c78a4509be150c88c83d301623b7c93a812706ee05260a485270af5049e26f9119082e29141d8858d1ee217f44fc8513209e208c13d861d024e3e7c1f7814d03ee022a486cecb121a399c0168d5e921f243c624802d18e9243e01380291a3d24361b4898f196e41dc7b8806f06d2399c827914910923e7c6f78a490802011a485c59502e2149c0c54909801e321a483c98f18cd24167a980091ea101160978044817302e43c44903931e32c247fc251090601fa0dfc00d0032432c7db41ad835a06fa3b7c019002a37ea158c76f0562120c7cc48f98b9a32f247ac2a11fed23b600e81691a1923a623c87c28f3f11247bd4617818e2b443cf415f8bce002437c847902be185a076c47901d922be12988ae8f97375446f8f2a8f631ec43e548e3931e339a46fc021240901563f19085145a0f84230805508c5236e41b91ef107915060bc923280ab158c2a084f7087e015224cc49908151aae28b909e8c1f105c12b43f58882479405042a58076120435541ff811e3dda040c3f501010636920906106e902fe2f3864b0df202fa078c5390806215489682e501e207fc152826f0e0206321c5c4bd2416)) (q (ReplayFast.packedGroup 6 0x234008822900de00cc1b288491c4a19ac6c7408d84521124019823d198a33ac224806f006609cc676803306ca008c4248c3b082231ac1e18a89077e078c2e4808d19e21e2c08c4273889201bc019836503d20efc4248c6a847b112401983650d72413c676884918d6094411e89530cee1f94420848d0c2219a42ea8cea845309cc0198449194608a40198c7b21cd08a60198c7b1a9a220c11485c51ea508a60198f4f002219ac6ed85c9138a3d5478482288cef00cc1b28cef0a0233ca335c2510bb509ce01984490cd609cc0198eb719461ae4036803306ca1df43cb87bd0ac209444248dda8cd700cc14f8f2a84e731ec6a6411b84e6132c0168739023646c2317c5c9202518b603789b9222e029440290530a5918762418dce88ab00645ce8454845f1474117460b92a62102294c52906b916be2e485ae8bfb15442aa8d0c8b67230478245af80663bf4816904f1e9d168e2e48e968b073e842e48fac88ab2e9c917432b86561154089455ba3d240e22abc0c51dc1040e0da810283331bfc7e94033806641f40cc444f889e09c4124444f9e663f24037844f1cf910ce2e48e5681df481c29c83c902b203bc2ad892483bb1efc87541998aae00cc21989a908a6066410981dd1505155e2eb8032830f0a3c0c3815a8a4b123444843378052443a055cc97209e33fa04cc2b3217500f684a87bd007900ce83b8265013200cc0558357218502ae04c80ab00660d5c1c04123927a0592055c033013203c4055865b06ca0d5c12483370a4a3a4c7e48f4b005a006403581230a970d7c811452580660264078865b0492155c13884bd06ca0d5c19b80ab09be237c1de85c91c3233847a3806b2321136626f8e92867f46047c840998066099404c833f1f2209948c040998066099404c833f1b12099401990fc870343f46c44099813200cc132858281330cfc14f803304ca02641c0806b0d050e0601982650702214419f836509b21724813888311c5136680e83bd110633821c0c2651d22172419f8e9282071e5c3de81a510ba090a04cc2650066481400683810132040c77d4381870200cc19f800d005a099426c82c500d6458c39d8fc90cd6008429244d9853e00cc19f82651e9609cc0108dd90c2a006c65081bb1e8d0e0619f800d005a03fc13280330702152c035902b1f921cec903853907922d3c26c818b204603bc2ad88431249152e139833f001a00b407f826500660a7c1c0806b0e76462c12982510a962d3c2d190290a3e40922d1c26500661a1c903853907922fc426c80ef0315152e7e5854b0bba3f1a1c0c29f04ca00cc7a68f290d0e481c29c83c90e5e13640c5847901de156c6ec881904a23d1c03f8ca08207099414f833f1d6a458c77c40998066099476b86570bda01f429c83c901323ad423c8ef900d6168c4f283810fca0ae41b986e70762156408145a39dae005c46f8dc48b1b172480e4583867e430a2bccfc90b923f0a2a5c54b00d63ca22b8c6530b7d15961288e02870300b41c0454b9f9235ac2b28dfa8a4b094470f44df8b923a42268cfdd00323c3224fc49f18c600446df449f802a2422019c2cf0065126e24d8019002e369a24ac4950032005c6e7449b9c8a00546d644959dc20054702444f999a4644702437d91720df21f6c3ed0032004c64343ed9d86004465743ab9ae617246b6437186e2311400c8c4a86e300440098d34859f0034902425f8af239da0d0c5c91c99055e2e48c7c823f172465b410b9da2172476540cf82e603f2062c5c91db502c61fb8370807f08b40d740338066155c268865b049200fc0588207104e1b82058c36510be0cfc32d82490aae1344912827905020774058835104be277c46682ff09f203142d9849b0ae102c619f811f0226033c33d812109360e3201fc0330cb609242ab84d101560cfc1b2803f0bda42cc0cc85c7075602c41a882cf0d161c0416d852511aa055a058c65b049209e4140855709a2044c137810b0c86080c4668423071a06bc05885a303410eae1b290b30cb6092413c82810aae13443a2886502260e34085403f8066048c01f41578cee040a091c0ab067e196c2ab824909a20a0413c888d019e1a2c1e281230d620b341828303077a19dc0ab85270205052608982030fad00fe1b280330cb6092419f83370aae1344055803f07560ef40a483ed089e11a6036806f1a91113e38485c91dc20d7c79943ab8066196c19f8249015600fc1b2833706d6237c1de844f07560fb61f68468889f01b4037894087db00b42c1854a875700cc32d84fb067e00fc00385c9208e3c3c2898e3686ef00b41bb437982d22492199c1bb20c9040e1d683ab09a20e32019c33f0066482432b833307da210c24f8495020634cc6b08d57209e113c6a34103892a0fb424f884324121a1c081872f104e136442288190a960de4696808f1a390de62a586570b06137c904806f06f234c22c1c02910461dcc8278c4a89bf13ec26f454b8b92367a24ac3ed093e210c904868702061cbc41384d9108a20641c683ab076201b490484950b92393c73e8ea50de21fe224ac06d0cae00b48be873f0ffa1f942e4849515623ccc2ca8ee0892b3f842d783728927023c69f41998d0e2714081849303310cce01984951086482432b83331b3236540478d4f089f209c31684d10a950cce24f865d2412195c2c186870206) (ReplayFast.packedGroup 6 0x1ccc3a986dd221e37b465a84871edd1b767ea8e2b1f3a19861288622898f385c30a8f88826b26a41388213160a41dc38d806f026a00c426486ad02f202ec059841701921b7484f413580de04d41cfc39f0df504d635c8dbb026a39ba125c6a3051e01d439780e9049629cc26386610e63173480c46618cc21a0e2e68e288cc301bc39987530b9a1a0a263c5cd1d31092e39780e913520a04351915f036a09c4109828f00ea41dc384806f049600c426486ad072b05e405980c90dfd092e03780e90496147433b8395005626ac63b4395a13e198420b8395098e02dc64080bd02f9092e03780e91d5a131c2e5824a8e5f01d408c472580322e1238fce9b10f2399217ec18305fa43ba38ec25122291c6e2e5876f1f163f0c2178e188e33172c3b78fc313563862384c5cd0a5505867488db11d260584739452b8b96407a1aac2c504e241fc87585170f6e437408e817906aa14ac0ad45d98b9a1a22026c0e90506013400585bd112501660c185d9035e01640d94161898e058237fc27903b2044c0b7815902a6145c0bc84528df7397c4d58daa873f147487588790efe1ef41cf88a08dc305e436ec51706a91ae6015803119050a3e5a9828f06591ac62648762851f0a3c35986af94a60f662e68f0a851f2f644d4827120ee0a3c87585cb0f7e3b6c5c68dc8851f172c786411984262c148af89a90692050402c85d5051e076421a8327023101660c18355016612bc02c83d88693457c1098ae5069208cc8c446a3801a002c1b1837c80eb01d4914468b851a3a0a23dc36708f5048e0f4812320a91a262e58ea08d0740c45308cf08cf7076408246778b9a36e2217c25112a62e3203ac42f042601d44e8466f9e4e3efc27f8fb88cd33cec7068b0d1efd18767be8ffd1e72382c5968ff68bc72c0c0d745d787660ed467045d5a30e02ea229c0310992431a03ac075016d0bf60aa82fd08a50d560ad835502a915762ae8c988927124c6a1454189961ab42a090fa8b133bbc0478eea80c3018415981128af70df469c856f191a371475a882f1dad061e037808f1dc2061c1b7456f811a3bca0d5c28d035515767718dd111023c322aacdbd001e32120c3c61d1dc1046608c81868a47155429e45159dca3714224800f191901a6097918f00d214c2211c4231931139e29b878489cb21dc84f43258a6e12b20d5c32502520acc0d544af8ade14f42cf84e688ef1cfc18ec7eb0ffa1f942c4405389c20a3455c805301a10b0e93989b111f9014e029812884b70b0c23b40d18ca613840688688827715cc135412b84b628c2026c183024a04ac09d804d063a139a23dc5e909f9026e015873301361d4c25e8469851a20cc55c42af89c21e8a074c0e90506060c50085d92431099e51b82af04cd108e0078dd083db07b42ae440f8f52051e16281d5028e1ce21e1c4af11f50e9e24289ba86db00ac0188c72847b17bc20f84ad074e148a0cac23d089206543798c7b1e12271419dc1150643008c20790f084ff094443e4277851a268a114c09905660a343578ab8832b02340ca806d00de08a452686b50bae0a7c6854229832a175c14f8468832b112411e83cb04521a140468277149a1ad40ca8029004e175c6834195a0f62934008873b0e7e444c8a487970f7a209461c851d0a32146c1fb836d0ac211e423d827f037605f40ca833b0bc61c9419090e913fd09fe7178e33001238b213bc449047a0f2c114827f0d6a08a4008808d0e76444c3cb87bd0a3a158412882531c0e37fc13b916f053e375213fc0290bae15ea114c22900de01b4224808d078609fc52685d718810f0e224836501a60a7c1e14229889208f404682290d6a175c21183cb8f1a139414683ca8847108c5268c41005a3172211cc4b005a15ea13fc449053e3272114c23d011a09fc211851d0452444a211c44906ca333c00c907b229234141fb8649148e34021a2c361048109fe11e808d0452444c28b8651089200cc1b285d504e2145487f82ab11e609fc1a2842305ed175688985170e761ef444582428b67212468a4511909238fa229c5cf05d108f683b823c880301b444143c3909231821dfc51d00da43ea1d5c51d110d0afe00c806d24050a4628e8027222509de70088431c05061e8778186847b0a7c0468277149a08f41b288490522175c68a42918b92175c68c4277847a09ce2eb83aa847b08f4008808d04720d9403680270efa220c39f87970f7a09cc5268c390ac209dc442904f10920a442e48e330802210c71642919c7e38dc4218e3a84ef004401983652292444c1fb851d0cde21242884273847a00440368365109219ac2a3423d811a0d944248449047a2934351423d88921bea114c44906ca212445c41e7804e45ea08cc53d0aaa054a046c29f00af41dc1b28849006611240468c8f1b8e003c08c8eb71dfa079c72580571e05079e76c8dc7001e01bc0148a5b10f216ca08cc033011a3b6475b806f0892323c77f83f72292009c2298d3a811b41dc0468011045201bc0198365047a04640f388491c4619ac8ba41e786ca21240dd801100de1124019827304a219ac82f83bf0c2a16043cb87950b9207940f382710ed641bc3e281b1180209040e282bf052209dc3e0911b18462b548528b1484e700cc689806f047200cc2a688850ebe210c715423d80de00cc1b2904f03d20efc4248dfc8233))) (q (q (ReplayFast.packedGroup 6 0x497a09ac183230d04be20883c28227185470a40ed83ee3e9a064cf1b011a3d12030c02b0e7500fe2e58b5c8003000401f8060816b17347f340ad8b9a3cca053c7ed1352457c2de828105e500fe424802102d216f416c8249039609e40898201007e4722030c8f700c102662b78ec880c331ec030800110c201d404c801d0282029c78d8f891ede3b2400c80c702d223b422883ef03c6185c09f813d03ae20dc23c8375031a1f8c20b8869243a07dc7cb40a7813200040a0801d00ea018443080c702d223b422883ef03c6029c0568617003204fc09e81d7106e11e41ba87e52122297c83340ad956e3ed2053cf051d6e3bcc16280a70426492a04cc06100ea00040568f7d016a17347cd91b9004205a404c40b580c215b42e68f9a815b01d4030800110c202b405a82131352457c5828271036a00840b48929049e03243638a3a81933cac7e08e751faa21ec66240b58306084c09740ad80c201d400088611dce3c1475b8ef3191e3b6416280131129018663d800110c2018405a87ed06ce070c05680c711da11441f781e301923c5c7628f871ed61e7c00c81348193031c22881e311da0fbc0b4814103860d9c00e886101da032400c8617027e04f40d284c903ae20dc23c898a83af0c044f981130542173c83c41a59ca639bc73181358a3a01bc4f040c99da63abc72180c91d8d03b678a8f791cbe3db4064c4c922a502b606480ac816b23dc000834923722124010816906ce15b404cc0990349021e64d8f21013a394a030c8f70002021c3f6801d06ce018406388ed0bfa0b2405a40618e5e46e4043800102820074063883d08a20bec03040c983060a3425a40ad8fda0d9c0c18134810f00040eb808723722124010816906ce15b404c408783ae145c0008849004205a41b384af01da02b41648087042603240a940ad90920d9c0b48021243a02b42ea40ed8306083c500925d04e20ae417482f9048620dc07687bc83af000417e81a5804205a441e85cf0349070e2dd81d6831303f42a784b08133069483c853d0b3e153c04c8a36816b02d40c4853c80cf00741598a070386468c40b850b00cd02b60d2925d20f202b429e8551010d069617482f9069d054e0d98b050e8e0764193925c828f3fbc28e900e80c30dfc030413585fa12bc1c2412f8c7e2b9206fc73520a6051a05dc7af10b207e43d3852c800323dc63d800080b300a40978268800301d402c80010d6602ec7738ffd1e723fa47058f7d04a20b1408e824103f21ed40d7878f036a188c83b8fb4817701d402c80df1e6e000435980bb1bae3c5c7a1851d021241dc793410984a200548fa40df80ea016400086b3017646e42b6821313522bcc13880df00de042470a8de91b5e0b1443d913318ce078c1258148821301bc8af81b5135209c410986b30d0a0244084813502a641dc7b584831372105c82e85e282a714740378251058a047411f877f23d61ee426281e510ae07ec36b41358c2a398206fc0df1c1104761288618821300547c38e8d04a208fc8c587bd00521dac66e87671f7e120c08486a881bf00545eb8f7b1d02094411f87bd0f6a1dac3f190850f1e41dc7d984830d521e9451683e101c6130421f884f0ac60a5a05dcef11d663b9476289a90a3a09c4074400180b20004026d1ed1ff5000603a805900023d0c6eb8f370e5e14747a08eb3009a395426592451006437410989a922be12e41388281036a44fc2cb8c9f026a3cfa000d15f036a26a41388213160a01d402c81190e5e0a0c0a980df1c2638246d7806f0996491449f8803210a105c86e80bb02f20e3c08e8a830002165470740df93520a04141915f036a084c5828015249e14742cb80df1d16403433d81410466336c05b80290c1d037e03789a905020a0c1098b05034a132c922893f210a105c2ca80bb016e0e3c06f8a830cf6401a0d2c9a9050605862e48e8482a70a0414182711fe63854808806f1d1a132c90d865f19ba403c09ac1410cf504668e98eee81d301bc16290eb0f7a1ee43fd905310ae0f7c8348417070615d4775405981d21acc02c828f1352457c13881b516fe041630a8b7681d30164074872f009a13b433182390ece024410989a922be12e40a081d905020dfc08282eb08da12dc08c84c91452276c18781fd0f620b1a074c059051e01d410989a922be09c40da80e90d6615b409a8ddb0c2a3c6a09ac135099205840d28dd31bca1474229907f02f20ae405d815b02a610d429141a58992069428e92450d62202c64d87bf047d069630a8f2482c3376465087711e3104d672986151b5103a602c80750e5e198c4d4828101d209c41098135243e466c28e839508a504d607481198b9a396a02cc28f00ea084c4d4915f160a09c40da81350ece050402c86b30ada09f408c8725098e01bc0b088530f2e06940f1824b818e006c8c141619cca18546d941198232000400c80150936381c6f384c906a9046613881190062132438d806f02621b8435641198e3601bc1cf824a80b304d40a082130ece457c0da89a9160a0a3c03a811900b207641408105090e0584398806f16ea1a0c01885cd20b6096481c4487803200542a34161850209c40b0806f0dfe19dc4d585cd1cf9092e73f89ab1b75058614082710dfe058209ad15f036a26a4138828f00ea1a8c12586b30ada04d45399077098e01bc38f88530f2e) (ReplayFast.packedGroup 6 0x3ad4082916100b3271441885ed06ca194446586f321a23c2417c89bf05120e34114820300b104160368c85004e36f42aa873f22f6001c418880b0f7a1d9475e91b522fe095424284bd04e20384298812d02523902060c9390236065c09c8d4b1bae3cdc12880151e760a9c91f80c102090a9e79d8dd7057e3c9c0368251002a2d8c8698f3909064834342895309d6042440587e5005a146428d8461054e28b41f880d6857f094400a91f91e82225c08241398066032422490a9057e342c6ea8dd918c2115409c88431bbd0afe52682bf1a921a7c79441979272046c13287f107a6065c6eb8f2704a200545b190d307a61b2479c848300aa27aa15fc033193a2934651427b989e35ac6c288ff1b0d09a60198cc319be41ec672424399b21534800417f8a9a3fd208dc8610d6a046a09cc3f7057d046e46f89391e4e352c79c811b193e04e40b4817f1e6e14ec5b281550afe062a0bfcc9f027200640f387970f7a48ac0c64139804e008400c92291e6e01b40f3873f0f2e1ef44058561049e174446d81390572090c0bf411b8042237c79c80191a96204479b806d03d63954016917d02361cfc3cb87bd1e82202c2b0824f11b60ae40eb8243848609c43e241eb826e07ac79f81c9048b098c2e941eb826e197424081eb14aa118c25e85170fde174441e827b13b107ae1298019101d072609b90990655065e019807d04da3cda082c6711ca903ae6608fb70a0e3eea02fc1611d1500c60188001026a194c1b4826f00be03ac47b89a922be01d47298271036a3c644c7884920ee441c64d8dd31e2a0ed416886e9131a3c8425e87530f1611cc3ee920f1e3d03ae01888f71d5d017e000813504de00c4329836901d601bc83b8197042626a48af8271036a263c424810515b6017c2f18ae5082e08cc05981790489017e72f8dab18ea017c1688e690a3e39aa02fc06f00bd065e0188bd881d700c403a8c24806304d400080eb0061041600c8015002222f2075c369042617b487f85a50e2a1cac54180eb09a6065a018c00106d2263c0f5915f036a26a413888f7026a0724018800106d221240824031a2be06d44d4827100ea00041b482c504d200c488388751092185453b4269a1d61ed43c7800104de0da483b9107109209a4887802b18ee198462e42699ce619846d841eb80020da44c78001026a072413786b904d2457c0da88f706d20bcc65690771e6a0ed442481eb1bc90bce0008135039209bc35c826922be06d403a836920ee441c42482fd00de0bcc82d8251081a1e2c71c42fd99d23f2c71083b503d509a64d4827100ea23dc1348c831cba01bc008873b0f7a16548cf8ea70a3e3aaa137c053240909a60688e94848b139435641eb8ef61af2068c0d1240907260008369131e23dc09a81c90ada00041b4836d220e172c75c88791e1907264d4827100ea23dc77d8eb5058a090c3db875300ea15b4724915f036a00041b490771dae07244c78c8c83930ed44c688491b89070600a801118e106fe2e681818b963c2a0bbcfff0b92402208ec2c50b32443408e4141a016189c70a40fba05617347f940f79f8a2c346fd40c78e12493a061cf73195e45bc7b84091997600ec52d8e6a800331ec000408d9f8202347b7405b9d5e09a47634059804a07ac07d80f7140e05da026c06f00b100060008181000205043ad805b009a00043ad803e810b16545a78fc080b70244187800102821acc061920d21ae084c8af83270cb20f148a2807509721acc0df8e8b1fe23ef4801900d00de120452d8cdb0292031c00d81f700b60c0c04241bfa28a05842e484cb22be06d403a82130972435c0df8feb20023edc037865f05c23834014874502923352061c1410d660244906800101220504359807522be06d410984b90bda0c3c0e090091fe20bf47de88310185070603a85c91ffe023c7f540c390aa1d9c4308ae506a209ba053ce811d16023c743409181220504359921281230504359800100ea0c3c32c81c101220f142e680c30d66006400880a68187172c80f90431fb601bc22540918002050418781c10d66451427685ed22be26a4109809120ee451432c85c70b7e030c26485d8818722a40e4822d046608d4453887f117607a406141c988de27cc12288a7039222b20e0d15f036a451403a86b31062081c0e085cd069e0d54264868886ab196442a824f04c2069c2279091171a1de21a7c6b30032004483b80a7892a029c666434983d21812187c141061e1acc08c430f80020c3c0a043278bda081c2e086f90c86119a187c75b0d5d0c060048f8285fb00640f490cd07ee1f2449642f98ca20f14147427d83c607cc0fa827d12c90bce03788530b290bae00c81e9169e2594429828d1d1d0b1e2e685cb1f450a3e2f68bb284d33b340478ed0849721a42678b451cbd08fe129848112a6275c40588410f6a24ca107c2530902254c405884112fa2952102c479090223120fec1fd1bad08067dc808f1f7907f6707808f1c2507ee2c48eb283cb17347b241d785aa05fc13e8166838721244634061802201820d2c0190022330a0c6c169004217441598928828300040a089a90bda457c10981350ca246e42d287150b5a060e3808720826b0d241098135018e02ca09ac2130269050600085ed0d76084c39587150e8e084c5829275040904fe1288483114a1e9209ec25312a6)) (q (ReplayFast.packedGroup 6 0x61c52840b980d641dc0fe81050172400466a82530bb502e613a88df079208ac29a849d0a9a10dc2e480b919b509ee32b92070a720f24343890b02f6140c20587170e2a13ba13accd30c021532121c06b1f6a3fdc00c808f03d202147fd896522fa1a2a107ccc1041e3ee211fccd31fee083e013862083fb1b240c685c70d0d05c666987f31ff103ae02a80c100d602ac02b8fe91fd605c47d980eb00320eec0dd854d027e1a64127825108f204b44bc8e0882e301ac011833d1fde094c2a680eb877a334202ac0c10156015c02a907702e203ac00c8105002a3edc6fc806703fa192c2e48fbd0e2a247c0c1814883fb3edc0b8898f0b7a061c28240eb8182015c055805520ee05c403580eb03fa263c2db85bd041e002437c8201044b089412784f90cfa059c8a34225801211e437c85e72276254c61b81e30ffa1f9413883f50e1a1fd2107c187044a40041079002844b1724102900c830f1c541448186840b094c24089530fca21046e083e083fb030402b85e700d607f432585c1001209d423c8201040a3354013866b02be476470684590fb108162e4813f19b5080600484790df209f41558a59014107f610085c903fa194411f8cd9048604fc127925b04550806800840119a907f6806840119b503ae05580c100ae015483b817100d63edc075898f0b7a17247de81a58e2a247c0c3c18306fe08940a441838bce060a075cfb70bce33043be81bb0f2e1af407591691bf2170437c81e307f2204a032d1d100c905c62f681710032041400a82011bf2263c3288715082a019c35d875902920c2439041718bda01ac0e38171030e3ee47ff81a519ae263c35d81fd0f2e1ea43de85610b9209448048e0f0e2a105439588470eb107f632585ed210a45f4743909902920d4416a86fd02de066c37185170e2a118c08481fd08f203620d2c8ff0a9a04fc4748e0e830f01ac0e381e92276093c128859512ca1fec842917d04e2061c89983f7057241a446d851706ba07f20cbc1e900d616544b2877d22fa336c1468c7882e301ac36481971f723ffc8038253090217244eb90090f6a20040b8419783d244ec1278253045620dc5f78bed1f7611e4197405580d61b245e98bd71fd641dc7d98019032e179c102813f19a206947f7864b0b821be402a87970f7a158412782510cfa38242e880670d8a1c5448f86e304d70b540a441a58032094c4eb89530f6a21042b0919323fa1e543838ff0832f00645eb8bd300d61b247f681e92276093c1288e09106e11e402a8b4e831b2f7c5ed8fb51ff210ec7fb418784020a3473841718ca2182c49940ab80ae02ac69b836702e235fc6bd826d03e220446bc8d69189a23fc0bfc8491a1d05c62f9826d102235e462680110c6e04f46b440ab818201ac02b80ab02e23ba413681f110223b9c76a8c8b0d8e04fc24188b11b8505c62f98eed04da20447738c8b004e1fc476a86c702b7213492f413f804e138a055c057018202ac09f81f104da3ed400c83670a023fdc0f4806b2276093c1288b651bc2382c2158837095209aa09fc0ab00ae0304408806b04da18040bf8cd28157030402b80ab1022192c32e806b0be60d9c0f881050a0216fc09f80270efa21343cb87a90fca056c01d8fb91bc20fbc1a3415b838e07a48b7866924b2074a09fc1050be6330466b8b651bc207a4215913b027e093c633826b106e143c2e840ab9022030402b806b0be618dc08280ab004e1df4426879701d6497c619824308f21f0c52e40ab820a336409e8cc080af00cc06081c7015609940ad80571b09056e224815b1a7201bc83b8d3506e205c44218d3f09260fdc1e591491046346a0b8cd3506ca350424087ad06de1ef441f8849020234fc68480dd04aa45fc3478d4282b7112483b803306ca065413d812990923442055c0330182071c035907704ca11240558057011a026466f81a5004e04a442191c5202904a601981c700ae112466f809900d60632055c0c120ee0994224806b06ca065c0ad88430156009c0b8884900160df422381e70a2e04a415c81870e7e452484583f71b95061e76e835d030d05c60198365038e21242bd40ab80d632246468c930d8e023c1fb80ab22920f2c0168c7282b70994224806b00660d941538027057e2124005837d094e111c39d873f0a2e04a440582b908c2056c0ac84bd02e20ebc1d6857f0abe1cb461c8556857f3b5c363873f1dae448477b42a788920d943648c89191a325424086c70f5a0dbc61c883f0eda212462f837b01c612248fe4197818241dc1328449032e210c153806b0efa1e5c00883650cd606544248e1922de386a153c365032a09a66618a4d109231a20cbc449032e01ac3be87bd0f2e220c0088561032a093c00880270e7e3f1c235901d187200840dd8259877611e49188698832f0654134418d9106405a094c7bd0f52110c21040c1818204a449c8f1682733dac00c8cb1076e009c0dd8699000e24044588de88253030483b829f1d5e3c546a3801904ca3c64224806d1936009c0948843143e3c7a094c4491d5e3c8478e8f1500663c6c2408c9b00fe172412782591e46374c1e5818c8237006400a8df8820b00640088cc08183030449c8eb31a6200cc75b81051d6222fc75a844900da321436380270e7e202c3f28a4b1d7a210c50f8eba820b030449c8eb300663adc6988449117e) (q (ReplayFast.packedGroup 6 0x4bc0108fcb04b204fa060c5f104161d3c3c082710205016e132803300b602fe14f80c880b70994854836500b629340ca829f013f21246ec405b832a0a7c79440599092375202bc8b11bb90156060805500b234cc02d8ec504ca1124643802707da3b0c0198ec900d63b2c04f8ecd1086015c767409f8892321c7618ecb07760fb44b78ec680b7016402a805b1d9a232c085405b80b2015406081c71d8a099422485f900b61bcc41889c50d420c8417b40918fc6074202cc05500b202447b580c11ab201ac7bf809f1ef602fc7be80c31f021a1c6b183bd0a3e1a1c7b58cb10b923e1426b8e610a4a237c6f440c39efa195c00c806b05b902fe7bd8f7f1ed6006403580c31f02033c0758107023e019c066827d03ea07cc0fb81c9017e054a066c00909521d6422882a1019a14cc0cd411f8df217043258f6b019e116c7bd8019023e078c13e81f512ca413427c411f8df200242e0801b0bce187c1e383ef0826190c8e889510966145c2878c310335041e7bf8f6b019e03ac4c785bd030e2b1a075cf6b003204fc65840cf88f2120418040c380d617e40f483f7011e3e142f687150e5643340fc84170c72180a04fc05900aa03046ac80911efe01ac40881388123016402a80911efa195c04f817b1f01027e02c805501223df432b87f11ef603046ac806b0bf207a441886871f06023c7c2809f0696398426d84d3005a2c846f488650b4e0094851834d0229024602c80551efe0d8c0488f810b860374563409188b6016402a87f11ef603042fc808f1f0a0236418814280b301540608059108602346b080911aae413c1328d5a8123210c6b081e9089207c46248d5b002201bc04789651aca0a343a68d5e811b01644218055011a030401980911f2e3dbc82780ea812301644218055011a0304035809108920fb406783cb121e45ec42687970b2a1f940618f9f197239a4455854d077606ec3ab8479049e1a644bd8df0819f1d0c82781fe8123210c04882651f1902460358265089232cc7b683ed004e4712046c83100b30d9402a80c1019e01640468d57209e35842f3810121a2058a046c449189200440378d5f02c6232c3798d61045245bc13b878f121e001a02cc0cf018200cc02a80591f3202447ca803307a602342248cb500de0d942e48f9b0796399429288491bd902460198f95089200cc65a90a111963e5c1e081f9051d0166067844900aa030408380590796243c22483ed00de45ec42680070f2e165422483ed0fca202c1e5806f00660d94424811f01ba060c0fd8a4b056202420fdcf751cbe3dc410d8de6830732dc6578cbb0a26318a08fc0c31f3e32e4222813e80b3041c37980cf0892030402a822904ee243c465806f06ca016400881e70b2a3e7c2a68849084d016622488cb00de32e465d81e9164201646314107819e015406090a908920fb403781071f5a3ddc65e80571f45041e22483ed023e009c42685830b92202c3f28a4b1ee1033e0198055019e03ae1328f88819f0d9402a80c104ca11246ad8f8f196601ac0678f8d01d6232c3c18f6d1f16398c2408a5a81d7099419f40cf84ca1124659836523023e443c18e6314e23e2a055c84d1865015e240813e80ab03040e380570156015469b8ee500d603ac32581071dce17b441886870a3e3b547748eeb03f60fdc04f8e47005a422427d8c8b001a230c25181d704c6033a083c64b1dca34dc2f688311daa041c2e080090df211e477485c91dde1c54155891f0dc6060c28b82b9210e118c12788010cfa1f6c35f88ab0292322a083c8310bda01ac0e381fb0e2a063476a8eeb07ee17b4774810703ae322c36382ca83af019c35d8148831b192c15141079dd21c5476a8eeb07ee17b46e188c310ce120c09f8951005a322c28b872b1c8e4264155835d04060c7a075c05700aa030469b806b01d63b9c32b81071dd20f1476a9207079211e42e48eef09c2061c7238a5b1915041e02a805701d63b9c34385c700aa015c06081c701563b940fd86870e2a14e424c83c881d7015c02a80c11a6e041c0758ed51dda12040358ee90b923bbc328818719161b1c09f410780aa015c06080ab08b63bb477281c71dd607ec0a18ed509020fdc083851705560d7437582b905aa1a6c385824f0456156441b41438e2a17b43288363112e0d2c2df814309d2102c4df86450b0903ae1b185c301ba046202ac0ab00ae030402a80eb031a35e429c83c90bba068c23c8d0f1ad209441de8c4d00fe35ea0c6cd7700de06346be88311ad200641008a34831b19740378ac9159a1b240f488311ad2006419783f70f3244ec23c87c31a1d03ae02b80551afe03040558d7700de03ac6bc92071af60da412985c91b0213846918581131e3132075c05700aa35fc12980c1015635dc03780eb227607a46be8d7f1af628d43288187078a31344518d6881d700640088d690ece313205ccd690046170c255406580460cf202ac0ab00ae030402a80eb017206344c785b7106206341de8fb50032006c32585ed00d6090c00486f9041e1c5413e86e3078e01940eb420f8df2002400c864b04490636418865d00d606347fa8fb719aa1a1c01381fd8ff200ea0c6c831020a17b4035818d06d214e41e4851f08f219b410782ab027e336c0478cd6831b04140358cd31f6a04fc41a823e81731b2405c83bd131e41dc7fa818d0b7a) (ReplayFast.packedGroup 6 0x52410281731fde0914131813701fa3a0423c802d23b24844069c3ef128d02260118043053e041401a805d1bae022400c88611e4d0226011804300ba375c00e8f3701123c9c0f581071ca90226011804300ba21846eb405d80ba01ac1628af680bb3cdc79d806d09d600b428e8b6321a6094400a89530b92202c3fe9245222e0f7c27a847f0832234201ac1050046010c02a829f1e8600d470a805d003221847df405d820a01540118043053e3d0c7fe80351c2a21847df805d005a3a3480281371ffa07241228205201d01767a1806b1fe645ec39f88490f2e1ea43de880b0fca16ec2de8b4d0ac2402c127825311b6403c2e782e905fe0bec3fa403584a200540358ff31ffa2fec5fc803509d600b402e8fbf0906254c084880b0fca146428d8461145a0f841f884f701ae164c2e480e680bb01ac275802d1d1a034c0a08251002a007c89d85fb03c62ae42088c3b00ba0222082c13900aa008c021829f0186041466988851e71041609c80550046010c14f810b018604fc008810502160d8c4248c66827f1474036813f004e079c39f8735213e44943d4885b10161ff420b911707ba13d42a28153058a15d418c838317d1054e03680270e7e202c88b851d0ffa0f742a2912509ea427c20e841903ce216c8698b630faa44dc40681430a8a079c3de879700da220c2b0823709221c4c53741438a3a1b4c36a83130d2215a209fcc9f18ce01b42d88cdb10f2065c0168cd718f209f455c87af044e204a09cc0550046010c14f810b01863ff470a8cdd004e01b40088f430e7e1f9440581e70f7a1e5c44185950ac2403c805824f0bca236c2e888611092173c1598fbf0b7a0ba40fb87030fe9030e7f98cd101863cda096c027021f01ac06f410b8216043c094c06d002a19ac08e8c9e821f01b434e8cdc821700547f98cd11e6e009c03585fe820f01b4016917d0e7e1e5c3de880b0ac205a41f1911681c3094400a860b074d010e02180e1020717bc071c5370c9a096c93740e19022016c01180550fe2038407188b11bae030c63340ab9bae383c633806b058a07a405540e391623852070c10504a2038c2f487850a2e040c083806319a63ce4013806b0871018e1288483052e30cc84388010eda424416287db01c21af40318c9e820f094479384cd198201ac486824082073ff47df8f4319ba0a5c035843c81c7094406981050c3a19bc89780cd890617bc61940ab804e4842041c08311dd016e10585910e9e1e040e688e08087015401180cd0156139c02d83bd020e041408182530cde14dc46f825300860ae416281591e7a375c0ae848d02ca1834071404384a641cc02187b9091a414c707810f1bad041e202853706620cd42ce8175062902ae408802300aa03343f8805b06ce041408385e90f0a145c05582531092042c08f82c5099a327c236807f1e75047e129848b210e12146fc410b9e7215ac66940ab86ce3fe47dd8cd91e7e212452e80270155041e02a8023019a1fc402d81030046015445882530cde041430e8041096e120402182b9058a3cf46eb86ed0f9e27c428b88b502b1010e12990730d361ef440a86ed0ed61f8c2cc861101c2010c66b410399b2009c8038cd91e7e004403580eb858a07a4908403d8416164447081e3007903360118055019a03ac064c5f7019103ae7fa820b11c2204415c8170819b20443f880cd11ce3edc66092430fe5033622d87f1020a16a42fb8fbb062238440108169083e0a6c10586470b360554164863280b7403c802805b1e8601ac129854d1022337202dc05b200903261e7853705361644041c08302a9016e1298367131e337400881bb174228ea01ec2b9115d008e01e802300aa016c1328d671ab61124624801100de03240198d5d223e243c1e581628193356c22480331aba01546b3911f02c60324487402380b601ac01e803304ca11240668f95196a008c7b783bb004e00440dd8033027e1534003869908f2093c096890112f237b2011c449006632d40118027002206ec7c4806b0a4218840f18f97082230ec1d8817d017a0222066c03d00b60334132806b01d60064081802702160eec0dd8027003204fc2a6911f0d3211e4241824f025a25e46f54103803211240358cb3196e413c65c83650db632ec3c586de81d700f402d80cd04ca01ac0758011004e041c081810ba23e3e2a083d11f1ed9040e013801100d6008c290911f03c607a42e48f8d1f22271420885c30bca1bcc7848a890c3e156408a40eb807a11248548cae819f213405f40cd80b601ac01e803300aa3e747d280cd1ef2112465f83bb0376009c00c905b027e1a641278479090604b44bc8df6819b1fc42248cbf004e00447c9802300d618842908fab03c610442e185e50c361164044405b807a016c14f8d46817f202c3f2830c80b700cc13280bf007a016c1328449053e326c78c801107550326379822904ed016e01e8055053e3c9201ec05b007a03241628365032a09942248d87189e06ec2cc8128819300f402a819504ca362a061c027002201ac3be840e807b016c132844900d600cc1b28195007a337c008866b1092385a01ec05b00aa099406182c500d6032400880270efa00f2064c19504ca11241b28ce10b92339c1348f0908922714379833a818711240358195204233a42a68011037619ac441824f0a42388481481e9204a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7a083c33907de0ed41b385cd090617bc1f480b9082e21246db809b1c7502b6035858b0f7a0d9c68282c510920d1202dc0ad00b63d4a056c7f1015a004c3f88107076a00bc1b3829f0bde17347b2810b09ba21245ce410b8fba1f843f38753210625d425e84c908d23962083cf310bee07bc2e68fe30182421408384650a2e0a6c1058083136d041e25e84c9035639ea056c36719de32a466585f70622212463740998fe2004c29d8de107de0264056903d021201ac129802f0b16415c3de81e920e60ae441e85cd088a47647f040ad8a7602b481e81071ea23cbc6538109053a3d82056c53b0be617e408381090cc604f405641098be60d9c17a90d0813337841f787f1002602640358109207a3f7c19c8cfc8213004c3f880991bc20fbc29d81e900d600bc426905724221f9412882b9107a380c1fd83608133026481e81071ebd026629d86c90bf2041c2e68f6505ea0262083cde1080e2d9429d82d3043a0b9c3858786820b35446ce84ff1b4503f662a811118b503b6035802f0b161e5c3de80ed04a641cc0d482c503d23402076cd0501d633f2058c41b076a02c2074cf8f1f1202d47b640e79486004a071c2b109b903662e58d4e81af20c45c040d388f22412066c02f1e923d4c0218ca881870d9c15e40b98672248409840b589021372055c54d205d02667b389d31ec9024e03584ea80c7172c6c3406196021a1a02accef076a3f42011c8530045014e0308baa8087106c44440238056310a00fc3671fca283405a401380aa008c0218ec51de2004c14f8eb3003e018c00e92291dca0b1428e80e904e206cc0b381f9042214b40a4905302d60f9200fc02300aa010c14f8d370026007c83b88c2803f3b147788eb300d60b14087802d1c8e014c772801f00c70ef4773401f9b860b140358b2f0c5a147423c847d0906121423f80e91daa3bb4138801f0b8a06cc1c881f907de20243d580630125014e6e18ee9245217bc3b38ed50b923bbc02987af1dce07e424181d50e8230ca031c56708320c5c34a848e8027010c0118c8b00c6004c83b8ed480c7008c02a80431de23b1414f8eb3191646f40878d368087008c02a83650066010c7698d331d9209942248ec7190e14744438849093d010e224803300460d9402182650132212414f80631a621ecc69c406380660264031806d0a3a08bc3d487bd0f4232142aa888680c7323428a812d1d69010e019802300aa0d946a28f051932009c14f8ec100d62124211873f0fca41dc2ae4035858a21cc875402380860da44248023006a018c7bd8d59053e3c5c03580431bd200541de8cb1004e079c42687390f2e1f943b490771ed602ac7c182a90c2212342f087768157193428f88d280c722c403140a58856062a031c023006a356414f8f1700d6010c6f4801500c61cec00387970bde029482a80e31f0502960f48f8102da147c7b58f830a263dfa031c0270155009601280a48087008c01a8f7d00c60a7c78b80b91ef6010c00c90771ed5010e01a802300aa3e1c6ac80431962147483b8f6b02d2030c73081372132072406c85d1048a11e48679268818701ac01689e521f647143fe8f851f020f7405dc27d2221010e28e806b170e2e2c008802703ce213412b91250f2e1ea442d880b0ffa105c20c841d222e0f7423c84f50a8a0fbc410886300863dac24083f702863e0437b82ef0ae9010e47d8042817322c4031c055004600d47be8d591f0e37a400a829f1e2e018c7bd851d017232c405d8f6b09060a5c425886d10163e041f7801b13ca398493a909901da052205dc0b90ece32c205cc51d00d60054013884d10161ff488b829718520f7423c8f6b1f060fbc2e285ea80c73c5c03180ab902232c2031cd59002a3df4013884d00c603347b540639ab201ac3be879703da010e7c0916f1efd00d601a88df008500d601180350086018c1de8c4c80c7008c02a80351b060a7c6a582c51a1e00e43da878f04a213546bd40438046015401a8d831af2010c14f8d4b058a02ac6bb851d00de018c6878d7b003a05a41f290530fee215c2e4852d03a6442c36b82150a9102ae6bc836702fe2cb40318d7d0a2e1e12021c023006a35e402a8d83053e352c16280431aee147403780631a1e00840694063858a094459690871afa11e424180b88087008c02a80351b060a7c6bc836702fe352c6268011165a35f42f4878502da145c0318d68806b00d41de80550046010c01a829f11be030c05d81291bae319c2b580111c22147c05540bb9e86337470a806b04a2153480240a58942428c2da8390811313543aa833280bb00840b4805d107a41e429e85a10aa2166a02ec5cf05d20bec1a88812806b00d40118043053e01747f48f39023a382c044801910c23ed2044c05d0046010c14f8105006a3fa40368f39058a3fd42e48ffb023a382c00d8879005a3a0c09b909924ea2ae414681c90ba6049412281b5029e1fbc0c2860906b21d6428188f480bb00d4082802300860a7c02e808900d60b1406b851d014a003405d80d382d20f9482987f703a6034c83440bb8032008c83b8df8814b1474162801b017605a41f2887920a61fdc29680a5221502ee28e801b058a38343b3811f10f217240058e11005a18b470985b70b7a36bc23c80ba81af382406b801910c23eca06bc06b058a031c00e8feb10920d8c48f8fb300ce) (ReplayFast.packedGroup 6 0x19341b480130b9600d41cb81031e8e105c2f8820b0182164410f85bf0b16116411880a3012e239201ac0130046007c2e58065005e040c7a3864d018233847e183b50fd21f8c1c583a4804b0cc4061401f8026008c012801f007200d401785cb10f240ca01cc0130046009400f8035083601ac017865d109a162c17882570fca0fbc28b8057106200e40428ced182e30547e783b507e21374028842c810b0f4c0424039805e09fa01ac035005e21342e6841b04ae147428d82f107de202c035865d0126172c0cf809f179e3f9c5e58ccf007239fc04d8399046e118204fc82d1c6500d6017806b08360bc41f782570a2e015c049803480af110405082b901b500d6035802f1062106c178884d033e173412b851b1056202c2c5865d006a00e402b82570a360bc42ca8bbd1fc239e404d83ff0732118202bc595199100e62648117139a08dc21640358e4e1c8c2618bbe803f009400980230072007c017806b109a162c3cb80570f7a172c01a903280af1f9402b800908f201847e084dd19bd01862e0864b0185015e3f280571f82405466f81e9161a137482b88e91c2d015e325882b0a7637842f983ef0b960184816401f80d6162c3de802f013e007c01ec0350b96408200fc09f00d6162c3de87a90f2e00bc32e8367007a17042f48a0d006a17341b3801f1356144201ec65d007a172c01d80df00ad027e035858b0f7a00bc42687e51016192c04f85c10df200242f3847908c646cc28b84410eba0ae4120824f0cfa143405482ab1f92137467340a992fe0aea04fc06b0b161ea43cb802f109a1f9404f803d1f8a338c19c84dd07de11e42418e1b106e1d6412780d4813f192c415865d0a7637842f983ef01860974030c1e90692466490840398026009401c802280af409422b85cd209100e61b1806b0b161ef41c9805711921e2c0b685cd01f60b1401c812f1c3d015e3cb87a9007a1ef44188bf70b8a115c2e69049058a00e42e588b11c5900f60f49140804b004c0118025007a015c5b7802f00da106c84f851d234d015e017806d000e1f6c32e8041194620c479580b101a61372020c02f00da1cd43fb873f083644ac0cf80d6807b032400940258026009414f8be6804b008c009829f16de17bc2e685cb004a10bc02b40259e5a03e47ad4023804a010401e801300c62724030806f004502664248d18804702642e685cb013e03446cd82c520e61ef4011873a813f369462c82c5070d02661c992070792237c51a80d104f60d6a030c5cb0c7a353a029c2ab0ab2102a012c01300a60a1c009804100a60264017841b04fe095c178851707de172c012802f00da106c39f806115660c7443c8d04804b00947174061805e09fc03685cb00c21a1c0fe8ab280c30dac2ef80608133004c02982870026014c2e580c91eb1014e009805300d6162c3de8797146600f4540801280a701041b4803d0026014c056863d20ee3ca404f8253130e2a2a02ac9711515014e01e80988083004c01e804100aa018c4e4806f00a61ada02dc06f0e72420c28e9245073a095a02ac04100aa016c31e8d4c80b7004c020805500b641dc054863d1a91016e31e8c4680ab0a7c6a84041a0ee004c01e805b016a00bc20d804104ae21343fe92410fca01ac55983f1033e01546778c1d183602ac21683e104a2014205ac013007a41dc02d806b0b161ef43cb8a33005e21343f28fc7202e339426e8479118e20dc010826680b700bc02d804100da02d4064c02f22f6030205ac0cd1e61016e04c805b0c7a3d1202dc05b015202b631e8ca081330a7c7a4405b8c7a3ca2020d17b175500f600987f1007a09b429b80410132016c1298785016a02b407e40b59aea04446b740ad805601640ce87e480b7173402d8da08133010406485cd1aa6016e2f7832480830104035805b0a6e1e14035802f013200bc136884d01da1f9402c40998a6e1e141368fe501d63f7a02dc58b175501661da853709ba250c23c83ef0771010602080590192016c04c85ef076a14dc3c283cf064a0fbc4a187e50fc21efc40e90730b9a0ae47b0883d02ca378a04cc26d0bde0c948cd405b8bde0c9491a40598a6e03242e68f330ca60abc2b987a308ea242c1bc818a808303242f7832503c900f63f88013007a010402c805b0cca286424080a918b60b1483987bf1335016e1b38c571ae200ac02d88490d4d016e6c881c706ce04140ce85e9186621241d44059808237841f785f300b2094c02d809918a200ac1da819d0fca250a04cc2530902497c1cd819c80b714ec0848a9a80b314ec2e681091b41010614f8d4d188e35440548d48807b1fc4009809900b600f4035858b0f7a41cc16285cb1fba112c819403d80b602643f880130082016401e8ca304a60d9c424846d00fe3d3a02cc39311ce120405490d3195a2a644cd825321221efc3d281a720e6467c10c82ed05820a542e587d280831fc402d8041007a3caa020c0130fe2026402d80ad04a60f4c1b38393007a434c79a8b5b00b23cbc20487851092145c020846d096e3754843873d13ce03942cb82ed05821bbc1fe81b9036e0fca02cc7f106ce038402c40ad807a3272054c3b504a6163c05a8481013a0a7493381bb0fca1f8425f87bf103a41cc054919e80b7016c0358099002600bc3f88367109a162c3f287bd156602b426e810720760b1412080391092)) (q (ReplayFast.packedGroup 6 0xfbc28b80571fa901f6017829f0106162c3cb87bd146601f4542841b0e7e1734043880b072627ac12780910b82192448f806702920d44381868108f226e423185170336024e2e58fdc8123106c041802f1e6202ec17840879e663f8c178825710f20fbc28b80571fcd01f6041858b005e021c20d84eb00fa3754178825710f20fbc28b80571c0d021e2758dfa810b00bc39f819f09e1020e035806d1e5101f63de879713d628cc2b24061897a017614687ee80b70ef400f4041803e0ef40208023003e004c14f88110296016c7b78f971e363e240f4841b22861c3a02dc8111552052c017873f0ffa017402d8f8c80bb1cfc8e283db1e310106009802300720a7c020805d00d601b47a2405d80ba00bc2c5873f0ffa172c04a806107ee40b2030cfcf0b2a3caa02ecfc11e8a405417587308083010402cc06b00da2f9a020c02f0b161cfc27587fd0082266c23c805900b7106c0cf809480b3172c3cb87bd0ac2093c7a391c5106e386a020c02f0b96162c3de879714663f0c20d909f0a3a01042ca8fd680833cc40208f3480a3212471c404b80b63e9201cc811003d00d62e590428057162c3cb87bd14662a02011c767003f004c011801f00320044543402386c6441c00fc01f01ce007c0099077004617e4015806d006a0da455486c30b960b1c3c480d10076399c2929154806b00d4009802b083601b4017801f0d860ed42e5828b1f2900d683b801f1552004a015c0230026007c01584e7184900ae01190770026007c01580350072012c7c488cf053e3c640358051135601746f54051923e19242f286f900121c541558479031a1b8c4b681511cc61bd43d7404b804611ec03040399eda11ec45b40358026007c83b802300562aa46128013003e008c1b385cb0f0a212428b82b101c61f8484184631f2900ae6578cb306ce00ac3c588f8805732d465d85e5005e497c42685a91935008e83b8013005e007c011806d083600ac361803508ee3dca01ad077003e004c01186c301622aa2015c41b00da00bc361802b1ee622247cb402b883601b401780b11ede17347bb802b1ef214741ef81310ffa1fec72f8741172a092c78a402b92723c540f48bc11cbe04c429f92108047007c009802b004619340128c248047007c0118cb31f1a0a7c01c40238056197483b801f00260d9c2f780230d860a7c01a85cd0b963ea401d8a0c806b01442f785cb006a3c74042806b178202e473340358b9a3c8c03589ab116237d2011ccaf1ee60a7c7b880231e2900ae83b801f0026020c0158369006a3e3c7b68f8d00963e4c02a88491bd5012e5c98b8f0d9201f41e48f1908f201ac04884dc806b00bc2f7826d0a6e12b447883cf082e10ac45b83b500b21f743f383a50b9a12f47d68fb11f5211c402a818f092e37d2015c013003e41dc041809300563e3c7b68f8d1f123e4c14e809d00aa3e447318deb172a0172015c5ef00560a7c01a8f991f2e3e7402a88b11bd900d601a8f1f00d626ac4588df0806b17342e583b5005e025c01a80870132120443580550dda1f743f087e30ea620743338133009606d455c8f2300d62d3a04ccf211f5a01ac146807a810f00bc043815b1cd500d604e8034812f3c9404b8fb100d62bea04bcfaf013a39ba015c5ef1ef23dcc7ba8f6f0dda0a7c78a806b03d200ac72f8bc1116d024e00986c91272024c7c78b8f17263db47c680e9012e3c62049c9390d92004c017836716ca378420b83ef01320ed44a187dd0fc61f9c1d285cd013613245cb8b9b1f323e5c0498f1a81371b2404d809f0cea1e0c734409f80d6440c4a1409b9ca61e0c791409996ca10ac29d89391e2a3dcc03585cd03d23ddc5e082ab0616062a041ccb30bde020c19288f8810732e465d8caf196a120404d8cbf0dda020c64d806b13560262041c5ef0b220a6c105808303c2145c15c820c81372a7455086c90c0e378464d83ef00d647740e840999162318a04bc7e3012701ac0e840859e3a07a47cf4063899224fa030c013003e0b1a028cf1b00463e5201ccf1900463e2a01ac02f1e423ebc03581e9005648443678130805701ac4f281311056145c48b8348804701ac0f48520803f00d400f8023002641dc01c805100de1adc33285cb0a3e00ac32684fb1b29014601c86b700c20ed42e58d4f0a3e03043f187491b2900e601c8063010a172c6c6802b00de014402d8d74810b01bc0e383d318a2312c4d5805d1881018e01c806100c60a7c6a6406387a60a7c02e842f1a15018614f8d48807300e435b85cb1b1a172c0378d6d00a300ac1da828b06720e741ea40398b9624e46a74035806a007c01180130072018c1b3839300a201842f484fd146901862e585cd06ce19746cd806108ae00ec59685b280c3367c596809880a3018429d8de107de1adc02885cd0b9635b46cc83fb05561f7c375881b069101462e58d948073007c00980630046171400f80130726115c51a4035803e004c14f80d8803f008c009801f006a00e4032841b00da193401782570a2e29a42e5827f0a3e37fc27d8e2c807b1a1c33982aa807300e420d806d0c9a00bc8bd87970f7a147c84f851714d203041f58dd509f6377a01cc41b00da00bc35581a2806b008c00f8013006a00bc03581030b161ef401e806b0b161e5c017884d0fca019408183c90bba11e428f80f70bae0f8201ac023003e) (q (ReplayFast.packedGroup 6 0x1734043c265053e3ce2041c6b31ff5019e86a80670da100d63598f54803b000c00e80350b9a172c3598d98800b34bc0028da280730a0c93a82090f8a04ac6a840379a5e08246aa4035803a002400180870b9a006401c808300d600644d5803705061acc93a87c5025600d201bc06b06ce172c04c8db51d3e217c36c803681331acc3f68db8812f0a0c35992750f8a04ac825408380d617bc00c84c913ca202c5dd85cd010619543278461090638ec37280b91a05020e04180c281271acc7b440918d663d92043c01d0006172c14f86b30b9a3d6a00ec01d00060994042c6b31469007600480850006021c03585ef04ca006400e8091004e024c14181b3036207e40da925f21221d0404ac62303aa004e12780128127204463c40918032056a00ec2650d660234132801d004e024414192750f8a04ac4088cd8812309940b0408b9d1a0014807401d8d0a01ac132836700320074045408d9d164034002c2830009022e2e49000810f01ac00c802d00fa0064016806b0bde09941b3801d02b600644f2880b005a03fc0358265201a43ec90b8517010e029411d401d8c9e217c00e408782d22972042c0030d66099414f920c810701ac017801913ca0d7c40585cb177600ea03ec65500f30a1403c407b890644fc3ba80be80130164004405d82d221242de824903960b6402e4009a0ee0104004407980f20934033c24f00c1018e035835f203500de2e685cb0bb240fc01b8cf880c30ae402b4037850601ea004c003001200dc03086b311ad018600186b306c6005403088491c25018600a83631092430201bc0030d6600da02ec279029100de004803706ca0174424849480bb002401b8365002a17248ae403780ba002400186b300220d9400a80371092070201bc3650b924532004c003001201846b48a350caa05141e28d4b1afa07a401b8d7700de1b0201bc285044600da030c0030d66002483b827280bb1ca40c9400980061acc00440598d66000a02bd09520b607e444e4009801241dc46b404b80da0b8a021c02d0a81008e001801f841617c491c400980061acc00490770331004e15c82468013000c004801322d641dc28e836504be452c1419275040606c409581b5003e3f8c2cb88491c09007e28e83650b923f642cb915c8027099485485788013002483b87508013000c00480130eb6235c15a91450eb619641e2920d00d61964053802d003b0d7c0bb401380061d6c83b8013033245143ad825f056a020c2f6855304e2161c1b291450eb6196401689e510820d7c3888a470af200747f191130a2e212438284851c0900761b284cb21f6145c2e491bb131e022a009c75b0026076c31240138bda154c2c390d70eb6171c1038203024206bc395843105ae1892004c1df0007004c0048bd90006002440f80128007010c167800900262d4c0048023003a012c021907700261b1c00b8003037e307c2e584d1003e37240308352803b0074021405380da0212021c0130012008c14f802f0b963c340878eb880571c5432b805308e9008e01582cf20ee00ac00980090046010c32b802f183e01b420d84fb0b961cfc18e8f07037e324428f81868087004c0048b66807301ac225402ba0ee004c0048393004600e449c8b6700863bd477e8eb900ae003400b8dc900560f6202bc41b00da00bc42680588087172c00940398046004c004907700722d9c5a9802f0b963bd4648806d0085012e009800920ee2d9a011c81120ee0a7c00980091bc20fbc196802300731b1c5b34023805e21342e587e51db60fec648401f9dea3bf47268f0d0836018a004c01f0012004c01180190cc900ae03e802a803f007c1de80390012006400f8013009641dc55b801900ae024c1a984bd0992005400c85cb008237fc02e8e768097019c00f807d00260024043804a80cf004c00f8009010e012c00c8015001a0e4c60c802b8056212202bc019150900ae0b487150bda194403381d700ae00ac0c692010311021e004801500260d8c04685c301ba021a046c013072600e41b18009002a0234043c5cd0b96016e4248e3080970064020c5cd0b963f6a00ec00d2451002602d800901ce002400f8013003a286414f881101b2172c6cd8d8710f201bc1d083a3127d0076009801f004600240208a190bda0e4c025801d00ce015c51587150ca214a41ae86e3010e061c110830b0b8e062487f40878bda063437c81d680af0b7c135404b885e27f2020c009004619940094009803e0ef4004402b85aa0d72004c02b00262dec00f829f00560104009802f004620440a5873f10161f9402b80090b963c740258f8a8013002403ec6510349002603e800908f246cc91383e080af00bc14f814b0e7e1ff47b688b71e2a106c88592410a2e14741f78f7900ae19440c3407d80fa3e8c4598fa080fb260c8ed4059833e0bc2015c05b00720104011801f00260a7c03e8059053e00bc2c587970f7a27ac519824f04a200ac043841b0b9640bc7a782f104ae21e41f7851700ae40ca043c73f0fca0e4c80b8e170b821cc4324891f2026019c0a483b30e06473c1f0402b8056021620d80848057162c4f5824f005e1cfc3f285e507261c2438c801d00561704324891f00ce052438186810fea11e41838373100e03d41d981371d2101f614f802f0106162c3cb87bd146601f47e08f2b1fa2106c178825710f2) (ReplayFast.packedGroup 6 0x452c10481b1049207e47aa81b50b72413c4b28013206e078c52783ef007100de359803500da0d9414f8f55209e40dc42f8849131e40e4714852519e100d63599018804700148f6801d000a008c317806d006a00dc002800900060a0c0d881b5229607e444985b922ee004c52783ef003225940f187ff06ca0dac2d780398c36263c320862913a900de00285a2806b001400182090b45008e00291ed004601b4002800900060d9414f803510be16ba01ac009000a0d9434285c9131e21242ad8ceb0a4a388a011c005003a18ba003c85502de0c1489188eb1411001600186b3000a001c5154005800e000c0428003001200740038023006a014401b904f00de0d9400c80050db608bc0338d2910be34aa002c019000a34bc3d68066806f0d94001801d000e008c01a8051006e147414f8d1d10920a0c01c8d0b036206d42cb40519aee34940d683808047001c004801d0032000c01180350d66014403780531b0236941b2904f0db6367c42f8da080a7000c00386b3146a008c0018009003a001c0288365209e014c42f85c91b29014e0118003001200740038035003201441b2806f00a60b8436d8029131e316a029c365013600a44c78c5680a31acc1c040358046001c00480030eb600d40288d81209e161c6cf85c1020101460118035000e00240478a2f0006161c14c8100806b000c3ad8007003a0e02011c0030d66001c0118968800f002400c800700a6001c004800300f600d432a8285049a0ae40de824f00d600bc00c8056806b007401a852b000f000c3598003001200d403c8087000e0144036801900fa3a2c808808d05061ffc28e8481021a092442583ef0b7216f480488490652384a03ed04f06ca006403e86db045e0204033c283229606c40fc806681033a9442f8ea880fb006475682832296025c0d881f90f5a019e0da801280a301b400c802d00fa00644f2880b00a2404428e9117052e11e42408e13106e09848064051803227943f2880b06ca413c8b58a4b2092217c825400780061acc0018009006a01e4043800700da4514745904f1d4a210c75480090902000c8a28e8b06ca01444c786f0800f1964364806d003200b44f2913d06be202c42081e300ce022c8048007040e1704321815e800f2fcc00c8007201a120452a91d9098a13041f787590102144c709408b803200b432c806d06be019c4f287e510160d942c38a4b007621544c7824f0a9a340c42f8cfe80cf00641428066810f01e4036803500120064001808701161acc00c829f0126396c7a0828324ea1f1409586db0121022e00c86b3010e007c7b4916b1e81021e03682b521ae1d6c2f691451cb63d0401683650aa61ce4003827921061f6c5258f651eb6081c42f83511ec205248fb8caa80f300d4004801d0032000c03d8079010e0d943598e9305060924327808b0902263c6738027019d01e604a8655005a01ac00c8079012b00b40358ff106ca014424188491c3d022e359902680f700d400e8003003e018e3598f4a806b1734011868500120074001807b006a018c04a80c702c20a0c93a87c5049206c40d9812b0b7a06d40fc80130fc6421404584810132147422f84bd0d1a1a4434b8217135a0adc1c78a168133263c8d7408b8116147442482971c210256031800300120074011807b006a0d9404a904f0132193c42f8249050644c204cc009003a008c03d8003006a018c04a809909020274141914b036207e40da809e813b0024001807b003a008c01a8063012a0264035848106ca006402886db004e263c641409981320a0c8a581b103f206d404e8483013f0c6c009c7970f52188c0098420813b0d942e4915881370d9400c8051223e120c04e409986ca3aac28e898f0016026463f409580c601ac0018009003a008c03d80350d0a006404d858d0f5a1e5c3d484df0506452c0d881f9036a025204dc64f04920a0c26c40638006002400e802300f600d40318e551e6e3d0c14192750f8a147412481b1025616f40da8f3f0b2e1f1a031c00300120074011807b006a0064031806d013e026c01380a30db61eb472e8cad1eba20fc1419275213205241a182cd0aed028e1b2898f1951027e3278249050610ca04dc0090032026c24080508137447c7b34063803a008c33f405180321cfc05f4035803200b4265805100c601ac87d8035236211e4241809b0a3a498470a409ba4c23822031c02d1e6e0efc7a14051899600b400c8365013601ac17091b1238a120c031916b013a217c028409d909238f2031c019099600b403591b10b92070c327885f00c5026e1b2802d003219fc036916b05c23d9c42f8a1f1ec501ee001914500f6058403d8003228a008c004801d06ca161c1728855049e027c035809b131e055c013809c813f4514219409d80321ce48a49083103a0fdc2e482a48137451426f407b8006008c004801d003201ec89682e504e2026c021c06b0085026e00c8f3700da010a03dc4cb005a17b42a9827105ca2154127809b00d601b403d409b8bda006487d905b0a2e06d48b982da80f70d942248849194201ec6ec4099804e111a043c6b31fe100d6170814721f50076001801d006a021c3598d92810f09942e68d78806b000c004801d006a021c017806b003201f401f408784ca0074001808304ca00748f64035800600740438099006a051401f4099803a)))) (q (q (ReplayFast.packedGroup 6 0xda40288fbb0036212466c8e1101124002028d077008600741b4805104e206c40da801b1092002c88381a70f2e1e543b5906f20e60ae416280ef053e00cc66e84cd0c563852028c00506d2441c52f8a3a808700cc14f801d06d241dc00d88491e4e327c6eb825101123cea00ec0430066007401f8e80808708e4008401d8472004400e8033053e395411c836908b6014483b801b109239c463c8daf04a23a140dd807f0776267c2468e870b823a2200ec01d0066058200ec0331d160a7c72a823906d2116c028884920ee36bc738801d10d21ef474380dd0e3a3a3200ec0331d1641dc7388369220e194c14f8e5500de1f8c3fd8ab1003900f601d8013802600f200bc0331d1a38548058cdd0052005a01ec05300b201bc326806500660044021803d00063b1476a80571de2147c4d48eeb04e2077427940578006016402980330056481c2f68eeb011e16ac777403d807a016c032801100861934001851f22be26a40da827100ba010402b405d80660da47308f81120600a441d405780de00cc02b82c50225016e032801100663dac0208df9007a3efc596851f1f7100f629c83c9007a0022021c0330082010a02cc29f0066000c00989a922be004413881b51d663c5c30a80411bad014e14f803300a62f9c79b405380a6004e0018213160a457c4d4851f06ae0a0433d822d046602dc05984250026053407940538006457c0da89a904e2084c28f8065006600440048ee51f663fb47bd805303d23fcc833907521d5015e019836906b200c480583371d0d014e413868706461c545318341022a134c35240438236230a007c00f0085014600880068097129400440399cca00cc73040218dda1234010402b805600e402580390c26000400485390555012e0008369009500ae0288039005601042098053000200241e4920709a612ea029c51f000100ae05080510072010400080090a7200aa028c03906c6170c025c0dd001100e632c817b0082179c000865905ca100c29c80390dcd01160088de8808700a4034404191be000200fc539003d006e00d800b06d2000200bc017107500ae01c82aa803f17b4015801e807f01d4001403b807619e4000403b800615b400440398cae00e424e84748073195c23a91cb0a6a01da01bc255002e462a01ac65308e900c64c78cd6805f049c29b802f07a20e241f3402f8a6e0f4409d402d8dda008200acdd7193e005472a4027a4e614d400c40218526468200fc3690ae100760198e8b0f123a1a00cc033058500560078044802700cc0c840118062000a004c135000500060008003a0ee0024002805900063c0a004c00900b2001401981188013001402c81be800f392c0198e468007000c359800512ae000c002800703023bbc1328ef900da3b8400f8ebf0012393c016801113ca45ac40587e51e26292c788884322920fdc787401186ca3b844c786c68013099477c8365228a49d41418f130f8a04ac788800b001a1b6a003c5cd002a00140018007018a004400986c700123b94645804b1de10026363801f00123ad48b58ec080131b1c03580088027004401684491dca3bc4036851d21f6017446140118aae004c36380111c8e31cc72483ab1ca10046363801f24ea0a0c3e2812b00223ad47598ec11d7a01b436d4011a3a6004425e82170a8610a41d6401180d60a0c93a87c502561b1c0088ef70d263232008c06b0d8e0042009c1a1050609242de898e800f005483b8005000617b48a290d7225a09e400980070291004e8a281a1056a004c363912d04e20b94021915a80273b547588ed70026161a00ac00504ca4752009c5c9011e2b62008c2830f8a452c0d881f9038a0ab412382b903aa42543d48027045e3262004c5c91e1a3bd41488c90800b000c0028357000a00240198a348013000c00283570006001433c80090bb2005400180050026002400883690cb617942df85f900d617342e5804100760084292805a8023007400c80110b9a0ef4666401d8cb60094035802f0b9a152c00e841b1fc21cfc18e83bd19fd005600180050026002400a80110043172c2e683bd19f1005632d8025078a01942e585cd00d600bc32d8033018e40fc821841b03d21174590910b113238c2009c003000a0d5c001801f24260026001800506ae000c00280090cf200cc02f4009800600140168013006a006400a806b001201ac33c865b006600dc2be90090a3e403480183bd19b61494709802102d2142423c807f049e1b2c43740378cb600cc0128ff0802b00d4009802d0006001400a806d0d6600cc7a08037041649348044035800600141ab8003000a004c01a806b005a196c0198fbd078a00e400883bd19b500e6019801d201100d61ab8033003e3d0200ac0230066018c0a28ff0802700b40018005006a01b400a80130afa006434286790cb600cc89e85c902ee078c28f83bd200233542928e0d004205a43ac8b690a1100de00c8072802b001400180150cb600cc34285c902ee0f147db40158006001401a80130cf20ddc00a85c900663edc01b8e0c80271a1400f8012806f12842fa8760806b000c00286850066031c011c65b0049007632d835e802700cc906400994f20a14127806111b9001600186b3000a18ec00186b3000a00fc00280030046020c0028023003a0024001803500da00dc359836500320dac74c82830ffe) (ReplayFast.packedGroup 4 0x1e443a985cd002e00a41d08397009231c46668cff23c6340a014c017053e442c1eb8f3307ee3d82013c3570cf21d2c13c800322be084c1b4800b00360f3400c814d05020074466814f0046005c21280af01e5006e059823303b201c200bc01706ae196c01583690bca147c01d83c50b7e000c111801b1092457c1098279004e07142978235138618c200ec3cd02a2006200bc0110066002413780051efe0a7c0088033001209bc0028f171d8a012c7b5845b00720da400d884912060edc02281bb01121b34154806f08f63dea002c23900220012009c23d00250016002801d053e00cc1b480031d6641dc00d88491daa322c6e18029135200fc1388ee5002601bc01b8eec800b00141289077059e010c11c80090ca60074017826d002e00cc1b488490456241c6fc8501005220ec707402f800a0944028803f005d0146019836910923852017c043000a094400b806f000a09441678043003a00cc1b4801b1092319c01480de802f00cc1b488491c110016028851f00a6014483b8043047200243298005053e00cc1b48057058a1334017801b1092005c7f9405780a2001416780430472002400e805903d200bc02b405983521e4c3ca905320de2bb40e7405780660da40188fed005201bc82d910d2129014e028826d002501460199077003a)) (q (ReplayFast.packedGroup 3 0xda483b8011220e0aa47b58f831f023dec0168f8680130024003c023007a03c43a58279050209c433c83570cb6005c14f803306d2000c8af8213001606d4006801b02f200741e6838f119a00641278517004e02dc31a80bd009e16b40e590770042001c79b80fb1dca3fb47f78e0902463eca003c033000e069c3c887970ea61fec00a806f005237e4660800f1ce1005614f8033002900a600b803306d201bc2be90691d0e00c40238e0e800f0a7c019845b1d66322c003804d1b85008600b85cd00523c4c6e78ee11e223be40108f0e8053173400b8033034e00a407d8fc91c3e339c8138055204500a63cb87fb0fc6) (q (ReplayFast.packedGroup 1 0x194c001800508e5000e004844d09a6001c29381150006084c21280cb016d001e0048035000b11e40048653004a09bc0098017003e010400280070066) (ReplayFast.packedGroup 0 0x10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32536 : (runProg 6 (evenMask 217) (s32536,get4 s32536 0) p32536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s32536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R Z7784 u116 116),(R u1 Z3 1)⟩,⟨(R u83 Z1180 83),Z5661,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u70 Z1954 70),Z6604,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7252,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u70 Z292 70),Z4052,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u83 Z1397 83),Z5869,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2144,Z6777,Z2144,Z2144⟩,⟨Z2997,Z7362,Z2997,Z2997⟩⟩,⟨⟨Z517,Z4911,Z517,Z517⟩,⟨(R u96 Z1556 96),Z6224,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),Z6877,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3193,(R Z7549 u82 82),Z3193,Z3193⟩⟩,⟨⟨(R Z748 u13 13),Z5287,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1754,Z6492,Z1754,Z1754⟩,⟨(R u112 Z2437 112),Z7143,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,Z7700,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R Z7807 u116 116),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u32 Z1219 32),Z5715,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,Z6646,Z2007,Z2007⟩,⟨Z2786,Z7271,Z2786,Z2786⟩⟩,⟨⟨Z314,Z4200,Z314,Z314⟩,⟨(R u32 Z1431 32),Z5987,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2171,Z6821,Z2171,Z2171⟩,⟨Z3035,(R Z7386 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z548,Z4981,Z548,Z548⟩,⟨(R u96 Z1601 96),Z6292,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2319 u13 13),Z7058,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7640,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z904 u17 17),Z5389,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u51 Z1784 51),(R Z6512 u116 116),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2478 112),Z7170,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3517,(R Z7720 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z160,Z3849,(R Z7836 u116 116),Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5771,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6731,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2869 119),(R Z7308 u82 82),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z374 u6 6),Z4720,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1479,Z6122,Z1479,Z1479⟩,⟨Z2193,Z6839,Z2193,Z2193⟩,⟨(R Z3100 u116 116),(R Z7511 u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z612,Z5054,Z612,Z612⟩,⟨(R u32 Z1639 32),(R Z6381 u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2350 48),(R Z7092 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z7658,Z3328,Z3328⟩⟩,⟨⟨(R u83 Z1021 83),Z5475,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1845,Z6552,Z1845,Z1845⟩,⟨(R u113 Z2553 113),(R Z7205 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,Z7741,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3875,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1343,Z5808,Z1343,Z1343⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6752,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z7344,Z2959,Z2959⟩⟩,⟨⟨(R Z483 u9 9),Z4789,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u77 Z1509 77),(R Z6180 u82 82),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2231,(R Z6857 u116 116),Z2231,Z2231⟩,⟨Z3152,(R Z7529 u82 82),Z3152,Z3152⟩⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z5198,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨(R u96 Z1658 96),Z6458,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z7123,Z2401,Z2401⟩,⟨Z3395,Z7680,Z3395,Z3395⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5610,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1899,Z6576,Z1899,Z1899⟩,⟨Z2648,Z7235,Z2648,Z2648⟩,⟨Z3637,Z7761,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,Z7789,(R u65 Z23 65)⟩,⟨(R u83 Z1186 83),Z5674,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u70 Z1960 70),Z6620,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2770,Z7257,Z2770,Z2770⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),Z4072,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R u83 Z1403 83),(R Z5930 u116 116),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2151,(R Z6796 u82 82),Z2151,Z2151⟩,⟨Z3005,Z7367,Z3005,Z3005⟩⟩,⟨⟨Z521,Z4927,Z521,Z521⟩,⟨(R u96 Z1560 96),Z6245,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2275 112),(R Z7039 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,(R (R Z7554 u82 82) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u77 Z765 77),Z5362,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1759,Z6498,Z1759,Z1759⟩,⟨(R u48 Z2462 48),Z7150,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3462,Z7705,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,Z7816,(R u1 Z90 1)⟩,⟨(R u96 Z1235 96),Z5732,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,(R Z6656 u116 116),Z2016,Z2016⟩,⟨(R u119 Z2823 119),Z7276,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z323,Z4400,Z323,Z323⟩,⟨(R u96 Z1445 96),Z5996,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2178,Z6826,Z2178,Z2178⟩,⟨(R Z3049 u115 115),Z7395,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5001,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),(R Z6358 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2331 77),Z7063,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7644,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5412,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z6526,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2482 112),Z7176,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3524,Z7725,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z164,Z3859,Z7848,Z164⟩,⟨(R (R Z1304 u73 73) u81 81),Z5782,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z6737,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),(R Z7312 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u70 Z382 70),Z4737,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1489 u13 13),Z6133,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2204,Z6843,Z2204,Z2204⟩,⟨Z3105,(R Z7515 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z617,Z5067,Z617,Z617⟩,⟨(R u96 Z1645 96),(R Z6392 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z7108,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z7664,Z3337,Z3337⟩⟩,⟨⟨Z1044,Z5495,Z1044,Z1044⟩,⟨Z1853,Z6564,Z1853,Z1853⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7209 u82 82) u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3589,Z7746,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3882,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1356,Z5813,Z1356,Z1356⟩,⟨Z2112,Z6756,Z2112,Z2112⟩,⟨(R (R Z2970 u50 50) u57 57),Z7348,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z499,Z4831,Z499,Z499⟩,⟨Z1514,Z6190,Z1514,Z1514⟩,⟨Z2237,Z6862,Z2237,Z2237⟩,⟨Z3157,(R (R Z7533 u82 82) u116 116),Z3157,Z3157⟩⟩,⟨⟨(R u77 (R u70 Z702 70) 77),Z5237,(R u77 (R u70 Z702 70) 77),(R u77 (R u70 Z702 70) 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),Z7128,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3417,Z7687,Z3417,Z3417⟩⟩,⟨⟨Z1102,Z5624,Z1102,Z1102⟩,⟨(R Z1920 u69 69),Z6581,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2713 113),Z7239,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,Z7769,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3716,Z7796,(R u1 Z38 1)⟩,⟨(R u119 (R u83 Z1192 83) 119),Z5700,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨(R u70 Z1969 70),(R Z6630 u116 116),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2776,Z7262,Z2776,Z2776⟩⟩,⟨⟨Z300,Z4152,Z300,Z300⟩,⟨Z1413,Z5962,Z1413,Z1413⟩,⟨Z2162,(R (R Z6800 u82 82) u116 116),Z2162,Z2162⟩,⟨(R u51 Z3016 51),(R Z7371 u116 116),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z531,Z4934,Z531,Z531⟩,⟨(R u32 Z1575 32),Z6258,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z7045,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3233 u55 55),(R Z7564 u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5370,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1763,Z6502,Z1763,Z1763⟩,⟨(R u48 Z2469 48),Z7155,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3489,Z7710,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,(R Z7821 u116 116),(R u1 Z103 1)⟩,⟨(R u96 Z1242 96),Z5747,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2020 119),(R Z6668 u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7281 u116 116),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z336,Z4576,Z336,Z336⟩,⟨(R u96 Z1452 96),(R Z6008 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,Z6830,Z2183,Z2183⟩,⟨Z3054,(R Z7502 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z573,Z5015,Z573,Z573⟩,⟨(R u32 Z1627 32),(R Z6366 u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2335,(R Z7083 u82 82),Z2335,Z2335⟩,⟨Z3317,Z7649,Z3317,Z3317⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5436,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1818,Z6538,Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z7180,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3540,Z7732,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z180,Z3864,Z180,Z180⟩,⟨Z1315,Z5786,Z1315,Z1315⟩,⟨(R u112 Z2070 112),Z6741,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),(R Z7319 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z404,Z4751,Z404,Z404⟩,⟨(R u77 Z1500 77),Z6140,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2217,Z6848,Z2217,Z2217⟩,⟨Z3121,(R Z7520 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u77 Z660 77),Z5078,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1649 96),Z6449,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z7115,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,Z7668,Z3351,Z3351⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5504,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1870 u116 116),Z6568,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 Z2634 51),(R Z7214 u82 82),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3615,Z7751,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3976,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1360,Z5835,Z1360,Z1360⟩,⟨(R Z2131 u73 73),Z6762,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2987,Z7353,Z2987,Z2987⟩⟩,⟨⟨Z504,Z4862,Z504,Z504⟩,⟨(R u32 Z1531 32),Z6202,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2241,Z6867,Z2241,Z2241⟩,⟨Z3179,(R Z7538 u82 82),Z3179,Z3179⟩⟩,⟨⟨(R u77 (R u70 Z706 70) 77),Z5248,(R u77 (R u70 Z706 70) 77),(R u77 (R u70 Z706 70) 77)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6469 u116 116),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z7134,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3424,(R Z7691 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u70 Z1131 70),Z5636,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1925,Z6592,Z1925,Z1925⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7243,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3658,Z7774,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3758,Z7801,(R u1 Z45 1)⟩,⟨(R u32 Z1212 32),Z5707,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1981,Z6636,Z1981,Z1981⟩,⟨Z2782,(R Z7266 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z305,Z4172,Z305,Z305⟩,⟨(R u32 Z1420 32),Z5983,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,(R Z6805 u82 82),Z2167,Z2167⟩,⟨(R Z3022 u57 57),Z7381,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R Z535 u9 9),Z4956,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1581 32),(R Z6270 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2300,Z7051,Z2300,Z2300⟩,⟨(R u119 Z3252 119),Z7635,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5379,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1773 51),Z6506,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2474 112),(R Z7161 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,Z7715,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z147,Z3831,Z7830,Z147⟩,⟨Z1254,Z5753,Z1254,Z1254⟩,⟨(R u48 Z2032 48),Z6688,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z7286,Z2840,Z2840⟩⟩,⟨⟨(R Z351 u67 67),Z4668,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1466,Z6028,Z1466,Z1466⟩,⟨Z2187,Z6834,Z2187,Z2187⟩,⟨Z3077,(R (R Z7506 u82 82) u116 116),Z3077,Z3077⟩⟩,⟨⟨Z594,Z5027,Z594,Z594⟩,⟨(R u32 Z1634 32),(R Z6373 u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u77 Z2340 77),(R Z7087 u82 82),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3323,Z7653,Z3323,Z3323⟩⟩,⟨⟨Z1003,Z5460,Z1003,Z1003⟩,⟨Z1832,(R Z6546 u116 116),Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z7186,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3557,Z7736,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z184,Z3870,Z184,Z184⟩,⟨Z1327,Z5796,Z1327,Z1327⟩,⟨(R u112 Z2076 112),Z6746,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2937 113),Z7340,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z475,Z4762,Z475,Z475⟩,⟨(R u77 Z1504 77),(R Z6148 u116 116),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2226,Z6853,Z2226,Z2226⟩,⟨Z3141,(R Z7524 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z5137,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1654 96),Z6454,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z7119,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,(R Z7675 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z1077,Z5561,Z1077,Z1077⟩,⟨(R Z1893 u33 33),Z6572,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u51 Z2638 51),Z7230,(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3620,(R Z7756 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3996,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u83 Z1388 83),Z5863,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,⟨Z2992,Z7357,Z2992,Z2992⟩⟩,⟨⟨(R Z508 u73 73),Z4874,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1546 96),(R Z6210 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),(R Z6872 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3189,(R Z7544 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z724,Z5271,Z724,Z724⟩,⟨Z1750,Z6481,Z1750,Z1750⟩,⟨(R u112 Z2433 112),Z7138,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,Z7696,Z3434,Z3434⟩⟩,⟨⟨Z1148,Z5645,Z1148,Z1148⟩,⟨Z1932,Z6597,Z1932,Z1932⟩,⟨Z2734,Z7248,Z2734,Z2734⟩,⟨Z3666,Z7779,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,(R Z7785 u116 116),(R u1 Z4 1)⟩,⟨(R u119 (R u83 Z1181 83) 119),Z5662,(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨Z1956,(R Z6606 u116 116),Z1956,Z1956⟩,⟨(R (R Z2757 u50 50) u53 53),Z7254,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u70 Z293 70),Z4056,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u83 Z1400 83),Z5870,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2145,Z6778,Z2145,Z2145⟩,⟨Z2998,Z7363,Z2998,Z2998⟩⟩,⟨⟨Z518,Z4921,Z518,Z518⟩,⟨(R u96 Z1557 96),Z6230,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2269 112),Z6881,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3202,(R Z7550 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u77 Z761 77),Z5307,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1755,Z6494,Z1755,Z1755⟩,⟨(R u48 Z2457 48),Z7144,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3455,Z7702,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3763,Z7810,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u32 Z1221 32),Z5716,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2009 119),Z6647,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2816 119),(R Z7272 u116 116),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z316,Z4212,Z316,Z316⟩,⟨(R u32 Z1432 32),Z5990,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2172,Z6822,Z2172,Z2172⟩,⟨Z3044,(R Z7387 u116 116),Z3044,Z3044⟩⟩,⟨⟨Z557,Z4984,Z557,Z557⟩,⟨(R u96 Z1602 96),(R Z6353 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,Z7059,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7641,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5409,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u51 Z1785 51),Z6514,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2479 112),Z7171,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3519,(R Z7721 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z161,Z3852,(R Z7840 u116 116),Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5779,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6732,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2870 119),(R Z7309 u82 82),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z377 u6 6),Z4732,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1481,Z6126,Z1481,Z1481⟩,⟨Z2200,Z6840,Z2200,Z2200⟩,⟨Z3101,(R Z7512 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z613,Z5056,Z613,Z613⟩,⟨(R u32 Z1642 32),(R Z6382 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),(R Z7093 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,Z7659,Z3331,Z3331⟩⟩,⟨⟨(R u83 Z1023 83),Z5478,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1846,Z6558,Z1846,Z1846⟩,⟨(R u113 Z2554 113),(R Z7206 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,(R Z7742 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3878,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1352,Z5809,Z1352,Z1352⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6753,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z7345,Z2962,Z2962⟩⟩,⟨⟨(R Z484 u9 9),Z4804,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1510,Z6185,Z1510,Z1510⟩,⟨Z2232,Z6858,Z2232,Z2232⟩,⟨Z3153,(R Z7530 u82 82),Z3153,Z3153⟩⟩,⟨⟨(R Z694 u13 13),Z5225,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),Z7125,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3397,Z7681,Z3397,Z3397⟩⟩,⟨⟨Z1095,Z5613,Z1095,Z1095⟩,⟨Z1905,(R Z6577 u116 116),Z1905,Z1905⟩,⟨(R Z2654 u50 50),Z7236,(R Z2654 u50 50),(R Z2654 u50 50)⟩,⟨Z3639,Z7766,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z3706,Z7790,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨(R u119 (R u83 Z1187 83) 119),Z5679,(R u119 (R u83 Z1187 83) 119),(R u119 (R u83 Z1187 83) 119)⟩,⟨(R u70 Z1963 70),Z6624,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2771,Z7258,Z2771,Z2771⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z4100,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u83 Z1404 83),Z5946,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2153,(R Z6797 u82 82),Z2153,Z2153⟩,⟨Z3006,Z7368,Z3006,Z3006⟩⟩,⟨⟨Z522,Z4928,Z522,Z522⟩,⟨(R u96 Z1561 96),Z6246,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2279 112),Z7041,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3210,(R (R Z7555 u82 82) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z775,Z5363,Z775,Z775⟩,⟨Z1760,Z6499,Z1760,Z1760⟩,⟨(R u48 Z2464 48),Z7151,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3463,(R Z7706 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,Z7817,(R u1 Z92 1)⟩,⟨(R u96 Z1236 96),Z5743,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2017 119),(R Z6662 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2827 119),Z7277,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z326,Z4512,Z326,Z326⟩,⟨(R u96 Z1446 96),Z5998,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,Z6827,Z2179,Z2179⟩,⟨(R Z3050 u115 115),Z7396,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5012,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),(R Z6362 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,Z7065,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7645,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u83 Z967 83),Z5414,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6532,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),Z7177,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3525,Z7726,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z165,Z3860,Z7852,Z165⟩,⟨(R (R Z1305 u73 73) u81 81),Z5783,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6738,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),(R Z7313 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u70 Z383 70),Z4740,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1497,Z6134,Z1497,Z1497⟩,⟨Z2205,Z6845,Z2205,Z2205⟩,⟨Z3108,(R (R Z7516 u82 82) u116 116),Z3108,Z3108⟩⟩,⟨⟨(R u77 Z647 77),Z5069,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1646 96),(R Z6396 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z7109,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,Z7665,Z3339,Z3339⟩⟩,⟨⟨Z1050,Z5497,Z1050,Z1050⟩,⟨(R Z1865 u116 116),Z6565,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7210 u82 82),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3594,Z7747,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1357 u82 82),Z5814,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2115,Z6757,Z2115,Z2115⟩,⟨(R (R Z2971 u50 50) u57 57),Z7350,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z500,Z4839,Z500,Z500⟩,⟨Z1519,Z6194,Z1519,Z1519⟩,⟨Z2238,(R Z6863 u116 116),Z2238,Z2238⟩,⟨Z3158,(R Z7534 u82 82),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z703 77),Z5240,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1712,Z6465,Z1712,Z1712⟩,⟨(R u48 Z2409 48),Z7129,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,Z7688,Z3418,Z3418⟩⟩,⟨⟨Z1117,Z5625,Z1117,Z1117⟩,⟨(R Z1922 u69 69),Z6584,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2714 113),Z7240,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3651,(R Z7770 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7797 u116 116),(R u1 Z39 1)⟩,⟨(R u119 (R u83 Z1193 83) 119),Z5702,(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨(R u70 Z1970 70),(R Z6632 u116 116),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2778,Z7263,Z2778,Z2778⟩⟩,⟨⟨Z302,Z4160,Z302,Z302⟩,⟨(R u32 Z1414 32),Z5966,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,(R Z6801 u82 82),Z2164,Z2164⟩,⟨(R u51 Z3017 51),Z7375,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z532,Z4935,Z532,Z532⟩,⟨(R u32 Z1576 32),Z6262,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),Z7046,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3236 u55 55),(R Z7566 u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5371,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z6503,Z1765,Z1765⟩,⟨(R u48 Z2471 48),Z7156,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3491,Z7711,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3828,(R Z7822 u116 116),(R Z113 u19 19)⟩,⟨(R u96 Z1244 96),Z5748,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2022 119),(R Z6672 u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7282 u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4584,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z6012,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2184,Z6831,Z2184,Z2184⟩,⟨Z3055,(R Z7503 u82 82),Z3055,Z3055⟩⟩,⟨⟨Z588,Z5019,Z588,Z588⟩,⟨(R u32 Z1628 32),(R Z6368 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2337 77),(R Z7084 u82 82),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3319,Z7650,Z3319,Z3319⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5453,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1821,Z6540,Z1821,Z1821⟩,⟨(R u113 Z2507 113),Z7181,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3543,Z7733,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,⟨Z1316,Z5787,Z1316,Z1316⟩,⟨(R u112 Z2071 112),(R Z6742 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z7332,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4752,Z459,Z459⟩,⟨Z1501,Z6142,Z1501,Z1501⟩,⟨Z2218,Z6849,Z2218,Z2218⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7521 u82 82),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z5105,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1650 96),Z6450,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z7116,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,Z7670,Z3352,Z3352⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5506,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1871,Z6569,Z1871,Z1871⟩,⟨(R u51 Z2635 51),Z7227,(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3616,Z7752,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3980,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1376,Z5847,Z1376,Z1376⟩,⟨(R Z2133 u73 73),(R Z6765 u82 82),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2989,Z7354,Z2989,Z2989⟩⟩,⟨⟨Z505,Z4866,Z505,Z505⟩,⟨(R u32 Z1532 32),Z6204,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,Z6868,Z2242,Z2242⟩,⟨Z3181,(R Z7539 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u70 Z714 70),Z5258,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6470 u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z7135,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,Z7692,Z3427,Z3427⟩⟩,⟨⟨(R u70 Z1137 70),Z5637,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1927,Z6593,Z1927,Z1927⟩,⟨(R u113 Z2724 113),Z7245,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3661,Z7775,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3759,(R Z7803 u116 116),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u32 Z1215 32),Z5712,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z6641,Z1990,Z1990⟩,⟨Z2783,Z7267,Z2783,Z2783⟩⟩,⟨⟨Z308,Z4184,Z308,Z308⟩,⟨(R u32 Z1424 32),Z5984,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2168,Z6818,Z2168,Z2168⟩,⟨Z3029,Z7382,Z3029,Z3029⟩⟩,⟨⟨(R Z536 u9 9),Z4957,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1582 32),(R Z6272 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2306,(R Z7054 u82 82),Z2306,Z2306⟩,⟨(R u119 Z3255 119),Z7636,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5380,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1775 51),Z6507,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2475 112),(R Z7162 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3510,Z7716,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z150,Z3842,Z7831,Z150⟩,⟨Z1255,Z5757,Z1255,Z1255⟩,⟨(R u48 Z2035 48),Z6704,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2864 u55 55),Z7290,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4680,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1471,Z6102,Z1471,Z1471⟩,⟨Z2188,Z6836,Z2188,Z2188⟩,⟨Z3078,(R Z7507 u82 82),Z3078,Z3078⟩⟩,⟨⟨Z600,Z5028,Z600,Z600⟩,⟨(R u32 Z1636 32),(R Z6374 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u77 Z2341 77),(R Z7088 u82 82),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3325,(R Z7654 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z1005,Z5463,Z1005,Z1005⟩,⟨Z1834,(R Z6548 u116 116),Z1834,Z1834⟩,⟨(R u113 Z2516 113),Z7187,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3559,Z7738,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z185,Z3871,Z185,Z185⟩,⟨Z1337,Z5799,Z1337,Z1337⟩,⟨Z2083,Z6747,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z7341,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z478,Z4765,Z478,Z478⟩,⟨Z1505,Z6164,Z1505,Z1505⟩,⟨Z2227,Z6854,Z2227,Z2227⟩,⟨Z3147,(R (R Z7525 u82 82) u116 116),Z3147,Z3147⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z5151,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1655 96),Z6455,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z7120,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3392,(R Z7676 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z1090 u81 81),Z5566,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6573,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2645,Z7231,Z2645,Z2645⟩,⟨Z3632,(R Z7757 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4008,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u83 Z1394 83),Z5864,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2138,Z6772,Z2138,Z2138⟩,⟨Z2993,Z7359,Z2993,Z2993⟩⟩,⟨⟨(R Z509 u73 73),Z4875,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1547 96),(R Z6212 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z6873 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3190,(R Z7545 u82 82),Z3190,Z3190⟩⟩,⟨⟨Z741,Z5272,Z741,Z741⟩,⟨Z1751,Z6484,Z1751,Z1751⟩,⟨(R u112 Z2434 112),(R Z7139 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3437,Z7697,Z3437,Z3437⟩⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z5646,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R Z1948 u6 6),Z6599,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2748,Z7249,Z2748,Z2748⟩,⟨Z3668,Z7780,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,(R Z7786 u116 116),(R u1 Z8 1)⟩,⟨(R u119 Z1184 119),Z5671,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u70 Z1957 70),(R Z6608 u116 116),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7255,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z4060,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u83 Z1401 83),Z5872,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2146,(R Z6794 u82 82),Z2146,Z2146⟩,⟨Z2999,(R Z7364 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z519,Z4922,Z519,Z519⟩,⟨(R u96 Z1558 96),Z6232,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2273 112),Z6882,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3206,(R Z7551 u82 82),Z3206,Z3206⟩⟩,⟨⟨(R u77 Z763 77),Z5342,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1757,Z6496,Z1757,Z1757⟩,⟨(R u48 Z2458 48),Z7145,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3456,Z7703,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,Z7811,(R u65 Z70 65)⟩,⟨(R u96 Z1229 96),Z5720,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2013 119),Z6648,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2821 119),Z7273,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z319,Z4216,Z319,Z319⟩,⟨(R u96 Z1440 96),Z5992,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,(R Z6823 u116 116),Z2176,Z2176⟩,⟨(R Z3046 u115 115),Z7390,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4985,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),(R Z6354 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,Z7060,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7642,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5410,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1787 u33 33),Z6522,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2480 112),Z7172,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3521,(R Z7722 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z162,Z3854,(R Z7841 u116 116),Z162⟩,⟨Z1281,Z5780,Z1281,Z1281⟩,⟨(R u48 Z2050 48),(R Z6734 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2876 119),(R Z7310 u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z379 u6 6),Z4734,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1484,Z6130,Z1484,Z1484⟩,⟨Z2202,Z6841,Z2202,Z2202⟩,⟨(R Z3103 u116 116),(R Z7513 u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z614,Z5057,Z614,Z614⟩,⟨(R u96 Z1643 96),(R Z6384 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),(R Z7094 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z7660,Z3333,Z3333⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5480,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1848,Z6560,Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R Z7207 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,Z7743,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3880,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1354 u82 82),Z5811,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6754,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z7346,Z2965,Z2965⟩⟩,⟨⟨Z497,Z4816,Z497,Z497⟩,⟨(R u77 Z1511 77),Z6186,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2235,Z6860,Z2235,Z2235⟩,⟨Z3155,(R Z7531 u82 82),Z3155,Z3155⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5230,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),Z7126,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3412,Z7685,Z3412,Z3412⟩⟩,⟨⟨Z1096,Z5614,Z1096,Z1096⟩,⟨Z1911,(R Z6578 u116 116),Z1911,Z1911⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7237,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3641,Z7767,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z7794,Z35⟩,⟨(R u119 Z1190 119),Z5692,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u70 Z1966 70),Z6628,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2773,(R Z7259 u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z4116,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u83 Z1406 83),Z5950,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2156,(R Z6798 u82 82),Z2156,Z2156⟩,⟨(R u51 Z3007 51),Z7369,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z529,Z4930,Z529,Z529⟩,⟨(R u32 Z1573 32),Z6250,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z7042,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,(R (R Z7556 u82 82) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z777,Z5368,Z777,Z777⟩,⟨Z1761,Z6500,Z1761,Z1761⟩,⟨(R u48 Z2465 48),(R Z7152 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3465,Z7707,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R Z7818 u116 116),(R u1 Z99 1)⟩,⟨(R u96 Z1238 96),Z5744,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2018,(R Z6664 u116 116),Z2018,Z2018⟩,⟨(R u119 Z2833 119),(R Z7278 u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z334,Z4532,Z334,Z334⟩,⟨(R u96 Z1450 96),Z6002,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2180,Z6828,Z2180,Z2180⟩,⟨(R Z3051 u115 115),Z7397,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z565,Z5013,Z565,Z565⟩,⟨(R u96 Z1607 96),(R Z6364 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,Z7066,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7646 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5416,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6534,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),Z7178,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3530,Z7730,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z178,Z3861,Z178,Z178⟩,⟨(R (R Z1306 u73 73) u81 81),Z5784,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6739,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),(R (R Z7314 u82 82) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u70 Z391 70),Z4741,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u77 Z1498 77),Z6135,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2209,Z6846,Z2209,Z2209⟩,⟨Z3109,(R Z7517 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z648 77),Z5070,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1647 96),(R Z6398 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z7111,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3340,Z7666,Z3340,Z3340⟩⟩,⟨⟨(R Z1063 u17 17),Z5498,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1866,Z6566,Z1866,Z1866⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7212 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3613,(R Z7748 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1358 u82 82),Z5815,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2121,(R Z6758 u116 116),Z2121,Z2121⟩,⟨Z2978,Z7351,Z2978,Z2978⟩⟩,⟨⟨Z501,Z4848,Z501,Z501⟩,⟨(R u32 Z1521 32),Z6196,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2239,Z6864,Z2239,Z2239⟩,⟨Z3163,(R Z7536 u82 82),Z3163,Z3163⟩⟩,⟨⟨(R u77 Z704 77),Z5241,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1723,Z6466,Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R Z7131 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3420,Z7689,Z3420,Z3420⟩⟩,⟨⟨(R Z1119 u6 6),Z5634,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1923 u69 69),Z6589,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7241,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3653,Z7771,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3735,Z7798,(R u1 Z43 1)⟩,⟨(R u32 Z1203 32),Z5704,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1971,Z6633,Z1971,Z1971⟩,⟨Z2779,Z7264,Z2779,Z2779⟩⟩,⟨⟨Z303,Z4164,Z303,Z303⟩,⟨(R u32 Z1418 32),(R Z5974 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2165,(R Z6803 u82 82),Z2165,Z2165⟩,⟨Z3018,Z7376,Z3018,Z3018⟩⟩,⟨⟨(R Z533 u9 9),Z4939,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1578 32),Z6267,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),(R Z7047 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3248 119),Z7633,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5372,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z6504,Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R Z7158 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3493,(R Z7712 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7824,Z141⟩,⟨(R u96 Z1245 96),Z5750,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2023 119),Z6680,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7284,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4620,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),Z6018,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2185,Z6832,Z2185,Z2185⟩,⟨Z3056,(R Z7504 u82 82),Z3056,Z3056⟩⟩,⟨⟨Z591,Z5022,Z591,Z591⟩,⟨(R u32 Z1629 32),(R Z6370 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2338,(R Z7085 u82 82),Z2338,Z2338⟩,⟨Z3321,Z7651,Z3321,Z3321⟩⟩,⟨⟨Z989,Z5455,Z989,Z989⟩,⟨Z1822,Z6542,Z1822,Z1822⟩,⟨(R u113 Z2508 113),(R Z7182 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3553,Z7734,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,⟨Z1317,Z5788,Z1317,Z1317⟩,⟨(R u112 Z2073 112),Z6743,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2934 113),Z7334,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,Z4758,Z471,Z471⟩,⟨(R u77 Z1502 77),Z6143,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2223,(R Z6850 u116 116),Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7522 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z5117,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1651 96),Z6452,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z7117,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z7671,Z3357,Z3357⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5507,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1873,Z6570,Z1873,Z1873⟩,⟨(R u51 Z2636 51),Z7228,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3617,Z7753,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3984,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R Z1381 u19 19),Z5857,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R Z2134 u73 73),Z6768,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2990,Z7355,Z2990,Z2990⟩⟩,⟨⟨(R Z506 u73 73),Z4867,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1533 32),Z6206,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),(R Z6869 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3182,(R (R Z7540 u82 82) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u70 Z715 70),Z5269,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6472 u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z7136,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,Z7694,Z3430,Z3430⟩⟩,⟨⟨(R u70 Z1141 70),Z5639,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1929,Z6594,Z1929,Z1929⟩,⟨(R u113 Z2725 113),Z7246,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3663,(R Z7776 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7805 u116 116),(R u65 Z63 65)⟩,⟨(R u32 Z1216 32),Z5713,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1992,Z6643,Z1992,Z1992⟩,⟨Z2784,Z7269,Z2784,Z2784⟩⟩,⟨⟨Z309,Z4188,Z309,Z309⟩,⟨(R u32 Z1426 32),Z5985,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2169,Z6819,Z2169,Z2169⟩,⟨Z3031,(R Z7383 u116 116),Z3031,Z3031⟩⟩,⟨⟨(R Z538 u9 9),Z4969,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1599 96),Z6274,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,Z7056,Z2312,Z2312⟩,⟨Z3260,(R Z7637 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5381,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1782 51),Z6508,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2476 112),Z7164,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3514,Z7717,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z158,Z3847,(R Z7834 u116 116),Z158⟩,⟨(R (R Z1275 u9 9) u17 17),Z5759,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),Z6708,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2865 u55 55),Z7291,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z353,Z4688,Z353,Z353⟩,⟨Z1475,Z6106,Z1475,Z1475⟩,⟨Z2189,Z6837,Z2189,Z2189⟩,⟨Z3081,(R Z7509 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z605,Z5051,Z605,Z605⟩,⟨(R u32 Z1637 32),(R (R Z6378 u82 82) u116 116),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2342,(R (R Z7089 u82 82) u116 116),Z2342,Z2342⟩,⟨Z3326,Z7655,Z3326,Z3326⟩⟩,⟨⟨(R Z1014 u19 19),Z5464,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1839,Z6549,Z1839,Z1839⟩,⟨(R u113 Z2518 113),(R Z7203 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3560,Z7739,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z186,Z3872,Z186,Z186⟩,⟨Z1339,Z5800,Z1339,Z1339⟩,⟨Z2084,Z6748,Z2084,Z2084⟩,⟨Z2946,Z7342,Z2946,Z2946⟩⟩,⟨⟨(R Z480 u9 9),Z4774,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u77 Z1506 77),Z6170,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2229,Z6855,Z2229,Z2229⟩,⟨Z3150,(R Z7526 u82 82),Z3150,Z3150⟩⟩,⟨⟨Z671,Z5158,Z671,Z671⟩,⟨(R u96 Z1656 96),Z6456,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z7121,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,(R Z7677 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5592,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6574,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2646,(R Z7232 u116 116),Z2646,Z2646⟩,⟨Z3633,(R Z7758 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4012,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u83 Z1395 83),Z5866,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2140,(R Z6773 u116 116),Z2140,Z2140⟩,⟨Z2994,Z7360,Z2994,Z2994⟩⟩,⟨⟨(R Z510 u73 73),Z4878,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1548 96),Z6214,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6875,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3191,(R (R Z7546 u82 82) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R Z745 u13 13),Z5275,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1752,Z6485,Z1752,Z1752⟩,⟨(R u112 Z2435 112),Z7140,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,Z7698,Z3451,Z3451⟩⟩,⟨⟨(R (R Z1174 u19 19) u55 55),Z5647,(R (R Z1174 u19 19) u55 55),(R (R Z1174 u19 19) u55 55)⟩,⟨(R Z1949 u6 6),Z6600,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z2749,Z7250,Z2749,Z2749⟩,⟨Z3670,Z7781,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3703,Z7788,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u83 Z1185 83),Z5673,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u70 Z1959 70),Z6618,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2769,Z7256,Z2769,Z2769⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),Z4064,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨Z1402,Z5887,Z1402,Z1402⟩,⟨Z2150,(R Z6795 u82 82),Z2150,Z2150⟩,⟨(R u51 Z3004 51),Z7365,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z520,Z4924,Z520,Z520⟩,⟨(R u96 Z1559 96),(R Z6238 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2274 112),Z7037,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,(R (R Z7552 u82 82) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u77 Z764 77),Z5345,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1758,Z6497,Z1758,Z1758⟩,⟨(R u48 Z2461 48),(R Z7146 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,Z7704,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,Z7815,(R u1 Z89 1)⟩,⟨(R u96 Z1232 96),Z5723,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2015 119),Z6652,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2822 119),Z7275,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z320,Z4348,Z320,Z320⟩,⟨(R u96 Z1444 96),Z5994,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2177,Z6824,Z2177,Z2177⟩,⟨(R Z3047 u115 115),Z7391,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4992,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),(R Z6356 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2328 77),(R Z7062 u116 116),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7643,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5411,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1796,Z6524,Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R Z7174 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3522,Z7724,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z163,Z3855,Z7846,Z163⟩,⟨(R (R Z1301 u73 73) u81 81),Z5781,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z6736,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2892 u116 116),(R Z7311 u82 82),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u70 Z380 70),Z4736,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1487 u13 13),Z6132,(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2203,(R Z6842 u116 116),Z2203,Z2203⟩,⟨(R Z3104 u116 116),(R Z7514 u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z616,Z5063,Z616,Z616⟩,⟨(R u96 Z1644 96),(R Z6390 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z7107,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R Z7661 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z1042,Z5494,Z1042,Z1042⟩,⟨Z1851,Z6562,Z1851,Z1851⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z7208 u82 82),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3579,Z7745,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3881,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1355 u82 82),Z5812,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2110,Z6755,Z2110,Z2110⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7347 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z498,Z4821,Z498,Z498⟩,⟨(R u77 Z1512 77),Z6188,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2236,Z6861,Z2236,Z2236⟩,⟨Z3156,(R Z7532 u82 82),Z3156,Z3156⟩⟩,⟨⟨(R Z697 u6 6),Z5235,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),Z7127,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3413,Z7686,Z3413,Z3413⟩⟩,⟨⟨Z1100,Z5618,Z1100,Z1100⟩,⟨(R Z1919 u69 69),(R Z6580 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2712 113),Z7238,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3644,Z7768,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3710,Z7795,(R u1 Z37 1)⟩,⟨(R u83 Z1191 83),Z5697,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u70 Z1968 70),(R Z6629 u116 116),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2775,Z7260,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z299 70),Z4124,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1409,Z5958,Z1409,Z1409⟩,⟨Z2159,(R Z6799 u82 82),Z2159,Z2159⟩,⟨(R u51 Z3008 51),Z7370,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z530,Z4933,Z530,Z530⟩,⟨(R u32 Z1574 32),Z6254,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),Z7044,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3232 u55 55),(R Z7559 u82 82),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5369,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1762,Z6501,Z1762,Z1762⟩,⟨(R u48 Z2467 48),Z7153,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3488,Z7709,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R Z7820 u116 116),(R u1 Z101 1)⟩,⟨(R u96 Z1241 96),Z5745,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2019 119),(R Z6666 u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7280 u116 116),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z335,Z4560,Z335,Z335⟩,⟨(R u96 Z1451 96),(R Z6006 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2182,Z6829,Z2182,Z2182⟩,⟨Z3052,(R Z7501 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z567,Z5014,Z567,Z567⟩,⟨(R u96 Z1608 96),(R Z6365 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2334 77),Z7067,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7647,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5417,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6536,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),Z7179,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3531,Z7731,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,⟨Z1307,Z5785,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6740,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2928 113),(R Z7318 u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u70 Z392 70),Z4744,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1499,Z6138,Z1499,Z1499⟩,⟨Z2214,Z6847,Z2214,Z2214⟩,⟨Z3115,(R Z7519 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z654 77),Z5075,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1648 96),(R Z6400 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R Z7112 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,(R Z7667 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5503,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1869 u116 116),Z6567,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u51 Z2633 51),(R Z7213 u82 82),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3614,Z7749,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1359 u82 82),Z5816,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2130,Z6761,Z2130,Z2130⟩,⟨Z2986,Z7352,Z2986,Z2986⟩⟩,⟨⟨Z503,Z4861,Z503,Z503⟩,⟨(R u32 Z1523 32),Z6198,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2240,Z6866,Z2240,Z2240⟩,⟨Z3164,(R Z7537 u82 82),Z3164,Z3164⟩⟩,⟨⟨(R u77 (R u70 Z705 70) 77),Z5246,(R u77 (R u70 Z705 70) 77),(R u77 (R u70 Z705 70) 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6468,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z7132,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3422,Z7690,Z3422,Z3422⟩⟩,⟨⟨(R u70 Z1129 70),Z5635,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1924,Z6591,Z1924,Z1924⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7242 u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3656,Z7773,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3756,Z7800,(R u1 Z44 1)⟩,⟨(R u32 Z1206 32),Z5706,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,Z6635,Z1977,Z1977⟩,⟨Z2781,Z7265,Z2781,Z2781⟩⟩,⟨⟨Z304,Z4168,Z304,Z304⟩,⟨(R u32 Z1419 32),Z5982,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2166,(R Z6804 u82 82),Z2166,Z2166⟩,⟨(R u51 Z3019 51),(R Z7377 u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z534 u9 9),Z4942,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1579 32),(R Z6269 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,Z7050,Z2295,Z2295⟩,⟨(R u119 Z3251 119),Z7634,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5377,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1771 51),Z6505,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2473 112),(R Z7160 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,Z7713,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z146,Z3830,Z7825,Z146⟩,⟨(R u96 Z1247 96),Z5751,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,Z6684,Z2025,Z2025⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7285,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4644,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z6020,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2186,(R Z6833 u116 116),Z2186,Z2186⟩,⟨Z3075,(R Z7505 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z593,Z5025,Z593,Z593⟩,⟨(R u32 Z1632 32),(R Z6372 u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u77 Z2339 77),(R Z7086 u82 82),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3322,Z7652,Z3322,Z3322⟩⟩,⟨⟨Z1001,Z5459,Z1001,Z1001⟩,⟨Z1828,Z6544,Z1828,Z1828⟩,⟨(R u113 Z2509 113),Z7185,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3555,(R Z7735 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z183,Z3869,Z183,Z183⟩,⟨Z1325,Z5791,Z1325,Z1325⟩,⟨(R u112 Z2074 112),Z6745,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),(R Z7337 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z472,Z4761,Z472,Z472⟩,⟨Z1503,(R Z6146 u116 116),Z1503,Z1503⟩,⟨Z2225,Z6851,Z2225,Z2225⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7523 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5128,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1653 96),Z6453,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z7118,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,(R Z7673 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z1070,Z5511,Z1070,Z1070⟩,⟨(R (R Z1892 u33 33) u53 53),Z6571,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 Z2637 51),Z7229,(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3618,(R Z7754 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3992,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1385 u19 19),Z5860,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R Z2135 u73 73),Z6769,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2991,(R Z7356 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z507 u73 73),Z4872,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1535 32),Z6208,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),(R Z6871 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3184,(R Z7543 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z716,Z5270,Z716,Z716⟩,⟨Z1749,Z6476,Z1749,Z1749⟩,⟨(R u112 Z2432 112),Z7137,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,Z7695,Z3433,Z3433⟩⟩,⟨⟨(R Z1143 u82 82),Z5644,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1930,Z6596,Z1930,Z1930⟩,⟨(R u113 Z2726 113),Z7247,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3665,Z7777,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7806 u116 116),(R u65 Z65 65)⟩,⟨(R u32 Z1218 32),Z5714,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2006 119),Z6644,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2785,Z7270,Z2785,Z2785⟩⟩,⟨⟨Z310,Z4196,Z310,Z310⟩,⟨(R u32 Z1430 32),Z5986,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z6820,Z2170,Z2170⟩,⟨Z3032,(R Z7385 u116 116),Z3032,Z3032⟩⟩,⟨⟨Z544,Z4979,Z544,Z544⟩,⟨(R u96 Z1600 96),Z6282,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2318 u13 13),Z7057,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3264,Z7638,Z3264,Z3264⟩⟩,⟨⟨Z894,Z5388,Z894,Z894⟩,⟨Z1783,(R Z6510 u116 116),Z1783,Z1783⟩,⟨(R u112 Z2477 112),Z7165,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3515,(R Z7718 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z159,Z3848,(R Z7835 u116 116),Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5760,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6712,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2866,Z7292,Z2866,Z2866⟩⟩,⟨⟨Z360,Z4712,Z360,Z360⟩,⟨Z1477,(R Z6114 u82 82),Z1477,Z1477⟩,⟨Z2191,Z6838,Z2191,Z2191⟩,⟨Z3082,(R Z7510 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z606,Z5053,Z606,Z606⟩,⟨(R u32 Z1638 32),(R (R Z6380 u82 82) u116 116),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),(R Z7090 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,Z7657,Z3327,Z3327⟩⟩,⟨⟨Z1015,Z5471,Z1015,Z1015⟩,⟨Z1843,Z6551,Z1843,Z1843⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7204 u82 82),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3561,Z7740,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z1340,Z5807,Z1340,Z1340⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6750 u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2958,Z7343,Z2958,Z2958⟩⟩,⟨⟨(R Z481 u9 9),Z4779,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u77 Z1508 77),(R Z6178 u82 82),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2230,Z6856,Z2230,Z2230⟩,⟨Z3151,(R Z7528 u82 82),Z3151,Z3151⟩⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z5164,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨(R u96 Z1657 96),Z6457,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z7122 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7679,Z3394,Z3394⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5597,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6575,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2647,Z7233,Z2647,Z2647⟩,⟨Z3635,Z7760,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z4028,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1396,Z5867,Z1396,Z1396⟩,⟨Z2143,Z6776,Z2143,Z2143⟩,⟨Z2995,Z7361,Z2995,Z2995⟩⟩,⟨⟨Z512,Z4904,Z512,Z512⟩,⟨(R u96 Z1549 96),Z6222,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6876,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3192,(R Z7547 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R Z747 u13 13),Z5278,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1753,Z6488,Z1753,Z1753⟩,⟨(R u112 Z2436 112),Z7142,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R Z7699 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u83 Z1175 83),Z5658,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R Z1950 u6 6),Z6602,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2754,(R Z7251 u116 116),Z2754,Z2754⟩,⟨Z3675,(R Z7782 u116 116),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32536 ok32536)

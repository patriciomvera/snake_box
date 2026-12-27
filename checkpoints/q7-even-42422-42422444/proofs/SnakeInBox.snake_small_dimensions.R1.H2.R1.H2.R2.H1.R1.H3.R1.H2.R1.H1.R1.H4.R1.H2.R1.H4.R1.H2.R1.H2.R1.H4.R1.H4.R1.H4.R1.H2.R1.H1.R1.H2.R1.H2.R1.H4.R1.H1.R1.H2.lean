import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s17882 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 74774038790152) (lf 1204357) (lf 1204357)) (node (lf 67624193450011) (lf 909809593067536406) (lf 67624193450011) (lf 67624193450011)) (lf 1712289) (lf 7822131141761518780444)) (node (node (lf 79724190736521) (lf 9076707888363561631756) (lf 79724190736521) (lf 79724190736521)) (node (lf 5839069255) (lf 891803990382395428) (lf 5839069255) (lf 5839069255)) (lf 1702429936701104218) (lf 6862999537914772619308)) (node (node (lf 50029859676187) (lf 891790796242894862) (lf 50029859676187) (lf 50029859676187)) (node (lf 1522266157846528083) (lf 137447141310506) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3260709) (lf 725162012774154252)) (node (node (lf 11812577420) (lf 81371645378580) (lf 11812577420) (lf 11812577420)) (lf 9150562459341049888920) (lf 3309941) (lf 17247862820))) (node (node (node (lf 110512261177481) (lf 666609713483513868) (lf 110512261177481) (lf 110512261177481)) (node (lf 8389107741) (lf 115454224138266) (lf 8389107741) (lf 8389107741)) (lf 68727060930637) (lf 8043591149838238384156)) (node (node (lf 1243039680132481045) (lf 9224038647673139658766) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 972891882211819656) (lf 111055640870948) (lf 972891882211819656) (lf 972891882211819656)) (lf 1153060609606779068) (lf 9298276000423524368428)) (node (node (lf 17044242358287) (lf 909805195021025294) (lf 17044242358287) (lf 17044242358287)) (node (lf 64327403610181) (lf 108856349327410) (lf 64327403610181) (lf 64327403610181)) (lf 3359031) (lf 725162012908371982)) (node (node (lf 7583703081) (lf 909808493555761172) (lf 7583703081) (lf 7583703081)) (lf 138003407855819) (lf 3506557) (lf 10805084210))) (node (node (node (lf 614443) (lf 747674506507878412) (lf 614443) (lf 614443)) (node (lf 4228243487) (lf 115454224187418) (lf 4228243487) (lf 4228243487)) (lf 1657395039200477232) (lf 9150566931048665137180)) (node (node (lf 30238650343447) (lf 78068681228302) (lf 30238650343447) (lf 30238650343447)) (node (lf 120960239378634) (lf 945847186716180518) (lf 120960239378634) (lf 120960239378634)) (lf 2105597) (lf 7822338320538517733428)) (node (node (lf 1319071) (lf 945833994321805326) (lf 1319071) (lf 1319071)) (node (lf 119311441748167) (lf 1107996566926999620) (lf 119311441748167) (lf 119311441748167)) (lf 3162439) (lf 1107974028549603342)) (node (node (lf 103366442524820) (lf 82465788215318) (lf 103366442524820) (lf 103366442524820)) (lf 16980353181) (lf 6862963493724590800912) (lf 630578721870413832))) (node (node (node (lf 2080514063) (lf 945832893065019404) (lf 2080514063) (lf 2080514063)) (node (lf 1548465) (lf 137447141310490) (lf 1548465) (lf 1548465)) (lf 136905775308983) (lf 8043618172535514284062)) (node (node (lf 1253401) (lf 78072573624334) (lf 1253401) (lf 1253401)) (node (lf 13893165199) (lf 891803993469665318) (lf 13893165199) (lf 13893165199)) (lf 3277077) (lf 9298140900131284402234)) (node (node (lf 1384489) (lf 747678904554307604) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 945866980207509578) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163) (lf 17247322138)) (node (node (lf 1107989974287310998) (lf 1107967979624366102) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14966972575) (lf 7379472332187444281368) (lf 74770146344968)))) (node (node (node (node (lf 10000375941) (lf 891787500258377736) (lf 10000375941) (lf 10000375941)) (node (lf 67623924883483) (lf 9224263832052555104278) (lf 67623924883483) (lf 67623924883483)) (lf 581671) (lf 9150296715071022415900)) (node (node (lf 7674638256168252850312) (lf 5534689832924518449166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 13826064583) (lf 91267250044964) (lf 13826064583) (lf 13826064583)) (lf 1144052860663316666) (lf 7822257251347178405932)) (node (node (lf 3959676955) (lf 78073110544398) (lf 3959676955) (lf 3959676955)) (node (lf 120410953392339) (lf 108859436351530) (lf 120410953392339) (lf 120410953392339)) (lf 3309863) (lf 141296639705100)) (node (node (lf 1433647) (lf 7748380189865518874644) (lf 1433647) (lf 1433647)) (lf 67626341195859) (lf 3408249) (lf 141304022384676))) (node (node (node (lf 900812294115631236) (lf 675616913275142156) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12685058221) (lf 91262283989018) (lf 12685058221) (lf 12685058221)) (lf 1639378441600868428) (lf 7600896313666168111132)) (node (node (lf 117110136283283) (lf 675618012786769934) (lf 117110136283283) (lf 117110136283283)) (node (lf 119860593524939) (lf 7785185316) (lf 119860593524939) (lf 119860593524939)) (lf 115457138711704186634616894) (lf 9297996778346138517550)) (node (node (lf 52228882915343) (lf 1107963581578117134) (lf 52228882915343) (lf 52228882915343)) (node (lf 120960776315090) (lf 108858899480626) (lf 120960776315090) (lf 120960776315090)) (lf 3375425) (lf 747686058359308302)) (node (node (lf 11879653521) (lf 909808493555908628) (lf 11879653521) (lf 11879653521)) (lf 8389369947) (lf 3473791) (lf 17247862852))) (node (node (node (lf 5167751181) (lf 909804095509135372) (lf 5167751181) (lf 5167751181)) (node (lf 12819325087) (lf 137447141097498) (lf 12819325087) (lf 12819325087)) (lf 68727597867061) (lf 7379481342685233922078)) (node (node (lf 1252030385236410391) (lf 945833992576516110) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 114912858300615) (lf 1125991174495354918) (lf 114912858300615) (lf 114912858300615)) (lf 3350935) (lf 7896161325630509187124)) (node (node (lf 29140078370853) (lf 78073111085070) (lf 29140078370853) (lf 29140078370853)) (node (lf 122609976631495) (lf 7748542346939895201862) (lf 122609976631495) (lf 122609976631495)) (lf 3539279) (lf 141297176625172)) (node (node (lf 103366442524820) (lf 891795194289274902) (lf 103366442524820) (lf 103366442524820)) (lf 6376087631) (lf 8043618164838932889616) (lf 7453124191697502322696))) (node (node (node (lf 5301854223) (lf 76970377756684) (lf 5301854223) (lf 5301854223)) (node (lf 1515681) (lf 108859436351514) (lf 1515681) (lf 1515681)) (lf 136356019486902) (lf 9371783745845017919518)) (node (node (lf 84628054252200188107210772) (lf 747675606287958030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 5436448785) (lf 945847188998209574) (lf 5436448785) (lf 5436448785)) (lf 3277079) (lf 9298122900026426048596)) (node (node (lf 12416524455) (lf 891794094777647124) (lf 12416524455) (lf 12416524455)) (lf 8120901717) (lf 3490145) (lf 108862456250394)) (node (node (lf 8120639541) (lf 747680009300525078) (lf 8120639541) (lf 8120639541)) (lf 1827037) (lf 7379517368183718068248) (lf 74774575529992)))) (node (node (node (node (lf 40133852274697) (lf 9076707886164538376200) (lf 40133852274697) (lf 40133852274697)) (node (lf 137451705696443) (lf 945838392368316438) (lf 137451705696443) (lf 137451705696443)) (lf 2040009) (lf 8043537106642709839900)) (node (node (lf 14161207443) (lf 666610812995141646) (lf 14161207443) (lf 14161207443)) (node (lf 44535120453701) (lf 108856349114404) (lf 44535120453701) (lf 44535120453701)) (lf 68727732084845) (lf 9150422824656682041388)) (node (node (lf 1286173) (lf 891790796242960398) (lf 1286173) (lf 1286173)) (node (lf 119861130461395) (lf 111057922768938) (lf 119861130461395) (lf 119861130461395)) (lf 3522857) (lf 88520081686540)) (node (node (lf 105015105872015) (lf 81367216242708) (lf 105015105872015) (lf 105015105872015)) (lf 67626072694811) (lf 3506553) (lf 141300532297770))) (node (node (node (lf 221197) (lf 76968632729612) (lf 221197) (lf 221197)) (node (lf 16980091053) (lf 945847186716147738) (lf 16980091053) (lf 16980091053)) (lf 17114734767) (lf 9150422815860589019164)) (node (node (lf 117110136283269) (lf 7748308128972945932302) (lf 117110136283269) (lf 117110136283269)) (node (lf 1679437) (lf 108859436351524) (lf 1679437) (lf 1679437)) (lf 17114816703) (lf 7822257255745224917044)) (node (node (lf 999887088878010510) (lf 891790798793261070) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 120960776315028) (lf 945866977925742642) (lf 120960776315028) (lf 120960776315028)) (lf 3506497) (lf 88520216051726)) (node (node (lf 168229171789875) (lf 9224263830953043476500) (lf 168229171789875) (lf 168229171789875)) (lf 14832853197) (lf 5829873768000938803216) (lf 111061479882826))) (node (node (node (lf 112710479093893) (lf 747674508521160716) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226783) (lf 115454224252954) (lf 12819226783) (lf 12819226783)) (lf 2023543) (lf 7822230222052832739358)) (node (node (lf 118209782161559) (lf 1125977980355690510) (lf 118209782161559) (lf 118209782161559)) (node (lf 122609439695047) (lf 1107976775717503014) (lf 122609439695047) (lf 122609439695047)) (lf 3547567) (lf 8043618185729653817398)) (node (node (lf 1368103) (lf 1125977980356427790) (lf 1368103) (lf 1368103)) (node (lf 118211661586583) (lf 945864780647383110) (lf 118211661586583) (lf 118211661586583)) (lf 3277139) (lf 141297310842902)) (node (node (lf 65424633159703) (lf 82471156924438) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 7379400274593406222360) (lf 666607513386516488))) (node (node (node (lf 113261375783055) (lf 909804095509397516) (lf 113261375783055) (lf 113261375783055)) (node (lf 2105505) (lf 111058459639834) (lf 2105505) (lf 2105505)) (lf 13872528070710125068344) (lf 8855419026968287068190)) (node (node (lf 119307280490633) (lf 7453232281387094294542) (lf 119307280490633) (lf 119307280490633)) (node (lf 14027448525) (lf 111055640870954) (lf 14027448525) (lf 14027448525)) (lf 3490073) (lf 725156514947497992)) (node (node (lf 1417261) (lf 81371645296660) (lf 1417261) (lf 1417261)) (lf 14564384969) (lf 3309933) (lf 17247862810)) (node (node (lf 12416639129) (lf 909809593067323414) (lf 12416639129) (lf 12416639129)) (lf 1810649) (lf 7896107267041817853976) (lf 747672309497905160)))) (node (node (node (node (lf 1188989886728962057) (lf 639588115719241740) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4094124061) (lf 3355738138) (lf 4094124061) (lf 4094124061)) (lf 16712081577) (lf 7379481341585722294300)) (node (node (lf 46731190542357) (lf 7748299121773691174926) (lf 46731190542357) (lf 46731190542357)) (node (lf 14564270279) (lf 7784972324) (lf 14564270279) (lf 14564270279)) (lf 114852675792889672658288700) (lf 8043744281021662281772)) (node (node (lf 121506572181645) (lf 78073110609934) (lf 121506572181645) (lf 121506572181645)) (node (lf 1744981) (lf 115455969345578) (lf 1744981) (lf 1744981)) (lf 3195187) (lf 945844441829752844)) (node (node (lf 3288719377) (lf 945837291111530516) (lf 3288719377) (lf 3288719377)) (lf 138003542139083) (lf 3244411) (lf 10805411882))) (node (node (node (lf 352271) (lf 909804095509053452) (lf 352271) (lf 352271)) (node (lf 4228341807) (lf 3355787290) (lf 4228341807) (lf 4228341807)) (lf 17047617710) (lf 8043699236229295472668)) (node (node (lf 7822230218758660702340) (lf 9224047654872394416142) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 59928551661581) (lf 91262820892710) (lf 59928551661581) (lf 59928551661581)) (lf 1056893) (lf 7822320306140008218676)) (node (node (lf 270367) (lf 7748542316153569624078) (lf 270367) (lf 270367)) (node (lf 65426781003847) (lf 1107994367903711300) (lf 65426781003847) (lf 65426781003847)) (lf 3195205) (lf 1157540562485264398)) (node (node (lf 64324987412517) (lf 9076707892761608142868) (lf 64324987412517) (lf 64324987412517)) (lf 16980353237) (lf 6862900443329807499280) (lf 137449758998636))) (node (node (node (lf 918828891648401540) (lf 76969169731596) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564849) (lf 111055641018394) (lf 1564849) (lf 1564849)) (lf 8121147447) (lf 7379517371482252951582)) (node (node (lf 963857191877664914) (lf 78069889269774) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 122609439694991) (lf 91267250290726) (lf 122609439694991) (lf 122609439694991)) (lf 3457297) (lf 9298113878533520130106)) (node (node (lf 100067236446375) (lf 675621310784782356) (lf 100067236446375) (lf 100067236446375)) (node (lf 9076798002144061571270) (lf 1107994367904022598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424599) (lf 88520753315862)) (node (node (lf 135802102669479) (lf 909809593067274262) (lf 135802102669479) (lf 135802102669479)) (lf 14967070879) (lf 7379409281792660979736) (lf 7748299118475156291592))) (node (node (node (lf 82209907356971112272592904) (lf 891789699818504204) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 178126521434181) (lf 1126015363751493658) (lf 178126521434181) (lf 178126521434181)) (lf 69827377979483) (lf 7379508369780556333096)) (node (node (lf 7969822190145161576584) (lf 9076545759876487626766) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14027432081) (lf 111055641018410) (lf 14027432081) (lf 14027432081)) (lf 3490077) (lf 88519813398536)) (node (node (lf 59926403915789) (lf 81367216193556) (lf 59926403915789) (lf 59926403915789)) (lf 16711885013) (lf 3506545) (lf 10804936740)) (node (node (lf 12416524441) (lf 1125982378402332694) (lf 12416524441) (lf 12416524441)) (lf 1777873) (lf 6641539521041959993372) (lf 74771354435592))))) (node (node (node (node (node (lf 1196164) (lf 74774575661064) (lf 1196164) (lf 1196164)) (node (lf 32439015923739) (lf 7453376400973216923670) (lf 32439015923739) (lf 32439015923739)) (lf 9445732885817342951584) (lf 7895918118056491204636)) (node (node (lf 97316511015053) (lf 9224281840953506480140) (lf 97316511015053) (lf 97316511015053)) (node (lf 1468220762757857351) (lf 909818389160312868) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1702428837122097210) (lf 7822230229749414133804)) (node (node (lf 3959660571) (lf 909805195020812302) (lf 3959660571) (lf 3959660571)) (node (lf 185823237144659) (lf 909835981346619434) (lf 185823237144659) (lf 185823237144659)) (lf 3309861) (lf 88520081489932)) (node (node (lf 103365905588364) (lf 747678904822841364) (lf 103365905588364) (lf 103365905588364)) (lf 1794139) (lf 3342709) (lf 17247928356))) (node (node (node (lf 110512261243017) (lf 666609718449569804) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685107373) (lf 7784923162) (lf 12685107373) (lf 12685107373)) (lf 68727060930605) (lf 6863008536317934354460)) (node (node (lf 1243039680132513813) (lf 675618011176157198) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1663051) (lf 108856349327396) (lf 1663051) (lf 1663051)) (lf 140754468700348) (lf 9372062976718496792620)) (node (node (lf 34636696870935) (lf 945833992576860174) (lf 34636696870935) (lf 34636696870935)) (node (lf 64327135043605) (lf 111055641018418) (lf 64327135043605) (lf 64327135043605)) (lf 3522871) (lf 88520215707662)) (node (node (lf 7583703057) (lf 81371108622356) (lf 7583703057) (lf 7583703057)) (lf 1126021967399051474) (lf 3359103) (lf 108862456250418))) (node (node (node (lf 1155085) (lf 76968632811532) (lf 1155085) (lf 1155085)) (node (lf 8523341855) (lf 7248101402) (lf 8523341855) (lf 8523341855)) (lf 13577380161132188794928) (lf 9298140883638609985564)) (node (node (lf 47830836387863) (lf 78069889187854) (lf 47830836387863) (lf 47830836387863)) (node (lf 120960239378572) (lf 91266713206822) (lf 120960239378572) (lf 120960239378572)) (lf 2105593) (lf 7822347327737772490804)) (node (node (lf 1319069) (lf 945833994858676238) (lf 1319069) (lf 1319069)) (node (lf 135804250415315) (lf 1126010965704917060) (lf 135804250415315) (lf 135804250415315)) (lf 3211591) (lf 1157560353694859278)) (node (node (lf 12617973941) (lf 747680004065935382) (lf 12617973941) (lf 12617973941)) (lf 9298154428528259072156) (lf 7379472327789397770256) (lf 5460875831733246869512))) (node (node (node (lf 3154255887) (lf 76973598916620) (lf 3154255887) (lf 3154255887)) (node (lf 1548449) (lf 909835981346619418) (lf 1548449) (lf 1548449)) (lf 140204310192311) (lf 8855274911780210950174)) (node (node (lf 13745439023113) (lf 78073110495246) (lf 13745439023113) (lf 13745439023113)) (node (lf 8191291231262545068174) (lf 7748542329347709157414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3293461) (lf 9371927876426256826426)) (node (node (lf 22542605918217) (lf 81366679240724) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777753) (lf 9076743951245441122378) (lf 1777753) (lf 1777753)) (lf 3375457) (lf 10804936730)) (node (node (lf 3825655849) (lf 747680004334469142) (lf 3825655849) (lf 3825655849)) (lf 17114587295) (lf 7379508360984463310872) (lf 891787497707880456)))) (node (node (node (node (lf 81373256810629) (lf 891787500795248648) (lf 81373256810629) (lf 81373256810629)) (node (lf 94905178124558541550600218) (lf 7748542320551616135190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 2040049) (lf 9297870667660967264284)) (node (node (lf 7674638256168252833928) (lf 666610811921399822) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 14362935495) (lf 1107976775717404708) (lf 14362935495) (lf 14362935495)) (lf 138555311210682) (lf 7896044227642150830124)) (node (node (lf 6107160603) (lf 1107963581577904142) (lf 6107160603) (lf 6107160603)) (node (lf 118211795902611) (lf 1107994367903711274) (lf 118211795902611) (lf 118211795902611)) (lf 3424553) (lf 747686058225090572)) (node (node (lf 11142112670088899641358) (lf 747678909252026388) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 67626341195803) (lf 3424633) (lf 91270270189606))) (node (node (node (lf 900812294652502148) (lf 675616917167456268) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12685058205) (lf 91264028819482) (lf 12685058205) (lf 12685058205)) (lf 1639371844329504812) (lf 7896044218846057807900)) (node (node (lf 99516071190661) (lf 675618013994729486) (lf 99516071190661) (lf 99516071190661)) (node (lf 13826097355) (lf 909835981346619428) (lf 13826097355) (lf 13826097355)) (lf 14093889002893577273406) (lf 9371783754641110941742)) (node (node (lf 52231030431771) (lf 1125977980356034574) (lf 52231030431771) (lf 52231030431771)) (node (lf 990910679573217428) (lf 108859436351538) (lf 990910679573217428) (lf 990910679573217428)) (lf 3408193) (lf 88520215838734)) (node (node (lf 16174686353) (lf 7453376399873705295892) (lf 16174686353) (lf 16174686353)) (lf 6241755165) (lf 3506559) (lf 141300532609094))) (node (node (node (lf 42333143965709) (lf 76973598867468) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819292335) (lf 4563812378) (lf 12819292335) (lf 12819292335)) (lf 66528305913909) (lf 8043564129339985739806)) (node (node (lf 1252047979033067543) (lf 78072573542414) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 14027448523) (lf 91264028917798) (lf 14027448523) (lf 14027448523)) (lf 3449251) (lf 8043735278220454035508)) (node (node (lf 160531650773029) (lf 1107963581578444814) (lf 160531650773029) (lf 160531650773029)) (node (lf 135804653068499) (lf 909835983628353606) (lf 135804653068499) (lf 135804653068499)) (lf 3162451) (lf 88520752578582)) (node (node (lf 1499191) (lf 909809593067192342) (lf 1499191) (lf 1499191)) (lf 8523604059) (lf 7822320286348798918672) (lf 639585921125171208))) (node (node (node (lf 113811198828687) (lf 891789696731332620) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105529) (lf 1126008766681628698) (lf 2105529) (lf 2105529)) (lf 139654554370230) (lf 8043699237328807100446)) (node (node (lf 84628054252200188107210760) (lf 747675606824828942) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7583965257) (lf 9076743931454231822374) (lf 7583965257) (lf 7583965257)) (lf 3293463) (lf 9298140914424935563348)) (node (node (lf 11342766217) (lf 909808493555564564) (lf 11342766217) (lf 11342766217)) (lf 5973286937) (lf 3514795) (lf 111061479538714)) (node (node (lf 3825541145) (lf 82466727870486) (lf 3825541145) (lf 3825541145)) (lf 1827033) (lf 8043618169236979400728) (lf 74769609555976)))) (node (node (node (node (lf 40134926082057) (lf 9224281838754483224584) (lf 40134926082057) (lf 40134926082057)) (node (lf 16778756283) (lf 82471157596182) (lf 16778756283) (lf 16778756283)) (lf 2039977) (lf 6862963500321660567580)) (node (node (lf 115458788458643) (lf 666610813532012558) (lf 115458788458643) (lf 115458788458643)) (node (lf 48933166964805) (lf 111055640805412) (lf 48933166964805) (lf 48933166964805)) (lf 68727732019293) (lf 9297996777246626889772)) (node (node (lf 15944730714125) (lf 909805195020877838) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661972979858) (lf 111058459639850) (lf 117661972979858) (lf 117661972979858)) (lf 3391789) (lf 88520081833996)) (node (node (lf 12819226791) (lf 81368424202260) (lf 12819226791) (lf 12819226791)) (lf 104576584825608357357895706) (lf 3539321) (lf 111061479538730))) (node (node (node (lf 352269) (lf 76969169600524) (lf 352269) (lf 352269)) (node (lf 16980091037) (lf 91267250044954) (lf 16980091037) (lf 16980091037)) (lf 16174932143) (lf 9297996768450533867548)) (node (node (lf 6641530511650192507012) (lf 675618016679084046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 59928551710789) (lf 1107994367903711268) (lf 59928551710789) (lf 59928551710789)) (lf 17114783935) (lf 8043618184630142189620)) (node (node (lf 999903581619609750) (lf 891790799330131982) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1761367) (lf 111058459639858) (lf 1761367) (lf 1761367)) (lf 3522881) (lf 141296774184974)) (node (node (lf 168229171806259) (lf 7748542319452104507412) (lf 168229171806259) (lf 168229171806259)) (lf 16980353243) (lf 6862891436130552741904) (lf 141301337915474))) (node (node (node (lf 112711552835717) (lf 7453232280287582666764) (lf 112711552835717) (lf 112711552835717)) (node (lf 466993) (lf 7248166938) (lf 466993) (lf 466993)) (lf 8523817079) (lf 7896017198347805163550)) (node (node (lf 100615985488019) (lf 747675606019506190) (lf 100615985488019) (lf 100615985488019)) (node (lf 13893198023) (lf 891803990382641190) (lf 13893198023) (lf 13893198023)) (lf 3211529) (lf 8043681238323460374586)) (node (node (lf 3691323431) (lf 9224480000436622770190) (lf 3691323431) (lf 3691323431)) (node (lf 135804116164759) (lf 945864781184254022) (lf 135804116164759) (lf 135804116164759)) (lf 3293523) (lf 88520752775190)) (node (node (lf 93696104730989123407855638) (lf 82466190950422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14967070935) (lf 8043483061248158040088) (lf 6124985639985762959368))) (node (node (node (lf 113261375897743) (lf 7453376395475658784780) (lf 113261375897743) (lf 113261375897743)) (node (lf 9445588753034933305504) (lf 1107996566926999578) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16712130777) (lf 9150566932148176764958)) (node (node (lf 6789122479188201341064) (lf 7748380186566983991310) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14027448521) (lf 115454224252970) (lf 14027448521) (lf 14027448521)) (lf 3522841) (lf 88519813054472)) (node (node (lf 24741897609229) (lf 1125981278890573844) (lf 24741897609229) (lf 24741897609229)) (lf 16711885015) (lf 3285391) (lf 10805477402)) (node (node (lf 16711622839) (lf 945838390623158294) (lf 16711622839) (lf 16711622839)) (lf 1810641) (lf 8043681219631762702360) (lf 7748380183268449107976)))) (node (node (node (node (lf 92918464454789) (lf 7453124193896525578252) (lf 92918464454789) (lf 92918464454789)) (node (lf 8389107771) (lf 4563697690) (lf 8389107771) (lf 8389107771)) (lf 16174882985) (lf 8043564128240474112028)) (node (node (lf 46732801155093) (lf 666610817424326670) (lf 46732801155093) (lf 46732801155093)) (node (lf 13490512009) (lf 135247849406500) (lf 13490512009) (lf 13490512009)) (lf 114852675792889672121417788) (lf 8855401020266358947884)) (node (node (lf 121508719730829) (lf 1107963581577969678) (lf 121508719730829) (lf 121508719730829)) (node (lf 64327135158341) (lf 115456506216490) (lf 64327135158341) (lf 64327135158341)) (lf 3277107) (lf 141296640294924)) (node (node (lf 7583703087) (lf 81371645427732) (lf 7583703087) (lf 7583703087)) (lf 122610245066955) (lf 3342715) (lf 17247862826))) (node (node (node (lf 614415) (lf 945832893064888332) (lf 614415) (lf 614415)) (node (lf 4228341791) (lf 4563746842) (lf 4228341791) (lf 4228341791)) (lf 16107815086) (lf 8043708243428550230044)) (node (node (lf 7822230220957683957892) (lf 78067741704206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100344827939109294114947084) (lf 91264028852262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1056889) (lf 8043681235024925491252)) (node (node (lf 270365) (lf 909805197302775822) (lf 270365) (lf 270365)) (node (lf 47834326425623) (lf 1126008766681628740) (lf 47834326425623) (lf 47834326425623)) (lf 3260741) (lf 78072573599758)) (node (node (lf 64324987412501) (lf 9224281845351552991252) (lf 64324987412501) (lf 64324987412501)) (lf 14832803997) (lf 7379409277394614468624) (lf 141304022384748))) (node (node (node (lf 918828892453732493) (lf 76970377691148) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564833) (lf 115454224400410) (lf 1564833) (lf 1564833)) (lf 8523800663) (lf 8043600158137004769310)) (node (node (lf 963870386017198226) (lf 891790796242845710) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 13893197967) (lf 1107976775717650470) (lf 13893197967) (lf 13893197967)) (lf 3490065) (lf 8043744288718243676218)) (node (node (lf 11678318759) (lf 7453160227091591118868) (lf 11678318759) (lf 11678318759)) (node (lf 8191327264458147414166) (lf 1107994367904088134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3539287) (lf 1125988427595989014)) (node (node (lf 135802102669463) (lf 945838390623109142) (lf 135802102669463) (lf 135802102669463)) (lf 14967038159) (lf 8043492068447412797464) (lf 74769206820872))) (node (node (node (lf 82209907429036952849072140) (lf 9224263826554996965388) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 178126521466949) (lf 7785512986) (lf 178126521466949) (lf 178126521466949)) (lf 69827377979451) (lf 7822230227550390878248)) (node (node (lf 7969822190145161560200) (lf 9224119712466432475150) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16174948497) (lf 115454224400426) (lf 16174948497) (lf 16174948497)) (lf 3178789) (lf 1125988426656464904)) (node (node (lf 90673421238059478307651596) (lf 81368424153108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14564368537) (lf 3539313) (lf 10805084196)) (node (node (lf 16711622809) (lf 891795194289471510) (lf 16711622809) (lf 16711622809)) (lf 2105561) (lf 6862900449926877265948) (lf 891787497708011528))))) (node (node (node (node (node (lf 9463472261) (lf 1125974681820938248) (lf 9463472261) (lf 9463472261)) (node (lf 67623924949035) (lf 891795196839772182) (lf 67623924949035) (lf 67623924949035)) (lf 974919) (lf 8043492070646436053020)) (node (node (lf 114908697043081) (lf 945832894810177548) (lf 114908697043081) (lf 114908697043081)) (node (lf 118211393167559) (lf 945847186716147748) (lf 118211393167559) (lf 118211393167559)) (lf 139654890217690) (lf 7379535393577343860780)) (node (node (lf 6107144219) (lf 945833992576647182) (lf 6107144219) (lf 6107144219)) (node (lf 185823505580115) (lf 945864778902454314) (lf 185823505580115) (lf 185823505580115)) (lf 3326245) (lf 141296639623180)) (node (node (lf 12617883788) (lf 747678905359712276) (lf 12617883788) (lf 12617883788)) (lf 67626206978131) (lf 3252619) (lf 141303753916452))) (node (node (node (lf 756688309946753156) (lf 675616911664529420) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12685107357) (lf 135247849357338) (lf 12685107357) (lf 12685107357)) (lf 62129722466349) (lf 7379517370382741323804)) (node (node (lf 99516071190675) (lf 675618011847245838) (lf 99516071190675) (lf 99516071190675)) (node (lf 6107537483) (lf 111055641018404) (lf 6107537483) (lf 6107537483)) (lf 2089087) (lf 7379508373079091216430)) (node (node (lf 52228882915351) (lf 78072573886478) (lf 52228882915351) (lf 52228882915351)) (node (lf 119311307530389) (lf 909835981346619442) (lf 119311307530389) (lf 119311307530389)) (lf 3506491) (lf 141296773840910)) (node (node (lf 11879702673) (lf 81371645493268) (lf 11879702673) (lf 11879702673)) (lf 1126021967399051466) (lf 3383707) (lf 141304022384690))) (node (node (node (lf 3020136461) (lf 76970377641996) (lf 3020136461) (lf 3020136461)) (node (lf 12819325111) (lf 7784972314) (lf 12819325111) (lf 12819325111)) (lf 1974481) (lf 9371927859933582409756)) (node (node (lf 47832447000599) (lf 891790796242763790) (lf 47832447000599) (lf 47832447000599)) (node (lf 1695823) (lf 91267250077734) (lf 1695823) (lf 1695823)) (lf 2105585) (lf 8043708256622689763380)) (node (node (lf 1319065) (lf 9076743918260092289038) (lf 1319065) (lf 1319065)) (node (lf 135804250415303) (lf 115455969345604) (lf 135804250415303) (lf 135804250415303)) (lf 3260743) (lf 88520618360852)) (node (node (lf 12349513876) (lf 82466190868502) (lf 12349513876) (lf 12349513876)) (lf 1826911) (lf 7379508356586416799760) (lf 639585916695986184))) (node (node (node (lf 25840603766799) (lf 1107962482066276364) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105533) (lf 945864778902454298) (lf 2105533) (lf 2105533)) (lf 139654621749462) (lf 9150422816960100646942)) (node (node (lf 31337759301653) (lf 1107963581577854990) (lf 31337759301653) (lf 31337759301653)) (node (lf 5436465169) (lf 909818391979180070) (lf 5436465169) (lf 5436465169)) (lf 3326229) (lf 9372080998813587701818)) (node (node (lf 10920724719606218145800) (lf 81367216111636) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5973401673) (lf 111058459918410) (lf 5973401673) (lf 5973401673)) (lf 3440993) (lf 17247387674)) (node (node (lf 3825655833) (lf 7305658333195195957270) (lf 3825655833) (lf 3825655833)) (lf 778321) (lf 7822230218754297856024) (lf 909801896485797896)))) (node (node (node (node (lf 1122313) (lf 9224263824355973709832) (lf 1122313) (lf 1122313)) (node (lf 12752224443) (lf 909809595349286934) (lf 12752224443) (lf 12752224443)) (lf 1974473) (lf 9371657643955939688476)) (node (node (lf 10134659219) (lf 666610812592488462) (lf 10134659219) (lf 10134659219)) (node (lf 14362984647) (lf 3355787300) (lf 14362984647) (lf 14362984647)) (lf 139654822838458) (lf 8043618180232095678508)) (node (node (lf 50031738740763) (lf 1125977980355821582) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410819158163) (lf 1126008766681628714) (lf 120410819158163) (lf 120410819158163)) (lf 3457321) (lf 88520081621004)) (node (node (lf 11879702695) (lf 747678909788897300) (lf 11879702695) (lf 11879702695)) (lf 67626072694859) (lf 3449251) (lf 10804936746))) (node (node (node (lf 900812294652559497) (lf 76968230076428) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16980091061) (lf 891803990382395418) (lf 16980091061) (lf 16980091061)) (lf 1639378441399271468) (lf 8043618171436002656284)) (node (node (lf 117108257235077) (lf 7305586271203111387150) (lf 117108257235077) (lf 117108257235077)) (node (lf 14631403723) (lf 945864778902454308) (lf 14631403723) (lf 14631403723)) (lf 14093889002893308837950) (lf 7379517383576880857140)) (node (node (lf 122606218043535) (lf 7453376396575170412558) (lf 122606218043535) (lf 122606218043535)) (node (lf 118761551708308) (lf 1107994367903711282) (lf 118761551708308) (lf 118761551708308)) (lf 3440961) (lf 141296773971982)) (node (node (lf 1378133375436881971) (lf 7748524305053594992660) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 8389369885) (lf 3539327) (lf 141300532674630))) (node (node (node (lf 86321394720901) (lf 747674506776330252) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819292319) (lf 108856349179930) (lf 12819292319) (lf 12819292319)) (lf 1675405039931916340) (lf 6862999530218191224862)) (node (node (lf 1252047979033116695) (lf 78073110413326) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 14027448519) (lf 891803990382493734) (lf 14027448519) (lf 14027448519)) (lf 3482023) (lf 8855392017465150701620)) (node (node (lf 160532187643941) (lf 1125977980356362254) (lf 160532187643941) (lf 160532187643941)) (node (lf 122609976631447) (lf 909835984165224518) (lf 122609976631447) (lf 122609976631447)) (lf 3195219) (lf 88520752660502)) (node (node (lf 30239992635415) (lf 945838390623027222) (lf 30239992635415) (lf 30239992635415)) (lf 6376054815) (lf 5829873772398985314328) (lf 639585921662042120))) (node (node (node (lf 95668115996815) (lf 909804095509250060) (lf 95668115996815) (lf 95668115996815)) (node (lf 1450145) (lf 945866977925742618) (lf 1450145) (lf 1450145)) (lf 2039929) (lf 8043708244528061857822)) (node (node (lf 84628054252200188107194376) (lf 747675608032788494) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5436416017) (lf 4563812394) (lf 5436416017) (lf 5436416017)) (lf 3326231) (lf 9298239993616737894484)) (node (node (lf 828759099802173576) (lf 945837291111399444) (lf 828759099802173576) (lf 828759099802173576)) (lf 8120901657) (lf 3539297) (lf 141300800765978)) (node (node (lf 8120639513) (lf 82467935830038) (lf 8120639513) (lf 8120639513)) (lf 2105567) (lf 7527172385566955733016) (lf 909801896485879816)))) (node (node (node (node (lf 1188989885655154697) (lf 639588114645499916) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16778772667) (lf 91262015537178) (lf 16778772667) (lf 16778772667)) (lf 1646761) (lf 8043555121041219354652)) (node (node (lf 1220629) (lf 7305577264003856629774) (lf 1220629) (lf 1220629)) (node (lf 40136939708425) (lf 115454224187428) (lf 40136939708425) (lf 40136939708425)) (lf 68727732019261) (lf 7896125292435443646508)) (node (node (lf 85837127663781805736280076) (lf 945833992576712718) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119860996235410) (lf 1107996566926999594) (lf 119860996235410) (lf 119860996235410)) (lf 3359023) (lf 891801246301208588)) (node (node (lf 11745419407) (lf 891794094777778196) (lf 11745419407) (lf 11745419407)) (lf 121510733439179) (lf 3187075) (lf 141300800765994))) (node (node (node (lf 614413) (lf 76970377560076) (lf 614413) (lf 614413)) (node (lf 9298010295745849426076) (lf 1107976775717404698) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 17114456239) (lf 9371783744745506291740)) (node (node (lf 7822122132367603810436) (lf 675618017215954958) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 59928820162629) (lf 945866977925742628) (lf 59928820162629) (lf 59928820162629)) (lf 9445881521099733975230) (lf 9150422829054728552500)) (node (node (lf 999903581619609742) (lf 9076689875064563744782) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 48934106587207) (lf 1107996566926999602) (lf 48934106587207) (lf 48934106587207)) (lf 3547567) (lf 891801246435426318)) (node (node (lf 1482805) (lf 909808495837659156) (lf 1482805) (lf 1482805)) (lf 14832853149) (lf 7379400270195359711248) (lf 17247928428))) (node (node (node (lf 774704907479523460) (lf 7748380185467472363532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96718788214909369626001440) (lf 7785037850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69827109511255) (lf 8043591150937750011934)) (node (node (lf 118209782210711) (lf 78068144439310) (lf 118209782210711) (lf 118209782210711)) (node (lf 113813078204559) (lf 945847186716393510) (lf 113813078204559) (lf 113813078204559)) (lf 3326217) (lf 8043699252721969889338)) (node (node (lf 1324087980348211239) (lf 675621309711040532) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 135804653068487) (lf 9224317901636362715206) (lf 135804653068487) (lf 135804653068487)) (lf 3342675) (lf 88520752922646)) (node (node (lf 93696104730989123407757334) (lf 82466727821334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14967070927) (lf 6641539518842936737816) (lf 666607514460258312))) (node (node (node (lf 1187857) (lf 7748524300655548481548) (lf 1187857) (lf 1187857)) (node (lf 1459212463857270853) (lf 115455969345562) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1153058410315055288) (lf 9298140884738121613342)) (node (node (lf 7969714099905612644488) (lf 747675610717143054) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14027448465) (lf 7785037866) (lf 14027448465) (lf 14027448465)) (lf 3391773) (lf 88519813136392)) (node (node (lf 59926403964965) (lf 747678904554389524) (lf 59926403964965) (lf 59926403964965)) (lf 14564384921) (lf 3457393) (lf 141304022384666)) (node (node (lf 12416622761) (lf 82470620184598) (lf 12416622761) (lf 12416622761)) (lf 2105565) (lf 6198817663272125448220) (lf 747672312719130632)))) (node (node (node (node (lf 92919001325701) (lf 666609712409772044) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094074909) (lf 108856349065242) (lf 4094074909) (lf 4094074909)) (lf 16711753897) (lf 6862999529118679597084)) (node (node (lf 46732801187861) (lf 666610817961197582) (lf 46732801187861) (lf 46732801187861)) (node (lf 14027399305) (lf 137447141097508) (lf 14027399305) (lf 14027399305)) (lf 139105067049149) (lf 9298122878036193493036)) (node (node (lf 990895282853224596) (lf 1125977980355887118) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 46734814781461) (lf 7785513002) (lf 46734814781461) (lf 46734814781461)) (lf 3309875) (lf 1107974028415385612)) (node (node (lf 3288703017) (lf 1125981278890704916) (lf 3288703017) (lf 3288703017)) (lf 138003676356819) (lf 3391869) (lf 141303753916458))) (node (node (node (lf 352283) (lf 76973061914636) (lf 352283) (lf 352283)) (node (lf 8523341883) (lf 108856349114394) (lf 8523341883) (lf 8523341883)) (lf 17047339182) (lf 8043744272225569259548)) (node (node (lf 7822230220957885309060) (lf 747675606019424270) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 114912724082829) (lf 891803990382428198) (lf 114912724082829) (lf 114912724082829)) (lf 1056881) (lf 9150485879449511854132)) (node (node (lf 270361) (lf 909805197839646734) (lf 270361) (lf 270361)) (node (lf 65426781003799) (lf 945866977925742660) (lf 65426781003799) (lf 65426781003799)) (lf 3293509) (lf 78073983500302)) (node (node (lf 64325255864357) (lf 945837292856688660) (lf 64325255864357) (lf 64325255864357)) (lf 16980353229) (lf 8043492064049366286352) (lf 1157562559697469558))) (node (node (node (lf 918828892453707908) (lf 891789696731267084) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2105535) (lf 7248314394) (lf 2105535) (lf 2105535)) (lf 140204444672215) (lf 7600896314765679738910)) (node (node (lf 963870386419859607) (lf 909805195020763150) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14966972615) (lf 7748524314949199642662) (lf 14966972615) (lf 14966972615)) (lf 3522833) (lf 8855419042361449857082)) (node (node (lf 12215189671) (lf 675621315213967380) (lf 12215189671) (lf 12215189671)) (node (lf 9076770979996205891734) (lf 1126008766682005574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473755) (lf 10804822042)) (node (node (lf 135802505322663) (lf 82470620135446) (lf 135802505322663) (lf 135802505322663)) (lf 14967038111) (lf 7379454317788934766616) (lf 747672307484540936))) (node (node (node (lf 82209907429036952849072136) (lf 909804097791148044) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1630279) (lf 91262283989028) (lf 1630279) (lf 1630279)) (lf 68727731871803) (lf 8043618178033072422952)) (node (node (lf 2080612379) (lf 78068681359374) (lf 2080612379) (lf 2080612379)) (node (lf 8855378520966094717072) (lf 7785185322) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3195173) (lf 725157614727577612)) (node (node (lf 103365905588364) (lf 891794094777729044) (lf 103365905588364) (lf 103365905588364)) (lf 14564270233) (lf 3178869) (lf 17247535140)) (node (node (lf 1531963) (lf 82470620250134) (lf 1531963) (lf 1531963)) (lf 1777825) (lf 7379409283991684235292) (lf 909801896485928968))))) (node (node (node (node (node (lf 10000343173) (lf 909801896486141960) (lf 10000343173) (lf 10000343173)) (node (lf 67623924949019) (lf 891795197376643094) (lf 67623924949019) (lf 67623924949019)) (lf 974887) (lf 8855148809891132719132)) (node (node (lf 7674638256168252850316) (lf 76973599457292) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 117661570236615) (lf 91266713174052) (lf 117661570236615) (lf 117661570236615)) (lf 139654890217658) (lf 7527109346167288709164)) (node (node (lf 50031738724379) (lf 78072573673486) (lf 50031738724379) (lf 50031738724379)) (node (lf 185823505596499) (lf 108858899480618) (lf 185823505596499) (lf 185823505596499)) (lf 3162407) (lf 88520081571852)) (node (node (lf 103365905588364) (lf 747678906567671828) (lf 103365905588364) (lf 103365905588364)) (lf 67626206978075) (lf 3375481) (lf 137449758998564))) (node (node (node (lf 900803498022609028) (lf 675616912738271244) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16980091067) (lf 137447141048346) (lf 16980091067) (lf 16980091067)) (lf 68726792233005) (lf 8043600157037493141532)) (node (node (lf 99516339626131) (lf 675618012249899022) (lf 99516339626131) (lf 99516339626131)) (node (lf 120410416455883) (lf 115454224400420) (lf 120410416455883) (lf 120410416455883)) (lf 14093889002893577470014) (lf 8043618181331607306286)) (node (node (lf 34636696870927) (lf 78073110757390) (lf 34636696870927) (lf 34636696870927)) (node (lf 121510330785941) (lf 945864778902454322) (lf 121510330785941) (lf 121510330785941)) (lf 3350935) (lf 88520215789582)) (node (node (lf 11879686289) (lf 891794094777991188) (lf 11879686289) (lf 11879686289)) (lf 6241869909) (lf 3441023) (lf 141300532297796))) (node (node (node (lf 5167620109) (lf 891789696731217932) (lf 5167620109) (lf 5167620109)) (node (lf 12819325103) (lf 135247849406490) (lf 12819325103) (lf 12819325103)) (lf 68727597867093) (lf 7379454321087469649950)) (node (node (lf 47832447049751) (lf 909805195020681230) (lf 47832447049751) (lf 47832447049751)) (node (lf 12322848423588720590862) (lf 1107976775717437478) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3318163) (lf 9298086853637220974644)) (node (node (lf 1319057) (lf 9224317870850037137422) (lf 1319057) (lf 1319057)) (node (lf 119311441649815) (lf 115456506216516) (lf 119311441649815) (lf 119311441649815)) (lf 3457357) (lf 88520618491924)) (node (node (lf 12617949332) (lf 82466727739414) (lf 12617949332) (lf 12617949332)) (lf 6376087639) (lf 7822230214356251344912) (lf 7305550239107557474312))) (node (node (node (lf 43432789811215) (lf 1125976880844193804) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515697) (lf 108858899480602) (lf 1515697) (lf 1515697)) (lf 139654621749430) (lf 9297996769550045495326)) (node (node (lf 48929945329673) (lf 1125977980355772430) (lf 48929945329673) (lf 48929945329673)) (node (lf 5436448841) (lf 945847188461338662) (lf 5436448841) (lf 5436448841)) (lf 3211543) (lf 9298113888429124780108)) (node (node (lf 11879653543) (lf 81368424071188) (lf 11879653543) (lf 11879653543)) (lf 5973401625) (lf 3473761) (lf 10805084186)) (node (node (lf 8120639543) (lf 7453232285785140805654) (lf 8120639543) (lf 8120639543)) (lf 106390194915959185433296928) (lf 7896017195049270280216) (lf 945830694041632776)))) (node (node (node (node (lf 22541666230281) (lf 7748542312855034740744) (lf 22541666230281) (lf 22541666230281)) (node (lf 137451705696443) (lf 9224281846451064619030) (lf 137451705696443) (lf 137451705696443)) (lf 1974441) (lf 7379454319987958022172)) (node (node (lf 14161191059) (lf 6124985643284297842702) (lf 14161191059) (lf 14161191059)) (node (lf 1646665) (lf 4563746852) (lf 1646665) (lf 1646665)) (lf 2072701) (lf 8855274919476792344620)) (node (node (lf 6107389979) (lf 78069889384462) (lf 6107389979) (lf 6107389979)) (node (lf 120410953375891) (lf 945866977925742634) (lf 120410953375891) (lf 120410953375891)) (lf 3506473) (lf 141296639754252)) (node (node (lf 11879702671) (lf 9076545763175022510100) (lf 11879702671) (lf 11879702671)) (lf 50033349713947) (lf 3473785) (lf 17247387690))) (node (node (node (lf 122893) (lf 747674506507796492) (lf 122893) (lf 122893)) (node (lf 12684992669) (lf 909818389160312858) (lf 12684992669) (lf 12684992669)) (lf 17114734799) (lf 8855274910680699322396)) (node (node (lf 117108525670533) (lf 7453160223793056235534) (lf 117108525670533) (lf 117108525670533)) (node (lf 14631420107) (lf 108858899480612) (lf 14631420107) (lf 14631420107)) (lf 17114816759) (lf 7379535397975390371892)) (node (node (lf 855771900802154638) (lf 7748524301755060109326) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 120960574963860) (lf 1126008766681628722) (lf 120960574963860) (lf 120960574963860)) (lf 3473729) (lf 88520215904270)) (node (node (lf 168228903354419) (lf 891794097865015316) (lf 168228903354419) (lf 168228903354419)) (lf 14832853205) (lf 7379382255796850196496) (lf 1157560357452955718))) (node (node (node (lf 112709673787525) (lf 747674507313201164) (lf 112709673787525) (lf 112709673787525)) (node (lf 17114325175) (lf 111055640870938) (lf 17114325175) (lf 17114325175)) (lf 1675407238955171892) (lf 7379508364282998194206)) (node (node (lf 87421443301523) (lf 1107963581577773070) (lf 87421443301523) (lf 87421443301523)) (node (lf 114912858267791) (lf 945847186716246054) (lf 114912858267791) (lf 114912858267791)) (lf 3514795) (lf 9298113875234985246772)) (node (node (lf 160532187676709) (lf 1107963581578510350) (lf 160532187676709) (lf 160532187676709)) (node (lf 135804116164807) (lf 9076707920249398837318) (lf 135804116164807) (lf 135804116164807)) (lf 3227987) (lf 88520752709654)) (node (node (lf 65424633258007) (lf 82470620053526) (lf 65424633258007) (lf 65424633258007)) (lf 6375989279) (lf 6862891440528599253016) (lf 9076437670186895654920))) (node (node (node (lf 113260302041231) (lf 945832893065084940) (lf 113260302041231) (lf 113260302041231)) (node (lf 2105521) (lf 111057922768922) (lf 2105521) (lf 2105521)) (lf 13872528070710259286072) (lf 8043744273325080887326)) (node (node (lf 119307280507017) (lf 7305658328797149446158) (lf 119307280507017) (lf 119307280507017)) (node (lf 7583965201) (lf 108856349179946) (lf 7583965201) (lf 7583965201)) (lf 3424537) (lf 9298276023513268551766)) (node (node (lf 3959791659) (lf 81371108425748) (lf 3959791659) (lf 3959791659)) (lf 14564384981) (lf 3244397) (lf 115459526115354)) (node (node (lf 12416639157) (lf 891795194289405974) (lf 12416639157) (lf 12416639157)) (lf 1826977) (lf 7822320290746845429784) (lf 747672307753074696)))) (node (node (node (node (lf 1188989886728896521) (lf 639588115316588556) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1548349) (lf 2818867226) (lf 1548349) (lf 1548349)) (lf 16712081609) (lf 6715398554930970476572)) (node (node (lf 29139004497941) (lf 7453151216593801478158) (lf 29139004497941) (lf 29139004497941)) (node (lf 14027399367) (lf 7248101412) (lf 14027399367) (lf 14027399367)) (lf 68727329366109) (lf 7896161321232462676012)) (node (node (lf 103914386137229) (lf 78072573739022) (lf 103914386137229) (lf 103914386137229)) (node (lf 119861130453138) (lf 1126010965704917034) (lf 119861130453138) (lf 119861130453138)) (lf 3162419) (lf 909815644810723340)) (node (node (lf 855780697969049742) (lf 909808493555695636) (lf 855780697969049742) (lf 855780697969049742)) (lf 138003542139091) (lf 3219847) (lf 141301337702442))) (node (node (node (lf 221199) (lf 891789696731136012) (lf 221199) (lf 221199)) (node (lf 4228341815) (lf 1125991174495322138) (lf 4228341815) (lf 4228341815)) (lf 17047617742) (lf 8043681221830785957916)) (node (node (lf 7822230220957885309074) (lf 9076473702282449567758) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 59929625468997) (lf 1107996566926999588) (lf 59929625468997) (lf 59929625468997)) (lf 1056895) (lf 9297996781644673400884)) (node (node (lf 1318945) (lf 9224263827654508593166) (lf 1318945) (lf 1318945)) (node (lf 52232641470535) (lf 108859436351556) (lf 52232641470535) (lf 52232641470535)) (lf 3178821) (lf 945844441963970574)) (node (node (lf 29140480991253) (lf 909808496374530068) (lf 29140480991253) (lf 29140480991253)) (lf 14832804045) (lf 8043483056850111528976) (lf 141303753916524))) (node (node (node (lf 918820095555379332) (lf 747674511205515276) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564861) (lf 108856349327386) (lf 1564861) (lf 1564861)) (lf 8121147479) (lf 6863008537417445982238)) (node (node (lf 819742003801809042) (lf 78068681310222) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 14966972619) (lf 91266713419814) (lf 14966972619) (lf 14966972619)) (lf 3440913) (lf 8043708259921224646714)) (node (node (lf 100617059377319) (lf 675621310382129172) (lf 100617059377319) (lf 100617059377319)) (node (lf 135804116066455) (lf 108859436662854) (lf 135804116066455) (lf 135804116066455)) (lf 3359063) (lf 88520753250326)) (node (node (lf 101717107859607) (lf 891795194289356822) (lf 101717107859607) (lf 101717107859607)) (lf 17114587355) (lf 6862900447727854010392) (lf 7453151213295266594824))) (node (node (node (lf 44533509398537) (lf 891789699281633292) (lf 44533509398537) (lf 44533509398537)) (node (lf 178125984563269) (lf 115456506216474) (lf 178125984563269) (lf 178125984563269)) (lf 2056315) (lf 9371927861033094037534)) (node (node (lf 7969822190145161576596) (lf 747675611254013966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14027432137) (lf 108856349327402) (lf 14027432137) (lf 14027432137)) (lf 3473693) (lf 88519813185544)) (node (node (lf 59926403964941) (lf 81366679322644) (lf 59926403964941) (lf 59926403964941)) (lf 14564368585) (lf 3482023) (lf 17247322148)) (node (node (lf 12416622745) (lf 82471157055510) (lf 12416622745) (lf 12416622745)) (lf 1810593) (lf 6420178592157042720796) (lf 74770146476040)))) (node (node (node (node (lf 92919001391241) (lf 6124985642184786214924) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094009373) (lf 111055640756250) (lf 4094009373) (lf 4094009373)) (lf 136355549610152) (lf 7379508363183486566428)) (node (node (lf 1243022086335823893) (lf 9076464695083194810382) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 14564270217) (lf 108856349179940) (lf 14564270217) (lf 14564270217)) (lf 140754468946140) (lf 9371909854331165917228)) (node (node (lf 990895282853224588) (lf 891790796243107854) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 64327135158293) (lf 135247850012714) (lf 64327135158293) (lf 64327135158293)) (lf 3326259) (lf 725160913396727822)) (node (node (lf 3288670225) (lf 891794094777843732) (lf 3288670225) (lf 3288670225)) (lf 138003676356811) (lf 3416479) (lf 141304022384682))) (node (node (node (lf 614427) (lf 76973598785548) (lf 614427) (lf 614427)) (node (lf 4228309023) (lf 111055640805402) (lf 4228309023) (lf 4228309023)) (lf 1974385) (lf 8855419025868775440412)) (node (node (lf 1237015) (lf 78068144357390) (lf 1237015) (lf 1237015)) (node (lf 121509793849485) (lf 909818389160345638) (lf 121509793849485) (lf 121509793849485)) (lf 2105599) (lf 9298059832039456702516)) (node (node (lf 270353) (lf 9076707889463073259534) (lf 270353) (lf 270353)) (node (lf 103367511432038939215151126) (lf 111058459639876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342661) (lf 88520216444942)) (node (node (lf 64324987297813) (lf 81371645968404) (lf 64324987297813) (lf 64324987297813)) (lf 14832738461) (lf 7379454313390888255504) (lf 630578717441228808))) (node (node (node (lf 1171471) (lf 909804095509184524) (lf 1171471) (lf 1171471)) (node (lf 1548473) (lf 7785185306) (lf 1548473) (lf 1548473)) (lf 140204444672183) (lf 7896044219945569435678)) (node (node (lf 963870386419851410) (lf 945833992576598030) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 122609439662223) (lf 891803992932794406) (lf 122609439662223) (lf 122609439662223)) (lf 3178773) (lf 9150566947541339553850)) (node (node (lf 12215238823) (lf 81366276587540) (lf 12215238823) (lf 12215238823)) (node (lf 9076798002144061472918) (lf 945866979670638666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3539291) (lf 10804871194)) (node (node (lf 135801968320663) (lf 82471157006358) (lf 135801968320663) (lf 135801968320663)) (lf 17114587343) (lf 6862963498122637312024) (lf 74769609474056))) (node (node (node (lf 82209907429036952849055752) (lf 909804098328018956) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 5302198343) (lf 91264028819492) (lf 5302198343) (lf 5302198343)) (lf 69827243499579) (lf 6862972516317008347180)) (node (node (lf 32437673631771) (lf 78069889318926) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728595) (lf 135247849619498) (lf 1728595) (lf 1728595)) (lf 3227941) (lf 725160913262510092)) (node (node (lf 12617908397) (lf 909808493555646484) (lf 12617908397) (lf 12617908397)) (lf 16711884953) (lf 3277173) (lf 141300532297764)) (node (node (lf 67624059232283) (lf 82471157121046) (lf 67624059232283) (lf 67624059232283)) (lf 2105553) (lf 7600770212876601507868) (lf 945830694041763848))))))
set_option maxRecDepth 524288 in
private def p17882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x149c2b58009015a02bc09a806b030e022c16a82a104221c243b286810c261a2c2ef868f0d221a1c2e086850cfe07a41b2819b05d6012c00884d08eef009420a80268e3705fc02a470f84de09ac132825d0f761e1c0ba879e8e131c6c387877702ee1c22387c17502f21c3a5fec1bf02992fee5b48278832f131425f826f04ba065c16d84368ad70fec1fa8001000e135e19883128887131425f82d3086d094e0b081710295034e0698132827f110c2b5863480fb04fc2b285630156135c03e825301d907e61d783a480d70aac03582510269008e01181f901f52fe61bb836f050d1cce398873308052fde0d2808a97eb03840154bf3851e0a2a5f8c1cb02b92fbe044805897db04cc0394beb891a121c1d9822c8963064c2584be98636113a5f3c31b1319074619e81d097830a6c5e047898f1212aa5f2c303051e0ccc1454be38a7a09ea21dc40f08752f86159827a97bf14140d841d7862a0c4c1a081d697bb1234242822709452f6e002802a97b3080c0d9422d845a128a5ebc433083d2f5614d816b05120a2c0ad815d068210cc20f81f383e611d2166c2cd17a70a5c1444add839e06ca1cec405080e2b720ebc397073a100a041c08300e106360b481d702b9056612c8267031a059c0f0815897a3146c0d94bcf831a059c0ad4bcd839e2f120e8c1d101992f2e0b1814a979315441834bc78372053a5e2c1b9035d2f0e0ba814e978302040144bbf82c205725dec57508812eee0dd81ae97730be40444bb78b12167424c4bb58ace145a5d9c2b3063a09ea5d8c16102b52e9e5bb8502970f06540ad4b8385c20a222cbc1b70afd165618f81bb174d163618e85768b0b06e42bfc1af0afb2db40a74577860615ce5be827a8ac30ec41d14527811a2e0a266c13d099902f625c80bc88e312ec238446f897611ba08ac13b022912ae25b84aa894f12dc2534079827e01e203fc13f00fd01ee09f807a81db04f407640e9827a03a2075c13d01d5126625c8498893712e424d451f8a4e147a276c52709d9139629384e489ab149c26a44eb8ac213aa271c56109c5151e2bb85468ab316342ac456f8ae615fa270c57309c115b62c2856e89a7165c26945678b2a15f21f3c56d07cd15962b383e68ac715941f345318ac60f9a12ac53104a901f609f807c8f4b0f543d24635827e18d2221c4bd08852e062608b808117051c0454089828e022208ec1430239021e0a38086823f050c08f4133828204ca07dc14501f503d60a280f481ef051407b44a38982128a23ac4c308e904c60a08130826b050409a44b5897e12d2250c4c10941127e260849e8357051c0d5452d876a2e1a285c16504aa14b42c6850a8ad3123c245453384aa0f9c2b485328a5314a412a453584aa14d42994baf85c20a322d2c08100b114562d285149747119c0ef8ba28f7b10143de427184e20ffc1378089000a021a5ccc4c1097e0e842424b83800602b406c499f88fe11f437242fb8d0e184c02585c083570bec0d580888f4b0bc45c1478f85ee0ec42014441897a110205ec221093502de05e8001016d1dd60dc81bf133d13360f6836d07ce133407446e5898212fc132825d041a1b9424387648dc72e6413c4677811a2e4a322c00716e915ae2bc84db8ad6136a31ac1a305de01ea27cc56b09f1183633b86450c6a043430646778cee19a408086e28ecb1d943ba820704121e3a3bac79f04061e923b2c7610eea08143b24677820e03fc33b4bad840e2dca5d5c09503912ea600380028a470c24195450d87fe0fd416144ef8aee143226bc58d09dd134609e80ed00fe13bc2c684d683ab164c0ea84d10a4514862d2852089e315ac27844d9811e0c4a266c4ef0b1a1592055c4cd09b1029605280aa974f0c0c5b881ae8f671eac3d983390f6d2e9603a8016815702ac0014ba386b611925d0c26504de05fa5cfc27b173b1e040a644dd89a213725cdc27717331e040a54575899a15d25cbc005030d02c60028002815302a405880028a2313442884b95811e2e4e00480029723014c001459f812a0cc2221c1a305de110a2cec59f0b392e3e29f879b8992053a3c0c5030a7b158429e44f389a213ca38dc79b0e3605cc3c04b8d898a12fc21b4b8b837e053a1efc4bf07be100a5c4c25508de132c29644a987ce12a42d18562970f08ac0a180a7023909160a183b5170d08960a18225048a09ca5c3c3d508052e161f683ef04e52e0e15382e28a5714ac12a47898f1209522c5c205036515a6268856c8997132c2c545138b3e144a267c4cf0ad20f9a3c4c5290b4716942d144e78b2e139a3bec77d0ef609ca383c7090e0e09ca3c3c7870f1209ca079c14501e504be0a0812e97030ef425144b1896210e23a4c24504191d1e3a3874904e503e60a280f884930504124812e96ff023c001446b895e11aa3cac4af086d12b625b84ac89eb167c27a452f897a110412a85750aee14ba2ccc5850b31155e2d285568aa70c14263c553089e131c2c044e98ae613a23b6c005058514de29b803d007e1e5229bc76100821db2282c5370b2a145a264c4c90a092df65b4854a89bf165426f4b7b8892111c5bcc1b116e20c125bbc5610aa515462b9855096eb02340014b73860e06cc5b8c5530ac214725b7c11301452db628b84fb8b2a13ea5b5c1b90361146e2b9851a96d3165429b4b67810201c22a1c5970a85) (ReplayFast.packedGroup 6 0x1bfc00b81470b8a09a413181c2802f001c3788713028605140da80b7063205f400b827882fb096c136826904c61c1c0a3814902fa170a0d6c4e90e26051c0a181450a8215145b4851b0b7e17742da800b0a4617bc37f8279063202dc0da81ad0e2116fe2a1854109d21c4c134826304da096c2df86ff0137026c38345ef8bd21c4204dcb6909f609e404d814c8b7f09a4131826d04b616fc38345e9812e06b22eec147028a0584007802d0de113a63898001028e05040a181450b5e17442ec850900161c442f485230bde077c38084e906660a2c38a833b0e320c4c18c85dc8be32fec2a045dd97a214ec13c44e98196018427486fd0a8a17722f7c145028617440a085d90a46002c2f487110be60e0c000826904b61c740f080d906662dcc38c8351080a1c52291c0ff0e05002e28481cb177e00040a281410396035c380871304d2051c131826d04b61c1c00586f1000e1bfc33485af0bb217cc06385f10a4617bc04e814d09fa150c335c0610bba1bf2334c099012e09ba005c71304b609b413482630e0e00040a281410396035c380800d001616fc2a184d3003203142ee86fd00721c322eec147028201bc162870d0506010438a82d50e2d16fe0a1814509fa14e433f45098e26000413481470282098c136825b028a1c2c334802d0de219ac37f870702c616fc32385dd031214240aa81cb0182035c38045098286051428485070a7a13ec33fc279029a0c640da80b68313051c0a081888cd7051c0a28669005a0254005452387fa0fdc29145f3828a05042ec85f302021c0a334c70b000205040a286690dfe19ac0e580d70e020734388466b82c2051c0a081450cd616bc2ec867f03130624032806d0df919fe389826904c609b412d870702aa1424283853d09f609e404e814c8cd70584389826904c609b412d8099012e09bc383466984d209b4003816c8caf05140a185d1028217f400080d70c4a03043804639828605042fe81470b6a01b430c80650df907d61348141028609b43c586f90ef605b40b1860f0c8e03f43b341ef83ea07bc0ae418585360a220c0c18104c206121b0c1a305de11021aec36107d60d72319c3910609184e1bb836f0515177e1a4828c8b830c0c5be82788b4b0b54155456b85b60aaa29bc33b0605149e19182790142144e272853e8a1b089c10944f78636126a1b8c289051a0f4c1b844d1832a057a00bc4d1002d13561ab80da89a3135429f44c5852a09da261c0e300310f8e0b5815a86e30dc412b43e187c20f8c21e44c1864609e225fc4e50aa9126e24d827a89530ac413d449b96fa0c12230c3dd0261116e1b7845587b60852117c4af08c9047604080050306015c117811c889711840f9444381220d4c189417b875a167427a851309360454104817a86ff0dfc0fd80fa884b0dfc07b440386ae0a321ffc3a1055909ce1d883b70629069e02e8057034e02220ecc3f102320c9c05d80b503ee03e20ebc2bf055505a60b481d902b9012e02581d684af012c3c7424580960912112c04b0449085602584028427012c13941c78426095c10a41c5838e097c0e243fb8a362daa1fac19b0ce90fb6080863286cb081c35b43598d521aac23c86a685f714f42c042eb829e2e9c182427196e206c2137cb9d04f109ae1e882430951099618d857684bb18e433580ff0da9065e0cb86cc842302ac27b420f839a06ba0f4c53d04f1066e37080ff0c85012e0258536832f108c3414183800a169209ac449088e2e7a090c4cb0ac502be28d81ae80972e8402584c5097e02bc22184390f22065c09084050f3902be22180ae823f13ec0a740af8096131426184bf023e10e40cb81210f5e02bc09a845b08ae1a8a09ac7ab02ea1dfa057c3ed07f6012c26284bf023e10e40cb812106b21eac05783f50f4e0ca43d6877f063605d434b411f898a12fc21c804b032e04840c1811f0096065c0908175080a1e1208fc3ed07f6012c0cb812106b2047c05784c5097e10dc16d819b067204d20cdc4bf098a10dc260869b0d3e060c2108695054e121434c84790f79060e20287b6823f131425f84390982131408f84c30d421b9402584bf07f60fb40cb812106b21a7422a843705b604d601c8742823f131425f843907ea0fec0258329015e13041f68197023e1ea43da831b02420d643d986e88243130c25f83fb07da2e8a08fc3f507f6012c19480af098a130425f826f04d6099412e81750f061df421b831b0dda109437382a7090a1bac387899f041e1b62057c04b097e131421b82db0e7200e43cb405f87222eb2025c05f171a012c137826502fe0b6c05783f504ca01745bf811c815f0fd41378265001209c408e806b82fe016a02fc04b1732099412e80af04221d94137826503060ffc02f808707ea047c01b87710e0a1d840bb82fa80972e34153804b1732130425f83ed04ca097409982110eca02bc01c879f0ec21d44090806a815f2e3416d872d007a1c92054c65f0cae03142eb406b8cc2199c23c866880972e340488003009602441fd83f500d60c24156850d00120cc2035c26504ba2e6410784c509861304137826b062a0a9c3b281c302fe01ac34486810d1e1a443438693089610843da406b84ca09bc0bf83f50e12002408e805b05b609c2025c091062e130c00182a706262e6426283ff07f60fd41f6826f04ca097419880950152)) (q (ReplayFast.packedGroup 6 0x51c2db81370956169c2d585ad099614d42388199092e186c267843305ca18ea03cc4b90286051c2db8077028204dc228846f0b0e164c2d185350332068c30d863f0862129c3064025891e048403c848900ee1ee40a181470b6e050403e863f0842108c12e8615004a1bec008800f0c6e10743084025828e10041fb8145015210743b680248153051c131826d028a2e5c013407d8286051c2db81450832105c308802d001e1bea03cc3fd04d211d40a081430c0a048403b814508be117431380dd018212bc3ad407787de05040a1825b028a11dc03c84b500fa117c22e80dd00ee02a4104812101d603fc31e8627018e1d3a075c141028a037432d866f018a1d3a054c141028a03741fb826308ee128433086e10db61b44063875709221d6203bc47707de096c25a845107ee098c2508141026e05141c38391071607fc10083cd097201dc08083590152197c1b385630ab20cfa03bc4b90282051406e8147026e050c2fd85b30c4618ac06081e5047e0d9c19f87570ab6155c24a84f30a5214c403b80ea83ff05040a183ec80fb01e41fb826308ee12840a0814300fa07fc1f6c10d020e11f430541ff88ee0fbc12d84b508a2051c0a183ed03fe0d6408085b305de0b94317842f0c5107fe0ff820087db05040a18665020218c21e6c14102860fb21acc147028216e417782e50cc610bc32e42018282050c0a285cf0202175a0ffc38b070e04dc05541d38c6a044c074407d88ee0fbc12d8079096a11441fb8263094205040a1807d040e07fc100835903a6190407f867283a704842288147026e050c25d81ed06da11bc2c3858f0b2614842ba8535088202ac22980ff079e0f3409285b70c7618f40e98199086a118c30b4453828e05042de8361033219c4218864a8883051c0a083f501fe16f41b082e50ce210bc33643f5828e050c2db836105ca18fc217863a86b308241fb826308ee12840a0814306b2190c249879886b303fc1d68674824305040a181450bb603fc2e940ab897607b41b6812108dd01f60a38141026e050c0a286610b921b8431685eb0dbe12e41d681ed06da11bc2c785910aea0d8436e842f0dae0f3c17284ce80f30fdc13184770942051c0a081370286051430684b707ea11e433085c90dc218b42f583d1075a11040d1819f03321b7433e83590832106c21986df0da61b5c1b6801105da019c2b2807d0156044c03c4441828618b41fb826308ee128437083ad0442050433083d1048605142f581470b9212dc09b84410a6a16b4256847b0dba114c36f84170da60bb41b5853288f704dc29a857b028e0d842e44441828219841e881450bd6051c2e484b7026e07ac0f6867d0dbe106436e82ef083a1104369857906d6133a1fac141028611fc23d83f488f305040a1847907db0fb433344e984da098c0a181470e35116e46d83dd8812234a174c289051a0a3c19985c0843b08744c0831d1551087618d831f12f508461e9835a81ab03541ee813283eb021c5ed808883d305d400c41c183be13420d6c28b05e60a320c4c37506f60c420bec5f1050505b615682f1055d055e18e82790a7615440a4415585e209cc18b845b0629052618e830481af0d3c146409d89c21402035c1470286098c20083f704da0b04035409b801202d204cc1b90922154a04bc147028201ee16a806e80cb124419181bf089d018e16982aa80c3058c5cd4053802e01840298065007a00cc381826304da018a036c769052a1bca032c06100a6005c131826d0ebe00c4386806382fe051c0a0814300b60a9c0374061806e00e43af40538e5600f439140198afa06c200bc0170f2600f43b54017807e01043af400b87fa051c0a183f7028a002c00480170b6a16bc00c80990662172a00cc017001600243a28147028216ec0a180fd0b69005e0058009002e09a4131826d04b61d1c01e8744802f05040a18145002e17442ec80fd0ece05140a080170bb2050c2e880fd0eba05140a080170bb2050c2e8800b01fa001437981450282005c2ec81430ba2002c07e8061001209a4131806304f214e429f84d309ca0064050819f043a05242f080530bda0eac1748115042201ea031c09d0382178a00bc001028a0504031800b000a1be4071875501ae003c004801707fa0fbc134814704c610041fb81f50f4207040db864f0cf201840ab806d0e65018e005800100120014031800f0dee00f43794063802e09a40a0814304c609b40a286690bfa183c0b6806302ae035c31280c10382050c30f81b70ea5018e0a181410bfa005c134814704c601b430c80650e5e07040db861e802f09a40a38141028609b40a286f501c6003c3a680d7002e17f4307816d02ae01b40318618802f05140a086f501c61d3406b800f04d2051c1368097002e19e4327816d02ae01b4352806380ca1c9a00bc26904c60702005c1470282005c2dd81430bfa1424005865909d2177432381570c9201b403186fc802f005c0848702802f005c2748713028e050c04d85b50016026438885e903d2147204dc01709d21c4c134826304da096c0c485dd02fa1c2c28486570396055404d850682fb13a42ee80170e2609a40a3826304da096c0a2817d0de200b438386690c72055c32b417d802e06b42748001028205140718522802f06b427480010282051400b817d0a471c0406c83330cd505f6061866a802f) (ReplayFast.packedGroup 6 0x1f22196c32f07e20cb21acc1bf09f6159c5c5842717d10cfe1a784d885df026413642ed922a07fc5e342eb807e22ea136c40904d723a402088f084bb102447b425592260acc48b41fb915e0acc4594099813209540fd825d04d609b4175817b125e0b4c20188b103fe07342c242eb83f609b40dc82c701ae24144a382a112810b9613d8b9f0a7e058c26487cb17861f12163c93712622404150c20503d109b649980d7128509ae48a80d71221097647780d711e5095604c840904a907fe0ff890484ab23a446988f711d623cc0dc817b11f608140f488f4848705140a180b70e3d061e0e5846d08d105ee25781d28133095404c84af03460e0c0c3817b0636067e0cf890882f705ec182854b0aaa2da428f827b05620aac1698933120223141018b6a81330954121818701320c6c4848919126625441698403040a22d44a481cd030a05d40d987cd16da2f2a04cc09902f724640bd8910813302641c182ad055e0ac4169827b126624dc498853b037212442b78be881330c142a58b6904f60ac415582d3126624dc04c893084ab0954257840911d2234c47b88eb063606e447a81a302ea0e0c17542558812090e47488d311ee23ac47d831b03720814120c1b116f214741c1853d09520ab20d1c1a3055908fe14a816304dd08f619d805e84770afc10a423983720806103839116f107fe0ba894083f7236c06b88de83b32264191894283a70e841ff81a3857e2f720cfc03d1199066e46a8199807a22ea0c5c2ab055e0ac41c1849a830f236c471817b85a6050615582af05620e0c27b413786360c7444e412b807a231206bc2d301ad003e1c1800e825323bc093c2d3055604961b882ae82470b4c174412181462e2c089c11102e20172008c13d002103fe10c817a815704f405540eb8012076203ec36d00f9035612680d481bb0dcc22540a983f61092011c37d0045021e0a681b9036e227203fc2f5011202c4043407d83da11ba03dc357051501e607f862080ef06e4263830280db0ac42bb402d895e1232012c2db055d003e15882ac8017003c3af802504da098c0bf800f0ebe00b40a381410286010c02a8005001601ec01c872280171d9c1fe840100da0a84005402d80661c0a012c0410ed500460f6836d1711003e0a38141028601dc0128079021a041c2d8800f0c0e068c1778011005a183411e807c805b00440a1802500f204340a38141020e16c4007860705de12f409b826307ee01fc1b08579099e0ea4016407f828605040a285cd06ce0db430180a90c1100460a1802500f2041c086814104c60fdc008821b005b128c305401180f2009408681070282050c1e5860d079217fc21a85f7047205142e683c70c0602a430481ed028e16c4007860705de068c09b852e801f009403c8107021a05040a1800f07960f24306842f0bfd003e0128079021a041c06e807f0282050c033860b04360ea425c81470b6205142e6807707fa09a409b84cf07ce16842798499001e17f400880eb0c12106423a802d0df612bc24440eb828205140a185cd07fa0fdc0f6844701da167c300400f81ba05040a180670c16051c2d881450b9a09a41318417083618242fa81ed0892003c2fc8bab01d903760a08145028617341b5836d0bfa105c304407f80f20504012810d020e050c033860b043612e40a385b1028a173403b813707ca0b9417685ff0bfa10bc21984170c1a17dc304823d033207b43c44079804a05040a18079020a17ea03ec4ab177a16a203cc10b004b05040a180250cc201f436e80790486090430684310d4d01e60a180250c5a0504330807d0dba019c0cd8221075a05142f580790dbe0db40f6807f028e172403b813701ba18341e884ab0b5616b4267853505ca066436b84330d4d03760a385c90282198409b8431085e1a9c36b8199079e0b9429940bd976e11c203ec145004a17ac03c86df00fe050c31681470b920504330813704c60fdc09081a306da07b4110807d025604a4092825509b613c40e9407d84420eb417781a306da07b429983e7024e048c26e86350226133203cc07f004a05142f581430c5a051c2e481410cc201dc1fe8269026e098c1fb807903d6079433e86d1083201f436e860d05de128c23a841d0336114436983ad06d609aa03fc025028219840a1826307ee12e40904079804a067c0c580dd028a17ac0a1862d028e17240a0866100ee04dc13183f704da095429584db00f2167436980eb0cfa003c251819b082e0eb405e86dd05de108c03f868d0086061a075c025033e062c06e80ea833f05043308143048608fc306807d0da1062e0a180250c5a0504330826307ee0884090c4a3033503ae0a285eb028618b40a385c9026e095403c841d0da501e627884db06d601e206ec1470b92067c0d1867d08321b72054c3fd04d2117423a407d87fa117c0f9407980220bb4076811300fd00960818143004a190c033c3f704c6128a012c1410286181411d81470b6e0484247821b004a19040f6836d00f2122403381990346186c218863e80cf123c24481ed0972050c0a385b70282181409b85350a5215242bd851507ea14bc31f842f086218ec30d83cf00ce0b1c204818a80f3050c0a0807707de096c3dc8079096a18340a081430c0a0f4425c81470b6e04dc03e863f03460bbc29a85330b26125c238407d8282050c30283d10972))) (q (q (ReplayFast.packedGroup 6 0xabc158843517622e7a0fac40305962f3c0bd83651136245c4a68907040a06c428e851709c614f427d80a3014209ec13c80871716044407082b1051e05840b881f500b50d962018365056209ec29f853b099215bc2278417092222821b2c2ad072a071c24f841b06ca07a4102820311a10d9648688bf09220d9220dc1c71182247447e849104121ada20bc4171715106649884051295105e032817512190d9e44a8405113d066e46d840511ca238446b8b9511c622340dd819b11ba2f8429f853b0a3e15bc0d7844f089a072c248846d06c6239a0cdc88d11c606ec0bd88e70922113c2c1851f0362081c45d4011813200441b3819b082e24e44a18941122a06e41c444178e6e049a15dc4c90a3e0aea1b3c12306ce0dc21c7c919036e25241c4cbe1056614fc1c48b9e86cf048c0cd83670a7e14ec28f8551060a0c0c199828b082a05740e58bc512260e3c460436784f609e412a828f05160ccc03b83671275100e0dc81bf11250fbe0b58bf487cf06e415d43c583be0eae0ae841308d10e2628f82e68023004405442b7976a113a054c8c9007a2412008c099033602a400882b6870f0e3c1018b7886c712bc23342b7856e24b44988be10a761544182838f11890ade15b893d12922f8429d8551060a0e3c46642b7856e06e41acc1390653140c28e82bb85ce053215bc913008223f215ac255115209ec148c53b0aa214da008c19b002224cc49889110372078e072827b023f14fc264814f02ea2402072c2b1055a0e0c18285530a96109c08f407783720c0c03b80ab8a9613ec5b4814f084e09ea008c19f080a00245ba80e502520ca41b7837b06f202ac0dc81390a0614742c0814d029e06bc0d8844d17d206740e58237043612ec23480110576179a09cc53d16ee0e1a055c8a9122e246c19d8537045e11a4232854d0a9e152c48e849f03961294273859916d21244065827b0dde120415a82b7071202aa072c00916ea0394199836306760a0445188a903721ae41008411045e22e2072c00916ea0544181854b0aaa13ec5b4851f04f609e41588295055a0aac1ea813101ca06e403b81af036205340a78651097208dc10d81e3033a04e428540e5918200f447e40a98132066c19680a901ca225c44a889b080a2f8444f853f0a7613242a885371112077c449815d02c2021a072c371037e0394148892d1262244415983f5173e145c173c16117e206ba148c1bf080a0f34264851f17fa05840ae81cb03be0d62072c1bf01ca24b449888ad05662ecc1fa858d0a7e145c27280a1122203140d740e5837e0f342648b8b02e2039414883ee81cb0f3427280a302220284202858d06060ac41d5854b00b62da42b38279089a09fc17380ab0d860f1417a82e2815302640cd80a901ca227444a889b112610140dc889f07ce22841fec2a1112103960728933123210141e681b7129e13240ef8bbf029903960a881bf01ca0ff45b483f504f20a0449843fd8a2e152c1828383055a0ac413d8b9f0a7605842b7815d089a072c0ef845706b306bc48d40e5837e163418182b10a960ab426f84fb16d2159c1ac8383014602845fe8b8b04f22fa4226873d0e76245c00981eb033a087c5bd8595046e142a054c0e5112a222419d83030a962da413d827905620a3c14a82ab01521f0a072c32d01ca24cc45a833b0b1a0c0c158854b05562da413c828f052a1f34054c00502d6056c01584330152107a072c1bf01ca0ccc1b183ef052222b448883f50a2e06bc0e580c508d202a42f243f596d20d6413d43ef92620cec4594363857622b419e89348577101419d88b685230f3419d84c9171605d445340e5837e0a8c2c683030d920ac42a5835d055a137c5b4856706b2114410880a3014209e4226893111660d8c1d580e5052211bc15d85470b1d0fb60b5802a87cf077c1f2c4af07a305742098466879f06ec36481af0502072c35c841108d10f362aa853f070f0c0c140827886fb2f6446a434791c60c6c46f405985ea016219fc29504f10a1e14c8347051504a61d783b70559026604c812903af075c203826a83af24fc020890a82530cfc04c8129050e101c0eb424386321cfc1918242860324cc18d8323125e2e5444a41d786320b2c39488f711de0c6c19182d311e6223c0eb82af09b20e6c180428785961d044a78935050e0c6c169894503ae0d24180c341042904a619f809902520c041998407050f0b2c3a0893505a6075c15782870532103410a83d7086d0c060948301080e0b2c3a0894f126a0b4c0eb82af12960e6c1d0821506fa254a180c407126a251416982af05560e0c1588573060104a6394812886fb127c1a08bf909221ba219fc099067d0db600480b885970b2c15e82aa86d7253c4a28323172a227a19fc409080a23e20aac3a107fe055415742ef875e085204cc2ef01320bac1b5837d06320e1c19f832306d90cfe1e58041120a0cfc44843cb808224021bec36b04d60f1c1be43c9851e01ea1e3c041007e22fa1bec92d1276240c49c8175069e0f1a1b5c37d06e209ac1d4836705662f8429f851f00820dac47e43a98752240a1e3c38b0f92058c5f986e2875300f446342eb85d623721c5c29b05150e1e18c892d127a24e4191834f09b2225a1bec31b06e324f41b6c03f11990dae0dc8b9f02a606ba107c1b9041d0d9e01f88ca865f0a3c14d826f02c6) (ReplayFast.packedGroup 6 0x15fc12f81cf08b211d406386b480b30404013822506922f540ec80c303a60564152824300020c3c02c8461059a01e2079c20303d101e610a808901e601e402a8223034903ce08d83bf02fe2fba013c0f303b2009c05e840512660c8c44a4085800a05ac042829d005102f64a78323113d009e07a82a502020c64013831506260f4c12180bd07e60ecc1cb83b505c601640b481c7179e061c109823502e2053c280851b0362080c103890c817b0c64080802706260c5407a824306860f4c10a83a5054a0f940e5846301ba06bc28b84fb04620584222843705e6107a013c137004e0dac1b38405064624ca013c10100b203d415280910002090c18c83270262009c1f982e3017a0c441da83b100ba069c0b8816b01ef2fc42bf40bd861e02f40b48bcf030e12bc109849d090902f60b481c700f22f3c0c3811b0425016644583231199009e18c810104860c9c00082c1004e0c441d28169179e111423584af0f2a01ac3d282f5028e015a013c101061e111401384af0962123424282270419009e2228bcf02020c3c048816907f203dc07a82a50002090c163849f038e016415882f105f20bdc0c38437004e084c231845d03e6085c0ae829502c21aec35e86bf0d5a1abc1d3836903ce04d423e80bc80b3111407a82a5000201640ae815f02c2104c20a816b029a119c0f984fd086a0a542698ba505f901660e584630afe10dc0b88058864f0d2c188830187ae0f54232840b086d0b0610a834308e60c4411783a4852f017417c805481e7040412180f301860a5c11d82ad05560e54164821484770af411d429785a2177a079c1d902020c640798315072a0c4c1e98137048607d4127c34305960852125c16b02b903d648c8323112503ce0808091054a04dc121831903ea05a4123831107420e6c1ca806705960854239846908ca072c079815b086a10c4155841f05620a3c13b853f0a3e06bc07a40f3882a05ac0798380848f0c3c1a182ad057e05b20fac36b080a0c020f9c7c306461f320ecc8e306462232080c13703b101e608080790bf2041c32a4079821a01e2080c61d0d66040432640638d620c44365810d00c507861a086130625074e0488351016505b6157816d08a906963a4820d048e057a0c3c19302be093c21e413f87d20fac198412f87e60fe419840c5895e1212060c0c50ca603042f340c79152229c10188a2818b031c06285d481eb04bc48c40b3862607d418b406388c21942026c0f50bc900460088099009a02cc0314113811e00241938119017502ce004808f0166044c1a0834901d70d441a7808f01d502ce0a28143016503ae1668bd501d60852089c08f09b20a340d68317064e184c1ea8245042a0514059407f8a7e14ec28f856f035e061c22640638132013400881d3044a01fc29f84c90a3e030c031823102c2056c0ae82a5029e05c409f8113035a0b041db83b10621044e06181f304960d440f08267050a0a240c282970226022413983bf0002015209fc171054a056c0618225027e0a341c581ad06ca016c0d2808886cb091418883bb066104fe0b880c302ba07cc0ad824b06a2078413382850512061420682970226022402d83bb07821b3c36086cd0b8e109c09f42a5880622740db8918850b0a145eb4231829a021c201891883eb0ebc198406380c60af415f833102260a34153831082270d441a482150e821cfc3908bcd0e5d030e1a08299051501fe112827b04f20ac4147828b05120d44169825503f6030c0e7807f12922f8449e40c392962f8449f407f88060d940d5807f0186044c22780a1000607d400980050f9508961a7828b051a104420a8465086a056a0e9c727024e0baa026c04d172a00420cdc175171d013604c80110336074c026889d071e24f2026c1d30132013400841f5835e15fc28e842717c501360cd8403009a10640fa8389125a101449f41f59222101448d41ab829a02be05785008227000406183650146044c2bf404d88060134158827b173e14fc29d81610992147c2b7815d089e11340e5848f08da07d416083b707620c442318485035507d622282f7083d06ae2018365035e105c48b407f8b02160c29e851f00fd051e1198225090d01ae2518749090d019e1d9849e809b100c026806702ba057c0b0841302d62e7c137846704aa12bc21a82c704fe0a5436282a50f91019e5e7816903ba01ac2578485091a019c286406b83ba072c201814700060c5418b800506de0cc403583f30776084c044805b03ea226c45083fd1125051e201800101860d94051811100ae051c10981f50146044402e40c389c2138c29d851d00ff09ec0d78254809b2f3c0b484030186000c002804d095e01ac1e881dd042612bc0d58487044a088c03f41ab846208cc03fc05b035601fc3ca404d8806030c5e78169009a05740af816108262e7c137846908ce09541848435058e09fc361404d8806077402683659136224c1c48896809b072c00181c7009a084c5c283f70749013620181f5009a016c1da83a507d60f4c26b404d800a0134044823507e6127a0fac1710462165c097c41b122d030e048830f061a1b04364825503f60eac0e581dd035e04bc28e865109c614f4061827901420a0444a41d38022066c0e98933113a10144a7894902f6254448c81b7054224220e9c0990022066c20181f508320d940e983a107fe)) (q (ReplayFast.packedGroup 6 0x21c01388d9121e249c45581b906760c1c2aa84090a3e23b40d7816b17e103be18e81b7173d02760df831f0139015e0dd80a08057010c02b802b019f009c48f40578102015c0678093023a051406082af05b2062411d40c1854e0402015c0ef010e0244015408780860044491402b831a0a940e280430126009c48788c30e62249c492802b0632021c0608311048e101449440c1924a1cc4493839b07420a9c11d892b00ce0a7c24886bf04fe1b1a043c2ad07fe0e0c4958207023606c4031c51f0b3500ae46188ab0002069415f819300c60c2c198813f06ee0dec098802b018205840d78b6d010d018e03186cb0492042c3284193924a249c1d08192834b249449382ad07fe064e186892b00ce1244367418d8086009c46c40ef80860bfc04980cf004e0bfc049806d019f020402b811d028a033c077806f030f0b6411d411d80021dda02bc08100020ab402b811c813b028404e8bfc82ff0a542604167852a0c6c0b3417b852a0c740b3c29104f1056614a8526828f0c7c0df8537097e02820a1c1bf0646028409bc51304f504d601e8a7682432b0411f87fe80af0ed402b4101810204041ec806e823f05845c34119863e0ab41c183050a96137c27d8001037e0482080c08116ce01bc07ac251026503ae18e818a81af0b6c0c540c7881223b2036c8c3007a23fa025c36f06550046008802700da012a05bc03f0751029e0c2816b02b6057406e828480db01b408040a582ea053c281809b8a7a2ddc03ccbe504f101b600081c500da029414d83ec80db000403c81188097009c008804b01ee01b418c8313069e075c07b831306820d241a88315072a02c4044808504c6050c134809b0391021611d821505920aaa036c04b014e0bac07b81b5016201b420380b7069e021205bc93f0f9e252c1598163173d01b602580f70162029c17581b511ea23c4159806c814f012c07b81b5014e02c416982ab056201b2053c8d3080e035c472408585160a3c036827904de14fc264814f010a0cbc0b182b30f95021604288f480db09ec172853f01d623d2025c04b0201017615782ab07a61582025c001038a029c0258333071601e40e1826702fe031a025c00109d20714053808d036a049c07a804b029e05c40ff80b700da017207ac8df068e237446a88bb070e235a05dc2d10475012e28080bb0a36012c1b8831b11e6083c45840c780aa2ee402e40bb8a06140429e8b770a3609ec18181fb04aa23cc1078942816b000414d802a80b7070c11580b4804f0044013805a811307dc1ba80f880f308ac114829700f1009e01380f7020101e6130822b0452022402a4027804e03d4063834700f206d42028945009624140f482a103fa02ec4a340f5804e0c6c063834700f206d4202894f009624240f482a103fa02ec4a84027804e06d407a88db125a24c408f8be081eb009c0da81c505d619dc07a894112722f8429f84c903fe053a07ac3590569009e07a88e3128624cc0e2800916ea22d429b854b004e000a07ac0f5125e24c446d81b503c504660f781c281eb03d408081b50002009c0f785170a96071404680a7038608a402e82b104f62e7c29f81610992057417681cb0a6e06bc45440f591be03d4080cb93038903d60da800111aa07145ba88a511ae22ec29b820304e1016e008805b01ea040406884090231046e2488482823304041354117823202d2089c14f085a15b427f410181ee0c64189831507a60e5408088ef0e6a101c1278934820303dc18c8313062a0f4c1ca84090e52101412788f881eb004402d80f701ea236c49980d10e6a06d40aa89371262124422789010b0605d43cd40f584da016c00881b507ba102407a88f481ef023c0e240f591ee101447c817b11f61244227858301d71324042814e80b7016c03c80eb081223ca075c31b04b902160ba88e880d72dc4181405b8022021422d805b00d603461e5892c80d706d403540bb895e2faa042c08511ee102449940858022116c0da808481330a54137408580b601ac0f1893080d7102409c88f511d2140c5e1405b91e610244974027800206d427d8b69029e09ec0b882b1055a14b402e401f8812236a008c0990022090c18c80270012007c04784d9062a02ec1b6837507a603ac089811706ea0f4c10a808500b60634068815d02be059c0c9821280b70dd41af816901f1007e1a3801f0096031c035805b06e101ae121812680b70c6c0dc88c901e6241200fc01f06e20c6c464803f1271007e0138079068e0c64121806b003e016a05bc0c703fe05d418d890880b707d4202831b129d007e121804b00b605a400f82af055a0afc05b847308d22f3c11781cb03ba084c0e3849f0afe045c0b88234816f0b5c11d401f8602007c1f88473045e0e8a00fc24300960c6411d82ab0596002412280b700ae01740d3801f02e203da063c941017b0c6c4a4407992660c6c497406b80122dd41ae816900d60abc1ed835b179e0dd405b8117042607740c9815e80d70d7410883d307e20dd41d180b707ca045c231806a80b706e40cf4059807a2422025c91506362462013c2430632040401382250186074c0ac804b05160a340d6838b06220c4c122808907aa000412b80568097009c08082250186074c0ac834917aa0164080831901ea074c0ec82a5017a090c16683150096085404481c704e60ed402d817102fe) (q (ReplayFast.packedGroup 6 0x3ac018802f14aa0874074c179171500560858141031203f42b885030636102415182b90aee09ec19a8337050214e42698031005e13dc10b8179085a10ac0a7814b092e12440d081bd0726157c2ae851109e615d40b280e906c20052082c4050812009c421882103c6218c1e68139037e1394264858101460284227844d029e05341d6822100fa07b40ce85890b1e13d4277811502ca0a540828156828f0cec0a3817d05620ae41558a9703e604e4281802f0092074c5c58b1c82fb03bc2bb41478676102401380011086078c0c58537058a152c0be828f052a2084431814707ea03843e083ed10ad074e16d889a8127074c0198092843b0b6c45d421785b62232049c09303a6009c42280271096050416d8039102d03be18e80ee83e70c7418d89be83c70c7418d882283a7024c5478093004e2a6454b88430572074c046831b0aee0cec4e941d3865a087409c851d038a10142bb8333067600c40f181d30385078e0e2840513be27841e7895683af009c42d41b59426273c41581b9040605cc00c40c996da06c2049c093007a024c01380c9011a00cc4128835107a01d441f40c98812024c01380c9006620d407e883e82430c7c29b40c98066140c06481b90652053c0ba88568193208c0fd888681270324049808d004e048401b81b513ee03f44f641b596ee0cec18380310706009440c4121881205140dc803110c5024e06481210125066e0dc81b7133504860138409080a04840dc8145006e03f447f8217157505162818329029e04d65618179109904865628b1f036a0704484411d863e028c0828304819303240468a3b1486271419d8077148903f618d813881df0c6c4cd40c992c628ec204831d027207fc5144075867601da02ac31d0799009e013805515da00f452540558192023c02a8121004e09f408e82b101de01d40dd803d143629740f482a102ea07f45308113074215a2077c03d14bd032602a802701de2d1c5538b45037207a41018a5a80ab048401380ef04fa2bf457d88ff0122023c51d89ed132600ac0dd87f901c6015427184eb013e03f406481cb039a134455d4055951e14740f980548243009c0f14075807a259a02ac20f1575009e03a8055011e0244013812104fa00ac09a819b007a271c50c81450fc1066e01e8a54826b00f44b2412180ea01540478091004e09f44c889eb15ea00ac54681450fed01d601c8027006e28e202ac02701de2bcc01e8a50804f09f40eb811d010e0ac40138091011e0154090813503360c8c0dd807504f6080c5ef419b807a257a09ac9d312ee1fac0dd8130824304840dc803d026a0c8c13d853f0992147c5c5816f16d504d63e8896f03361312090c1b9024204d4191827b0a7e139428f80a302062daa09ac1b90faa131429f853d0a3e0ca412141218fbe2714098896280ab015454c803d1445015602a8121007a29ec3f481fb0f021312090c03d12e10156000899b13ee200c0db8054804f09f40eb811d0562021c01380ef026a048420481f5150904860dc81210446140c28e814f16d605d41018a74844714f413b803d052a1f9a090c121011a06e44f987ff098a14fc29e851f0652083c56041218372088c29f853d0992147c194814f16d605bc4cc8323024104d609a8b1a83af08ac0eb808f03b200e41188037047d090e4c1820f12b108fe2048a28846306e4000832909c614f401b803912c60c8c0bf827901421f7c14783ee845703bc01b822980722902112c28f07d901d64e081310fb5015614a80e3098a14e429f84d309ca132400a809f029e01d4088817100a9088e13d84c506461f6210fc1b70299085e0e08afe842306dc15041ff836e0ca20fdc1b7178507ce28e8503151e06dc57e82e717f9056610f811481df07cc13e8027081203bc16d815903ef28ac01e8aba83eb0b6c0ac41f381de078e01b80391475042e08589a4830f25e404689d481df03bc13e818703b300e40d2c037142d03be13e818701de069408c81d7807206d601b8a44834b09f40c3803703ae03bc156838304fa061c0da831b060a152c5b4803904f20a040d241d7867609f40c38039006e06965228a3900ee290a077c2b104fa061c17f80ef034a025418e858d038a0cb413d8333067214fc01b851f1432074e51183cf1449069613e818701de069401b81c99382070e046895e834b09f40c380ef056200dc0b5c40906760004511831b060615442a6853b09ce09d41478295142a1f6c0b5815d07da072c07080ca81df069407741b593a202344b840ef856210240da831d079a147c01c8037147206dc07781af02c22fc451441b5806e00e40d3c963011a27120d2c33b006e0ac42bb831b007229120c9c96f011a273a0c6c0e1014106264d1808d13f9061e08e8027010e0b6c0ac82af07060ac4204818b01d60c6c4c687f5011a13144f4853b06762f220acc19508762e1a0a2c1bf0263038c0ac411d8ad6009a085c08d13fd01de18d8076820315345b984e701e3042406640278086009c03640cf83be0572060c503029d021e01580870ad6020404680c1023a0abc0a280f1030d031e18d86e2810f010c067802b011e0234021810105620afc15e8087004e249c45589250676031c39982d7055e0e0c1eb839f060e10dc495854f087e12442b68428818f0004078829f07da031a080c02b011a0ab404783830086) (ReplayFast.packedGroup 6 0xb7414640bd853e0ad405e82c50582099a162c1f3127502f609181f3012e02f215ac2b505890b1e01c8a92858b00dc161c039147d0b060f9831b16c90ad614f8123063607cc01b8a7a853f0aac14f801503e62d2a14fc29f03e6005406b893085570054153c03704e10a960e68ade853f0c6c0f9801516ad0a76522814317fa03840718161016b02d43ef4299806620e214bc1bf17162ff4050817502c2038407180b50ff90a4618e8266850b004440a4281807e285a13fc03b15e109d6008881884e300e451e423f863a09242c0806481770054595408581760e7c1cc808483e708fc0f9827084e701044b14271847e09c411f824303c5029e053838a84e30054526826d807a2bba135c015132a00f44b442698ef2049c550426785c20ba2127c333175d00861708195170e01c40108288847f08fc01f823f0566099c18d804117c215dc1278a1684cf08fc132c0411489097606a88cc849f14f419e824e84ab010451e42518082265205dc2af01760ab211fc23f04aa0942127c31b00ee0ccc1274255847e095412e8125807a2a4a04bc097024909862aa853f00f1097e18e809a84bb090c00a8257807a2a4212ac31b002a01dc01e8333067a093c29e824904f20a3c1458b0284a3094450f8015143a1d7409342518636005403b8333067a093c29e824904f20a3c1458a62849f06e4281851d0b020ca40a7820f035e11340ba81cb08da11a456342498a7a2ddc007c27b001e0c1211fc23f045503565d7819509a20b8406a8072848f081c586423f847e091601e8b12847f08fc121c00105a6049c15583f7080213a4161423f802a08c601e8b08845729c400a8a690ee6049a112c299068a0a2a092c5a505aa0492110c22112c9088e18f8304844302344e3421d94a202444e34027807a2bc200ac02703e6005210bc041148107ce01f81ed808228e200ac027002a078e578803d149d075e19d8264837b288404889c08317265c04689f0827b10244f1413982762962013c139007e04e4013813b808228ea09cc027002a04e401e8a588273009c00a8af880eb2ad404889d8804f01d40138139007a01d209cc0150082287a060ca6d0122272a04fc13b027a027a013c075008201d401e8027002a29ba013c075027206dc060801503f600f428184e30a7a009c5384137826e023c0c541a192d6023c5364139818201d409c803d034104e603a804100ea05d40608015027206e401e814f0a06138c29e8026827326dc0478b60818301d406081390082005401e8a6e82730c740fd81390a0505be28f814f02de06c2060c075002a06f4060819301fa0c6c0dc838703a726d40468a0c81fb284c04689be818301d40ba81d3037203f406041d380ea074c046803d13a1074e00a8041136d06f603a8015037a00f40e4c04114dd06f619d8075002a01dc020803d14e106d60da808f011a28420dac9bd012225720d0ca75011e25ba0c4cb19012227d20b5ca750122273a0a3c0a3020606c20a2cb77065104de0c5809112a901d603a8015162200fc5214093952a2b040db838906462c6a03ac093007e01d2074c2b9026e2dba03ac0e9002a000454981b900ea265c1918409157e07fc271853d014205fc13c80e1044a1ff203ac08f011a2c3c03a89f082632904047896281d300545894093802a024c50f8a2301d20c8c0dd8be10a7e14ec28f856f035e113c2268405039612442368a2506c6289a074c015143e0acc0e4895f011e05ac5104093948a00540dc8a3f0126258c1918389047d024e047808d148201d44e24027800229b4048808f139625ac09883230fca09e40508409051e03841f68a2e802b00540138093006600f44164093802a009c04980311085024e50b80158126009c00a814501d200cc0c440e981d205140498027028e024401981b9104a080c0f481b4828f03a40498015004e00cc0dc883b040607a44424145828a024c0138146828b024c0138145006600f441a414581d206e40498027007a00cc0d0808f01ee207419181bd0a7a09ec15882ad030220f41868144837b06e428e8329041e20ba0d0c093007a0054013883a828b05d434140e9812600cc0498027007a20fa049c0e9012205140498031138903a60a2801501d206820c5c96d011a2732074c1450126005401380e903722bec4f9808d1632060419681c5133205e4191868281d3051400a80e8831321bc0488828828b024c01381890122209a049c093028a00c451d41458126075a074c03114ed024e049818b028a06f404780e909c614f4018804712c903a60188503037a023c4b280e914a506f600a81a0808f06fc02341a1806229420a2c0930372062c01381a1011e0514271853d0062011c4b141a1831600540188a40808f0c8c051804704f5062e0c5802710b1062e04981b9004e00040a284e30a7a06240478821064604c405082790f7e0384147840907da21320c4c015004e21820bec27b05620ffa0a2c1b90a3a083c0a24157811e2902049c09300622912049c02710c500560ab801505fe024c013803310d1055e00a82ff01262bb200ac2ff0126009c00a8147806600f4419410b82e62e2a082c31b0a6d00560138015011a216457a831b13d60cec2bb82b90062294a00ac147020a005418e83cd09ca13240858a97006229540df8b8b008a028a085c147020a005418e83cd0992))))) (q (q (q (ReplayFast.packedGroup 6 0x244a081c407162903fe02e828c81fb03f4020803b11a903f616388dc81e707b452740e581760304203808c8183010452340bb94e6101c517407580ea287a04fc03f013d02a61708184813f00f458a408d808228a203ac041142d005e03a80a9002e02341354017802a01d400b809f139102a603a80150152299c00a801700ea02a405d831d149a287451e81fb0a0614f41248bb314c502ee4e4809114c902a604a8075002e005405489fb0f460244593831d16560cb40e28b29153e00fc0df83f5164a03a42a58141047e0924435814906062cbc2818581023203941c183331716113c22682bd057e050c0d1817108da03841ef8197081a0e02054c075002a02a40ab809100ea005405d81b701e6030418e8b09007e0fd4581854b0482043c0a440c1836e03cc03a8015160902ee0488075002a2ac40dd8323155a02ec1208203152102f60dd8ab0817700fc55540a980ea005c00a809f807a27ba03ac01700ea027c0548220813f02a403a8a5300ea005c054821d063a0bfc04a809f038a0cb452a81bf07ea152c023825f060613242c0833317162fa41458171081a065a054c075006e02a205ac357175d02962648046813f005c04f8075030d027e03a8017013e08743b1831d05d2049c1708a4f0076230204fc075007e09a203ac00100ea027c05a8b7512de027c05a8075038600045ba8017026e02944b840b5802e01d404f8193016a005c03a809f026e2744052c31b037202940d340b5802e01d44e0409f80ea02ec0db80bd063a011c12f84e50992147c2c0809f0146028410f814f036206bc10c80e103ca067411b80b514f6290c226844f021612ec07f852a816b087c0b081b702fa07ec0b180b4817b01d400b816b0176025408881c5064606dc03a8017017a0244143876f065a29040fd81750542140c3418a790a7a06045f08085018102f608880bb036e0c8c00b80fd05662f841c480bd173e14fc0a984c903f6040a07ec075002e03f4060411180ea005c53b809113a103f63a58126817701d400b80bb063a011c12f851f0b0203f40dd8bbb089a072c236811113ba048c22c8a24822302ec023851f01fa2eec0dd81b1046e097c2c08be9063a139405183ad043601d424881110082082c01a852509f20452091c35708d1044605d831d05d201d41698a1e81fb01d451140bb80ea005c0de4075807e044407e831b024602ec03a801703a503f603a80bb002e03f2088c0bb00ea005c0da40bb807a01d40888b1d063a02ea088c075002e0622081cac10122278a03ac243002e01d401e818a80eb005c03a831d006e040c05dc1bb0175040e01e82e280eb01d40db80f313e2024458740bb84be011c28e84e5028d011e18e8260802f02ec0238017050102f61918bbb0a0a2f8205dc017002a024c00b8039007a010450f80971175024e01e8a1c808f011c00b809311aa005c0d24093812e2a4a023c017002a2a42015c03d161d005e04980470056005c054c03d004e025c47e4093806e00aa023c02b002e0054136402b802a005c5268a39007201044608097149d005e00b802b012600dc018803f007a09d404b8b10802f02ec0158093017a005c107851d09c614f414b825d0392290a00bc02b01260a5c00b8a29117a010404b8a2e802f02f405d802b01260a5c0dc832903fe138c29e85830152023c12e801704e60c8c02380a304f609e4227828502220ac4147848f05160a2418783410616040a139c273034102a605e802b01260a5c0548097056a2d7a14bc039148508ae1a78bae83ff132428f83e68127024c00a8157807a2c1a081c3c3059d024e00a8a66805702ec0dc8001005608ac04981cd041e161428b817502f213ec13a814d012e05840b18103007e217c5e087fc820702f4520808f12c628fc159829c812702ec115802b0372024c0478157007a00c401f8275012e2afc4cb83290646138c14b80a30a02040c1fd4157845600ac0dc80bd02fa138c29e825d02ae01045f0832312c5055e05e81ff02ae0aae191808684bb0a8c04b81ff008e0a120bec503065205f40a741578fca029c5174093817608ac01580bd012600f401f82c4812702f405d81b904ba14f4271822b005602a404b82ab0082055c0498998855700040d08ae30646028413c80e101c60a3c1f6880e84bb140c194814f02ea2b02115c02b007600dc01c8243147d05f60ba8a28810f038c050402b837202f400a82ab010e073410785850a2e05d40bc84fb160a21740a6808f02c628f43fd803f00562c0a043c2ab037202f400a817d007a2c1455e808f06522654271853d06462f8407480a11606217407180870ff505f60dc80bd002a28b45328a3d0652023c15080410a7a25a45358a63064605f2013c03f004d02ee12e822b05a202ec48c8097007e2cca05dc25d01750b4601b822a84bb097411582d105cb00fc01e803705c72c4c04b890885bf00fc12242dd824e0b4c02982ae85a3023c00a89af036e2c2410181e916ad0b3e16f82cf0429097611580bd04ba00fc5b0425d802a02f45a98097006e250a115c25d05a2295453d801514d2073411582b30076023c4b888cd036e06bc28e853d04ee0b5e1478b8285a302f453b42c5920a025c587425d946608ac00a8a69007609720ffc1a1012e2324047888a83e7097c0ff40bd817a07cc160c03f056b0104521429f86aa) (ReplayFast.packedGroup 6 0x32410f420f841e005c10a813a8443005c00a8a56842b00fc107c017041e025c52c803d15f1084e00b806c823b138c5bb811c841f005c00a81f0841b0b7457c41f194ae00f457b41e1872a046a069c24d01a506ce1028491036503be1cf80ee81e7009c07941d7807a08e20eac40515b5074e204823e83a32aac0e1c041152106fe0dc8098817b02f45958775153d06d62048876817b02f40db81b9135d02f605e897c83670adc0d841ad8afa2daa03cc53d16ee01e20cdc9e3007a270a0c9c9e70082278a07ac17f0f022ff2037c06f01ea01c2056c85f10fa05d442440018002077c23480db015a0dfa0c8cb03007e28f20c5c041007a0a620c1c379032105de2048b0682e30c5418983950686046a05cc5030299016e02d80b882270ae40bc81128213042418b416d895e10e20b3cb3b040a2bda0afc16702be2c1c0bc885c82cf2abc42381771521057e0ba817310ed055e01a8a9282ab01045984137936e06dc5994133853601ea06fc17310ad0366204884680a7036406f837b00a503be16583990235002e00580ee8253002c0b6412580160552091c00b0475046e0058214822f002c109410d88122a42084c00b051a0f540d6831303c20bba07dc3530789014e0f880fa8017014c00540af836e02ba04cc31b0131002e131825b041a002a083c1d508dd041626f808682030c7c0b840ef825203ba078c0f115aa2b6418f898681e303c45f3898881e30c8c18e8ae881df0dbc0b6408181022af2074cabf007e28a2055c31b0b81027e20480ab05ba027a055c11b05ba001453440118086004204fc0051439021646d806b80722a4202cc0170005001e2028ab6800b001c02c803f000a00f416f81670ff900160038059007e00dc01e803105be2a4c481885f06360012003c0590676001c0358167007a200403b87ea80d7027c0bd803d002e266c0188b9310c5001e04280590496072c00381d7056201aa003c0ab002e000c0588007007a266c0778b1d10c6066c07440ab807a2a6204fc03d100502062028ac68053101454540058102001419d85370aee17042a582b1051e13ec0c182530051021602c833b015602140828167007a15342aa809f0fdd02ae0558058813f139c28f81cd013d02ae01880850676005c082803d0a9a1554273851f013e0734058884c813f03c40d94085881204da035c2ad0706040202cc059010a01ac04f8097007e00f416f81c31525027e0e78037007a242418d81c30155016601b8059013e01640358097037d01ae083803d161201ac548410780b2042207fc03d1591021608680ff0636016401f8085013e048c10181b4810b0c6c042833d02460c0c2bb80370406153415884e70b4a041c4744085810a049408b8ac6824b0c6c101819282370c6c110820e822f0c6c0c5820e821b03fc18d805902120cf409183030406153455e84e7020d042601e8b0a820f04240e840ff85ca01645ad840715c1021601e8a9a80b300fc02c808501fe049408381c30489041e16f831b0316083c5b58203157d03fe02c808504d502ae130851f006e0df2042c0ab012e089401b803d0e56021405fc031103102ae05f8231063602ac12b40bf895e08c418d8231017e2a0454881cd040606cc28e8b77060a0e0c1568485091a089c5c040bf837209a40fe848d090e0e0c2478552815702fc0e481b902be09a407f820301562c1a07fc1fd0706043408382af055a122c16c83bd170204cc11682330bf102ae0dc83050156154a02cc05901fe00f458b40ff85fe03fc01e8b0c80bb080c5864059817e005c02c828500ba029c0ab8169044a0b3414f8319063a0c6c07c89b70f620a0410a8009022d016608d82d300b20a241468415066609ea08dc2070722074c08d82870c65055e1038633006e155428f81b3039613440ab405d80ba0c6c57281cd00be0ccc01b8baf12790176133828a80b30bfc02e828b006e0162145c2070c6600dc2aa851f03660734469818111ed074e14382070c6600dc2aa851f0366072c26888db030224ca08dc0bf0a9e15542cc851f036607340e9811b15c10a1e18d823080bb0b5402e8142850b2aac0c08b4c80b30c6c02c4281806221fa031c063090509ee5f8805e84eb101458a4273807a2af2136c40914f909ae01e8b02828b05140a4426984422daa007c5550a7e0c6c007410186760404183425d807e2bc2124c407169d07762048a2e83230dbc234415f83ba06440af4243960600d442e4241880a2b4211fc407161508e60208a2e8443092428e421d837229a210dc03f162d086629f8555001d082e18d824883ff102455c41fb85b603aa0f2c4071659074e1528a04828f00f40a341c9807a00dc4804147807e2c0a093caf10f1a049a088c11105c2051a035c33d063601ac5e6416f899205ba0e1c31b03fe09820dfc03d1215038e07180ca837b010401a884c836b101c55f41a7807e291a026c323009906960e68095836e06bc28f8046809b025405f800d01c601320d1c0331035065e01f8b0e83272dac0c5c51f04c1062601d83c680f30c6c03c418786462d820c0c31b047105f602089f882e306ec100416b806e055e01e8902828f00ec47e40af815e087a0a1c2d5051905060dc82a0826f00f45624123867a01ac56e4119957e00f45174115824a287a07fc2d301fd044618e82e8821f0b0c463410b8072)) (q (ReplayFast.packedGroup 6 0x2e4c01f80f681b701044f7402781aa006c01380f90036009c06d8b0303a226545778b0d071a2bdc0db814481f32c140208b48814f010455540278036012401380db032d009e00d80f90092036c08b84d1170e07040e58161014e0cec10d805f004d045e54e8a8d09a207040e5823d13a503e600d80db009200fc13a40db8036039206bc997015e2bc2053c9eb015e2562038c4051371006e00182db032a15ac038801b02b5024604880a680af0c7c02b40a98122000a00ec1db022d00061a981df019e000400e80da80030d4c0008442814f0d4c18b402b83c20c9408d4021809200fc0108b23002e035a010c03f004200ac0538407156e00fc00681330449029e010803f154900ae010803f014e2a0a010c03f0056008404d80a901ca2c5c0c08b12815300fc11680a91241008601b803d007e2afc0108902805700fc015800d801a0d445d78138801b04e4115800c81d306f44298033157d030e02080f8801b03a40618123001a030c07480410247069c58a40e9880e030c09181d7018603a2087c10f036e049209dc04103c5048e06a81388187030c09c82d5028604ec0c28349024505a6019888082cb00bc01c8830827f00bc01c884c801b00f4006413b85922f4a09cc2dd0092062416e816a825f00bc42f41138372124408941298066220a092c1bb1511043e4ba81b91319042601a803b00822062082c8e9006e28a2025c3af0095040e15180f48137083c04d40f9806a216a07bc03d0062217a04dc40900ea012401f807501360124135803d161e04241a7810281af02c406b409b813601d407ac03f0091026e2048075009200f404d40ef837206b204dc075009202dc57c803116062ebc5c1885f06660a3c5c9809b0b8103b60ba89b481cb00f402440d7806221b205bc075016e0122066c40903c9032e01d8af8818f102458140c184661ff205dc37908c902e62028b34816f00dc03a80b681370c7418d89b6812f0b742048b0480eb102403a809700b60b745324097881201d404d80b900ea025c05d40b980ea102405c803905ba231205dc07f14d102e616e8a3c81370b7452b40998066205204ac46b06c60dcc07782ad057e04a2046c7f702c603d203ac40905ba01d2045c031007a00dc40c407580ea0724118803d00fe2bda044c645101501fe18d80d680eb016c16e803d1609016e10781248093003409d80750092016c006818900f32e1c0ca8077881e05b203ac075001a07b40208a491486291424881b900f2044c191883100ee01660048058809300340608049001a101412a404980ea016c006813b03da09940dc83290a7a0124160407997c20bec227405b80b60234006407792e625c44b28963028225ba034c1b7035d016e09c805b001a01a4006804114862914159831b0aee093c0c4405b80b6085c006405b80b60034034c40904a9016e0f380e480930acc13b82d7031100563f180b1106d004e082854a801b287c00a8a59002629bc538800d1396077c02d400d8092298c006833b00ee293a024c00d002a01e4281851d07ce293a009ca1f001a29cc5378a71080a298c02481610025016e00a84d1021d013618d81b9013602e2024c1cf002b28bc00a80bb143e012452c800d002e293c026896b036e0c740d28095008e272c0e584e5031a1352026c017175100560068a4f01761f9452c8a2f143e058c538831b03720264119826f14c60f244e54013947e05d401c80c705ae231a006c20f002629b4006805b062e0c4c1d7813f025e07e4045822e80272ea40098a63002a1f94536800d06260c6402d8a4f143e00340098a6314e229640dc807f067d003650f805b14b207745278a6d06a6272c0098a6308a201340a8833300d2003453881b90b0a06bc0d5819d0a32147428b84e70a7a159c065822103d6059428784ef09e2163c076846f06461132034c1dd149e29b41a989cb0026298c02683330fca0a5453881b9035e06ac28c81610a86139c14180cd00d22e1c463405b8026081c531404d94b2287c0e58a4f03ba004c5318a6d049629c42028a7306a60d0c02d8a6d0372004c531824b0fca0a5407b89cb04961f94044804d12d50226047824b02d203e41b6818a80b729b41a981dd0112293c5368a1f14e206e40098a630fca0a5402d80f7863209e429f816f147d016e07b81c503de016c004818a83bb004c0ee8a628027004c527418b831628fa009ca1f14da08240098a58839f2e1c087401386660d441a78a73080e28bc4e581cf14e22f1405381b90a321f94273801301c625aa119c163039a06aa104cbaf021d081e2028a7280931024531401386660d4404789cb039e06bc28c851d0a2e000c273853d09f6287c00480cb029a053c41c8013009209da025c309009506a601c88ac82e3229c01b89c4825b00dc47e400b862a002c18b411b82e20e6c18a405381220d3409680528117046c1b983790625006e0d482f9009e006c045405d80ba2bbc1238a3c80bb081c02e8209165d081e526820514d50176103805c82470784154812300de022c5fb825917d908b601c8af883c30e6c0f0419980720662113c163029908965508a1f156a00144ec41e7841e0d3c0844107846e079c083422186420a4c13c4219863a086210ac033106d084e27e84d30985042e020810a841f083c1098037002e083c109822105ba00ec52c40c9836e) (ReplayFast.packedGroup 6 0x37423980b2800300cc0008409006228a200ac015000200ac00a800d014e2a42015c037006600540768037005606dc020800d10e604cc4d5402b806e00cc0068037005600fc5ae82a116ad00fe006805b018900ae01b8015005600fc0e5815d02c201940588133029a140c28084e30a3600f45b5820500ea016c0244075801a20340b382ab13610196006803d106d00fe00a8011023e06aa01bc00d006e090c0068015002200ac058813315ee1fec4ca81b7007e021c2708501023e087a01fc00d06462c2201bc0ed002b00ac006803f006e073403a80a1002a035405f800d039a2c240068bc503a6145c005808f0ace2bdc0328b06817f0034584815f0b090056015803700ea0284006803d042a00f4021800d002a087411940a1801a024c5484075881200de01f8037025229f44268107158603f40898aba806f02c4099803f00b603fc01b8a7d12ea29fc54380bf01f900de0998075006e101407e81f70142260c01e896080eb1fbc01e87dc806f0034090402b81b600dc0158125000200da015c02b03ea00dc204819a806f0034503800d01b6280c4f78037019e07d40d44037801a036c50189ef05fe01d401b8a0902822812083c05b01fd036e02080db000204f206dc00d01b5031e00b8aca80bf003408a403f801a00fc000805e807f012401e8107007e031a056c0ad02e605e458840898112281a09ac00d1221048e10781228117083c0454027841e009a099c20f1725046e107811a802b083c00a4131841e2e42097c20f09a902ce10780b2825b28d420282dd145904ae264800e81ff03fc51b4099801a026203bc077017502c610780b08007083c0014129806600f44174045808a0562053c0ed014d045608a8aee824f2cc40db89b2824b102408c4123806602c44284117822e03f2090c273145901c60388a8c822f01fc07c4115802e2b32085c40905ba2c22063c00d018d0426006808081fb03f45624107807e046207ec03d1465037e09a817501bd028619181b902fe14fc29d84e50a3e15bc04380a101cf06c40d7844d01ce041a07cc03901e903de1ce8aea81eb23a401e88bc81db07d400840d7863a061a06acabd01a7026c58640cf93ca0b740c940a983aa2b4a00bc07105ba042c0388033019e0b74020886d0152005c5c982911341033e16e800d02a9018615c80608107063c0414071881201c2065c8ad0c8a1f1a062c0411699022e045880880a7110c048805303f1005e00b8b22817f06ec19181b28177101c2048b3880270c7c00981208097012c05d833081730e34111408f85ba2652005c2cb011e002a057c12715dd02a616e8b2281330b7459e402b82e200e40154077880e0b745a0405980b201da04ac1d300821024124408b816221da042c039126101e6203840916b101de084812f120500a60a8840700522aca036c00d01ed016601c805880d700fc0b5403b80362a12000c0010021001e00380108037006c008401f802200ec4698077003d00ee036806b05ba00ea036c011007209b2013c3a1004d00a62048028806f276c00689d6805700f445140118056004446a8011033100ae00881d8804f12bc0138314802300440158037002e02c40368099117d01b600b80b1011500de036802b802200e401b802b1476005c058402b81160592013c0c507722f72005c02b00150046013801100f200e44604079807a009e0088a39025a004601380790022012445f88cd010a23440a088ca810b00cc40a808502ea232a042c585080a072c04a88ce802300f403c88ff002202fa03cc039006e1f7c03c80271476291417f81b90576059429f817f12c604c45c94079806e08a40138037007228ec3ef8079138a101452380cf02c206fc5224079802e05ec4b18b9302c9009e0138085004e01de16e80fc807700ec1634071807a2932013c02700e204ac480407380822c12038c027054d018e0318b6a804f009c038807305ba01044894073807201c601388fd00e2009e01382dd01c9016602081a2804f016416e802680b30b74039803b001a03dc09781f300b2265a039c2dd019501c616e827e804f040c48140018206009c00081f515e1009e00081f50275000600380790036009c000808f09a22e1c0fa81cb02c2012401f80e501ad00060fa80f5004e00040388b8702c213440e581f5035606e45894071970e058426881cb03ea00cc2c5851709f601040388b93015e03b40a54071815a052a000c19507c6006c0038027000201cc5c3816103ea02a458b8805160201dc14a8b9300e22672054c01b000e009c0008073170e05840fa80a9172601044098b4313760a5403840a9808204a2039c1f502fa01ca000c001015101de01a886680e703ec50740718426087a013c1f501ea07d408a40078206006c00682ff09a22e1c0e5816103ea001c01380af00e60684047807104d501ce00381f5170e058426881cb015e01cc202807680e701cc58a407780360034135804880e726e45c98168804f02e4592400783ea006c00680071555006e06a820f004e006c02fc1470091009e00d8027032a2e1c03b8049007e012401e8274804f017c013804900e6065a02fc0d5004e017c039819080bf009c039804904ba012426881cb0436017c19c833b007e27c40e08b1480e70394013c027032a134416d807307c2034a07bc103161d009e00d8049004e))) (q (q (ReplayFast.packedGroup 5 0x242048acf001210240078009001a00240ff400f818e2aea005c4090012002c3f7800f01ea02c409f400f800210240028983158202c407482db01d62aea005c0010012102400580050fa61fcc3f8800d8812010401c811903f603d2005c009000210240028041006600e408c80f50162048c40f81fb10a90026000801a800b000400d800f01ca002c16e8009001a002c0108005002200d43fe401182ae010c01a805917060a3c0568061162100160798049001600240368407001a0014008806b026602d443240118266209a007c2dd00150036005800d041a0b74019813310e1003609980c280170024005840915221024049400b801210240f88009081200340058b0902ea2d5a005c00b0012102408a831b0372003c100803d01a9003e138800f00fe0122007c1b9120203440b7800e801b0024204800d1642026c59b81b902ce0062006c00908120454008800900160394006401180121024005800d0072027c0088bcb007a140c1058a688023032c03f8088801b003408581b90256053a006c4090321002e00480010812002c0998874801700040198b0480130024005800100662b02005c00900160024021802f01d203d403f80fc801700cc55d4009801204cc426400983ae0004004813310a90026099811710a1001e05d80a8800703dc000c0030812002c0008003016e00240068007026a240449b8141033d001e003805f007200345848015002202441c18007001a03540058001000602dc004849100ba018a008c00d03a6000a005c001001a002c0428b0680171024001c003000e00040824003800e000a004c001003d000e07c8001801a0004005810d00021024006800b15ee0034005800310ba000406980091612044c577400b80120004001800d002e004404d8033001621ec0a0887880230004001800d00660362005c40900010026000800d02ee00cc0008003001a06d2000c0030012000c00380010016210406f80ef01f9002e001803300150006001800b04060002005c007001a00c455e4001800e0034417800114590026003884f0002017a001c00b0012000c0068094801700240018007023201040054009802200245ba80150006003406680070482017a008c0b100b6000c00680110056102405e805d00f200a40f481d28023000c003812d007a002e00381088007004400581c50022009401381c7072a002c165811b009612cc0f0818300ce0e6c16d856b000604c4041804f00a201bc11a801c8057005c003800d00be01c457a8991011a2bb2008c0b102660044029835308d600ac1174011802a03ca003c00701f6005400881f501e500c6000884c8057) (ReplayFast.packedGroup 4 0xb740108005080e00244dc8811036e003a004c0090026003416e8021000a01ec14780150fae058c02689b6802b004c00681b7063a097c137851d0021002600982dd0042005400c81b7001200e44f881b70181006600288970072265a00ac00d05ba0084009800505222ebc5c187d712b60ccc1478233015604da009c00d05ba008420380050fda007c4bf8ab7175e02d4023833313b213b40e680e28023054c034400f814a089a006c2dd0002101c0028ab516c600844d98127101e058c11981ab1416072c03d812f065a071406b80230cf5002e00581030131002e003810305ba01dc00289a90042201c55281b702c608cc0d58a01039604bc59f80e10139002600f88af04661f22003c00702060462003c2dd0242000e204800900062aec0008409000a002400189831582002c07e4003801210240eb80090812101413e8005001e263c0018081001a001a007c0010012102400280fd00222b044c18abb0017002c00781bb00260c7c202840900aa05fc272851f0a76015c2b780e680230004204800901fa003c00280f1021e00f400a80ff095e00440fe8487005a123c1c18553146100460008009081200140078011036207a428f8a7f007608644ba4015801e06cc008c00100121024002898b15ce003456b400f8012102400289850002)) (q (ReplayFast.packedGroup 3 0x240088b5d023a29aa008c0110b06003c5bb84e30012005400c80031611006600580030012001c1028211006603240b1808a8023002c00384c90021003e00580070a06147400740158026002c0db8007080e0c7c080822300ae028c226844f070a01f423e858901de13d40224013800200240018007001a2d24005809b16aa025c1088b50801b0004001800900e6000c002800904a2002c003800d0a96155427d80118a3e003e008821e801b000c004800d071a052405c8b36801b001c00480030082034a005c00900062a8c0008003000a00244be801f155a002c0fd8aaa8017000c0e18009800e002c0818013001a) (q (ReplayFast.packedGroup 2 0x6c001800715d9000e000800f0036000c0058007022202ba007c0010036001c579400d8082046416e80030017000400d81150002002600d8007800e000c0048005001e026c4d8800b040a2652005c0010016000c0048005001e00344d589af135a2dac28e820b134d003e0078013001606dc003809b0006) (ReplayFast.packedGroup 1 0x18001000a006c00640058002000c00480168007000400d8003000a001c4c840038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17882 : (runProg 6 (evenMask 217) (s17882,get4 s17882 0) p17882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h77 h85 h89 h114 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s17882 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6824 u85 85) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1482,(R Z7354 u98 98),Z1482,Z1482⟩,(R u112 Z2485 112),Z5066⟩,⟨⟨Z380,Z7014,Z380,Z380⟩,⟨(R u51 Z1773 51),(R Z7492 u82 82),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R (R Z3126 u53 53) u57 57),Z5432⟩,⟨⟨Z622,(R Z7109 u85 85),Z622,Z622⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7651 u85 85) u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3493,Z6038⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z7212 u82 82) u122 122),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2292,Z3848,(R (R Z6384 u82 82) u118 118)⟩⟩,⟨⟨⟨Z186,(R Z6905 u85 85),Z186,Z186⟩,⟨(R u32 Z1535 32),(R (R Z7404 u77 77) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2748,Z5122⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z7052,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1866 u98 98),(R (R Z7514 u82 82) u89 89),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R Z3208 u118 118),Z5506⟩,⟨⟨Z735,(R Z7129 u98 98),Z735,Z735⟩,⟨Z2150,(R (R Z7688 u89 89) u98 98),Z2150,Z2150⟩,Z3572,Z6106⟩,⟨⟨(R u32 Z1219 32),(R Z7240 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2338,Z3878,(R (R Z6494 u89 89) u98 98)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z6946 u82 82),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u32 Z1580 32),(R (R Z7427 u77 77) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2865 u52 52) u55 55),Z5184⟩,⟨⟨Z518,(R (R Z7071 u77 77) u89 89),Z518,Z518⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z7571 u85 85),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u112 (R u96 Z3306 96) 112),Z5618⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7153 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2217,(R Z7746 u98 98),Z2217,Z2217⟩,Z3642,Z6162⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z7293 u77 77) u82 82),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u112 Z2390 112),Z4802,(R Z6726 u118 118)⟩⟩,⟨⟨⟨(R u5 Z302 5),(R Z6975 u85 85),(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1649 96),(R (R Z7452 u77 77) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3035,Z5263⟩,⟨⟨Z565,(R (R Z7090 u82 82) u118 118),Z565,Z565⟩,⟨(R u119 Z2022 119),(R Z7602 u122 122),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3417,Z5745⟩,⟨⟨Z989,(R Z7189 u77 77),Z989,Z989⟩,⟨Z2241,(R Z7800 u122 122),Z2241,Z2241⟩,Z3756,(R (R Z6304 u77 77) u85 85)⟩,⟨⟨(R Z1409 u89 89),(R Z7318 u82 82),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2436 112),Z4956,(R (R Z6782 u77 77) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6851 u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1486,Z7369,Z1486,Z1486⟩,(R u51 (R u49 Z2591 49) 51),Z5070⟩,⟨⟨Z404,Z7037,Z404,Z404⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7498 u82 82) u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z3155 u117 117),Z5457⟩,⟨⟨(R u5 Z632 5),(R (R Z7115 u85 85) u122 122),(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z2110,(R (R Z7657 u85 85) u122 122),Z2110,Z2110⟩,Z3505,(R Z6048 u82 82)⟩,⟨⟨Z1148,Z7220,Z1148,Z1148⟩,Z2307,Z3859,(R Z6400 u82 82)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6921 u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z7411 u77 77) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2755 u50 50) u53 53),Z5140⟩,⟨⟨Z495,(R Z7057 u89 89),Z495,Z495⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z7528 u82 82) u98 98) u122 122),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3234,Z5540⟩,⟨⟨Z739,(R Z7135 u98 98),Z739,Z739⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z7700 u89 89) u118 118),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3614,Z6118⟩,⟨⟨(R u96 Z1244 96),(R Z7249 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2351 48),Z3884,(R (R Z6552 u98 98) u118 118)⟩⟩,⟨⟨⟨(R u5 Z257 5),(R Z6951 u82 82),(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u96 Z1601 96),(R (R Z7433 u77 77) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2959,Z5225⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7075 u77 77),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z2004,(R Z7577 u85 85),Z2004,Z2004⟩,Z3328,Z5632⟩,⟨⟨Z894,(R (R Z7164 u118 118) u122 122),Z894,Z894⟩,⟨Z2226,Z7769,Z2226,Z2226⟩,Z3688,(R Z6188 u85 85)⟩,⟨⟨(R (R Z1359 u82 82) u122 122),(R Z7298 u77 77),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,(R u48 Z2403 48),Z4854,Z6740⟩⟩,⟨⟨⟨(R u5 Z315 5),(R (R Z6982 u89 89) u98 98),(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1653 96),(R (R Z7458 u77 77) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z3049 u115 115) u121 121),Z5267⟩,⟨⟨Z588,(R Z7095 u85 85),Z588,Z588⟩,⟨(R u48 Z2045 48),(R Z7615 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3427,Z5841⟩,⟨⟨(R u116 Z1024 116),(R Z7193 u77 77),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u48 Z2254 48),Z3762,(R Z6314 u77 77)⟩,⟨⟨(R u32 Z1426 32),(R Z7329 u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2472 112),Z4992,(R (R Z6790 u77 77) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6861,Z159,Z159⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z7378 u118 118),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u116 (R u114 Z2668 114) 116),Z5083⟩,⟨⟨(R u65 Z447 65),(R Z7041 u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1819,(R (R Z7503 u82 82) u85 85),Z1819,Z1819⟩,Z3163,Z5461⟩,⟨⟨Z671,(R Z7119 u89 89),Z671,Z671⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7662 u85 85) u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3515,(R Z6058 u89 89)⟩,⟨⟨Z1191,(R (R Z7227 u85 85) u89 89),Z1191,Z1191⟩,Z2314,Z3863,(R Z6460 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R (R Z6934 u77 77) u85 85),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1560 96),(R Z7416 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u119 Z2822 119),Z5145⟩,⟨⟨Z505,Z7061,Z505,Z505⟩,⟨Z1924,(R (R Z7536 u82 82) u122 122),Z1924,Z1924⟩,(R u119 Z3252 119),Z5601⟩,⟨⟨(R Z772 u77 77),(R Z7140 u118 118),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z7705 u89 89),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3618,(R Z6130 u98 98)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7264,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2376 112),Z4751,(R Z6618 u122 122)⟩⟩,⟨⟨⟨Z291,(R Z6961 u98 98),Z291,Z291⟩,⟨(R u96 Z1606 96),(R (R Z7437 u77 77) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2999,Z5240⟩,⟨⟨Z548,(R Z7081 u77 77),Z548,Z548⟩,⟨Z2014,(R Z7586 u89 89),Z2014,Z2014⟩,Z3339,Z5658⟩,⟨⟨Z936,(R Z7171 u122 122),Z936,Z936⟩,⟨Z2230,(R Z7777 u118 118),Z2230,Z2230⟩,Z3703,(R Z6248 u85 85)⟩,⟨⟨Z1380,(R (R Z7304 u77 77) u122 122),Z1380,Z1380⟩,(R u48 Z2411 48),Z4911,(R Z6749 u77 77)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6993 u98 98),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1657 96),(R (R Z7465 u77 77) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z3078 u52 52),Z5303⟩,⟨⟨Z606,Z7099,Z606,Z606⟩,⟨(R u112 Z2058 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3437,Z5954⟩,⟨⟨Z1095,(R (R Z7199 u77 77) u122 122),Z1095,Z1095⟩,(R u112 Z2273 112),Z3816,(R (R Z6332 u77 77) u118 118)⟩,⟨⟨(R u96 Z1445 96),(R Z7335 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2477 112),Z5015,(R Z6808 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6889 u85 85),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1522 32),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u116 Z2672 116),Z5105⟩,⟨⟨Z472,Z7046,Z472,Z472⟩,⟨(R u116 Z1852 116),(R (R (R Z7509 u82 82) u85 85) u122 122),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3181,Z5494⟩,⟨⟨Z715,(R (R Z7125 u89 89) u122 122),Z715,Z715⟩,⟨Z2136,(R (R Z7668 u85 85) u118 118),Z2136,Z2136⟩,Z3555,Z6074⟩,⟨⟨(R u32 Z1209 32),(R Z7231 u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2329,Z3869,(R (R Z6474 u85 85) u118 118)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R Z6938 u77 77),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1574 32),(R (R (R Z7423 u77 77) u85 85) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5160⟩,⟨⟨Z509,Z7067,Z509,Z509⟩,⟨Z1943,(R (R Z7567 u85 85) u89 89),Z1943,Z1943⟩,(R u48 (R u32 Z3280 32) 48),Z5610⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7145,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2203,(R Z7739 u98 98),Z2203,Z2203⟩,Z3633,Z6144⟩,⟨⟨Z1316,Z7270,Z1316,Z1316⟩,(R u112 Z2386 112),Z4773,(R Z6686 u118 118)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6971 u85 85) u89 89),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1645 96),(R (R Z7445 u77 77) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u51 Z3008 51),Z5248⟩,⟨⟨(R Z560 u67 67),(R (R Z7085 u82 82) u98 98),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z2018,(R (R Z7594 u98 98) u122 122),Z2018,Z2018⟩,Z3395,Z5736⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7176 u85 85),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2236,(R Z7789 u118 118),Z2236,Z2236⟩,Z3719,(R Z6282 u122 122)⟩,⟨⟨Z1395,(R Z7312 u82 82),Z1395,Z1395⟩,(R u112 Z2431 112),Z4927,Z6757⟩⟩,⟨⟨⟨Z375,(R Z7006 u122 122),Z375,Z375⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7473 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z3108,Z5342⟩,⟨⟨Z616,Z7105,Z616,Z616⟩,⟨(R u112 Z2071 112),(R (R Z7644 u85 85) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3456,(R Z5990 u98 98)⟩,⟨⟨Z1114,(R (R Z7204 u82 82) u89 89),Z1114,Z1114⟩,(R u112 Z2280 112),Z3831,(R (R Z6358 u82 82) u89 89)⟩,⟨⟨(R u96 Z1456 96),(R Z7342 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2481 112),Z5060,(R (R Z6819 u85 85) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R Z6826 u85 85) u122 122),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1483,Z7362,Z1483,Z1483⟩,(R u112 Z2487 112),Z5067⟩,⟨⟨Z382,Z7015,Z382,Z382⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7493 u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R Z3130 u53 53) u57 57),Z5436⟩,⟨⟨(R u5 Z626 5),(R Z7110 u85 85),(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7652 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3495,(R Z6042 u77 77)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7215 u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2295,Z3849,(R (R Z6392 u82 82) u122 122)⟩⟩,⟨⟨⟨Z187,(R Z6914 u122 122),Z187,Z187⟩,⟨(R u96 Z1547 96),(R (R (R Z7408 u77 77) u82 82) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2749,Z5127⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7053 u77 77),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1871,(R (R Z7522 u82 82) u98 98),Z1871,Z1871⟩,(R (R Z3210 u118 118) u122 122),Z5507⟩,⟨⟨Z736,(R Z7130 u98 98),Z736,Z736⟩,⟨Z2156,(R (R Z7689 u89 89) u98 98),Z2156,Z2156⟩,Z3579,(R Z6110 u77 77)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7243 u89 89) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2344 u77 77),Z3880,(R Z6498 u89 89)⟩⟩,⟨⟨⟨Z247,(R (R Z6947 u82 82) u85 85),Z247,Z247⟩,⟨(R u32 Z1582 32),(R (R (R Z7429 u77 77) u85 85) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2866 u52 52),Z5185⟩,⟨⟨Z519,(R (R Z7072 u77 77) u98 98),Z519,Z519⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z7573 u85 85) u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R u112 (R u96 Z3309 96) 112),Z5625⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7155 u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2218,(R Z7747 u98 98),Z2218,Z2218⟩,Z3644,Z6164⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z7294 u77 77),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,Z2399,Z4803,Z6731⟩⟩,⟨⟨⟨(R u5 Z303 5),(R (R Z6979 u85 85) u122 122),(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u96 Z1650 96),(R Z7453 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3044,Z5264⟩,⟨⟨Z567,(R (R Z7092 u82 82) u122 122),Z567,Z567⟩,⟨Z2025,Z7605,Z2025,Z2025⟩,Z3418,Z5746⟩,⟨⟨Z992,(R (R Z7190 u77 77) u85 85),Z992,Z992⟩,⟨Z2242,Z7801,Z2242,Z2242⟩,Z3758,(R (R Z6306 u77 77) u89 89)⟩,⟨⟨(R u32 Z1418 32),(R Z7320 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2437 112),Z4981,(R Z6784 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z6853 u122 122),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1490,Z7370,Z1490,Z1490⟩,(R u116 (R u114 Z2665 114) 116),Z5071⟩,⟨⟨Z405,(R Z7038 u77 77),Z405,Z405⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7499 u82 82),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z3156 u117 117) u121 121),Z5458⟩,⟨⟨(R u5 Z633 5),(R Z7116 u85 85),(R u5 Z633 5),(R u5 Z633 5)⟩,⟨Z2113,(R Z7658 u85 85),Z2113,Z2113⟩,Z3510,Z6050⟩,⟨⟨(R Z1173 u55 55),(R Z7222 u118 118),(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2311,Z3860,(R Z6410 u98 98)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6927 u118 118),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z7413 u77 77) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2757 u50 50) u53 53),Z5142⟩,⟨⟨Z499,(R Z7058 u98 98),Z499,Z499⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7531 u82 82),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R Z3235 u55 55),Z5541⟩,⟨⟨Z740,(R Z7136 u98 98),Z740,Z740⟩,⟨(R Z2184 u98 98),(R (R Z7702 u89 89) u122 122),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3615,(R Z6122 u85 85)⟩,⟨⟨(R u96 Z1247 96),Z7257,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2363 48),Z3885,(R Z6584 u118 118)⟩⟩,⟨⟨⟨Z262,(R (R Z6956 u82 82) u122 122),Z262,Z262⟩,⟨(R u96 Z1603 96),(R (R (R Z7434 u77 77) u89 89) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2962,Z5230⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7077 u77 77) u118 118),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u119 Z2006 119),(R (R Z7578 u89 89) u98 98),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3333,Z5633⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7165 u118 118),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2227,(R Z7771 u118 118),Z2227,Z2227⟩,Z3697,(R Z6234 u77 77)⟩,⟨⟨Z1360,(R Z7299 u77 77),Z1360,Z1360⟩,(R u48 Z2404 48),Z4861,(R Z6743 u118 118)⟩⟩,⟨⟨⟨Z346,(R Z6983 u89 89),Z346,Z346⟩,⟨(R u96 Z1654 96),(R Z7460 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z3051 u115 115) u121 121),Z5280⟩,⟨⟨Z590,(R Z7096 u89 89),Z590,Z590⟩,⟨(R u48 Z2047 48),Z7616,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3428,Z5845⟩,⟨⟨(R u116 Z1025 116),(R Z7194 u77 77),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2260 48),Z3763,(R Z6318 u77 77)⟩,⟨⟨(R u32 Z1430 32),(R (R Z7332 u85 85) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2473 112),Z5007,(R (R Z6794 u82 82) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6862,Z161,Z161⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z7389 u118 118) u122 122),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u116 (R u114 Z2669 114) 116),Z5091⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z7042 u89 89),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1820,(R (R Z7504 u82 82) u85 85),Z1820,Z1820⟩,Z3166,Z5462⟩,⟨⟨Z676,(R Z7120 u89 89),Z676,Z676⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7664 u85 85) u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3528,(R Z6062 u98 98)⟩,⟨⟨(R u119 Z1192 119),(R (R Z7228 u85 85) u98 98),(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2319,Z3864,(R Z6462 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R (R Z6935 u77 77) u89 89),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u96 Z1561 96),(R (R Z7420 u77 77) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u119 Z2823 119),Z5146⟩,⟨⟨Z506,(R Z7063 u118 118),Z506,Z506⟩,⟨Z1930,(R Z7537 u82 82),Z1930,Z1930⟩,(R u119 Z3255 119),Z5603⟩,⟨⟨(R Z773 u77 77),(R Z7142 u122 122),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z2189,(R (R Z7709 u89 89) u122 122),Z2189,Z2189⟩,Z3619,(R Z6132 u98 98)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7265,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2377 112),Z4757,(R Z6636 u118 118)⟩⟩,⟨⟨⟨Z292,Z6963,Z292,Z292⟩,⟨(R u32 Z1636 32),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u51 Z3004 51),Z5241⟩,⟨⟨Z550,(R Z7082 u82 82),Z550,Z550⟩,⟨(R u119 Z2015 119),(R Z7588 u98 98),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3352,Z5712⟩,⟨⟨(R u51 Z945 51),Z7172,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z2231,(R Z7779 u122 122),Z2231,Z2231⟩,Z3704,(R Z6250 u89 89)⟩,⟨⟨Z1383,(R (R Z7308 u82 82) u85 85),Z1383,Z1383⟩,(R u112 Z2428 112),Z4916,Z6751⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z7001,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1658 96),(R Z7466 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u116 Z3086 116),Z5304⟩,⟨⟨Z612,Z7100,Z612,Z612⟩,⟨(R u112 Z2061 112),(R (R Z7636 u85 85) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3439,(R Z5970 u77 77)⟩,⟨⟨Z1101,(R Z7201 u77 77),Z1101,Z1101⟩,(R u112 Z2274 112),Z3823,(R (R Z6338 u77 77) u122 122)⟩,⟨⟨(R u96 Z1446 96),(R Z7336 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2478 112),Z5016,Z6811⟩⟩⟩,⟨⟨⟨⟨Z179,Z6893,Z179,Z179⟩,⟨(R u32 Z1523 32),(R (R (R Z7401 u77 77) u82 82) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u116 Z2673 116),Z5110⟩,⟨⟨Z475,(R Z7048 u118 118),Z475,Z475⟩,⟨(R u116 Z1854 116),(R (R Z7510 u82 82) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3182,Z5495⟩,⟨⟨Z717,(R Z7126 u89 89),Z717,Z717⟩,⟨Z2144,(R (R Z7670 u85 85) u122 122),Z2144,Z2144⟩,Z3559,(R Z6084 u118 118)⟩,⟨⟨(R u32 Z1210 32),(R (R Z7235 u85 85) u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2332,Z3872,(R (R Z6476 u85 85) u118 118)⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z6939 u77 77),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1575 32),(R (R (R Z7424 u77 77) u85 85) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5167⟩,⟨⟨Z510,(R (R Z7068 u77 77) u82 82),Z510,Z510⟩,⟨Z1948,(R (R Z7568 u85 85) u98 98),Z1948,Z1948⟩,(R u48 (R u32 Z3283 32) 48),Z5612⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7147 u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2204,(R Z7740 u98 98),Z2204,Z2204⟩,Z3637,(R Z6149 u118 118)⟩,⟨⟨Z1317,Z7271,Z1317,Z1317⟩,(R u112 Z2387 112),Z4774,(R Z6688 u118 118)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z6972 u85 85) u98 98),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1646 96),(R (R Z7446 u77 77) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u51 Z3016 51),Z5253⟩,⟨⟨(R Z562 u67 67),(R Z7086 u82 82),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u119 Z2019 119),(R Z7595 u98 98),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3397,Z5738⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7180,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2237,(R Z7794 u122 122),Z2237,Z2237⟩,Z3724,Z6290⟩,⟨⟨Z1396,(R Z7313 u82 82),Z1396,Z1396⟩,(R u112 Z2432 112),Z4932,(R (R Z6779 u77 77) u82 82)⟩⟩,⟨⟨⟨Z377,Z7008,Z377,Z377⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7480 u77 77) u118 118) u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z3109,Z5345⟩,⟨⟨Z617,Z7106,Z617,Z617⟩,⟨(R u112 Z2076 112),(R (R Z7645 u85 85) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3488,Z6026⟩,⟨⟨Z1119,(R (R Z7205 u82 82) u98 98),Z1119,Z1119⟩,(R u112 Z2281 112),Z3832,(R (R Z6362 u82 82) u98 98)⟩,⟨⟨(R u96 Z1458 96),(R Z7344 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2482 112),Z5062,(R Z6820 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R Z6828 u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1484,(R Z7365 u118 118),Z1484,Z1484⟩,(R u51 (R u49 Z2589 49) 51),Z5068⟩,⟨⟨Z392,(R Z7017 u118 118),Z392,Z392⟩,⟨Z1796,(R Z7494 u82 82),Z1796,Z1796⟩,(R (R Z3152 u117 117) u121 121),Z5454⟩,⟨⟨(R u5 Z627 5),(R Z7111 u85 85),(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7653 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3496,(R Z6044 u77 77)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z7216 u89 89),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2301,Z3854,(R Z6396 u82 82)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6917 u77 77),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1548 96),(R (R Z7409 u77 77) u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2750,Z5128⟩,⟨⟨Z488,(R Z7054 u82 82),Z488,Z488⟩,⟨(R u5 Z1880 5),(R (R Z7523 u82 82) u98 98),(R u5 Z1880 5),(R u5 Z1880 5)⟩,Z3211,Z5511⟩,⟨⟨Z737,(R (R Z7132 u98 98) u118 118),Z737,Z737⟩,⟨Z2166,(R Z7697 u89 89),Z2166,Z2166⟩,Z3595,(R Z6112 u77 77)⟩,⟨⟨(R u96 Z1235 96),(R (R Z7245 u89 89) u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2345 u77 77),Z3881,(R Z6532 u89 89)⟩⟩,⟨⟨⟨(R u5 Z255 5),(R (R Z6949 u82 82) u98 98),(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u96 Z1599 96),(R (R (R Z7431 u77 77) u85 85) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u119 (R u116 Z2872 116) 119),Z5186⟩,⟨⟨Z522,(R Z7073 u77 77),Z522,Z522⟩,⟨Z1977,(R (R Z7575 u85 85) u122 122),Z1977,Z1977⟩,(R u112 (R u96 Z3310 96) 112),Z5627⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7156,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2223,(R (R Z7749 u98 98) u118 118),Z2223,Z2223⟩,Z3647,(R Z6174 u77 77)⟩,⟨⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R Z7295 u77 77) u85 85),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,Z2401,Z4828,(R Z6736 u85 85)⟩⟩,⟨⟨⟨Z308,(R Z6980 u85 85),Z308,Z308⟩,⟨(R u96 Z1651 96),(R Z7454 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z3046 u115 115) u121 121),Z5265⟩,⟨⟨Z568,(R Z7093 u82 82),Z568,Z568⟩,⟨(R u48 Z2039 48),(R Z7609 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3420,Z5752⟩,⟨⟨(R Z1014 u52 52),(R (R Z7191 u77 77) u89 89),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2247 48),(R (R Z7809 u118 118) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3760,(R (R Z6308 u77 77) u89 89)⟩,⟨⟨(R u32 Z1419 32),Z7323,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2458 48),Z4984,(R Z6785 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6855,Z141,Z141⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7372 u118 118),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u116 (R u114 Z2666 114) 116),Z5072⟩,⟨⟨(R u65 Z434 65),(R Z7039 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R Z3157 u117 117) u121 121),Z5459⟩,⟨⟨Z634,(R Z7117 u85 85),Z634,Z634⟩,⟨Z2116,(R Z7659 u85 85),Z2116,Z2116⟩,Z3512,(R Z6054 u85 85)⟩,⟨⟨(R u119 Z1181 119),(R Z7224 u122 122),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2312,Z3861,(R (R Z6450 u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6932 u77 77) u82 82),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1558 96),(R Z7414 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2759 u50 50) u53 53),Z5143⟩,⟨⟨Z500,Z7059,Z500,Z500⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7532 u82 82),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R Z3236 u55 55),Z5588⟩,⟨⟨Z768,Z7137,Z768,Z768⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7703 u89 89),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3616,(R Z6124 u85 85)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z7258,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2364 48),Z3886,(R Z6592 u122 122)⟩⟩,⟨⟨⟨Z284,(R Z6959 u85 85),Z284,Z284⟩,⟨(R u96 Z1604 96),(R (R Z7435 u77 77) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2970 u50 50) u57 57),Z5236⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7079 u77 77) u122 122),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u119 Z2009 119),(R Z7579 u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3335,Z5634⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7166 u118 118),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2228,(R Z7773 u122 122),Z2228,Z2228⟩,Z3699,(R Z6238 u82 82)⟩,⟨⟨Z1374,(R Z7300 u77 77),Z1374,Z1374⟩,(R u48 Z2408 48),Z4904,(R Z6745 u122 122)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6984 u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1655 96),(R Z7461 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3052,Z5287⟩,⟨⟨Z591,(R Z7097 u98 98),Z591,Z591⟩,⟨(R u48 Z2048 48),(R (R (R Z7633 u85 85) u89 89) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3430,Z5848⟩,⟨⟨(R Z1036 u82 82),(R Z7195 u77 77),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u48 Z2261 48),Z3764,(R Z6320 u77 77)⟩,⟨⟨(R u32 Z1432 32),(R (R Z7333 u85 85) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2475 112),Z5012,(R Z6798 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6886 u77 77),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z7398 u77 77) u82 82),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u116 (R u114 Z2670 114) 116),Z5097⟩,⟨⟨Z459,Z7044,Z459,Z459⟩,⟨Z1822,(R (R Z7505 u82 82) u85 85),Z1822,Z1822⟩,Z3167,Z5475⟩,⟨⟨Z695,(R Z7121 u89 89),Z695,Z695⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7665 u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3536,Z6066⟩,⟨⟨(R u119 Z1193 119),(R Z7229 u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2326,Z3866,(R Z6464 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R (R Z6936 u77 77) u98 98),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1570,(R Z7421 u77 77),Z1570,Z1570⟩,(R u119 Z2833 119),Z5147⟩,⟨⟨Z507,(R Z7065 u122 122),Z507,Z507⟩,⟨Z1936,(R Z7539 u82 82),Z1936,Z1936⟩,Z3260,Z5605⟩,⟨⟨(R Z774 u77 77),Z7143,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2191,(R Z7710 u89 89),Z2191,Z2191⟩,Z3620,Z6134⟩,⟨⟨Z1307,(R Z7267 u118 118),Z1307,Z1307⟩,(R u112 Z2378 112),Z4758,(R (R Z6680 u118 118) u122 122)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6964,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1642 32),(R (R (R Z7441 u77 77) u89 89) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3005,Z5242⟩,⟨⟨Z557,(R (R Z7083 u82 82) u85 85),Z557,Z557⟩,⟨Z2016,(R Z7590 u98 98),Z2016,Z2016⟩,Z3359,Z5720⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7173 u77 77),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2232,Z7781,Z2232,Z2232⟩,Z3706,(R Z6254 u98 98)⟩,⟨⟨Z1385,(R (R Z7309 u82 82) u89 89),Z1385,Z1385⟩,(R u112 Z2429 112),Z4924,(R Z6752 u85 85)⟩⟩,⟨⟨⟨Z353,Z7002,Z353,Z353⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7469 u77 77) u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R Z3101 u122 122),Z5305⟩,⟨⟨Z613,(R Z7102 u118 118),Z613,Z613⟩,⟨(R u112 Z2065 112),(R (R (R Z7640 u85 85) u89 89) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3452,(R Z5974 u82 82)⟩,⟨⟨Z1102,(R Z7202 u82 82),Z1102,Z1102⟩,(R u112 Z2275 112),Z3829,(R Z6348 u77 77)⟩,⟨⟨(R u96 Z1450 96),(R (R Z7338 u85 85) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2479 112),Z5057,(R Z6815 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z181,(R Z6902 u77 77),Z181,Z181⟩,⟨(R u32 Z1531 32),(R (R Z7402 u77 77) u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u116 Z2674 116),Z5116⟩,⟨⟨Z478,(R Z7050 u122 122),Z478,Z478⟩,⟨(R u116 Z1863 116),(R (R Z7511 u82 82) u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3194,Z5497⟩,⟨⟨(R Z720 u77 77),(R Z7127 u89 89),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z2145,(R (R (R Z7679 u85 85) u118 118) u122 122),Z2145,Z2145⟩,Z3560,Z6094⟩,⟨⟨(R u32 Z1212 32),(R Z7237 u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2333,Z3874,(R Z6488 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R (R Z6941 u77 77) u118 118),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u32 Z1576 32),(R (R Z7425 u77 77) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5178⟩,⟨⟨Z511,(R Z7069 u77 77),Z511,Z511⟩,⟨Z1954,(R Z7569 u85 85),Z1954,Z1954⟩,(R u48 (R u32 Z3284 32) 48),Z5614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7149 u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2205,(R Z7741 u98 98),Z2205,Z2205⟩,Z3639,(R Z6151 u118 118)⟩,⟨⟨Z1322,(R Z7273 u118 118),Z1322,Z1322⟩,(R u112 Z2388 112),Z4779,Z6712⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6973 u85 85),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1647 96),(R (R (R Z7448 u77 77) u98 98) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3031,Z5260⟩,⟨⟨(R Z563 u67 67),(R Z7087 u82 82),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u119 Z2020 119),Z7598,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3399,Z5743⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7183 u118 118),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2239,(R Z7795 u122 122),Z2239,Z2239⟩,Z3738,(R (R Z6294 u77 77) u82 82)⟩,⟨⟨Z1404,(R (R Z7315 u82 82) u118 118),Z1404,Z1404⟩,(R u112 Z2434 112),Z4942,(R Z6780 u77 77)⟩⟩,⟨⟨⟨Z378,(R Z7011 u118 118),Z378,Z378⟩,⟨Z1765,(R (R Z7489 u82 82) u85 85),Z1765,Z1765⟩,Z3115,Z5368⟩,⟨⟨(R u5 Z620 5),(R (R Z7107 u85 85) u89 89),(R u5 Z620 5),(R u5 Z620 5)⟩,⟨Z2079,(R (R (R Z7649 u85 85) u98 98) u122 122),Z2079,Z2079⟩,Z3489,Z6030⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7206 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u112 Z2286 112),Z3842,(R (R Z6364 u82 82) u98 98)⟩,⟨⟨Z1466,(R (R Z7348 u89 89) u118 118),Z1466,Z1466⟩,(R u112 Z2483 112),Z5063,(R Z6821 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),(R Z6840 u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1485,(R Z7367 u122 122),Z1485,Z1485⟩,(R u51 (R u49 Z2590 49) 51),Z5069⟩,⟨⟨Z403,(R (R Z7028 u118 118) u122 122),Z403,Z403⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7496 u82 82) u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z3153 u117 117) u121 121),Z5455⟩,⟨⟨Z628,(R (R Z7113 u85 85) u118 118),Z628,Z628⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7655 u85 85) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3498,(R Z6046 u82 82)⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z7217 u98 98),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2305,Z3858,(R Z6398 u82 82)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6920 u85 85),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1549 96),(R (R Z7410 u77 77) u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2754,Z5133⟩,⟨⟨Z491,(R Z7056 u85 85),Z491,Z491⟩,⟨Z1899,(R (R Z7524 u82 82) u98 98),Z1899,Z1899⟩,(R Z3233 u55 55),Z5537⟩,⟨⟨Z738,(R (R Z7134 u98 98) u122 122),Z738,Z738⟩,⟨Z2169,(R Z7698 u89 89),Z2169,Z2169⟩,Z3613,(R Z6114 u82 82)⟩,⟨⟨(R u96 Z1241 96),(R Z7248 u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2349 48),Z3883,(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R u5 Z256 5),(R Z6950 u82 82),(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u96 Z1600 96),(R (R Z7432 u77 77) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2958,Z5198⟩,⟨⟨Z531,(R Z7074 u77 77),Z531,Z531⟩,⟨(R Z2002 u55 55),(R Z7576 u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3326,Z5630⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7157,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2224,(R (R Z7751 u98 98) u122 122),Z2224,Z2224⟩,Z3675,(R Z6186 u85 85)⟩,⟨⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R Z7296 u77 77) u89 89),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,(R u48 Z2402 48),Z4831,Z6739⟩⟩,⟨⟨⟨Z309,(R Z6981 u85 85),Z309,Z309⟩,⟨(R u96 Z1652 96),(R (R Z7456 u77 77) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z3047 u115 115) u121 121),Z5266⟩,⟨⟨Z580,(R Z7094 u82 82),Z580,Z580⟩,⟨(R u48 Z2041 48),(R Z7613 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3424,Z5800⟩,⟨⟨(R u116 Z1022 116),(R (R Z7192 u77 77) u98 98),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u48 Z2249 48),Z3761,(R (R Z6310 u77 77) u98 98)⟩,⟨⟨(R u32 Z1420 32),Z7324,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2471 48),Z4985,(R Z6786 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6856,Z158,Z158⟩,⟨(R (R Z1514 u85 85) u89 89),Z7376,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u116 (R u114 Z2667 114) 116),Z5078⟩,⟨⟨(R u65 Z441 65),Z7040,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1818,(R (R (R Z7502 u82 82) u85 85) u98 98),Z1818,Z1818⟩,Z3158,Z5460⟩,⟨⟨(R u5 Z638 5),(R (R Z7118 u89 89) u98 98),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨Z2122,(R Z7660 u85 85),Z2122,Z2122⟩,Z3514,(R Z6056 u85 85)⟩,⟨⟨(R u119 Z1184 119),Z7225,(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2313,Z3862,(R (R Z6452 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z6933 u77 77),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1559 96),(R Z7415 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u119 Z2821 119),Z5144⟩,⟨⟨Z503,Z7060,Z503,Z503⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7534 u82 82) u118 118),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u119 Z3248 119),Z5598⟩,⟨⟨(R Z771 u77 77),Z7138,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z7704 u89 89),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3617,(R Z6126 u89 89)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7262 u122 122),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2375 112),Z4741,Z6596⟩⟩,⟨⟨⟨Z286,(R Z6960 u89 89),Z286,Z286⟩,⟨(R u96 Z1605 96),(R (R Z7436 u77 77) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2971 u50 50) u57 57),Z5237⟩,⟨⟨Z539,(R Z7080 u77 77),Z539,Z539⟩,⟨Z2010,(R Z7581 u89 89),Z2010,Z2010⟩,Z3337,Z5636⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7170 u122 122),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2229,Z7774,Z2229,Z2229⟩,Z3701,(R Z6246 u85 85)⟩,⟨⟨Z1376,(R (R Z7302 u77 77) u118 118),Z1376,Z1376⟩,(R u48 Z2410 48),Z4910,Z6746⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6985 u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1656 96),(R (R Z7463 u77 77) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z3077 u52 52),Z5298⟩,⟨⟨Z600,Z7098,Z600,Z600⟩,⟨(R u48 Z2050 48),(R (R Z7634 u85 85) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3434,Z5860⟩,⟨⟨(R u5 Z1050 5),(R (R Z7197 u77 77) u118 118),(R u5 Z1050 5),(R u5 Z1050 5)⟩,(R u112 Z2269 112),Z3813,(R Z6322 u77 77)⟩,⟨⟨(R u96 Z1440 96),(R Z7334 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2476 112),Z5014,(R Z6806 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6887 u82 82),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1519,(R (R (R Z7399 u77 77) u82 82) u85 85),Z1519,Z1519⟩,(R u116 Z2671 116),Z5103⟩,⟨⟨Z471,Z7045,Z471,Z471⟩,⟨(R u116 Z1850 116),(R (R (R Z7507 u82 82) u85 85) u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3175,Z5488⟩,⟨⟨Z714,(R (R Z7123 u89 89) u118 118),Z714,Z714⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7666 u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3553,Z6070⟩,⟨⟨(R Z1195 u85 85),(R Z7230 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2327,Z3868,(R Z6468 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z6937 u77 77),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1573 32),(R Z7422 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5152⟩,⟨⟨Z508,Z7066,Z508,Z508⟩,⟨Z1941,(R Z7544 u82 82),Z1941,Z1941⟩,(R u48 (R u32 Z3274 32) 48),Z5606⟩,⟨⟨Z777,Z7144,Z777,Z777⟩,⟨Z2200,(R (R Z7738 u98 98) u122 122),Z2200,Z2200⟩,Z3632,Z6142⟩,⟨⟨Z1315,(R Z7269 u122 122),Z1315,Z1315⟩,(R u112 Z2385 112),Z4763,(R Z6684 u118 118)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6966 u118 118),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1643 96),(R (R Z7444 u77 77) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u51 Z3007 51),Z5247⟩,⟨⟨(R Z559 u67 67),(R (R Z7084 u82 82) u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u119 Z2017 119),(R (R Z7592 u98 98) u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3394,Z5727⟩,⟨⟨Z967,(R Z7174 u82 82),Z967,Z967⟩,⟨Z2235,(R (R Z7788 u118 118) u122 122),Z2235,Z2235⟩,Z3716,(R Z6274 u118 118)⟩,⟨⟨Z1394,(R Z7311 u82 82),Z1394,Z1394⟩,(R u112 Z2430 112),Z4926,Z6756⟩⟩,⟨⟨⟨Z372,(R Z7004 u118 118),Z372,Z372⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7471 u77 77) u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z3105,Z5306⟩,⟨⟨Z614,(R Z7104 u122 122),Z614,Z614⟩,⟨(R u112 Z2067 112),(R (R Z7643 u85 85) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3455,(R Z5982 u85 85)⟩,⟨⟨Z1105,(R (R Z7203 u82 82) u85 85),Z1105,Z1105⟩,(R u112 Z2279 112),Z3830,(R (R Z6356 u82 82) u85 85)⟩,⟨⟨(R u96 Z1451 96),(R (R Z7340 u85 85) u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2480 112),Z5059,(R (R Z6818 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z184,Z6904,Z184,Z184⟩,⟨(R u32 Z1533 32),(R (R Z7403 u77 77) u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R Z2679 u115 115) 116),Z5117⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z7051,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u116 Z1864 116),(R (R Z7513 u82 82) u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R Z3205 u118 118) u122 122),Z5498⟩,⟨⟨(R Z721 u77 77),(R Z7128 u98 98),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z2146,(R (R Z7685 u85 85) u122 122),Z2146,Z2146⟩,Z3561,Z6102⟩,⟨⟨(R u32 Z1218 32),(R Z7239 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2335,Z3875,(R Z6492 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R (R Z6943 u77 77) u122 122),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1578 32),(R (R Z7426 u77 77) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2840,Z5183⟩,⟨⟨Z512,(R (R Z7070 u77 77) u85 85),Z512,Z512⟩,⟨Z1959,(R Z7570 u85 85),Z1959,Z1959⟩,(R u112 (R u96 Z3300 96) 112),Z5615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7150,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2212,(R (R Z7745 u98 98) u122 122),Z2212,Z2212⟩,Z3641,(R Z6158 u122 122)⟩,⟨⟨Z1327,(R (R Z7284 u118 118) u122 122),Z1327,Z1327⟩,(R u112 Z2389 112),Z4789,(R Z6719 u85 85)⟩⟩,⟨⟨⟨Z300,(R Z6974 u85 85),Z300,Z300⟩,⟨(R u96 Z1648 96),(R (R (R Z7450 u77 77) u98 98) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3032,Z5262⟩,⟨⟨(R Z564 u67 67),(R Z7088 u82 82),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z2021,(R Z7600 u118 118),Z2021,Z2021⟩,Z3412,Z5744⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7188 u77 77) u82 82),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2240,(R Z7798 u118 118),Z2240,Z2240⟩,Z3741,(R (R Z6302 u77 77) u85 85)⟩,⟨⟨Z1406,(R (R Z7317 u82 82) u122 122),Z1406,Z1406⟩,(R u112 Z2435 112),Z4955,(R (R Z6781 u77 77) u85 85)⟩⟩,⟨⟨⟨Z379,(R Z7013 u122 122),Z379,Z379⟩,⟨(R u51 Z1771 51),(R (R Z7491 u82 82) u98 98),(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z3121,Z5420⟩,⟨⟨Z621,(R (R Z7108 u85 85) u98 98),Z621,Z621⟩,⟨Z2083,(R (R Z7650 u85 85) u98 98),Z2083,Z2083⟩,Z3491,Z6034⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7207 u82 82),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R u112 Z2287 112),Z3847,(R Z6368 u82 82)⟩,⟨⟨Z1476,(R (R Z7350 u89 89) u122 122),Z1476,Z1476⟩,(R u112 Z2484 112),Z5065,(R Z6822 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17882 ok17882)

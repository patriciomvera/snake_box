import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s22474 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 954870334661230632) (lf 1597579) (lf 1597579)) (node (lf 7583703081) (lf 9150566947541339553850) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 9076743914961557405704) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144046262788374734) (lf 9076707919149887209540) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927828394321764490) (lf 8043618164838932889616) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639157) (lf 141296371826696) (lf 12416639157) (lf 12416639157)) (node (lf 14564384967) (lf 6567788569145960087572) (lf 14564384967) (lf 14564384967)) (lf 1144050661371592886)) (node (node (lf 3959660571) (lf 9298140883638609985564) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 882790193923629082) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 9076680874462378754074) (lf 8389369933) (lf 8389369933)) (lf 3416479)) (node (node (lf 160531650773029) (lf 9298077842039919706156) (lf 160531650773029) (lf 160531650773029)) (node (lf 972891882211819716) (lf 107762944901188) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974953) (lf 8781532975879558823974) (lf 974953) (lf 974953)) (lf 3162451))) (node (node (node (lf 109962438312073) (lf 1144021519950659638) (lf 109962438312073) (lf 109962438312073)) (node (lf 102266796671155) (lf 8855365009061525962828) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 7748434228663000907788) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 8781596043866528170054) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674566190327676371080) (lf 8855139800492854706200) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001394393267) (lf 1157554856002420748) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 9076599806370551054356) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 981871590655615114) (lf 7600896314765679738910) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548449) (lf 1157559254988521498) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 9076870025646728658970) (lf 6376054863) (lf 6376054863)) (lf 3490065)) (node (node (lf 97318121824393) (lf 7600878309163263246382) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 1071965570347876385) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 945847188192903206) (lf 16040960235) (lf 16040960235)) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 6862873421732043227152) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 9298140914424935563348) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089990970819895490) (lf 6125012664882062114830) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664576213) (lf 1107996566927245386) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525703317) (lf 6862900449926877265948) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 1071934784021995534) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 8781596016378737475604) (lf 1794139) (lf 1794139)) (lf 9372076526007534436538)) (node (node (lf 121506572230797) (lf 9371927861033094037534) (lf 121506572230797) (lf 121506572230797)) (node (lf 178125984563269) (lf 882796797234806822) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 945863679390810148) (lf 778329) (lf 778329)) (lf 3522857)) (node (node (lf 128654538801290) (lf 9298140893534214635566) (lf 128654538801290) (lf 128654538801290)) (node (lf 130306155323533) (lf 1157555960211685458) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399271468) (lf 882803390479368242) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3375485))) (node (node (node (lf 918828892453707914) (lf 6641539514444890226704) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388647) (lf 88520082333708) (lf 12282388647) (lf 12282388647)) (node (lf 134704470319253) (lf 891790798524825614) (lf 134704470319253) (lf 134704470319253)) (lf 9298276040562678857908)) (node (node (lf 14362787998) (lf 7527055294175667142684) (lf 14362787998) (lf 14362787998)) (node (lf 4228341807) (lf 1157540562887917588) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 7305658335394219212826) (lf 122610245001371) (lf 122610245001371)) (lf 115457138711704186634616894)) (node (node (lf 10671579279) (lf 9298140890235679752232) (lf 10671579279) (lf 10671579279)) (node (lf 117661167575234) (lf 1157533967831318578) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777825) (lf 1108019656671526948) (lf 1777825) (lf 1777825)) (lf 3227973)) (node (node (lf 11879702695) (lf 9372080995515052818484) (lf 11879702695) (lf 11879702695)) (node (lf 52232104501263) (lf 1126034055449444385) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298240007367613317292) (lf 8781596032871411892274) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 918841536568459288)))) (node (node (node (node (lf 40133852274697) (lf 963877534184423468) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 9372026955618059157562) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 693631315408535564) (lf 1712209) (lf 1712209)) (node (lf 1144045712696787118) (lf 9002956971651933814852) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1187857) (lf 9371864802941729341456) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 725164211797442572) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 7748380189865518874644) (lf 135804116164807) (lf 135804116164807)) (lf 66528440393785)) (node (node (lf 6107160603) (lf 9372080982320913285148) (lf 6107160603) (lf 6107160603)) (node (lf 1056831) (lf 909815645750247450) (lf 1056831) (lf 1056831)) (node (lf 14832853197) (lf 8781541976481743814682) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 100617059377319) (lf 9371873825534146887724) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1098986069003108385) (lf 1663051) (lf 1663051)) (node (lf 909383) (lf 7453376409769309945894) (lf 909383) (lf 909383)) (lf 3318163))) (node (node (node (lf 1155211) (lf 954875284275494988) (lf 1155211) (lf 1155211)) (node (lf 133053390700723) (lf 9150566957436944203852) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432081) (lf 7748515293456293724172) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 1062958370959196230) (lf 16577880275) (lf 16577880275))) (node (node (lf 221205) (lf 6862900447727854010392) (lf 221205) (lf 221205)) (node (lf 12819325083) (lf 1157562552583929868) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 7453376399873705295892) (lf 5973286937) (lf 5973286937)) (lf 69827243499579)) (node (node (lf 1286173) (lf 9297996769550045495326) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 107756703219745) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 882796790993436708) (lf 8523603999) (lf 8523603999)) (lf 3473689)) (node (node (lf 96768366002312) (lf 9371765740242601426990) (lf 96768366002312) (lf 96768366002312)) (node (lf 59928551710733) (lf 945866977925742625) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 9076743931454231822374) (lf 16846282987) (lf 16846282987)) (lf 3506545))) (node (node (node (lf 95117487743115) (lf 9297843639466133225488) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098979476296319124) (lf 9298239994716249522262) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 46734814781461) (lf 6567788565847425204238) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 1098993765584797778) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 116558702772373) (lf 7822131141761518780444) (lf 116558702772373) (lf 116558702772373)) (node (lf 8389107741) (lf 725164212334313492) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 1107966880113295380) (lf 50033349713947) (lf 50033349713947)) (lf 114852675792889672658419804)) (node (node (lf 8117414157133615939732) (lf 8043564134837543878696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840344261) (lf 1157536166049300518) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 1071965570347876388) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424565)) (node (node (lf 59926403915789) (lf 9298276001523035996206) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 1157560358258262098) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 7748524321546269409330) (lf 139104396091597) (lf 139104396091597)) (lf 3506557))) (node (node (node (lf 43432789811215) (lf 7600770206279531741200) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577454263) (lf 1157506477221642248) (lf 16577454263) (lf 16577454263)) (node (lf 134704470204565) (lf 9224317870850037137422) (lf 134704470204565) (lf 134704470204565)) (lf 69827109511223)) (node (node (lf 84628054252200188107194376) (lf 9371765730346996776988) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 1157554856539291668) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 8707610884998695272474) (lf 138003407790235) (lf 138003407790235)) (lf 9445881518900173848766)) (node (node (lf 14966579343) (lf 9372026945722454507560) (lf 14966579343) (lf 14966579343)) (node (lf 40136939708425) (lf 1157540564901183538) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 7453286337776762372134) (lf 1925349) (lf 1925349)) (lf 3424585)) (node (node (lf 12819226791) (lf 9371864823832450269238) (lf 12819226791) (lf 12819226791)) (node (lf 131405666967755) (lf 9076491713382424199176) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 1071954575231877170) (lf 7584210991) (lf 7584210991)) (lf 981891931351760920)))) (node (node (node (node (lf 1188989886728896521) (lf 900827139937992756) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879653521) (lf 9371864833728054919240) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 7231871351402665394188) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 9076870048736472842308) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072140) (lf 9372062961325334003728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 1157516373094875148) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 9076545763175022510100) (lf 14967038151) (lf 14967038151)) (lf 113643749955258445145505848)) (node (node (lf 102815008792731) (lf 7527046288075924013086) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 84669374930970) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 909811794104107034) (lf 16980353237) (lf 16980353237)) (lf 3178765)) (node (node (lf 1384489) (lf 9372026947921477763116) (lf 1384489) (lf 1384489)) (node (lf 181425459003467) (lf 1157562556342026308) (lf 181425459003467) (lf 181425459003467)) (node (lf 581671) (lf 8781541983078813581350) (lf 581671) (lf 581671)) (lf 3514795))) (node (node (node (lf 13624270987) (lf 1080980471888609364) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 9298276018015710412876) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 7748542315054057996300) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 9076861042636729712710) (lf 16309182643) (lf 16309182643))) (node (node (lf 679963) (lf 8855148807692109463576) (lf 679963) (lf 679963)) (node (lf 138001260109979) (lf 801729253887852558) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885015) (lf 8781541973183208931348) (lf 16711885015) (lf 16711885015)) (lf 140204578660539)) (node (node (lf 51129237069837) (lf 7600977379558972555294) (lf 51129237069837) (lf 51129237069837)) (node (lf 9445588753034933305504) (lf 17247830052) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 1071947978161569828) (lf 14967070879) (lf 14967070879)) (lf 3473693)) (node (node (lf 12550791341) (lf 9371846805035894243374) (lf 12550791341) (lf 12550791341)) (node (lf 114912724082885) (lf 1071967769371164705) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056427) (lf 1107976775717945382) (lf 2056427) (lf 2056427)) (lf 3408249))) (node (node (node (lf 112711552835723) (lf 6420169578360718196752) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437260579666835947558) (lf 9372026973210245202010) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 102762974726248130400632852) (lf 9076545759876487626766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 9224435001823744327762) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282224793) (lf 9150296715071022415900) (lf 12282224793) (lf 12282224793)) (node (lf 16980091067) (lf 1157522970701611028) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 891797393312612378) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245805)) (node (node (lf 34636696870927) (lf 9371765736944066543656) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026932878649893058) (lf 141298385092646) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2105567) (lf 1107996566926999588) (lf 2105567) (lf 2105567)) (lf 3408193)) (node (node (lf 15906250925) (lf 7600896326860307644468) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132620) (lf 141303619682408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 9076689894855773044786) (lf 139104127590573) (lf 139104127590573)) (lf 3539327))) (node (node (node (lf 1216014783430770703) (lf 9371702673355143708688) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825655861) (lf 801729253485199368) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 7305604288900155785236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204444672215)) (node (node (lf 12416393353) (lf 9150422815860589019164) (lf 12416393353) (lf 12416393353)) (node (lf 12819325103) (lf 1157560354097512468) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 7305712378589747757082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056889)) (node (node (lf 270365) (lf 7600842279266732589100) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 1107983375673507890) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 8781451911086266007590) (lf 1925315) (lf 1925315)) (lf 3162443)) (node (node (lf 16040583343) (lf 9372026953419035902006) (lf 16040583343) (lf 16040583343)) (node (lf 113813078204559) (lf 7748380183268449107976) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 9076861031641613434930) (lf 8523735119) (lf 8523735119)) (lf 900827138327379996)))) (node (node (node (node (lf 110512261243017) (lf 1080971125033140276) (lf 110512261243017) (lf 110512261243017)) (node (lf 32439284441139) (lf 9372026963314640552008) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 8707610877302113878028) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011731837136) (lf 9076707920249398837318) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 97316511015053) (lf 6862891440528599253016) (lf 97316511015053) (lf 97316511015053)) (node (lf 67624193450011) (lf 909815644810723340) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 7748434233061047418900) (lf 1777753) (lf 1777753)) (lf 136905641107641)) (node (node (lf 102815008776331) (lf 6862999530218191224862) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564833) (lf 1157554856941944858) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 8781596019677272358938) (lf 16980353181) (lf 16980353181)) (lf 3375377)) (node (node (lf 31338833174537) (lf 9150395804158429397038) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478226456770) (lf 108862456528966) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642313) (lf 7748542329347709157414) (lf 66528037642313) (lf 66528037642313)) (lf 3260781))) (node (node (node (lf 1155085) (lf 1144046259834699888) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 9371927887421373104206) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953392339) (lf 9076743917160580661260) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 945866979402203210) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190542357) (lf 9372080980121890029592) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 945844441963970574) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 909808495569223700) (lf 14564368537) (lf 14564368537)) (lf 9372081034555501134010)) (node (node (lf 85837127663781805736230924) (lf 8043744273325080887326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 137449758998564) (lf 1728707) (lf 1728707)) (node (lf 17114587343) (lf 945853783786012708) (lf 17114587343) (lf 17114587343)) (lf 3178789)) (node (node (lf 15772000395) (lf 9298113871936450363438) (lf 15772000395) (lf 15772000395)) (node (lf 130305886871749) (lf 1126010965704917025) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 9076897053841562697766) (lf 68727060930605) (lf 68727060930605)) (lf 3506553))) (node (node (node (lf 112711552966797) (lf 8043483056850111528976) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639143) (lf 9298276037806919712880) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 8781451897892126474254) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513076) (lf 1108015258624950376) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12215107736) (lf 9371702679952213475356) (lf 12215107736) (lf 12215107736)) (node (lf 12684992669) (lf 1157533965818052628) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 1107970178647621658) (lf 122610245066955) (lf 122610245066955)) (lf 9445872513900345000124)) (node (node (lf 10551960966121102983182) (lf 9371846801737359360040) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 5839069255) (lf 1157562554328760358) (lf 5839069255) (lf 5839069255)) (node (lf 2105565) (lf 1108000964973576228) (lf 2105565) (lf 2105565)) (lf 3522881)) (node (node (lf 130304007577741) (lf 9371873829932193398836) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556295) (lf 1157560360003092588) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 9076707909254282559538) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1135014318145765392))) (node (node (node (lf 113810124955787) (lf 7527055287578597376016) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639541) (lf 1157533965012746248) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 747678904554389524) (lf 65426781003847) (lf 65426781003847)) (lf 140204310192311)) (node (node (lf 1269787) (lf 9371864809538799108124) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 747686059164614682) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 8781451904489196240922) (lf 6241869909) (lf 6241869909)) (lf 2105593)) (node (node (lf 1319069) (lf 9371765739143089799212) (lf 1319069) (lf 1319069)) (node (lf 114912455614661) (lf 1157533969039278148) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 7305793449980110340134) (lf 15906676933) (lf 15906676933)) (lf 3293515)) (node (node (lf 8781505959783715618958) (lf 9298077849736501100602) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 8781451894593591590920) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735727) (lf 891820485338775620) (lf 140203907735727) (lf 140203907735727)) (lf 981891931620196380))))) (node (node (node (node (node (lf 1589386) (lf 981891932425502760) (lf 1589386) (lf 1589386)) (node (lf 7583703057) (lf 9298140900131284402234) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 9224317867551502254088) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374702) (lf 945863680867319876) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 927837190414786698) (lf 7600959357463881646096) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639145) (lf 1157554855733985288) (lf 12416639145) (lf 12416639145)) (node (lf 16577667287) (lf 7231871355800711905300) (lf 16577667287) (lf 16577667287)) (lf 1144050111280234678)) (node (node (lf 6107144219) (lf 9371927859933582409756) (lf 6107144219) (lf 6107144219)) (node (lf 516157) (lf 882794047985975322) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 7453376403172240179226) (lf 6241755165) (lf 6241755165)) (lf 3449251)) (node (node (lf 160532187643941) (lf 9371864818334892130348) (lf 160532187643941) (lf 160532187643941)) (node (lf 7969930299079227113608) (lf 141300398358596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860231) (lf 9002893904764476096550) (lf 860231) (lf 860231)) (lf 3277139))) (node (node (node (lf 900812294652559497) (lf 927848738104918074) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1089973376620331187) (lf 9298086866831360507980) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448465) (lf 801717706465624076) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 9002956972751445442630) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850316) (lf 9371648634557661675544) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107355) (lf 1157555955514064908) (lf 12685107355) (lf 12685107355)) (node (lf 8120901717) (lf 7305793440084505690132) (lf 8120901717) (lf 8120901717)) (lf 69827377979483)) (node (node (lf 981886983952629915) (lf 8043618172535514284062) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 1107974029354909722) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 9076897047244492931098) (lf 8523604055) (lf 8523604055)) (lf 3522833)) (node (node (lf 101716168335497) (lf 7896026214343152943150) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688581) (lf 1157555959406379078) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846266603) (lf 8707809049979369701414) (lf 16846266603) (lf 16846266603)) (lf 3441009))) (node (node (node (lf 1207006483456327693) (lf 7526956208386795044880) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 134702859460757) (lf 9371927890719907987540) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089990970954113218) (lf 9076491716680959082510) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 134706483601589) (lf 9076870052035007725642) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136316053) (lf 7379409283991684235292) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107765) (lf 1157555955648282638) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 9076743921558627172372) (lf 67626206978075) (lf 67626206978075)) (lf 2072701)) (node (node (lf 121506572181645) (lf 9372026940224896368670) (lf 121506572181645) (lf 121506572181645)) (node (lf 178126521434181) (lf 1157532867514368038) (lf 178126521434181) (lf 178126521434181)) (node (lf 761945) (lf 1107993268392067108) (lf 761945) (lf 761945)) (lf 3391789)) (node (node (lf 128655344107658) (lf 9371927869829187059758) (lf 128655344107658) (lf 128655344107658)) (node (lf 130306960629957) (lf 1098993765584617505) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 8781532982476628590642) (lf 132507057873069) (lf 132507057873069)) (lf 3391869))) (node (node (node (lf 918828892453732493) (lf 6862900443329807499280) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135801968418983) (lf 141301337702433) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 9076689875064563744782) (lf 119311307415701) (lf 119311307415701)) (lf 2023543)) (node (node (lf 1253401) (lf 7600842270470639566876) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 81370840047636) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 7453232287984164061210) (lf 138003407855819) (lf 138003407855819)) (lf 140204578889967)) (node (node (lf 12819095707) (lf 9371927866530652176424) (lf 12819095707) (lf 12819095707)) (node (lf 117661570228418) (lf 909824992068845618) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105553) (lf 1126035154961088548) (lf 2105553) (lf 2105553)) (lf 3293509)) (node (node (lf 11879702671) (lf 8043618185729653817398) (lf 11879702671) (lf 11879702671)) (node (lf 61028197523471) (lf 1157562559563251828) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 9076743938051301589042) (lf 1957999) (lf 1957999)) (lf 927848735823216664)))) (node (node (node (node (lf 40134926016521) (lf 981891932693938220) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686383) (lf 9298276008120105762874) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 9076491715581447454732) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 9076743947946906239044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 8043708236831480463376) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 1157509776025010188) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 747678908983590932) (lf 14430134471) (lf 14430134471)) (lf 113643749955258445950943320)) (node (node (lf 50031738740763) (lf 7379454321087469649950) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 1157536165243994138) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 9076689881661633511450) (lf 16980353243) (lf 16980353243)) (lf 3211529)) (node (node (lf 11678318759) (lf 8855419034664868462636) (lf 11678318759) (lf 11678318759)) (node (lf 50033081294923) (lf 1157559257807093828) (lf 50033081294923) (lf 50033081294923)) (node (lf 909351) (lf 7748524314949199642662) (lf 909351) (lf 909351)) (lf 3408225))) (node (node (node (lf 13624254603) (lf 981896882039767116) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 9298140910026889052236) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 7748524300655548481548) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 1071965570348154950) (lf 16577880243) (lf 16577880243))) (node (node (lf 417813) (lf 7526983234382605828120) (lf 417813) (lf 417813)) (node (lf 16845889723) (lf 725160913396727822) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 7748524305053594992660) (lf 8120901657) (lf 8120901657)) (lf 140204713140467)) (node (node (lf 15944730714125) (lf 9371783745845017919518) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 107762944606244) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 891803990382395428) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 101166412513416) (lf 8043618181331607306286) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928551661581) (lf 1157540566511796298) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 9224317884044176670758) (lf 16040943819) (lf 16040943819)) (lf 3539313))) (node (node (node (lf 112709673787531) (lf 9371630615761105649680) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675319574676) (lf 9372026971011221946454) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327135158293) (lf 7305658328797149446158) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 1108000964973756498) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087519273109) (lf 7895918118056491204636) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107381) (lf 141297176576020) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 9003074038853966594068) (lf 67626072694811) (lf 67626072694811)) (lf 114852675792889672658288700)) (node (node (lf 8117414157133615939724) (lf 9297942731852075089960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 945847192018108454) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827037) (lf 1098987168514752548) (lf 1827037) (lf 1827037)) (lf 3408183)) (node (node (lf 11068532865974057410572) (lf 9372062977818008420398) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8707854109071898132676) (lf 1157562557281550418) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 891810589734125618) (lf 139104396091565) (lf 139104396091565)) (lf 3539325))) (node (node (node (lf 43433863553039) (lf 7822131135164449013776) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577388711) (lf 725164211529007112) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 1107963581578412046) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528440148023)) (node (node (lf 10268876937) (lf 7600896313666168111132) (lf 10268876937) (lf 10268876937)) (node (lf 4228243487) (lf 1098959680723755028) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 8781397861293667696666) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105473)) (node (node (lf 8191210140627843104910) (lf 9372062974519473537064) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120453641) (lf 141299190399026) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 7748434242956652068902) (lf 1990885) (lf 1990885)) (lf 3457353)) (node (node (lf 11745419407) (lf 9371873831031705026614) (lf 11745419407) (lf 11745419407)) (node (lf 131405666967751) (lf 945830694041714696) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 1098976173398753330) (lf 69826572574799) (lf 69826572574799)) (lf 1135014318682636312)))) (node (node (node (node (lf 92919001391241) (lf 927848737702264884) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686377) (lf 9371909869724328706120) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 7305658327697637818380) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 7748542346939895201862) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072136) (lf 9372080975723843518480) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 801729253753634828) (lf 16711622809) (lf 16711622809)) (node (lf 16577716439) (lf 7231925398996240449556) (lf 16577716439) (lf 16577716439)) (lf 113643749955257345633878072)) (node (node (lf 120407194837147) (lf 8043555122140730982430) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564861) (lf 88521021653018) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 9076707896060143026202) (lf 14832803997) (lf 14832803997)) (lf 3293453)) (node (node (lf 22542605918217) (lf 9372080991117006307372) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459019851) (lf 1157536168196784198) (lf 181425459019851) (lf 181425459019851)) (node (lf 8121098345) (lf 9002902911963730853926) (lf 8121098345) (lf 8121098345)) (lf 3539297))) (node (node (node (lf 1269899) (lf 1117009268907638868) (lf 1269899) (lf 1269899)) (node (lf 64324987297813) (lf 9372062994310682837068) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 945832894541742092) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 9003083073541012045894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 679987) (lf 9371765728147973521432) (lf 679987) (lf 679987)) (node (lf 16845856923) (lf 891801246435426318) (lf 16845856923) (lf 16845856923)) (node (lf 14564384921) (lf 9002902902068126203924) (lf 14564384921) (lf 14564384921)) (lf 138005018534075)) (node (node (lf 85835946946058649289785356) (lf 8043699237328807100446) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 141303082745892) (lf 1614019) (lf 1614019)) (node (lf 14967038159) (lf 1098969576328445988) (lf 14967038159) (lf 14967038159)) (lf 3490077)) (node (node (lf 11745468555) (lf 8855355985369596788782) (lf 11745468555) (lf 11745468555)) (node (lf 130306155323595) (lf 1157555959674814538) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925323) (lf 1125991174495862822) (lf 1925323) (lf 1925323)) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 6862891436130552741904) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957927) (lf 9298276025712291807322) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 7305712371992677990414) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664330421) (lf 9003083080138081812562) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429708441) (lf 9297870667660967264284) (lf 14429708441) (lf 14429708441)) (node (lf 12685058221) (lf 882786895388745748) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 909811792090529818) (lf 121510733439131) (lf 121510733439131)) (lf 139105067245789)) (node (node (lf 52228882915343) (lf 8043618178033072422952) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276696404162) (lf 1157554857747251238) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1826977) (lf 1126010965704917028) (lf 1826977) (lf 1826977)) (lf 3440961)) (node (node (lf 12684992653) (lf 8043618184630142189620) (lf 12684992653) (lf 12684992653)) (node (lf 8707854107422429315212) (lf 141303753916520) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 7748542335944778924082) (lf 130307497500845) (lf 130307497500845)) (lf 878285499884830736))) (node (node (node (lf 113809185431691) (lf 6420241635954756255760) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655833) (lf 882794046778015752) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 7748326146669990330388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204444672183)) (node (node (lf 14563877001) (lf 9297996768450533867548) (lf 14563877001) (lf 14563877001)) (node (lf 12819325087) (lf 1157562553120800788) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 7453286331179692605466) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1056881)) (node (node (lf 270361) (lf 8855220876281263800364) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877828) (lf 1157560356110778418) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 9002812839971183280166) (lf 1990851) (lf 1990851)) (lf 3195211)) (node (node (lf 16040452239) (lf 9372062982216054931510) (lf 16040452239) (lf 16040452239)) (node (lf 131406606491851) (lf 8707610875103090622472) (lf 131406606491851) (lf 131406606491851)) (node (lf 8523735087) (lf 9076870038840868192306) (lf 8523735087) (lf 8523735087)) (lf 927848736091652124)))) (node (node (node (node (lf 92369178460297) (lf 1116999922052169780) (lf 92369178460297) (lf 92369178460297)) (node (lf 102816619602099) (lf 9372062992111659581512) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 8781397853597086302220) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731607728) (lf 9224281872839343685702) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 97316511015049) (lf 7526974227183351070744) (lf 97316511015049) (lf 97316511015049)) (node (lf 11584834534455804051482) (lf 945844441829752844) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401685) (lf 801722104512135188) (lf 5973401685) (lf 5973401685)) (lf 9445854497302812229816)) (node (node (lf 120407194820747) (lf 8043591150937750011934) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105535) (lf 1071945232335880218) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 9076743924857162055706) (lf 6376087639) (lf 6376087639)) (lf 3408145)) (node (node (lf 57727112241161) (lf 9297969756748374245422) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 141300532576326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 909818391173873702) (lf 66528037642281) (lf 66528037642281)) (lf 3309933))) (node (node (node (lf 24740957921293) (lf 1144052856904466556) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996995733) (lf 9298239990318203011150) (lf 103915996995733) (lf 103915996995733)) (node (lf 133605092925651) (lf 9224317869750525509644) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528305913909) (lf 8707809069770579001418) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 6198817663272125448220) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124061) (lf 141296774479886) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 9076707892761608142868) (lf 16711885001) (lf 16711885001)) (lf 9372081034555501002938)) (node (node (lf 86322065875085) (lf 8855419026968287068190) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 141304022384676) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 97863514603556) (lf 14966972575) (lf 14966972575)) (lf 3227941)) (node (node (lf 12550791307) (lf 9371900848231422787630) (lf 12550791307) (lf 12550791307)) (node (lf 112713566560397) (lf 115459526295634) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 9224480013630762303526) (lf 62129722466349) (lf 62129722466349)) (lf 3539321))) (node (node (node (lf 774704907479523466) (lf 9371648630159615164432) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135802102669479) (lf 9372063014101892137072) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785941) (lf 9076599803072016171022) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618382004) (lf 1108016358136594536) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14362591384) (lf 7527046286976412385308) (lf 14362591384) (lf 14362591384)) (node (lf 16980091053) (lf 1157536164841340948) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 1125984577425539098) (lf 138003676356819) (lf 138003676356819)) (lf 9445872513899808129212)) (node (node (lf 10551960982613844549658) (lf 9371864816135868874792) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5839118407) (lf 882803388063301665) (lf 5839118407) (lf 5839118407)) (node (lf 1810593) (lf 1126015363751493668) (lf 1810593) (lf 1810593)) (lf 3547567)) (node (node (lf 130304812884109) (lf 8043735278220454035508) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 1157562559026380908) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 9224281861844227407922) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878287699444989976))) (node (node (node (lf 113811198697611) (lf 8043564121643404345360) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825541145) (lf 1157536164036034568) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 891794094777729044) (lf 119311441748167) (lf 119311441748167)) (lf 1144050661371822294)) (node (node (lf 2080612379) (lf 8043708243428550230044) (lf 2080612379) (lf 2080612379)) (node (lf 17114325175) (lf 1157516374034399258) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 9076599809669085937690) (lf 6241820749) (lf 6241820749)) (lf 2105585)) (node (node (lf 1319065) (lf 7527109346167288709164) (lf 1319065) (lf 1319065)) (node (lf 119310502125765) (lf 909834881834975265) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 7748515307749944885286) (lf 16443547845) (lf 16443547845)) (lf 3342667)) (node (node (lf 3288719377) (lf 8043708259921224646714) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 9076599799773481287688) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 8781541999571487998020) (lf 140203773485263) (lf 140203773485263)) (lf 1135014318951071772))))) (node (node (node (node (node (lf 1122313) (lf 1135014319756378152) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 9371927876426256826426) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 1107960283043528712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913600174) (lf 8707809066472044118084) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837191354318991) (lf 7600977371862391160848) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639129) (lf 1107974028146950152) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 7305658332095684329492) (lf 122609976631495) (lf 122609976631495)) (lf 66528440393833)) (node (node (lf 50031738724379) (lf 9372026939125384740892) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 891801247240732698) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 7748524308352129875994) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 160532187676709) (lf 8043708252224643252268) (lf 160532187676709) (lf 160532187676709)) (node (lf 972891882211819656) (lf 1062957271447273505) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 860199) (lf 9076680881059448520742) (lf 860199) (lf 860199)) (lf 3391829))) (node (node (node (lf 9597722763) (lf 981891933633462330) (lf 9597722763) (lf 9597722763)) (node (lf 133053122248883) (lf 9371900864724097204300) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432137) (lf 8781451896792614846476) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 9076743949046417866822) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674638256168252850312) (lf 6198817661073102192664) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845873339) (lf 1157559254048997388) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 7748515297854340235284) (lf 5973385241) (lf 5973385241)) (lf 69827377979451)) (node (node (lf 981886983818403978) (lf 8855274911780210950174) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515697) (lf 1125988427864424474) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 9224480007033692536858) (lf 6376054815) (lf 6376054815)) (lf 3408153)) (node (node (lf 828759099802173576) (lf 8855256906177794457646) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59928551710789) (lf 1107994370789785670) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 8781596026274342125606) (lf 15906726091) (lf 15906726091)) (lf 3457393))) (node (node (node (lf 1207006484530069517) (lf 7600743184681767469072) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 846777897163571348) (lf 9372026969911710318676) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1744981) (lf 891790796242845710) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 1062964968028962898) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136348821) (lf 7526983236581629083676) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 1157559254183215118) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195803) (lf 1062930883168501780) (lf 67626341195803) (lf 67626341195803)) (lf 68727732084845)) (node (node (lf 6936696433977169445004) (lf 9372080983420424912926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178126521466949) (lf 891803996489564198) (lf 178126521466949) (lf 178126521466949)) (node (lf 761937) (lf 945864778902454308) (lf 761937) (lf 761937)) (lf 3457325)) (node (node (lf 128655344124042) (lf 9298239972726016966702) (lf 128655344124042) (lf 128655344124042)) (node (lf 121509793800333) (lf 1157559258746617938) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 9076680887656518287410) (lf 139104396091621) (lf 139104396091621)) (lf 3416479))) (node (node (node (lf 1171471) (lf 7379409277394614468624) (lf 1171471) (lf 1171471)) (node (lf 16577388723) (lf 17247830049) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771093) (lf 945833994053369870) (lf 134704738771093) (lf 134704738771093)) (lf 8523817079)) (node (node (lf 10330573028833030774804) (lf 6862999529118679597084) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341883) (lf 88520618999828) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 7748380193164053757978) (lf 120410684874907) (lf 120410684874907)) (lf 9445881521099733975230)) (node (node (lf 14966579355) (lf 9150666016837537234984) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1157536166854606898) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 7231925408891845099558) (lf 1712289) (lf 1712289)) (lf 3342661)) (node (node (lf 16040468655) (lf 9371783759039157452854) (lf 16040468655) (lf 16040468655)) (node (lf 61029271330831) (lf 1157562559697469558) (lf 61029271330831) (lf 61029271330831)) (node (lf 8523751535) (lf 9224317890641246437426) (lf 8523751535) (lf 8523751535)) (lf 954870333587488792)))) (node (node (node (node (lf 40134926082057) (lf 1135014320024813612) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 9372062984415078187066) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 1107962482066227212) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 1071964470836527172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898509) (lf 9371927853336512643088) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 141296639705100) (lf 16711622837) (lf 16711622837)) (node (lf 16577650899) (lf 8781397857995132813332) (lf 16577650899) (lf 16577650899)) (lf 113643749955258445950943288)) (node (node (lf 6107389979) (lf 8043537107742221467678) (lf 6107389979) (lf 6107389979)) (node (lf 466977) (lf 945844442769276954) (lf 466977) (lf 466977)) (node (lf 14832853149) (lf 9224263834251578359834) (lf 14832853149) (lf 14832853149)) (lf 3227913)) (node (node (lf 12215189671) (lf 9298140892434703007788) (lf 12215189671) (lf 12215189671)) (node (lf 1486237360290627659) (lf 1107993268392067105) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 974919) (lf 891803992664358950) (lf 974919) (lf 974919)) (lf 3440993))) (node (node (node (lf 10403045515) (lf 1144026468625399884) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 9298239989218691383372) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 8781541968785162420236) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 1098987168515031110) (lf 16846315731) (lf 16846315731))) (node (node (lf 679957) (lf 7600770210677578252312) (lf 679957) (lf 679957)) (node (lf 12550824091) (lf 725164211931660302) (lf 12550824091) (lf 12550824091)) (node (lf 14564384981) (lf 891794097059708948) (lf 14564384981) (lf 14564384981)) (lf 140204578791643)) (node (node (lf 33537051025429) (lf 7600959365160463040542) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105521) (lf 108862456250404) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 945847186716147748) (lf 14967070927) (lf 14967070927)) (lf 3522841)) (node (node (lf 828759099802173576) (lf 9371783754641110941742) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 100344827939109294114947084) (lf 141300801011786) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958123) (lf 1071947978162110502) (lf 1958123) (lf 1958123)) (lf 3277173))) (node (node (node (lf 95118293049483) (lf 5829873768000938803216) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098981675520925844) (lf 9372081014206750490710) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327135043605) (lf 7748380186566983991310) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 8781713144053909782610) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 116560313385109) (lf 8043492070646436053020) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107373) (lf 747686058761961492) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 9076870022348193775636) (lf 67626072629275) (lf 67626072629275)) (lf 114852675792889672121417788)) (node (node (lf 8117414157133615890572) (lf 9371729708147047514152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670172896167502018) (lf 1157540564095877158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827033) (lf 1107994367903711268) (lf 1827033) (lf 1827033)) (lf 3391803)) (node (node (lf 90673421238059478307602444) (lf 9372080992216517935150) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 141303082745960) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 8781541989675883348018) (lf 132507057627309) (lf 132507057627309)) (lf 3359103))) (node (node (node (lf 43433863667727) (lf 8043492064049366286352) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 1157509775756574728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 6125012668180596998164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 69826975031351)) (node (node (lf 12416393365) (lf 8043618171436002656284) (lf 12416393365) (lf 12416393365)) (node (lf 8523341855) (lf 1157559254585868308) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 9076545766473557393434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056895)) (node (node (lf 1318945) (lf 9372080988917983051816) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1157554858552557618) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 801732000116785190) (lf 1876163) (lf 1876163)) (lf 3490121)) (node (node (lf 16040452263) (lf 9371900852629469298742) (lf 16040452263) (lf 16040452263)) (node (lf 122609439695047) (lf 1107960283042971656) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574767) (lf 1107983372787712050) (lf 69826572574767) (lf 69826572574767)) (lf 878288799225069596)))) (node (node (node (node (lf 110511187435657) (lf 954870335466537012) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686353) (lf 9371927884122838220872) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 7748380185467472363532) (lf 5436448785) (lf 5436448785)) (node (lf 132507192107217) (lf 909835983359918150) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82209907429036952849055752) (lf 5829873772398985314328) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9150418326558640242840) (lf 882782497342234636) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577650887) (lf 7305712375291212873748) (lf 16577650887) (lf 16577650887)) (lf 136905775554777)) (node (node (lf 102814874558603) (lf 7379481342685233922078) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564857) (lf 141297579786266) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 945840591123136538) (lf 16980353229) (lf 16980353229)) (lf 3326221)) (node (node (lf 57727112241189) (lf 7822230230848925761582) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455051) (lf 945864784204152902) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584161833) (lf 9076689888258703278118) (lf 7584161833) (lf 7584161833)) (lf 3178861))) (node (node (node (lf 13624369291) (lf 1135023667417153620) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337364) (lf 9372081008709192351820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 8707809035685718540300) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 9076870049835984470086) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 8043618169236979400728) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 1157533965415399438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 9076689878363098628116) (lf 14564368585) (lf 14564368585)) (lf 138004481663163)) (node (node (lf 85837127663781805736280084) (lf 8043708244528061857822) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 141303619682340) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 1107976775717404708) (lf 17114587351) (lf 17114587351)) (lf 3359007)) (node (node (lf 15772016813) (lf 8043708253324154880046) (lf 15772016813) (lf 15772016813)) (node (lf 114912724082829) (lf 1157559258209747018) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9076861025044543668262) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 7526974222785304559632) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639155) (lf 9372063002007264231514) (lf 12416639155) (lf 12416639155)) (node (lf 119311307530437) (lf 7748434229762512535566) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 9076870056433054236754) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429905049) (lf 9371657643955939688476) (lf 14429905049) (lf 14429905049)) (node (lf 12685058205) (lf 882794047583322132) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 945840589646364698) (lf 138003542139083) (lf 138003542139083)) (lf 139105067180221)) (node (node (lf 52231030431771) (lf 9297996775047603634216) (lf 52231030431771) (lf 52231030431771)) (node (lf 1026937276964839618) (lf 1157555957258895398) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1810649) (lf 115455700910116) (lf 1810649) (lf 1810649)) (lf 3473729)) (node (node (lf 15906349229) (lf 9371864822732938641460) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898083468) (lf 141304022384744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 909824988243640370) (lf 139104127393965) (lf 139104127393965)) (lf 878288798419763216))) (node (node (node (lf 96217938927759) (lf 7600833256674315042832) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 1157532865501102088) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834291348) (lf 693635713455046676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 136905775308983)) (node (node (lf 101715094446217) (lf 9371783744745506291740) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 88521021095962) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 7748434236359582302234) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105599)) (node (node (lf 270353) (lf 9297942734051098345516) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 1157562555134066738) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 133056612303042) (lf 9076599816266155704358) (lf 133056612303042) (lf 133056612303042)) (lf 3244363)) (node (node (lf 131404458746023) (lf 9372080996614564446262) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 7305712368694143107080) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 9076897060438632464434) (lf 69826438094895) (lf 69826438094895)) (lf 954870333855924252)))) (node (node (node (node (lf 109961364504713) (lf 1135014320561684532) (lf 109961364504713) (lf 109961364504713)) (node (lf 133602945179827) (lf 9372081006510169096264) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 9076545758776975998988) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597390000) (lf 945864780378947654) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 97316510998665) (lf 7600761203478323494936) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107379) (lf 1157540562351046668) (lf 12685107379) (lf 12685107379)) (node (lf 8120901719) (lf 8707664924895688933396) (lf 8120901719) (lf 8120901719)) (lf 1153058410315055288)) (node (node (lf 120409073901723) (lf 8043600158137004769310) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548473) (lf 1157555956453589018) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 1071941381092343834) (lf 6376087631) (lf 6376087631)) (lf 3440913)) (node (node (lf 57727112224777) (lf 9371756733043346669614) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058123378647646346) (lf 1062958370958917665) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129453998121) (lf 8781559997477323096102) (lf 62129453998121) (lf 62129453998121)) (lf 3342701))) (node (node (node (lf 42333143965709) (lf 5756068777307456864272) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460787) (lf 9372026966613175435342) (lf 134702859460787) (lf 134702859460787)) (node (lf 981902380739748034) (lf 1107962482066784268) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727329169461) (lf 9076743951245441122378) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 6346391615862070296604) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107771) (lf 1062927584633036814) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 945837292588253204) (lf 14564270233) (lf 14564270233)) (lf 9372081034554964132026)) (node (node (lf 103914386186389) (lf 9150566932148176764958) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734412161093) (lf 801732003941990438) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1071954575231434788) (lf 17114587295) (lf 17114587295)) (lf 3309861)) (node (node (lf 102266259734666) (lf 9150548926545760272430) (lf 102266259734666) (lf 102266259734666)) (node (lf 130306960629963) (lf 141301337882706) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 7305793456577180106802) (lf 68726792233005) (lf 68726792233005)) (lf 3187075))) (node (node (node (lf 918820095555379338) (lf 6198817656675055681552) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16577405111) (lf 9372081028500401651824) (lf 16577405111) (lf 16577405111)) (node (lf 134704470319301) (lf 7748515294555805351950) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150688575524852891828) (lf 9076897093423981297774) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117659959279768) (lf 9371720694350722990108) (lf 117659959279768) (lf 117659959279768)) (node (lf 16980091037) (lf 945837291111456788) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 6567788572444494970906) (lf 122610245066907) (lf 122610245066907)) (lf 9445872510601273245884)) (node (node (lf 86441664369572614550798350) (lf 8043735271623384268840) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118211393167559) (lf 1157532868319674418) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 135247849914404) (lf 1777873) (lf 1777873)) (lf 3178821)) (node (node (lf 1062952877965025420) (lf 9298140896832749518900) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232104534031) (lf 1157560360137310318) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298240007368015970476) (lf 945853785262669874) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 878288798956634136))) (node (node (node (lf 113811198828687) (lf 8043591143241168617488) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639529) (lf 945844441561317384) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 81370840072212) (lf 135804250415315) (lf 135804250415315)) (lf 1144050661371822262)) (node (node (lf 32437673631771) (lf 8855419025868775440412) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 801729254693158938) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 7748515301152875118618) (lf 8389369941) (lf 8389369941)) (lf 3187075)) (node (node (lf 1319057) (lf 7600977387255553949740) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 945863679390810145) (lf 110514274869385) (lf 110514274869385)) (node (lf 134156258156740) (lf 882796793409601574) (lf 134156258156740) (lf 134156258156740)) (lf 3457357)) (node (node (lf 3288702993) (lf 8043735281518988918842) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 7748524298456525225992) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411798191) (lf 9076689904751377694788) (lf 131407411798191) (lf 131407411798191)) (lf 954870333990141982))))) (node (node (node (node (node (lf 22541666230281) (lf 954870334929666092) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 9298239979323086733370) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 7748326142271943819276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788145326) (lf 8781596042767016542276) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 927837191354310794) (lf 8043699229632225706000) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622839) (lf 1157560353292206088) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 7453232284685629177876) (lf 14967038163) (lf 14967038163)) (lf 66528440393817)) (node (node (lf 3959676955) (lf 9372062967922403770396) (lf 3959676955) (lf 3959676955)) (node (lf 516145) (lf 1157533966220705818) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 891797395594592282) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 1368103) (lf 8855364991469339918380) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 1157554859760517188) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974959) (lf 9224254833649393369126) (lf 974959) (lf 974959)) (lf 3424597))) (node (node (node (lf 10403029131) (lf 1135017070347386952) (lf 10403029131) (lf 10403029131)) (node (lf 133053390684339) (lf 8855419052257054507084) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948557) (lf 9076599801972504543244) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 9224317901636362715206) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252833928) (lf 6346391613663047041048) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325107) (lf 1125988426924900364) (lf 12819325107) (lf 12819325107)) (node (lf 8120901705) (lf 882786897804951572) (lf 8120901705) (lf 8120901705)) (lf 68727731871803)) (node (node (lf 981886983952621706) (lf 9150422816960100646942) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515681) (lf 1157562553523453978) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 801731996492808228) (lf 6375989279) (lf 6375989279)) (lf 3424537)) (node (node (lf 101166882300070) (lf 9150404811357684154414) (lf 101166882300070) (lf 101166882300070)) (node (lf 42336231399437) (lf 1157560357452955718) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941739) (lf 9002956955159259398182) (lf 1941739) (lf 1941739)) (lf 3482023))) (node (node (node (lf 1207006484530167821) (lf 8043465042451602014224) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1098981675520925874) (lf 9372081013107238862932) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158341) (lf 78072305188878) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 1071972167417921618) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 98966516727957) (lf 7600770212876601507868) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107757) (lf 1107974028549603342) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 1098959680724336660) (lf 67626072694859) (lf 67626072694859)) (lf 68727732084797)) (node (node (lf 8117288054694580748428) (lf 9371720700947792756776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747322053) (lf 1157533967026012198) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 108858631045156) (lf 729169) (lf 729169)) (lf 3506477)) (node (node (lf 1417261) (lf 9372026949020989390894) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1108000967859552338) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 7453376416366379712562) (lf 132507057823917) (lf 132507057823917)) (lf 3441021))) (node (node (node (lf 25840603766799) (lf 7526983229984559317008) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819292327) (lf 1157502079175065608) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 9076743918260092289038) (lf 121510330671253) (lf 121510330671253)) (lf 69827109511255)) (node (node (lf 10330573028833030774792) (lf 8043591149838238384156) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228309039) (lf 141297177133076) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 747682207518474266) (lf 138003407855771) (lf 138003407855771)) (lf 9445881521099197104318)) (node (node (lf 12819095695) (lf 9298239969427482083368) (lf 12819095695) (lf 12819095695)) (node (lf 57729259987013) (lf 945853789087875122) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 7305712385186817523750) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375433)) (node (node (lf 131403519221927) (lf 9371846809433940754486) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 7748326140072920563720) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1062947375842918450) (lf 7584211023) (lf 7584211023)) (lf 963877532842246168)))) (node (node (node (node (lf 1188989885655154697) (lf 878304193998700596) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879686289) (lf 9372080998813587701818) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 6567788564747913576460) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 1107993268392362052) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44531361898505) (lf 9372026932528314974224) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416524441) (lf 747686058225090572) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 9002758786880050085908) (lf 135804653068487) (lf 135804653068487)) (lf 113643749955258445950812216)) (node (node (lf 87421711769739) (lf 6862963501421172195358) (lf 87421711769739) (lf 87421711769739)) (node (lf 1056825) (lf 1157540563290570778) (lf 1056825) (lf 1056825)) (node (lf 14832804045) (lf 7748542322750639390746) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 12215238823) (lf 9298239971626505338924) (lf 12215238823) (lf 12215238823)) (node (lf 181424653697099) (lf 1157560357318737988) (lf 181424653697099) (lf 181424653697099)) (node (lf 974887) (lf 8707755006783841157158) (lf 974887) (lf 974887)) (lf 3490145))) (node (node (node (lf 1171595) (lf 1135020368882270286) (lf 1171595) (lf 1171595)) (node (lf 64324987412517) (lf 9372026965513663807564) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 9076689873965052117004) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 1107994367903989830) (lf 16846315699) (lf 16846315699))) (node (node (lf 417819) (lf 8043492068447412797464) (lf 417819) (lf 417819)) (node (lf 16845856947) (lf 1157509776159227918) (lf 16845856947) (lf 16845856947)) (node (lf 14564384969) (lf 8707754996888236507156) (lf 14564384969) (lf 14564384969)) (lf 140204578791611)) (node (node (lf 51129237069845) (lf 8043681222930297585694) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105505) (lf 141300800765988) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 91266444738596) (lf 17114587355) (lf 17114587355)) (lf 3391773)) (node (node (lf 101166882300040) (lf 7600959373956556062766) (lf 101166882300040) (lf 101166882300040)) (node (lf 100344827939109294114897932) (lf 1062960569982205985) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250187) (lf 1098969576328986662) (lf 16846250187) (lf 16846250187)) (lf 3252619))) (node (node (node (lf 112710479093899) (lf 6198808649475800924176) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633258023) (lf 9298239996915272777818) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 747675610448707598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 9003074072938827055186) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116560313417877) (lf 8855148809891132719132) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685107357) (lf 801729254290505748) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 801725399423025178) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792886373586534460)) (node (node (lf 1302559) (lf 9371756729744811786280) (lf 1302559) (lf 1302559)) (node (lf 954875284611965122) (lf 91270270484518) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827025) (lf 945866977925742628) (lf 1827025) (lf 1827025)) (lf 3350935)) (node (node (lf 11879686285) (lf 9371765743541136310324) (lf 11879686285) (lf 11879686285)) (node (lf 8707800064226900869260) (lf 141303216980072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 9002902918560800620594) (lf 139104127590605) (lf 139104127590605)) (lf 3383707))) (node (node (node (lf 1216014783430656015) (lf 9297870661063897497616) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1515577) (lf 747686057956655112) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 6567734525950431543316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905775538359)) (node (node (lf 14563877013) (lf 8855274910680699322396) (lf 14563877013) (lf 14563877013)) (node (lf 12819325111) (lf 1107974028952256532) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 9224119719063502241818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056893)) (node (node (lf 270367) (lf 7527055302971760164908) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 1157555958064201778) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 8707664934791293583398) (lf 1990891) (lf 1990891)) (lf 3539273)) (node (node (lf 12819226767) (lf 9371927874227233570870) (lf 12819226767) (lf 12819226767)) (node (lf 131405532717255) (lf 7305658325498614562824) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856700463) (lf 9003074055346641010738) (lf 62129856700463) (lf 62129856700463)) (lf 878296495806578716)))) (node (node (node (node (lf 110512261177481) (lf 981891933230809140) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 9298239987019668127816) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 747674510937079820) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107185) (lf 8781560015069509140550) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 79724190736521) (lf 6198808653873847435288) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232283) (lf 891801246301208588) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 7453286327881157722132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775325369)) (node (node (lf 120407060603019) (lf 8043564129339985739806) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564849) (lf 1062938033081122842) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 8707809043382299934746) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 26940786663433) (lf 8043591159733843034158) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221707) (lf 1157540566243360838) (lf 120410282221707) (lf 120410282221707)) (node (lf 7047028777) (lf 9224263840848648126502) (lf 7047028777) (lf 7047028777)) (lf 3244397))) (node (node (node (lf 1663115) (lf 1135024766928781398) (lf 1663115) (lf 1663115)) (node (lf 101716973740181) (lf 9298140911126400680014) (lf 101716973740181) (lf 101716973740181)) (node (lf 1522266157846528083) (lf 8781596011980690964492) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867093) (lf 9224444002425929318470) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004497941) (lf 9372026936926361485336) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 1157536164438687758) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 7748542319452104507412) (lf 16711885013) (lf 16711885013)) (lf 9372081034555501134042)) (node (node (lf 85837127663781805736280076) (lf 8043735266125826129950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 141303753916452) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 891810587452260388) (lf 14967038111) (lf 14967038111)) (lf 3408159)) (node (node (lf 12550774923) (lf 9150539919346505515054) (lf 12550774923) (lf 12550774923)) (node (lf 121509793849541) (lf 1157560357721391178) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 9076870032243798425638) (lf 68727060930637) (lf 68727060930637)) (lf 3473785))) (node (node (node (lf 112711552868493) (lf 7600761199080276983824) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669491) (lf 9372081016405773746266) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530389) (lf 801718805977251854) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298276040563618513108) (lf 9224444009022999085138) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429905055) (lf 7379454319987958022172) (lf 14429905055) (lf 14429905055)) (node (lf 16980091061) (lf 891801246838079508) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139035) (lf 1071941381091786778) (lf 138003542139035) (lf 138003542139035)) (lf 9445872513900345131196)) (node (node (lf 10551816850933027127310) (lf 9371783751342576058408) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1630279) (lf 1157560355305472038) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 1071972167417741348) (lf 1810641) (lf 1810641)) (lf 3506497)) (node (node (lf 15906218125) (lf 8855364995867386429492) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 1157555961956515948) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 8781560004074392862770) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 963877532305375248))) (node (node (node (lf 96217938911371) (lf 7379481334988652527632) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825639449) (lf 891801246032773128) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907539) (lf 9076491719979493965844) (lf 65427317907539) (lf 65427317907539)) (lf 135805995245751)) (node (node (lf 7969822190145161560200) (lf 8043699236229295472668) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819292335) (lf 141297579229210) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 801725403047018522) (lf 1810525) (lf 1810525)) (lf 2105597)) (node (node (lf 1319071) (lf 9371729710346070769708) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485861384) (lf 891820489163980868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 9224173768856100552742) (lf 16443613413) (lf 16443613413)) (lf 3260747)) (node (node (lf 131403384938639) (lf 8043699252721969889338) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 7748434226463977652232) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735759) (lf 7748524331441874059332) (lf 140203907735759) (lf 140203907735759)) (lf 963877533110681628)))) (node (node (node (node (lf 109962438246537) (lf 927848737836482614) (lf 109962438246537) (lf 109962438246537)) (node (lf 133603213615283) (lf 8043708269816829296716) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 7305712370893166362636) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 8707809067571555745862) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 8043483061248158040088) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916399648923) (lf 141296640262156) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401625) (lf 8781451901190661357588) (lf 5973401625) (lf 5973401625)) (lf 1153058410180837560)) (node (node (lf 837756402579759242) (lf 9371765731446508404766) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548465) (lf 1098966830100152346) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 1107970178648178714) (lf 6376087583) (lf 6376087583)) (lf 3457297)) (node (node (lf 89464347826477860678565896) (lf 7379517380278345973806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8634058124478159274122) (lf 1157554859894734918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 9076707902657212792870) (lf 66527500509225) (lf 66527500509225)) (lf 3285391))) (node (node (node (lf 42334217707533) (lf 5829855753602429288464) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 9372081009808703979598) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771796639938) (lf 9076870017950147264524) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675407238955171892) (lf 1071967769371410506) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 99516339658901) (lf 6641539521041959993372) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 1157554856136638478) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 8707809040083765051412) (lf 16711884953) (lf 16711884953)) (lf 9298289549712696230074)) (node (node (lf 121506572230805) (lf 9298140884738121613342) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459212463857270853) (lf 1157522971909570598) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 1107983372787269668) (lf 778333) (lf 778333)) (lf 3326245)) (node (node (lf 128655344124076) (lf 9371909855430677545006) (lf 128655344124076) (lf 128655344124076)) (node (lf 121509793849485) (lf 1157554860700041298) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639371844329504812) (lf 7748515314347014651954) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3219847))) (node (node (node (lf 918828891648401546) (lf 6346391609265000529936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819292339) (lf 9372081032898448162936) (lf 12819292339) (lf 12819292339)) (node (lf 117112149942421) (lf 7748524301755060109326) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 9224480053213180903534) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14362787992) (lf 6862972507520915324956) (lf 14362787992) (lf 14362787992)) (node (lf 4228341815) (lf 945844442366623764) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 7231871359099246788634) (lf 138003676356811) (lf 138003676356811)) (lf 69827243729007)) (node (node (lf 10551960982613844549646) (lf 8855392010868080934952) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 113263121064130) (lf 891810593559330866) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105561) (lf 1108016358136594468) (lf 2105561) (lf 2105561)) (lf 3195205)) (node (node (lf 1433647) (lf 9372026952319524274228) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 1157560360539963508) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298226494919463764140) (lf 8707809056576439468082) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878300893584719896))) (node (node (node (lf 783713206245908618) (lf 9371765723749927010320) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639513) (lf 88519813693448) (lf 8120639513) (lf 8120639513)) (node (lf 14564384979) (lf 1107966880112738324) (lf 14564384979) (lf 14564384979)) (lf 1117028513516011702)) (node (node (lf 50029859676187) (lf 9150566931048665137180) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 1157522971104264218) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 882790196339834906) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 29140078370853) (lf 8043699245025388494892) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125705) (lf 1157540566109143108) (lf 119310502125705) (lf 119310502125705)) (node (lf 909417) (lf 8707745999584586399782) (lf 909417) (lf 909417)) (lf 3490125)) (node (node (lf 3288670225) (lf 8855419042361449857082) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 945830695518486536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773255855) (lf 7748542345840383574084) (lf 140203773255855) (lf 140203773255855)) (lf 981891931754414110))))))
set_option maxRecDepth 524288 in
private def p22474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c4a8801710fe006445986890c2602fc41085630ab20cbc1918ed707a23b8c7728979007623a4774c14b1dcf00d40014ee5817e0cb419181dc9dc71bdc37a89f5017e1bec4f8832d06462a842dc81dd12f13b5e37a86fb13e2106c37c89f3095605cc552c0390e07025438e87030e4e039a4d4c9a90e0d27be1e583d5139f00ac00149a98dea1bec4f886f713ea1e862db89e90b7225e405f8821065a0c8c0ee805180a2000a383c0bf17991a2613e827f12a2006445946138402080c4a8801710fd02fe37a86f913e61bdc4fa88210df6158c2af855906520c8c2d38ed7017e15ac2bc85770cfa29945e98bd10d1218dc31c868713da273c23a80c5048e02d406188e9045222cc28282c90c2603a439287010e5e04e401c8003036e00dc1e685dc8c271bd437b89f50df227cc05f8ed70aee2f4431b89ed0c72273c2bc855f0ab211d406188b30ac60cb41948005154902fe76b85a70b6a1bd437c89f30df627c437b89f50dd6157c2ac85d90bae26a405f85430a8e128c25384ab13da279c459834708d611b431a80c111d20b2436787c301d61c0476f87a110fe080c30940bf93521bec37b85a70bae16d437a86f913e627d4375855f0ab2154477280b5017e18d431b863913da273c23580c3018a0ee445988e902e6141416487070e021cbc3e181350d9a03e427689ef09961e8e2668baa8e0f1bd437c89f304fe05cc39280e4817f3b9405a8ed70b6a1bd437c89f30df627c437b89f50dd6158c197832d017e23a40b8850505923b8c367830b04fa09fc3e187c912a222cc38087070f421ccc3098139082e106c01c89e710fe006405340bf9dca02d437d86f70b4e175c2ec8ed70b6a1bd437c89f313e21bac77386930f621ecc3dc87010e061c1c3e187a30e5602fc459817301d2001476f887f0406106c30940bf8dee1bd44fa86eb018202fc4f689cf09fa0b0e16186ce9dcf09fc13c88b3017e273a772c9a90df61bdc2d385d70bb21bd42ac832f06463b9477388e900b20532773ced70b6a1bd437c89f30df627c437b89f50dd6157c19783290a0a0b243678ee30f860c2c13e827f0e02254445987a101ee184c00c841713cd3b9637a86f913e61bdc4fa855f0ab218d431b846f13d93b8e16485050d261b3c3d88ee18f8a1f0a76fc563065e0cb402b80a68e733b7c1a246fd8dfa1ce40c2433f867e3b7e3b286ff03093b7639e87638f121d8a4d4c6fb0dee169c2ec86f50df227cc4fa882106523b742ba86311d46273c31c85a70df61bdc2ec81d713513b7631185748e931d2476dc7b50f8d3b66384872c9daf1bd437c89f30df6164c4f84b2197aa2eb42638bbc958b2bc43428ae6954b0e1c0d789e7001a25424f2c02f000526a655286f51042158c2ac832f065a0c8c76b8b21029623a4001802f158a3b1c051891f10fe03f401d806713ca25e40d889a89daf1bd44108ed58066000a769c62f056208a2768c02d024d3b3e24583629d9b00b40014ecb84660612764c6fb0dee169c2eb411985e604640b5451b8de2127428d854886c70cd41b147438e8604e2763c31b0aa205aa08ac11500053b16013805e9d8705e416782ef06613b0649684ec9d7f18842ba4ebd804e000a30ec6fb0856187275dc3470a1e0f3275cc6fb0c393ade2d686029d671d4418849af883e3acc2b3492d887a10fc31684f0922b24b40358069122924b64968067135d3ad619983529d670dec1ff4eb1866a000a757c62b044d3ab62b980029d571c243c947438a921cbc3e2878a889f13e4227449b8f8a1d0a227c51b093610cc2a4844f0f161f143c2478f8e0e1e3c2a44d5b8a9a0ffa3bfc7910efd1f363e787cc9aa7356c2648d529d53168c2ef4b3b8c5e08a259ccb3916760cc2753c6270ae93a962d885749d470b4c1234ea185a608341984e9f868e0e1a74ec5a30ae939b61998e6c9d370f6c6fb4e998b5a15d274bc3370b660e7a74ac6e30d053a4e2d882af03893a462d485749d131f1439747958f2a1dc2736c45f08811e5637e87950b812bfe3148e888e7f1bdc37a873f0b522bfc5b4c62f055e1ae258ec0eb01912bfe57f86271d122c7257fc73f0b52061c37d86f70dea15642a8832f06520c6c1368e6d0ad6180430186b703e605ac7488aff16d23a3c27647178f7e1c5a748c55106360cbc0b58e671d1f158c2a884e307fe3a2e24580e09cdb39b439f85a90dee1bd474586b70c5a399a745ce6d1d16138c7334e8b8e7e16a42ac855109da0ce43168574960f02bc5834e6d8b1e2dca5b4c4e301622da23bac7af0ee92c7658e8b0f015e2da258ec0b31d151cfe736858b163a02c45e046ff8dfe1cfa3c0c75d0f013a3622383449d1702c457f47838f3e1e0a733c0b31ccd39b63168e6c9d131be437a8e768f7b1ef439c47118f7a1c42743c45f019d3a1637c86f708c2195a4e2c097004a020a336c66d139525d637d86f7138a25d2741ce7b06811de63c487789d0316145e74e6d8b1616447368e79174539fe1d28e7d87220d1473dc7710ebb1ef43ae4e798df21bd4244867a938b1bec37b85bb0b7a271273bc48d0cf525d64ba85b712e539d609580469ce700940014e71874a0d125d9cb1d176613245e04e6f8916110a736c58f0b162f72735c5bb0b7a293a734c6fb0dea07b43014e67815e2c3a732c417040216743084e63865a0ca4730c189034d) (ReplayFast.packedGroup 6 0xcbc196866b017e03444a185250a920564032808d0146223a562cac515d92de637c86f504c618ac33e494f82e6253a59ac6f90dee1174311865696671ed439347538ea60c4253ac6a714a1291637d86f51d6d28ce0b980e9012a285639387b50e39030e37b86f50df6297437c8a5b0c6e18e452280c313bd284637d86f51072114a4f8c6fb0dea158c2ac832f065a0c8c1e68397006200d41ca8a510146052c7638a3d111e24144a1806901fe2aba4f6c7910e5525e6018800292d71bec37a81f70c0525661648138858718e4161487f93e221fc5bc836f1705251e37d86f90dee15dc32b856f0bb120b637d86f5105a166459a482d8df61bd45198a188f1b166c41647878ab20cbc1918ee901911c1639387b50f19190e382871e8237046c00146139db61e1a280c3330af20d5211ac6430aee184c5e682350b062e7a11ac6130c8615ac11a8501128e2546245843e8c27190c2bb82350c25253e07489510271251e3218577046a1bdc37c865b047e3b92321c2350dee1be437d86570ade187c2eb864317b216045e64749865e0d8c06d8079021e3b1a321c6fb0dee08d437c86570ade175c309c5011cd20cfa280c6f90dee15b42b98656846b0cfc37d86f70dea118411a856d0ae220e441d8b7f0bae16dc77242358e720cfc11a8e6908c23b9215fc6f90dea285211ac2350c4a08fc13cc261044908d631a80b5067e1be437b86f50dd60cb41948613042e08fc4bc891f1306069c5e68b53166606544b5896d129e251c28082bf04f21b3c3a482348c2725643098a11067e1bec37b8559065e0c8c50d8a750ad615bc30f86430bae27b44c180eb01b2031c001804d021e052a53ac959143629d437c86f50cf929d619f873914e92a0e00180271d8d29d673489ec94371be437a8329063609b430f8a15892a19ea4acc6130ac6157c1c08958942703ac06f4959867e184c39c8a1508c21bec37c86f5065a0ca453a856b1506260c5c38b9f179a0d9c50c8a1b1426166c33e895904d6069a541c739123d29d6309833f0df21bdc32c861f142639a45c38b9f06ce2f3250ac461047e247c4c18ee48c270ccc3094a11867e1bec37c86f70dea158c2af85590aa20cb41948edd070629d44f88a19143628442bb85d70b4616942b781af1d0a2564275859b16422852508c55f0ac60e0c508832d065206bc54149f190fe0dc44f84a138aa2157c24b86f51422284c76fcb9f177e11e45ec4a759dba157c2b183830df61be437a832d065229d45bc8b8306de286450d859b035e2562508c6fb0dee1bd450e85b71431260e37d86f70dea260c5088a5c96ff1be437b8625047e19625b6c0b316fd27b65b68bd906520c6c4f64edd866a0cfc39c8689150639a637b86f51cd216dc2dd8ec9923e264a734c6fb0dee1bd452e891f13052a0e2b1855f070e1bec37c86f515062f3452d8a19166b167c4b44a838ac6157c1c386f90dea2f345c38a8306e228cc50d4aa5971e0e945db4a338b362562517c6f70dea1be452f86fb14ba158c2af8387143a16640048a80942316ec4c949838df61bd44c149f186d22e6a4c1c5b70b7a2642309c4690c25256e5da84c717c523e676e81829167279405147098e121c8a444c19316a120b60038a80867f0cfc41688e913e120b619f86f5105a1be451986f7146a1bec5178559065e0cb41948323130616e45e685990b3628444ad81af002e222445988f91dc629e6014805e944b3af40a449f38ac60cbc196806300c2009405249f18dea20b400149ef8b5a39a24f6cb5304da27ae12780be93d32ef40598b6a93cf2dac0578b1493ab1274349433f867e1ce62bb8ec8867f275411586f70df617740e386f50df228cc51a8a2f0ac6157c2ac89e70c6e2894764856b0af211ac39c86850b3228441c08e79171e0cfc59b473996621ce45c149e78df61bd437c8a3313ce28ba4eac6f70df61bd437c8a33146a28bc4ea89790c72279e37b86fb0bba071c59a8ec90af22f445c585990b3626a61a08edd030125e637d86f90dee15dc32c856f0bad254639787c50e49178638287a48093012400145dd8bc215a42ee491f800623a6196832300520772459c129038e16e401d8063154121fe53c8a7506ce2a02410c69306ee1e863db86618f4e1daa32dc6610ad6196a229c029000502fe37a86fb13e21bdc4fa80bf0df227cc22989e70b321e845e64785806e000a309c57b06a9114e2b18613000a157c22983848e0f39cc05244538e0e1bd422989e90c2600142b1832f065a029c474887e8e0f2a9437a86fb13e21bdc4fa845313d216dc3098005017e158c197832d004e009476380a5157e247c43f806913d60d7407044538c2600142b1855f1d3e1bd437d89f10df227cc4d489510b3609f43098005017e1bdc4fa88210dd6158c2af8559065e0ca44f68637094613f434987b10e021e1438385b912f23b7c43f8007116603dc05a8453067627ba383c6f50df227cc37d89f1135225442cd87069dcb2efc76bc0b316d92a9637a8821000526a630980050d130cb419481ae8c271bd437c89f30df627c419683291352166c4a881af0dea1bec4f886f913e626a42cd89510c261a2400c8017116621fc0b984ab08363b5c4f48aa511d31bd437d89f10dee27d42db80bf104215641978323154200f44748ee39daa052a76bc6f50df627c437c89f31352)) (q (ReplayFast.packedGroup 6 0x2784047857b02ba20ec197855906460b9c51282c285cf1bdc37a86f914be158c2af832d065206bc1c3896d105a0b9a161c08f038e15dc2bd85630ab20b0c1e5802b00b61bdc37a8909072e19544f0815d0df2297c03b844f143a16645988ae702fe02dc4b680131171113e37b86f50df2297c03b8017072e25b432a859b13c20b9e0bf8b308587071c37b86f50df2297c03b8a3513e6018c2dd8bcd0b32166c50e801712d9023e2bd815d0dee1bd4197855906460b9c161814d132628d4047804112110e5e37b86f90aee15ec37a8a5f107601dc2b1855f123e000c4c98397070228742cc8b31179a07240148a9e872f15ac1cb86f70dea20ec4a843978af6057437b86f50df2297c03b85630abe15642368a47046a16642cd8a1d12da0e041c38019002e001445c8893040601dc20d86f70dea1be452f827f0946057441d832f0ab20c8c0af8039146602e45128908846b2b9c5c184491779057637b86f51076158c2ac823502ba0e5c2b4856b0af615dc39289cf07950e5e37b86f51076057411a839705863af45bf87c30df2297c03b85630abe0e0450e859913cd0e5e0ae87c3046a02d437b86f5107601dc37c86eb0abe15642a8833b0e7211a452389470cae188430f8397092e295c52684331dbe298c5de860d089d0e5e2758397000505760ae82350dee1bd441d85630ab21c7c234878507991c7e0ae82e70df21bdc37a832f0ac615642a8832d06460c6c32b86230e3200dc019802f036e06cc276814b014605ac28d89cd112625140338aae8e331bdc37a83039076000a0aec2350dee1bd441d8050826705d4034852701221c6438f87cf0f4e1cd4398815d060604ca3e4c06912891f0e0af87b180523ac2367c50512b21ccc36747518916036a047c6fb0dee023c19f42c38ac615641e683d50b4a0b0a39cc57b166904d628282c90d9e04d4399c7c90f221cca39bcb7301662f22397c61f0ae91c962b18559058615d42bd83d48e3715ec2ba451b8a36240c47a810b11a9146e28d892b01fe2812173c32d064615dc0ee415f82be3ac2171c3350c4639ba0afc02f02bd030e37b86f501850b0e37d86f705c5057e019815f006e0b0a171c5770bb10b0e2b1832d065e028c2ac832302961bd40dc83d1067e08d44c182e315420b0c42d42e396322a840958ae883731bec37b85770b4e17620afc033065e158c19680a30ab20c8c0a580770df21bdc37a8551065200dc0dc81b705ce07741718577079a2cd40d384ed0d7a1c940af872f0e36241c2cd88d88e5f01dc37c86f51122166c438472586fa007a38dc5590aa213b41978ec70dea057c380851b15162abc0458a6c8e0301dc37c86f5141a166c4ab451b820a03f44a042e7806e15442b181b3148a100c19a832d06520d7c0c582e7093b0df40d742e78ac615641e682e3865a0c8c39c81dc858700f401f88dc82bf15442ac84eb0ac60cb419780a30dea2a7c5d68a8115762ef45ea808b098e22320accb5117a6093c5b5415786fa0072061c5a30d7901de37a86fb00ee24141918a110ab20cbc0a588391da9023e2ee8983154102360348abe80ef1bdc37a86fb14ba0b24282817110721be452d86eb06520c8c03b87010e5e1f0c04785b505861b3c36689df0c6a093405a813501f202344c880030d421bdc37a86fb14ba15642a88037036e030a046c6f70dea1bec52e850502e201dc380872f06521bac37c8a5b0f86023c2da82c313be0c8c16486cf0c6a093405a8959142220e42b1832f065a00ec046408f8dea1bec50885590ac6023c1e888390f09023e50886fb0dea0cb4191833f011e07744c8898300822a82047c33f00ee1c043e1872f0dee1bd437d8a5d0a0a05c450888390df2296c3758563065e0cb419483230b6a1ce416189df049a02d40478958818728242788a74811f00f4046c8b3111d01de37a86fb02e2284437c8a5b0ac60cbc196872500ee22dc255827f01ce0014053888f000e3a1203bc7b114221bd437c86fb14b61bac2b1832f065a055c525849d00ee223c0538b8701d6004c4b4827d153e2b9c348812b02b101de37a86f90df6296c0ab8a4b093a1e2c39b86f714ba14140b88a110dd639a403b830504fa09d44b480bf0a36034407589430a4a15240af808f011a299a03bc7b10dea1bec37c8a5b02ae292c24e8e690ea21bdc52e82c902e220e4375831100ee030c347866b017e03444a1800305d60b8c4e381bb141101de3a881710dee1bd437d8a5d05921bac73483110f16146c19783290abe03dc04486f50df620e400f80030dea1be437d8a5b093a1bdc52e850502e2284437585630aa201dc4a1852505d615244e38415081e0cfc51e89f100f60e541be83fe80ef1bec37a8551065e034405f82df05ce28244e380770231146e19783290abe03dc00286f50df21bec52d849d0f161c6c37b8a5d0a0a05c441c86eb0032286420c85490a36024c2928a5100ca250c08d8ec682af1bd437d87510dee2974164817114221be452d86eb0ac60cbc19680d301aa250c05f827505d20c440ab80eb014e223c0ff8e858d1225a20abc6f50df61cdc0b88a110df2296c2b1855f065e0cb419480f71cd2223c0518b8700ca2b9c54f812b02ad39a637d86f5107207f40fd8991138e06cc0014b878026005441641598f161cdc37b86f50df62974282817114221be452d86eb0ac6) (q (ReplayFast.packedGroup 6 0x3a4100872b0f221ee43d486910b0e1842099c04b06ae1bdc37a86f914be01dc50e84170b32129c09983750ed61e9c3948a6502b602d418588b904fe03a2185c6f50dee01dc37c8a5f143a1664099815b01d62a02099c6f70dea28741978563065a0ca400280a51126002c0d7896c811b18a473c404b8ac6012c2af8385011a1bd437b8563065a0cbc02580a511261be452f8077143a166455d8a8101162a7a046c6f70dea20ec1978551063602341858944811b1bdc37a883b139e0ddc05a86f70dea0234484803900ee158c196832f00960294449841b04061bec2ac855107fe28fc0348133156e03e407f80fd14ae283c2788ab507b21ad43008ac287770eec015805c86ef1bdc37a808d121200e42b1832d065e012c05288930df2297c03b855f065203dc45c83e106760ddc1c28a1c86ef12ac20d820302ea1664004809506ee1c8c3ad876e87c31bd437b832f0652157c07b88b90092158c2ac838308ea28745238009017229a2046c6f70dea20ec1f08945011a000a1f0c6f70dea20ec1978a8286173af40b5408d8dea1bdc2b1832d065e012c052889300ee1bec2a8802b009a013c1ff89930bba28d451f85bb0119012e37b86f50df2297c03b8005009616642cd8a1d12da080400c80171172224c0b9827f0956106c381803900ee1bd437b86f914be012c2cc8a1d0b3625b400b88930836006445c84ab04fe05cc2b1855f07020804002883b065e15642a8832d06520c8c0d3830b01d21c9c3da871d01260e8c1f0800301921e1c0a583ff021e1f2451f43e180721bdc37a883b065e15641918347146a00f477189088747012437b86f50df2297c1948323158a2bb41268acb16f227841178ad08617012437b86f5065e15641948323016a05341268909016e27820cfc0b909fe253a073c00500921bdc37a86f914be01dc19785630abe156419685470a8a106c2098893146a028c00b801500ae015401c896d1172264c484827d058a253c05c844e8097012c10080770dee1bd4375832f0ac6157c2a8832d15760e045cd83a301ce184420d840d0826224c51f8a3501460eec1ff40e7809601245e88201000a1bdc37a86f914be0ca419187a50f561e9c3ad874101ce22e400c896d04fa067c0758ae7049a08cc4f040e78e52299437b86f50df2297c13f84ab01cd080603b86f70dea0804101896d002e224a025c00500921bdc37a86f914be01dc3758a1d082e129c02588b901d62f4455d8b9b15ce0c2c1bb876d0f221ea41d186111cca080c4b6801311250e8e37b86f50ac615442f183e3080a28fa185c0490dee1bd42af855906761134185404b8dee1bd437c8a5f0dd609fc50e84a7000a05cc073872b0f221ee4348866300ee105c396875b0ede0dd43c9883b065e158c2a8831b1576012c2a483a307c2251451f816b1dce0ffa1d1cabb0dee1bd42b1855f0aa2149c292851f02a628fc5268a57162a0ffc2728496809701dc37b86f5143a105c00286f914be129c0b9827f01ce1cb43ad876f06ee038c41d832f0ac60cb400e80030146012c0158a3507462eb2227c0b5061711d452342e78dee1bd451f8077139a17bc37b86f5147e1bec4e6860700d62b0a13ac7910e4108d6101841b012105760b980e680930c8c0ae8559065e01240a68149004e1c62047c8930f1a25b2024c6f50dee057441d832f0ac6157c19683290092023c07b838711722874517887f11261c1c0af408f80921bd437b890902e21be452f80770ac6157c002808f04fe12ac11a85990b3628744b68381002e057c44980390406106c38142358dee1bd437c8a5f011e12ac13f8005089e2422047c00500921bdc37a890902e2057431a86f914be01dc37585630abe22e411a8381002a00640af889312da00e4101841b0b3609f404a808f0e42122c3c88a4d0f72275211ac15d0dea1bdc37c8a5f00ee28742cc815b95ce1bd437b883b000600cc0548b14811f1bdc37a855f0ab211b411a8a4680931bd437b890902e2057431a86f914be01dc375833b0e72012450e84170b32129c5738bbd011e00141618377060a0c2c13a827d04fe1d9c3b6876913ea25b445c87cf0f221ed400987350f721c7444980d501a21a2c04a8a4d128a04ac23b815a811f01dc37b86f50df2297c2cc883b065e158c2af832d065203dc54088b90012224c38380a680931bd437b890902ba1be452f883b00ee0cbc2b1855f06520b9c07b83851172057c04789f30d1225b43c680491125023e39c808f02ba1be437b86f50ab215441a383bb148e195c05c862115c22bcc56d84eb098e295a173c6f70dea1be452f82e704fa09fc4b68397803222e2173c37d000a1ce40ae86350dee1bd437c8a5f00ee1bac1cb88b9095611e42cd896d002e224c101841b09461a3c3068a35068e291c05c8ae105ce2b62306c171007a1c0a251c0770836080c37b86f50df2297c25581710f661ee43da87910e3a1cac04a80e9007a02e451a8347148d11e637b86f50df2297c1cb88b909560014227c1710c6a1bac34987b90f221cac073439786fa001439c8171011e18d437b86f50df2297c03b86eb002a0064449896d0406106c2cd8bbd17360b9c5e9868d0c3e1ecc32b87b5068e1c7451a803d01290b9e37b86f50abe15443318479092e2932161c4170b32129c410408f8dee1bd441d85771d921bd437b83970caa) (ReplayFast.packedGroup 6 0x160471548f5850e1a6a46ec5811aa923661c884c1088211141a248b989ce110245bc48b06c11ece3b1877906821ecc1c748b38856224e25a838089b7134426d8566912316342c08d8c911f15ec1a8488d8b1e16046d048898c5a110a04cc09900b522160588cd0910716a438d487f816221ee0598cf090f30d8c1b083d706ca1e9235ec37906bd1aee35e856f0d7521c60c9818090cf163442dc5871b2120ee0598d64907302cc6b3482d81d60082410c17b02ee036a3e7c4bf01991aae3558574878b0f141aa47c98752011604580448f8b10841098eb88f8706740c047bf8162341a3dac1f703151ece1b283d706bd1ebe31086d30d7d1eb6130818e8f4f0e943d2ce83071d1e8e1308ed28f3f1d843b485c08f2f009c3c9c33300051c6e19986210e351e460588ce08f1b18bc15882268f1702b46454789804e04ec092478787520e3a3bec62f044d1dbe09d80ce8e8705c43a1472b806a1caa047c333011d04ce0b981328d9f05c436746f1867224b2161c6f10585067e252819e826b05c409a440d894a1032162c6ef05891d3e1448ea08d231bc4348413782e204da370c6ed0dc11a3e378868e812b05d404a409182ea0242074c17301d103960b980e48d971bbc36546c98dde1b22366c6ef0d99183e379860e8e2b1d3c38a470f8e9e1c3a389c7890e251db63d3877c8e8b1e9c3a2474d8f8a1d323b5c79f0f591da63d787968e171efc38545498f2615223abc78b0a910c463ab83108eab1d541884767866639ca049c17501250f6637a83d886171bdc18543778dee0dda1f0c17d07c10cbe0be832e85cf0ce4173423582ea08d208cc17702311d6e2128eba8eb30a2475140a782fa029a050c17d014102960be80a4829305e40a4435186660d42051c17d0145051e0bc8146828b05e40a2414b82f2052a1cdc3370735186e37d861a8c331bec30c434f86660d3a1aac33306a910fe19c843e887b0ce421e434d86660d321b0c33506c10d7e19a835e88830ce42204399866e0e621cfc337073d03de0bd80f6873b0cdc1ce46dd8dee1b7234fc6f90d3d1ba637a86e88d3b1be434e469b8df21a6a0b5c17702d51b9e37a86e68dcb1bd437246db8dee1b6a36cc6f70db11b5e37b86d68e5300a4394438582fa0e123a4c0371d2d1d0618885491d561d6239ac0b31a4d1c0e188875b0eb117be1fd8362880f00b42f74401880e153c20046698e0619a45d187238afe2e6a381c6f90dea1c8c38186291ced012e017804a8e07162433487230e06193a396c26b0e491cae19b839f023a021a221c33908851c662d887188e47162439147298b4e075c0e1472784c21c960f5818e8e4719a4390cbcf0b022f7205dc2b30dee1bd405d471f975602cc5b247038df21bd438f468782c23b42334c72315fe1a1c4f78b4d0cd21c0a343c6690b221a1a334c7230cd21c76156866d8c560994114466b888e0d0a334c66d13de1c7457f86690cd51c764f786690e422d5a334c66d0b2219a2336c6f50df219b4318871d0e4727bc3918b570b0a2f4a391c9ef0b1e1c862c68b468cdb1be437a866d0e3f18ac38ec2650cf919b64f7866d16ae16445d3466d8b1e19b238cc6f70dea2da2383c63713751c160598b728e0702cc59f46eb8dd61e8c58746eb8996131c58546b58df21bd403b8a550b36258a349c6fb0dee01dc52786a513fd1a3631b895e8d1706c42ec46898b6e0cfa343cb6101662e5a336cb4d01622bea335ce67167d19a65838b608c9f2f04320c0b316dd167e37d86f90dee167a308c5991361183637b86f5129a252c35189488beb0584070439796ea02cc5e540bf8df21bd41cb80bf0cd2199c4d140bf8dea1be41cb80bf0cd626fa2f7c161010d0566194831b04da056405f459f94b2259c2cf8a168b731aa435380488a8f1bdc19f89f90d4627da2a2c6f50092270c35389ac8a4f25cc2f589708a4b17d42f780768a3f21e4442806d10cd128e23c886d00da21ea23cc06900d6245a23bca2b144e16e44bf444f867e1bec37b8a210bd625f42dc8a2288272454441440d82e202e413d80e887c71904327857487c3083c05143d98a5e1ba21d1c535092d0e5e4d3866d137903d607a80cc870b10bc10a80a486ef0b7436d4353884a14242b3432f885a028a185c6530a221b62181c6f7051a191c34d414d82f20532173c62b08850b1616486cc827305c4162803b0271080611782331929056e311833908c21102099c27f0956152438280e48093012437a86f7005e0c0a05dc6270d71023e1a783530af20f42025c1eb03890126099804b00921bdc37a86f914be01dc2af8559065a0ca4191808f049a056c4f0859b12da06bc0d3837d00320e8c23a88b90176291a047c1330dee1bd437c8a5f00ee023c2cd896d065a0ca40d7804b0dea1bdc00b88930032069c024883b065e1544191831b00060804731826105ce091c1ae8749018d080606c803302d5023e05a81330dee1bd419683291662023c45c80eb150206bc100888912d9023e37b86f50df2297c255808e840308040248bd10dee1bd437c8a5f065a0ca45bc826117a6063434381af011e0e5a100c04917a22cc437b86f506520c8c1238b6b01cf08bc4f0408f8096023c002837d01ce0802047c6f70dea1be452f8077065e158c1968329014a06bc04742018dee1bd437c8a5f04fe299403b86eb1502)))) (q (q (ReplayFast.packedGroup 6 0x15fc4bb455f866a3a921cbc0b116321e8c76b41b98c4e0afa0d9c5630aa227bc0f5840281871a2c5ea40bf818615e405f86fb0dee06e42d381b30bb106e63c980c38372030c1cb8bd08373169c2f986fb0dee158c2ac85770372175c0eb83cc872f030c1cb849d97a605642c789ef16a10e5e31a80c3170617cc5d685a70cd21bdc37a855f0ab2023405d8bbd144612742358bd5098e290c52086a50c8227f2061c5f30df61bdc2b185590c6619a42d386b50e52030c1e6859b0bad030e35a85a70be618cc05d80c30cd2023419a85790aea18ac1cb86690be602fc2b18551065a0ca40d381af13de07ac1be86928d6b169c3198669017e1bec37b81b10bb2166e2b582be817719a404685590aa213ac05d84ec872f166c1cb469388060d7a345c58117c91a162bb8574893b168c2f985630ab2154424e80c3079a13b433bc2b30e51193e2d085748b7318c4114459b8b361c042dc86b48c8319a419a80bf0c7706ec001459b8df61be437b863b0b721a8c5038a0b0b36255231dc6f70d2618ec2cd89610d4a254a31dc6f90dee294c3528a008c6705642c0858513de2d5a2f9c5f30cd1184624584428c1b0cdc00145f38b4a15140ac821f811a087c0ac8b7913d215fc327421f843e3a045aa45458df61bd41f78600893b02fc37d86f70dea17742eb81b10ad61ae2061c0bf0df61bdc37a86b7018615ac3454437888e10da21dc33513c90f1e2d381d70052070210fc57f0b162d4210ec4031d9d057e7708756817f27e405f82bf13e60566390857f13e902fe32080bf0be617a403b40bf8df61bdc2b5856f0bb2175c4fc86f90dea02fc0c7818b043a0f1c10f80770092272c0af815917a21514308421f8c82087c21d862b0c5e1894507443b8ad61bdc37d856f0bae08741e389f9077202fc0c5864108761c6c30f849d0e7228443068469015a26ca21dc56b0dee1bec2b785d7043a0f1c4fc83b9017e062c0c785d9066a27cc2b1855f0ab2154419187590a8a0d7c1b0860d0806035421d846f1d9a052c063460d8ac615640474545843a27e405f818b093b0cb4194849c843f08744fc80bf0316063c37d86f70ad615bc2ec85d70df218d42a2862b0cee1d641b08347043e27244cd863b1371087e10f86328a8b18d42b586f70df615bc2eb821d077227e405f818f13e61514130860c8c6726544db460d866a158c2ac85510c662864767836108060d1c76686f08a8b1904316862f0b0e1cda10fc6370c1908764fc8a050c8208742a2821f171d183631e89988a8b023431586ea843f1b7c5c8862d0c5e1baa10ec9f9017e062c0c78a050df61bdc2b5856f0bb21be437a8049139605645c581d702bd056631a8639133a08743ac40bf940a15ac37b86fb0ade175c4fc86f90dea157c2ac80bf0092272c3068159011a187c38389f90dea15642a883b909d6270c59086f90dea272c03b832d065215120acc6f90dea02fc4e58077140a27e4196832902b22e3c2a28bd282b3183437c86f5017e272c03b8a050ad61bdc37d856f0bae27e419683290e0a0ee410f81590a8b166c2cc894d12d226c210fc6f50ab21544312863109d6270c10f895b1789087e37c86f51396012431c8685133a2f5410f85448e0b1be437a89cb0092157c2ac87050c4a18c4383cb8b08d61c1a382cb4306520c6c13689eb16b902fe05f860d8c4e19042c5858716ad093e01982b3038902fe320824f0c8202fc31586df0b162d5a05fca050c8227e4194831b017e286c50c826d011a0d8c127860d0dd72db45ae460d8ad61bdc37d856f0bae27e419a89f30ac615642a8832306360ee420184eb1d9a0ad437589ab0d4a2702127c58b16b102fe32089f90df61be405f84950916093c4d389a50bd61c144d0835d144a267a05fc9f9140a15ac37b86fb0ade175c19a89f30df21bd42b185590aa20cb41948363017e1a041b08b8f17ca2d5c1be83b9150e06b42018bd303363b34278860c849f27e424a848b0e0a2d645f2824f16e91c163208a110dbe1c12512c59917a9288e5de844717a1288624a8362943b12541b04a09831609b2502ca051411286633b848b0c65265631c899494232f2436f8bca941f2f8c36f8bde941b0ab40e24a0986761bec37b856b0ade17642eb89f9066a158c2ac80510799281601b8eb113f126ce57986df15e1262624a86808c8327e44c489f3011a2f043158640931327cc5ee89f3130f16045e7408581ae0212293c6fb0dea149a4bbc583174517b62f589b28a4f17b429389768bdb149437d86f5130e17b44c449f993e61c8e4fc85890e4527e65d18583179d27d62c38bd293e71bec37a85a10c0527c62ff86e893cf0a1c34e40a181460284108802093c3051c0a582d5019912ce2aa854d097212cc76049df8a260b3c0a549d58a0e13c24e6c2fd02d522e631688b8938f15b400149bf8eea0e3a4dec7150ef526ee2738888934702ac64248d9874a23624c9c3391d79264619c8ecc93070b4c102833092fb32ac0558dc892e72a7454d833092e32c3c586833092db188432986be92d30df40d64963892e036a4afc0b3015a32524acc0ad1925255e2238c8e92a30ea41d28c10929f02ac652494b81d600724a4c42106bd22462c78890928f02b464249458ee21d747384943816624b60568c80923f09b406c4909815e34da483c5811a8d24161f586bc9207) (ReplayFast.packedGroup 6 0x1fa346c17902f60322345c631087d1a2628a86d88cd307b40c74661895a18fe29983308c671b8c33d46198c0618243e2818a8c1b138c1ce45f1874a0e3a2f6c67511e916f6258869c8b3f1234314843e8b370a4434f449b8936072a2c9c53505f619e4372457d8b6607140e082cd041e07722b3c4bf052603da2b1c4af097a037a111c625047a088a2afc4bf0d3d15660f683c68aa300a40e082f10385151e284850f08811516030805d041e0292024c0491305136e02484da86a701241a9452780921d3a292c0491d85127602489ae866301242b3424b80920cc2124c24b063a0922227c61b0c32082c208c1d103810126024832d806e183210ec2bf127d06e607f88f282b308ac31f40c3866e273a05fc8f9068501de31884428093012403b8bd50cd2030c2c2841104d62d62024c1b9017e087433483350df61bdc37a85630ab215440248003005e00cc27686bb036e06ec0ac8a451766100c1968527089e16f42dd8a3a817f19a419a80bf0ac6156422983d0809301241cbc62d1d490d2e3138ea4869323dc49980fd13ed0cfe45e8913020a243a196c52512ea1bec29285ec865308bc4ee4323812e007218dc5b10566070a13ec6430e6106e60248077017e2f6c33481b9177e18b42af41b9817e01dc5ed8397017e2d4c0dc858f17b106e603b80bf17b606e4334421d8e0a0cfa0acc6fb0dee05644bf898d0b6e262a0acc1c70df61bdc735834a811b18c411340778cd201dc04686330cd201dc046849c80ef01dc0148eb10cd101de2ac86a10aa213ac05f827d02b22f3403b857f17ad056605f85630ab20f442a286fb02b22a7c1d4834b067e087451381b10bca29145e74159817e158c2ac83d10a8a1bec37c857f0b0a0c6c0ac8aa286370ea41a4427d817e158c2ac83d10a8a1bec37c86f7065a0ca4191831b098e2ef45df8973075209f419f45458cd2151c5d68581176e02345bc871e849f16c41274477892a09b2208c6f90dea262215fca0301fa240205dc033024d012605d85450ad610445db82bf0a8a02ec2b486fb0dea012430085630aa211dc1ff44118a8a02ec2084547975a16145a4447792d62e4c2c88b48882316045d640bb817600a44e343738ada3af210ec6f7067e28ac3528546817715a437a856b043a1bdc35c82b30ab21bd437b856b0ad21adc2a2855109da1bec02486030c020ca418d89ef03e61c6405d816b04da3a3a1a4ca290b26289a13ec6a3145a164c518421d843a15642a8854504fa13c4191814b017e158c1e885690df61bd40248603065a0ca418d81dd06920d2c1b98b39164e2aa40e481f311b605ac07f891086e702fc191832d03ba0cfc37b84cd0d462bdc4c081c915150d2e37d86f708ed0d2605f8323065a077410e85590aa2151413e84f10296158c1e885690df61bd4024860315422c645ed84cd12fe23dc01d81f30146221a10ec0bf043a0ea41a4421d843a2a7a1a4cbcd009201de05f89ef00ed09f6334821f80663ac210ec0490b0a05664f78a9080ef16145a940498cd201242b185450aa2271c017821c809301dc1948049065a06bc00c81a70ada05640018551063600bc019816b0367098406c415980ee0ca4024832d035e056400c81a70a8a15ac2b486f70dea15642a883230636271c017803309da05ac35b82b5037e062406c407780920cb419481a700ee056605f88e9138d01de2a285690ac61544334835f080606cc01781c08093087c03b80490bca01dc1a5872306ae166c2a2856b0df61be437b86f50ac6154452c8a3b12ce100c13e80650692198c33d835d142e167c2538bad0d221edc330837302b228b21b9c411074a0dca1a4c5630a8a154437b86fb00ee0d2c51d84030e46166c05f8559069215ec1e58a2d0dd62a921a4c0650a8a02fc37d86f7065a0c8c0ac8a2d0afa0d2401c83a903ba2cbc0e4898e8693019437b86fb12ce1be452c804906920df41ae8a490d1a199c59b819d150d0d262cf868a82b3151405f85630ab20f441e583490072167c34640778ac615142ac80bf0d120f2c2cd821f00ee16dc2f2833e80ef15142b585690dee1bd42f887010d121c8c2cd821f02b201dc2b185450ab202fc1e586fb0aa20234275857f17062f541d286a3144d1c062a28701043d1bae2c3821e8d131a242bd834b0b36087c2bf85450ad615a437d86f70dea0ca41918b3117a21b145ea86b90e320acc5b582470e7e08bc5a889d70366062a344c57b0b36151410f856b0ad21bdc37a860b17a21b145ea85f18d6e02ec0ac434b8e46166c10f83d70be20d2c375868906920d7a1a5c5f1043e0d2c1ef83d70e46166c37d86f7009217ac4b3835f06920df451683a90d1a3ac40148a8d033a299a346cabb0d171d9c54f45f18ac615142ac80bf0796166c10f85f10d121a2a1a5c21f069617c62f880488697151459783d70e46166c10f86fb0df21c842bd8bad176a182c1af834b06fa29ec0ce868d12c91c862cd821f0a8a02fc2b1855907961bac344c5eb0d111bae10f868b8be201da2cdc0bf043e1a2c10f859b017e1baa380c57f175917ce013813b00c1087e4c38bdd179e087c2f945458e0215a4334854502b11c1e3b485be8e0b01dc2db80488e0315ac15f86688dd7161c5ec46df8d4624aa35ac03703851a4e01b81c4805700ac4e3468b8b122e7a320c0350c1915f605f857c8be7)) (q (ReplayFast.packedGroup 6 0x9cc13b895313c6274c51984c513fe146c20d85290b3605ec45a817911da05dc491816d0c6a193432389fd057e13fc252892a8d4704042b2832b0de612a675c89fe881b04043a9868f0d4605ec45a817911da05f44408177124603742b0832702da0c4475989ed1dc212a44a98007081a27f4363869e895304043a9868f0d460374254475382ee248c0bc82ed05d2146c26289e28d1f05e408088ed02ee248c190855b05820b244e9868f057d12a60bd88b502f223b40bb89230ac205b41888eb313da3b842cd86c713fa129405c80e4861327b413a84a906111b1e31a8645057e141436546a382fa22041018a3313fd1a762b0817704f609dc486891b0c9a166a20cc561064e05dc3e887cb0dc2198c34d86350c8a1062183c561064e19c434e42e782ee05e416f82e5123a131428d41ff84f607fc0038311060e09d4173468f8c8e1b7233cc561064e1a72262c561064e19cc34e44c38b621afa20cc6cb127d0c26004841901d20b9e0958094820304041734307800e07fc3a980e885cf05dc0bc8107820e233214bc62b037308a433c82e681bb154c0bb831902f61a8435186e5037219cc33880dc83731a8c2ad83210d421b6c0bb8179052e06e408581050d4e234a0dcc6a10aa60c6437286630dce05f40bc8899060e06e43d580ff10a6106c20788ef0bee23aa0dcc309095609fc2ad83210d421b6c0dc86ef098a130c0be816d02f21594195878f0f723ae434786c70e82216407f8853040623ba42cc17d02ee218c1018924860f156c19086a10db606e4184855306321b9c2f186e50cc62164183489982ee05e449380ff11e106e60bb8179037121660be81790f5603fc175885311be106c2fc88ee8f5705f40bb88630836103c49285f712410c260bb817902f6226407f88a8860f0c1c1828309098a130c0bb816d02f2159419584ab0f1e1ee43d48eb90d1e1b14307892501fe23ba14bc6a10aa60c6435186e70bc61b94331855b06421b6c0be817702da1594195817b1d72216414b89231102280c45a8a0113fe1bbc164827f0956080c20d87ab0e123b6438181510f7708d409580e4852f05f40bb816d052e0a6451a80fd127a24fc43687bb127521660be816d02f205ec476890111fe216444f88fd052e0a643ddc6ef04fe12ac101841b0e061eae3dd87ab0d1e1b143074a3d91fe03f449e4a3b81fa141449f4a3582ee05e40bd88af01fa227a519c56506563ae2351c17702f2146c2ad83210d421b6c49486a302ee248c0bc80fb11d924a60bb81790d521a9410e46a382ee05e435181b9837224a2518c5530aca00bc01b8402945f05f40bc832106560774014805c945b2c2454483a9162d28ae131862b045102f605e8344945308140ee4a278a121eba512c58b0b2216147154983942a260a461c17102ea05bc42680151185288e0f5818a943714340a543d38b660f4a053c20f014d0ee61dc839c943316b40f981c4942f09ac4744a1586c2107c1b14a118c3e1a12507c6270b461b02503c39d083a0e7a502c37d06c127e622280ce93ef0ab435a49f583de078c12549f38cae0a3432f49f1844e0a04114466186f63ad22a3c41d0c5a151c31688890cc2110222bc45708fe10f24f7c5ab073d27ae0e4818088ef0c9c0bb831902f6036423b80da93d3160c2c88b4e93bb1b8c30049d783da18124e7c17d02f600723c0c4470f0210da4e5c17702f609ac06c475182ee05ec3a8475396661d4a4e4c2c90d95270e3128224938302e405b80be8d5f1abc37349b986e20d9c53b49b785120a040c649b38a1a05324d8c01b004210b41f044218042006c257842d06610ff619a83370bee10841fe49af8ae615b432b865d05ae0a24125409384fe12ac0ae8a150125269e2b285610701269619983350aaa155c1c049a186720cd44cfc4af092d267619983350a9e15341c041898506081c0c481ac85e718c44cf822905e605ac243899c933f18c417c80d702d6267629884429337063c0c6822504520bc41038289047a092a4ccc4b5095a0d824cac4f309e214b42428362931f152c2ab84028f031e041a1498d85f614d433c86e886170b5c185494986c6181430385a90b2510ae21589490c35187630e89491d71262e2d583f507352626133818e930f0a140c64983870e0d824bbc30112eb14f40b5496b8db6197a4b4c5b305ee0bbc34949678a720bec37249658b660f4c3a4896186be0d8c1a9c52b06a5256e1d3834092ab14dc4e6494d8066070a495c15f0d95244e2d681c092230acc092490f86e20d0247cc53702d523de0458010885710ac30d48f389761a7a474c1f7031d236e2878330910f125406f43d3806e0e6a1e7c3d30aae0f3a3e2c5390dcd1ede38787648eb30da41a047578a7227c23a7c28f01b11cfe01781eb0b5a1c7e38f804a8e73071416681c08e6f0784109818a86a712bc1a947318b4e15d2337c28713ce1a7c33786848e470a940e1470183161c040e24721806e16cc349871f83161c060e082ef05061c0238cc1c50e020702382c53b0802100c20f80d706c104662d681ed0e321c1417981190382063c0c582590e011c162d681ed0e3219a40e282f90e091c6629d853d0c111c16019816a8d6b16cc35a4701841a0b3412546fb95f204ac56641b382ee05ec0d946f982ee05e4156811e8def05f40bb86ea8deb0abc27746eb83d6) (q (ReplayFast.packedGroup 6 0x16d40bc85cb0b920cfc499803b039a04e44e083ae84f714fc032817700960ba407e87ff02fa21b401185b50aa605e42b283190bc60f9449a8403080a0e242d2835d1272148c28d86e70dd2189c35f827b126600f41d6413182da0ba415d8eb305d61c0c3e587550bc2190c0be8177009603f443680230b6a154c0bc83190262024429f803b007a0cfc1a485d50b9a087416086cd02b21a8409585e30dcd0bae0be817700960ba407e886d0576008c2da8179082a106c1a482c10b9a0cfc01d849a82631d543a0864302620242174c04b02ee03ec49142c182ee05e447e80fd12750afe2d08a1081bb012c06e8a00843b012c0bb81790439040607e88e681bb05dc0bc8a3c8097008c0bb81790246012c08080dd141d04060bb81790246040206ec6e301b909ee2d185cf0d55054635f86bb0c4e1d5a025c17702f2048c02581019646160458940e58b1e2c8a025c17702f2048c0a8804b03da09ea025c02302ee05e409185a70aa60c6458d86e70202039451881c300962c2419b839d0772174c0bb817902462c0c57a80230b4e158419383210ab60cac18c8a110aea2c7c314862b12e211ac57e8247088e08bc4ed404b82ee05e409180230b4e2c6c2a983190dce040407285650712012c20140e582ee05e409180230e522a24592817d0e922c2415f83df01c90afe011817d02f2222c51c89fb11f61a9401d803d146e26142ea8a1e820305dc0bc812302022ab40bb81790246008c2d38b1b0097012c2c58af8820305dc0bc8123164a04042a983190dce2c6c0a880230b4e0c9c190832b00ca07e45158a1115fa2c7c57a8247045e0afc58480370d6a0e741dc81c70742174c58181850aea1cf431487631d1a25c215fc0650aa615941c483df0806276435489d082a305dc0bc81230046169c592832706420cac18c8693038a2c240178aad02a22c6c51883df0372131c4b882358c52123422141b982fa05dc49a888b00ce26d20a8c17702f2048c01185a7037e0714000832706420cac18c81510c06171c11a857482a305dc0bc8123164a008c2d381c5000228440178aad0d262c24193832106560c640dc84c712e218a4221848902a106e60bb817902462c7c57a832702fa0c840dc8afd048e08bc48d887d00ce265a0dcc17702f2048c58f80230b42158419383210ab60cac18c862b145606e42ba8af912e22bd458981a70af20654581846b088e257213ec3f513dd09ee57c81b58b0a2c4a0acc2030c1d0406193832106560c6419b8339020105560558ac882a715942ad833706660f2a0a8cb130b062c12099c4951041039e13e809481270cdc4bc4023804605dc0bc8123012604cc0be8b17038e018c0a9402382ee05e4091809300462bd2072caad005e0202011c13301ce05dc0bc812301262c5c07281510642156c01186dd163e130c59286c5145e2602011c13301ce05dc0bc8123012603940a8802309862c94517897f13021a9c4bd40bd83da062a011c13302ee05e40918093162e0394584815102fa0c842ad817b0d861b6c2e0879b0f3a1d8c37f8155160639c41a08181030a11141b281910456008c0658a6b1592002c05e885482ab16c438d413381ce05dc0bc8123012603942b2855b07960ccc099857b02aa3a9459241558ab603942b283cb026615ec0bc83d102fa00a402d81c702ee048c0498b1715ea0ccc0738b0902a2154c19083190d421b6c0aa8afd02b2061439e873b0ef21da42df85750b5a06d458d86e70bce17a42f2838d135a1a9c2e041598af608ac116865f08d22b220aac55b01ca15941e581330af605e41e8817d0052016c0bb812301260ccc07385750b5a06d458d85870b162c8c57c8263031d04ce0bc85650ab603941e8817d0052016c0e381770246024c58b8af501ce0544190817b0dba2c7c2618b250d8a17043ce87990dfe1dac7658ac90d1a11140ac80c681cf05dc0bc8123012603945848b17064e0c842ad832b0632039c313861f0c5618a436d8b25163e2bf44b886c5098e2bd4123832881cf05dc0bc812301260c9c190832b0632039c317862d0265039e0bb81790246024c59180e516122c5c2b08553064e0c842ad832b06321b6c59286e502aa2c7c34d86c504f6295c26389710c622bd457e824701cd09ee0bb81790246024c58b86c504f61aa43328a0a84f705dc0bc812301262c5c362866514a5055618c809302ee05e40918321064e0cac3118625026503960aa80e4846b18ac314813282ab16cc349874902ee05e4091809307de07b4582859115f1054e54481c915e905460be8179074228b45178062826725c40598afc825704ac35386a5128104ae36f8922820325c42638b0881cb024c0bb81790246037658d857f1625024e06e810d01250376049817702f2037408188c081bb0424049c1010aca0cac254817b020222d406e8a01095609fc351882502f223b40be888102ee248c0b683210ab6080c20d812b057e1b6c36e86210126039416089d30ca23a92049c17b116a05f444081771246054417582e9012626ac4f18005000e06244a940e58266106c1018741062204bc4f680e48267080c099412b840612ac13f82c9025604ce0aa8153062209d44f687ba82570b24282841b040612ac13f87410a9205443848235025604ca06ec6a3020205ec45a817902fa22040bb892301ba1584347840d04f6) (ReplayFast.packedGroup 6 0x1bde37b858b0b1e390a37bc6f71b390c160f685ad06091c262d881c48e0f18bc7484703899a0e42380c58f1c95057632e815d0cb11b4e32e86590da611b237cc9b700911bde2c38d9e8de70fec0fb894911d116f632f8657051a16f21dfc5ab077d1bae1188d4a8dc312542f746df8ad6125433f44f385fe17fc3e2425984b213ca1bac7a106e917c64a285f08db70e943d946cf8f661cf2247c48f0d9b0fdc1b146c789d20e7212dc1e104b51b062c585851c7d096e0f4825a8d571aac2c2857f19d51aae68e858b19cd1aa635485850afe35c2354cde90b1635b22e7c5cf068918ce16d86b8810b17bc1fd81f711d21ed4352863301091a962f783fb03ee23a43da8085002e0d7a351c57f0b0a364234ec2870d3d1a6e15581c48d2716442c18dae8d2333142bb8cc68d1f1c4c39e468d8d1a15dc2bc8e088d1b38142bd8e4e8cf31b8c36046758a2e051a337c2331bdd19960e48eca8ca30b640e1464d8422072a323c27503e60fd4395464583da03a2321c5890b06391a1cfc4e9073d18fe2c885891b5918262b483f504ea07cc1cf86b10c1118ce10885e88c37025c00d460f812e016a306c5831ad918062b485f783d61c7c39245ed8512069a2f4c18b031e0a0c0d745e586e206744d4453f8a7e16fa2f0c2af0385174e2c885831a5d173e38387608b9b12b423645c980b6017c28b81488b8b073c0e145c3989e160462845a5827603222a2c5570a1e15122bec31b1899157e2b58569054e08a417b81c48a930a7416981c2817f0dc40ce80be8a8f05e40be805a8a8706142a0c5c10a7f1da439d43ad867e0eb4625452384ca3b4a1e4c2f700910f061e0809f00bd050e1e4814300c113d62ae83cb0a890ed6177824a86230ed4188410b85de13d2082c56b0a45040629f8101117e041448d41018216040229fc8e513a603fc48c452388f6266421f451b873e281c31f450384b21d3c0c644f585e2063a12dc24b04b613ca23ac54b0a9a11d2279c1a30319138e2b58440898b15ac2b486010b8a1ada25cc56b087d12a602e82d900bd12961f586151291127e0bd8179018d126e135818c8903082405241598052056223cc2ff0dcd11ce2398c630b023182239c58d0b0631aa0ecc1db03b2092a238c14308d5107e62b857f18b1106e371867c883313241c8441584c608921a1c369068510362408360880b11ac25c80c687fb141c287839c87cb0d0c73d839287bb0abc04643d18b1a31421dfc3ef073625841cf42c589c60b142a3839e877319bc25b843e875f141c19843ad8b0a31821c6c2ad044d0dde239855508e10d262c18c46867f16442c18c4e8653131c73f431b816631220acc1d302b10c461df83308613073c0f281c0860f00dc2be43058e02063a181c2c90d9d04ae20e812a85d716a475342e98e42063a09ac6ef026906ae28289c8835306ac19281a885cf16b44eb42e58b522772170c73f11d10b162d7860c858300bc37b411982ee046215dc02f0dd50a663138e9484ff189c319427b8066283213bc58f10cd06262d9818880470bd40114275805e2862139c53907f9087601986f884070a4c2af41ff896217b20fdc0330635079e2d98692839b14641bb41cb8846028a0c4c0370739057616d85110db505662d88722826326dc112412b8aae157420f8351069e15ec237410d853a27d2084c4f50a9613ca083c1e7031d03a6135818e81bb18ac1328224812b0c7418f8e608123129c2cc8690809712dc34f40238d6214bc37340078096001c08680070096040c025800702ee05e408488c0800f05e400388ed009605dc08340078096008c2da817705d228d407e812b026203a4182829905ce03742558091043a28ec16287c71666057402582e901fa05dc0be886d146a04ac09880e905c2245c16f80071239024602582e9146a03f4095813101d20b9c06e84ab02ee05e4172851b05c2245c16f891d02fa21b415d80230b6a154c0b6856503f60b0420d8095067e17542e88933007a140c0ac87a904ea1dfc3c78091075a0f740328389126a17fc201415982fa05dc436841b0ffe154c18c81590bc6073204ac41b0076072c3a38275012a001e0028007031224320fdc1770ffe154c18c85c50bf20736373834b0dd104c60be817700960ba407e886d004605e437986ef058224fc2e485cb1266018c01e8a60825705f40bb804b05d203f443680230aa605e418c81fd03f6080c19f89170582170c2e5812b0bf21b9c37486270d7d04ae0be817700960ba407e886d04060b04011817903fa0cfc2e68933007a172c10e86bb02561ca455340e982ee012c17480fd057628d40b681790642156c07485410a86127c25284ab127224dc06e83070d3a146c38184190d4224a432286d881d305dc02582e901fa28d401185b502f203a4139827f04ee247406e891b098a146c098821d147624a416287c10f9a073429189390cea19e20e6c6e10cc619e2098c0230ac20c842ad83030c8e283c36c40e982fa05dc02582e901fa21b415d8a350ac205b40bc85650eaa1c0c75983110e8a1db42f087cb1d1227b4184892f05d607fc09881cd0e82140c09784ff069203a449b80051d3d073602582e901fa05dc497817d10da0aec01185b50aca0cac29f827b0c1e0b0430d81cd043a1b3409585f70bf211e449a41cd82fa05dc02582e901fa21b415d8a350046))))) (q (q (q (ReplayFast.packedGroup 6 0x10a40a588ab05b20b7445385dd0b762af45d783db06be2e7204ac16f02e605d441f82c31162005c19789b1063e229c50d814b115e145c28c88ab0bba0e2c2dd8bae811f01d402a802f005200cc01b801302e605d417c897702d6152c2a785310a7627840a589df063e0b7405188490d760074423884510821a9c3ad8bb90716210a03ac055005e00a40198037002605cc0b8817502de225441e82f912ee05ac16188a30a96153c298853b1142028c050889f113a17ac104860715822ec41ed838b1742226c1be83cc80ab05c40b9801300aa1f6c0014055811e083c0a382f9002605b402a8075059e05140a587c50a960ed404d816a80ab051c04780d7041e0be40098173012e01540b580030a6214ec19b83390fc21f9c3f487e3071610d45d4408f841e051c009816d022201d402981c30ae2000a03ac2f9012a082403a832f000600842b88283011d083e009817302ea1f4c00141158a3204540a5414782e6004c0b787dd000502ee28c86dc812b07140de85a705b2083a009c0eb0025023e0e281c304120b64125401381a20a140b8816f011e025400980bb0fda230c45d89e5000600cc01482c3119e16740a342c3885e1e820a3cae301522c4205dc513017600a404e8053000614942b881c28177051c0a68033059e000c2b88650812b05c40ba816f0faa21340018513006600a40a3408f82e205d40b78095017621ac46487fd002a0b0c0018037006600bc16a808e858705bc05d87fd08a502ee04a80bb00521e4c186833c817702ec04a82c300660c3419e8eb506aa00543e5430d8672000a161c0bb012a0b0c19e833913ca05d40b7817105aa213405d82c3061a0ce405d809501aa1f3c21f843d065a18a42598ec111ea14bc333430d8026035434582850aae028c2cf83170412282216ac0d5028e143421e42c39d6a0d541b28675118502ee04a80d502ea05bc2b5856d13ca10fc4e38037006600a40478365002a230c4358145028e0b5416782dd0a1a218443184c310de21b431e86a717c1023e0b8817502de023c2ab8147109a2324214834f0679023e186817102de001405d833d06760d3c04782030f96145c28a87a11186234446988cf0c6e0b0a19ec33d16fa2b742268bc2867b0cf4569844b17110cf6223844915d502ee0b8817502de21ac46480a3063e051204ac0d50f9a02ec2b4856b0ada0cf4001817502de00dc0198029005e10fc3e38145028e0c7c16a82cf0aae14343d781bf01460254394433d8aee15b42b5832d000610fc01483cf104902ee3e6817102de1f4405d861f0fda000c0b8816f11922314461833d02ea213418f8037005200bc4108b7b152a028c16982d7075210bc2ee8b848c3f02ec16a82dd0cbe196c30f84bf13cd1ca6430885d10da217c0bf87b881771f443e680bb0e5220840a681450a3200cc756865e904305c40ba816f109a1fb446188c9118a22fc009833d000622ec5698b29045a05fc5ad88bd036e1f02394c17102de00a439487ed00051ca614287d1104214943944821839e027453c4729805202ec3948ead02ea05bc32f8519039a052400181fb041e1f5205dc16d0fa21f3406a82851042086c3458825017600a412f80030496214e2b885c4904b05c40b787ed11862324462833d1daa2c040588b7c90430a1412240bb828a26cc05d466782e205bc46588c31192234446288d5067a199c5c647ff855207123e8c7cd0f9f05c40ba816f0f9e00a400187ed00aa1f523e7c32d02e205bc1e785a70f9610a41e685170a2a1fb44f283e10f4217623e5c17102ea05bc3ea884d0006145c3e547cd866615ec75a835506ca230c28b8003009e1f2e01981468e4b0be439247c785b201340a240c5843601dc28d80c501ae048a1dac28107691786312899a87930a042f083c91d25095e12b8237044907d60fa89888f8b031c066851302951f06312822683cb07c40f247bb8b5a1cdc30147b98f72336c66a84c719a51ee66a984cd0996353a382c7050a7627340c747b58b6600dc15381e90389146e318844087fb0ff428d47b3806e16cc0e047ab891a099407046518066194408f47a98f5235ec6c1844b19051ea63d4895719111ea622684491b4d083e107805303b91e8610a80a28f3b0a9c15786e48a3712b428d435386a63ad234cc4b10d2a1a623ccc7cf0cb91a6634c84bf01be036c17c826c86a70d541a984408f1f3ad41a884ad11b51dfe08f8531024904fe09f80c88edb08143b647478aee1d1a304c0370c11191e2d58646858b16bc16243038dde0c0a39dc5910e750e5e19c83968d47160c351463f8b0618fa2e2c0290b891b1e31484148bc316c42f0430980520c221fdc0350d8d0e7e01a839e85c300cc1fd42c185820b823b6c12705fa07e2379c13b023d07960f2824a83ef1bcc3da81f70c3b084c30e45f7858200bc2fb476b8b26186235bc6d10d6d1d8e2bb8ebe8eaf0dc40ce88f68eab0fbc1b14601858218023a9c02f03851806017860087e30fc41b1474f8da23aa23a3c5b10da2075c2ef46c78b5e1b1a1cfc5af073d1d16256867e8e7f187c74c473b8b16163c71a46a59c2e162c6c444a58996386a1fdc5a703aa0a8c0e14211842202920fbc3fb0bde23a40fb86a506be12bc25283868e5723746ac4725850609b2391c3010dd11c86368865e8e3f13b4003471b8b4e284229fc53f0301) (ReplayFast.packedGroup 6 0x8a4112810b05960552099c56b02661842003c0070bc10b0e00383528577001c37c41e5800e079213ec0070f1d096e00382c28497001c16a421d800e0ff210bc0070791076600383b482eb001c0ba41bb800e0c120dcc00704b506de00382c4836b001c18841b3800e0efa0d6c00703b10436003810c834b001c4d7419b800e10820ccc00713e9065e003871882fb001c4b2417b800e0ba2024c007009105e600384da82ef001c293416d800e12720abc00706610556003824a82a7111c73e4133891604be00383630a5a285421f8105075d012e135818d0cfe0a44324804a825b00c413e40a780ae029a07fc1610bea03f606d828501ed03ee1be88b681cb1a3c022406d8c523a62035c70f0ef501a6263839080cf15dc3a740418062262a01fc22b0dfa1dc201ec5770c9d00363628542801318bc1578228800f01040bb817b08c600240038365001a273c542400d8b1e00240038365008206cc4e78a6e8013001c02081b3043a154c0be817702f2156c0bd800915f200f4005800d00ce20f441f8751007e03fc07e8b450df6211c4208369151e0abc5a083bb09e100f602081b3043a002457c8005000e0c9c195803c807f001c02081b30ea20e2c5a28369168100260048041043a06d2004c005000e00fc3a88067001201040d98327065606b2033c007008208742a9817d02ee05e42ad817b0016003441e883f01fe03f442386f5108100fe0038041043a154c0be817702f2156c0bd803f00ce002c0cc800d0336065c41e883f01fe03f44238841055e13bc3d5879d109614a41768b2d0dda001c0b6836906da0dac034815302662b52034c12f025a1d02033c041065606cc1938005034a0024003403f800e064c195804103660c9c002803d834a00260bb817902f600f4004889701f6229201ec17d02ee05e4035400782fa05e4036832b008206cc1938007000a0694034817d02ee05e401e8067007e2a5c5a28b2d0116064c035c84f01f6217201fc041007e1d44033806b01622f1a035c0410ea2019c0d9858f0845019e02081b3043a2be401f80e4807b01a4020821d007a2c1421d8aac807b0cac02081b3064e001c002803d034a01a42b0855302ee05e42b2817b00ce00fc06d843b168a2cb424b819307160e0c1f0406780d22acc3a8834e807b01a4020821d089601043a8821d082601043a8821d0152019c56f400782aa01a4020821d0ac2154c0bb817b000e2c1453b803f01b6125c21c838b0789001e0bd81770082036c06c8751066a08742a9817d0aca156c196800309da00bc0db8007055e086c0dd849f042e273c0ab835d079a01ac193832106560c6401e81b912e62a642638aa6842f01043a8821d14d602c453e415582fa05e4036415387162caa099c38b15c901a602081b313d10106196804102fa05e40348a9300db00a42a3805d03ae054c0014069808205dc0bd806d15fa00cc034841480db04cc2a9855b01f201b42764133808210d457e81330ea20f3a099c17b02ee010410b8b3d02fa0aec55880d904d610d457e8b630aa615945af813307fe0f6c1b7808b14e205541c58439934e273a10bc041030e085a1b7c17d02ee05e442b886901fe222a1a7c0b11571085e23b859116bd01ae55c80ad1555019e05680b1159100f60be817702f200f428f806712de00ec470406780ce01ac498406981b601043a8848d00d22d7a036c0410ea22d7c0bb817b01b61234034c58d16e101060bd817700d2036c0368751008216045cc406d80d2085c0bb817902f6036c2468439019201b210bc06908de1d442b085650702273c19680690ea211bc1b785650ac20e041908007042e0c6421a82b51112123425183390aa60ffc31d834f0b1a2b1a251c217064e05f40bb831902f60aec48f446f80d20e2c0bd817701b61234036443582ee05e40198120871705e40bd845f019101b6055858d15dd01a603683570266272c0368357016601a2099c5610aa605dc0bd896280db02cc5ca813308dd01a65a58591172901063a8848d174900fe0bb817b08c500f60be8177071600f401f804110be01b4439403f82fa05dc0bc885100da213201ec17702f200fc034803d11790e2e1c5803d08690e2e0be817910ea010442b436f86de0e2c5bb446f978e16045dd446384ca0362225cad701522c121b7c38b17020dbc539443582ee05e44718067118d10be19a8706837305f40bb84a30371108e0588b4a882b154c0bb81790ab6048408f82b309d506de2a9855b036e00cc38f4413959202b458643e1921603ec46b43cf81622d9a1e2c0a915ad0d3e0be8177069d05561e280af02a90f1656780a915f90e2e4dc8a7f06d22e621a7c915069e21dc0368864869f05f40bb8412865f03bc23280c885ab0b0c1e2866106610b0e231846706610a863158224841f143c23741cb8e9a1d2a0bac147031e0bf41254173874e39f20b8c263028d05be36b86dd09a2144428d4147831a081c0c741458dd20f6429a8076822f18ac20a40a385f2037a050c46d111e11ba04dc2a10ef9025604a8d03094a384a04ac0951c4e133468240958992131c686408f840e006a03ac7c50289015608b800280a7014c1f0401382e605d40b7801300aa00dc0198029005e01d4047883f012a108c0e580a1063e052c2a583ff06ba036a04ac16f02e605d441f82c3116222b404a80a10aae)) (q (ReplayFast.packedGroup 6 0xe7c72a400f801e17d42f7806b9b4a09ac72a400f942a0d8c00786410805003e1b183d706c20d9419a8755075636646448c4d001e35ec2318ebd1829003e1b28a15049628141bd825b06aa30545f8813f0742022c071838f00d6003a1d5c75506c60f5c1b08365142a0cd41d58e3d1986319c75e8c3907aa118c705837b04b604fa231c3a70f4904fe50a813f02ad0f561b183d706c20d9450a80e301de03ac0ab89831802119c0458355001e0e844df870c87570cd413580e9110e17f42ff872f04061a021b9c0b3015e16142c085830afe339468d8d051a32125450b848f021d0d061a88eb5083a096a179c3610632036c0778386821f09ac07489cd01c103262b18982802302cc0578011021e03241798133021e02bc68385910b1a339c0258d1e84cf262413382fd01b103260648d14865f03ac16442f3821e004405980af019106de01b81b68593008400d842d070103262b585850b02160c1648d0519ca032468d42c9826633840258d0a843b160470a4217912236520dac5851c5d06ce2608e7c825f1dd41c941219a5616146a340c9892a09ac06f82030cfd015601a84e91221012e2b5848d0096167a022cd470b023532008c0c900aa011400880af091612342c185811a15032602a8045002202ac2bb85690b0616042bf8585091612342438e35196a36540ad81f509ce1b940f6861880ab0114008848b008a00442bd80551bf212342c68e0e80ab011400880af00aa341c246858d1a3d015602280110242015470a848d0b1a390202ac045002202ac02a8461019101560978045002215dc0558055019332b42c6848d199101561d2856b088213041c887710eba22e42b6848d036638bc3ac8c0501d6015406441b38ad2163444885871c5607b43b58668825f01140088577025e122c2468e290b1a3962097c0450022122c02285770022160c24685811c6104862b5856909ca00d410e8440808b043c05980af008a00442c18d05092a160468d410f8ada3b52022c56d016602bc76a8d1480571c4402240118022043c09080af016604bc10b8011059215dc2bd856919fa345466a802b180e0eac2f28be70632284c04982f902d614ec298854b0a9e0f541cc4121815e02cc09780110592048466a81c90056301a090c1c7015e02cc097821700220b240d98d550242072461941b3802200d4059812f036a15fc2c18d57036635120dac1c7015e02cc0978011059207240088035016604bc10b81210afe30dc0d985831855048601a813b0be60cbc0da84e102ca0482164c5771a2e043e01a89c6802304bc2bb80b3002238ec0578d171c8a18d43468373186a0e9c43c85831c3d0046097857b0ada02cc05780111a82380c67e8dff021e072475e8c28821f02bc0598cfd0ada3af461483a905921cf43cd810f03010b262b68779071e0f5c76683631d363172008c12f016602bc00883a50756343c1b98c308023085c097856d016602bc16482f306821d7c3b087650e161da437f801110f2343c71c8d4f1d7a30c40e489a9021f16542df40119a8a341470e810f033a00443e18089038e07246158367806604ec02d42f386ca0d8470e8371021f15b45fe8d05000603ac18c810f0192195406342c9842e04bc2b680b3015e0b241b4836717fe345471c800301d60c64766810f18ca03241ed84450be10b2609783410ec21dd417982c9071d0bce05985831c710b2609780b3015e0f6c2c18d1518ca15b47664217825e15dc2bd80ab016632f465f8ca5059232dc1d28879042d0b2605780b3015631cc01a857f198206cc10bc583195504be1ba85770c6a02ac05782170d2204bc2c18cae842f15ac22183750af6085c27282c9194e04bc2c18ca2859315ac21f8445088613041ba8e7f025e32e42c18ca8825f15ac0978442842f15ac1ba844318ea160c0978c7082eb03ac2b5817504f105de1a782f30f55053611482210ade05dc0e14149844e27c402441398c5e00cc76982170719039e09c803b01cd030618980c1029a3af40a441b98dce1ba40fc8159037104de28282c9026d117629684028873116421c8354889702a4642443988b2138a21ac4e30699108e1cc856906a909f6248827c880b0ce41998405019d108619c83370a5e13aa20ac53b0a66036a209ca29049d0ffe1ff88150c7220ca1ffc63d0c6e206a1bac62308c210fa048c59906ea02421fec48b08790f9607b8157050a14cc07040a78852029a1f0c2cb05e20552003c261000d0f3e0e483a90c1614fa1e4c0b3016233ca1cfc033037505d64db8261047605d406c41518b660e7c12784e9056605420b3c31f0626070c0de85ad03f101f6017816702c201f40e2873905690f160b080d8877f12440ab43bb8a6e125a1dac53701b10ebe2c88dd087170fac0ab40a3814605aa1c1c0b1199d0dbe2c28c9a86d70dac11682331bd50dae1b58cc686db0db4116866e86db32741178cca86d708bc64d41ab8e6606aa161c161023d046e22f82c2818b139c76980c50f1901d619c862904d61234070811b0885013607580c7009a0b6403a435382c2036a1a7c7ab091a19b408e807686630da41ed83e486570e9c1c743278a6214dc03b4321855a08a218cc0eb01b5068e0d081a302a90c4628c82dd02910c1631385a90cf10bb62998351083a09f2174c62308ba0b0a16ac4ad092d0b0e161843e858b) (q (ReplayFast.packedGroup 6 0x117c284852d1d8110ce284850f087910b621484808847115414643e788be10f21e9c443087a188c23a435d884a0e020fec3d3090a11ec1d883e706ba07f4146843487a71af4242847b076207f4146842287330ee41468398876f28a438443b1876e0ec20c4c3d308b60622213c43902ad06ce2cf848d088a06cc28d42df8ef60b7a1dec0a919310a3626c828c87670ef41d98156882f160467f440f815a02cc0588c6e87c302c40598cce86a30e942e0420f847e1f02096c0eb035d021e75a820f06a100c60188041025a0fd42848407010e05a427741ef83c607bc02483e10ea5102e29c86e487b30f642c7858b187d0f6660e858718350f361e68c1d0b1a304a1e6c5910b1e30ba1dfc1e1053a0552039c82d06be3ac44a580730c990eae14e802f07470eac0aa41ff87ea07fa16bce71074a1e7a0b7c62f04521afc35d85a91319026e0b782d70135045611f8114861f164c187436b84c619a2187c96706c50c2613281aa83ff15a401781f30382171c302417983fe1b8c172847d098a18540bc413184c204c2180c56b0ad200cc2af814885bf1d9446c42dd83a600a40b342d185b6175451441a38346062a163c0270de50b16153825702a904c60a3856b02620b12104c35f05a20d82095c20902550afe1bd847b06c10ae61478986856f15fc6ee429b853637942668dd2853713242658dda835712540d586de81770b7405d428d899e055a01ec3350c4200f213ec49514420c64075853b0145045e08b826304e7042c1144251804a1c240ac8198843309ac070412b940a0df413e812b0d79085612080f4842306740c1420b88ca1e62053c5ad014d024620b809084130df4248411588d20452100c1e10f7507662d6830882330b0408c41d18c421b4a0e5c67f0a6a19f20d4c1e10755005e21680170421067e0e4887082bf08242a881f8826f06bc0d48283031d04d616f82b9043204d40e5829a826b0864128411d8166355a048c4a70121039e0598c9e81731644658403b8076373c1008d36816b02b463f40a58b0a0daa033c28301bd00ee01d822d045e32ca01dc6eb18f5002e2bb86210b46002c2ba4013816602b4637400b8c421b4415f85770cae0a34005800105a6168c0e8815505561ae438482ff0091002e31085770da2195c15f828d0b4616d431a86a100ce1764213849f066e000419a833306720e8c0ec811d04e614f4180800b0d7e289c1e6815709da00e424c84bf09761a5407c83530226037c1ec805b0c2e02940aa800500260adc01d8137104e20d441788370fd6067c27f8521081602e4187874280771fd43fd87f70fe21fcc37784fd0d921484205815e80170764033849f066e0ce408e83010a7a168c2bb86d10bb209cc3108657084e0cd41d1833300020afc14685b50c6a1a8416586b102aa185c109820b042a0c0c3918083003e1a54339816b02ae037c07c811109ee159c05a803b00161fe43fa87ef0ff61fc421984a1058e0efa005c135104e20bc40688050fb2103c00580e68077202441b87d700761fda08ec5a30da2188435c84a50a1214c408e84ec83b318842bb86d10cae019c2d185d9084e127c19a83390746000415f84270b461b4431080e101b612fc26a86b903b2185c22744d58ce6279a1d1c4b109aa129433883a289ab14242958156860712ec1c0403b80760c0a24fc5a30ec5116e29684d507ce055a17ac4dd02ad008e132866d091a008c17a42fb8d8e098c24f42f58c621a0a10dc5ad0502086c2a481e50389052601982ad04f605240e1429f866a0994315866d05ea15d214bc4d308b610f211ec13d053e047a11cc239047a05520a2c4e711721e341588ed30ca625b435d82fb0b520a5c0a2451f81aa08fc23080cc8a3718a42214153874e054a28cc2ab02a9091e31582ad048d029e0f9802f0382029c0414505855a088227dc12d0d6609d227cc3390c52193a174c57b05d11396388875d008e0d1409489f889c707243e444e189f613e441544db80021dfa268c213034d12de05180da8357080c06f4137835604da259c63104c2127c11243b18762055a15fc6210aee1c820ffc33904fe0afc32781ff0531129631085a30d6d11463148450893f042c2dc43b987ce1af20ffc56d0ad615a40ff83b882170b2c0858147093d128e09d80c683fb121422c815681cf07f4073449f936e055224ec4830926055a24bc56b0cfe192c112447f88fe03cc06f417581d603620b8ca1301d605c40ba83b5133e3ad21c5c3f70715124650282d106bd0e1623380cc81bb08fc06e4311847e270a031c0630bbe3b1418840a5870a029421485da8133009404c44878aba356a23bc531139911be12a8237044105c63158257022e098c0b8822907c2063a228c4890823110c1f7c43f07ab0d8c50a852d0a0e26640ab42f58ade0d8c341853905ea17ec35743bf8d96184c22843ab8b4e10420dcc2ff0371076616581d88683081c19283170b62065a195c4b70e89091e113824704510b462998340822b18942bd865f06661f0406782d10229096e1f7817c84970f7c19542478502079c35a8969009104fe140826d0626091a071c35f06c60dec1df406b83ca093a007c57f0b0616042c280b3001e362c71286451c41003e2bf85810b0a0dcc059800f02ca1244070836307ee01aa007c0b3015600441b985850b0215fc00784951b52) (ReplayFast.packedGroup 6 0x116a184c3090e010dae3ab87b7121d0d362c28e38866302a4655419f8b22162c71040e5839203940cf42ff8b1e378a0a8c5850b16391a02cc5851c3901561fd805500b207ea053c4e907f60acc12781fb05a2054417f86ba80830fd4053804084031c240e1820503f20c4c1db418984020622187c0b11a8906261d8818884231ef410842ed862a05aa173c58d1bd9057e0af81c0854b163c2c585851cb506d62c781b4833b16bc19b819c84c702bc2c28ddc84030fb426f874883ef163c71241bd815e37220cec60909f615d2051c02f03e6244a043c19d079d004e02481c48013028c009800904fa021a004c00903ee00241a6412d83da07d42f487370402102c1734009801204b405181bd04470afc1f38ecf01f603f40adc1190e09021e0ad836b025a028c1f78727026209840c7818d028e07a414c82b9077e06bc0aa822301d60064043415b84c6028c096815b014604b400481bd05490a8618782a10cd10a963d6826103c20a640c681eb857206ba0deca230c0207ac01782ed0bd20c5c18f820d0f5a0ad40de400981460dcc0968333069600241988011054a33c21b9c33101460e5c1b983e9016611d21cbc0a306620de41b9c10b06d733c42c68cfa8663028c087843504fa028c085826384c633ea009c04b002609f60598372802709f40878117002633c213ec11719e907de1f58d0a82b704c4176412d82b609f409680a3022e02cc009c26b0b1233e44748013093609ac0fb80e8854b160c67b427d82b604b405181170166043c678412d82b604b413e858d1a0109f6051827304fa163469280b319f6131c056858918ee34841308311031e23a46918c430532111c075833117d109f6051858d02160eaa0c8c2a5034504b60ad80a3032221ec68580ad18e209840c7818d028e161c68488e9025906460ad827d02b6064405142af83da1eb20c8c19106d602b41578c7686d716040568c75055f09843d6818d03ef051c096c299057204b20c8c1f708b2064468f427d889e0eaa131c58119ed056e0ad82630146345413e847c821f0cd4135810e84fb0dac2bf8d1884c7056c02580a28013098c004404b891a012a0adc15b08ca346a085c62f04c2042a0adc397082e347c22a8d1f0146056c18781918afe34820adc0a304e6347c6808cd907de33ec0ad857f1a4202f42ac8191055e302a0adc22f045a348c63b86230aee11840ad837504fa16f220bc34d01460e5c20b830f08b316042c38d1c861f16b405e866903da18741878602882f105c1a680a30b0209cc76788b707ae0d942c384631a3a15646044397872e347c21a84558b06342a224c0110ae90fbe25980a2872f10d41a6c58d0b02341a194c3a909010abe0c183a70d9d09f6285899481470fbc07780a304fa0abc1948ce6855f15ec199873f0d5509f605180ef055e0fbc672827d05d2028e13980ef055e33bc1f7834d072e028c194c58319c202cc1848cdc814711ec66f83350e3633a419484490d56028c636439788f6114467242af88aa03bc1f782af072d1156077834d07de339424c847a869b03bc67342eb83560baa14fc265061109f6314859f091a116422a844304fa13c213fc45f0b3d09f6297839a81df0d3413f829e81471254370827d142a123c07780a305e509fe1f78485061209fa242c3ef04ca09fa240c1c90a8206021a6c3ef04fe0d34228848086e70dcc68a434d890a12241a6427d892a1b8413e8982853f161421e4265892a099424b829e84ff16442c28d068357125450e81ab04fe0974479449d893a284a0bcc62702f101de24680768933189c20843e7868e0ccc24583e71d9d124619985790e610d7e19985790c9d0bb6502837d05da0d7a22dc3330af23a721f5c5831a3d0e1e767848b07d60d845098563070d0b8e24582e287df0fbc22d44858b0a3452240cd1508fb0dcc67a447b8b06338223ac58d1a0911962c08d1488b733b42c28d1e889f160421ec0b319ed10d6316841087df163c2c08ce6875702cc67d4397816633721bcc011072d0a862bc81ed02560c3c09bc18b040204da026c02901d6013406380cd13be06fa14cc0d912aa037a087c18f144212541bc800300f614ec087427387de0a641e483ab04c618ac1d582730541045e315811687df344c2c08d10810f03cc04343ab87de338a184c49506120a7a1aac10d054e0eaa027c3330af608fc1078469019e0b3c1aa804f00050c9e21a8eb0853310f42278d0f08b6012e31483390b3e09ac025851b0d0615d429786ad13a901de03b868b004609943d58299064d10f6689843d0b1a340a22dcd0f087a340c246858d1a25113e671843d0b22340a21ecd0f1a22160421e43ef8b0a3442171c62307de0b8a21fc6310823122c208443d88a2344a21ac495144209f403c8318855f0abc336404f8a2e013c0a541a1813a068400d443381663692213cd950b1236da211c59119690fa60598d1a877302cc6d4439d8b16373213ccd6b01623372085c27902162cea193c32713a90e6e33d869d0d0503f624580fc873303dc1428e8a832b2fc45ff819517d50de624a80e0868f122c22f84b906a904160828346869b18c4208428d8b560e6c1ce83e90519041622a837b020a0d321a3c34707720e6414683ed084d0d1e0fe856f087e0d841bc8423088503f607e80e085eb10cc212834706f60bd421e43e787ce)))) (q (q (ReplayFast.packedGroup 6 0x1e407e40fb817e0e2406040f7852e03fa031c063027d0306245801506c60d844c183f90aaa266425e83530de102fe07d8451017e030470740bf81f6122c00a85ef08a202fc2bf8e108183122c00a80fb0bde02fe2c385811c19018e2c380631b590146060822d01ed0056091810503fa0054091845100a202fc72141fd824609c4082c10503fa0d8c1ca8eb084e3048c05f8587002a160471f40518bc6014212bc0af1ad108c601b8eb0827f36c42bf8db6824710fc00a812304b604fc2288dd90b02375209fc12304b60054118827108a202ac09f8cbb0156048c12d8015046209c409f858f190d04fe245845105c60d8476782970716158c4cc84bd08ae095c09f811301950a162c08d9a84e308c41cf81228463048c12d83aa842337cc2c08de882470cb400a833508a2000c0918033075504ce05781239bae161c6ec40f7846234ca060cc79045e323a05fc48b0d9a03da035c3d706ca118a028c0fb0916285445b8ecf01ee0afc035898f0a760f9c1f280da802b10d421f82e308a202fc00a81870712030419a848b0266104450a88b71d9e15bc22e8403131e0ff429d8e8b01b60a141368313062e1b6421585d70bb201443ad40c181820c2400a40c1802a0e2424586cd01ee0302077c58f0b0a3572060cecf07ae22dc1b28335030e163c2c28e0f08c630f40578ebd01dd02fe2288211002a061c1c4833509162854767845d08060ff42a6853b1d16036c142826d05de030409180bf01fa03ec1e9421188a200541c4848b116e3b3c366836507ae084407bcecf116e122c07d82bf00d612dc1f3839905da03da108c58f0b0a39643d38e0e82b7163c2c58e10817b1b141a84015887e005204dc5ad0291018e2bf85811b6d005621a806308a20e24162848b116e3b3c05e809b02b6036c25e80bf01fa001407d80090152005464940bf89160f9c12b409b87123b3c45b806b0136114417182110b0234fc6e28ca11bea00542268233017d084624586cd1d9e0f5c50a8257052e0e1c13880d102ae266422b84c102260e4c06585810ee208ac69f821117f50b160318389015e22dc76782c500d60022162c0af071200241c48ecf073e026a031c43500c509c614b836306c20dfc1c5406388a202f403182c5071202bc004838904e1018e05e8063058b16046ba4063817a018c2c08d8480c70e240578009066a22dc767836507ae160475e84631839005603182591d9e0f5c45b8365082215bc099848b0f4a15fc2c083a1074e0e946f98c271be207d41fb899302d606b425b83ef0029018e2c08bfa802b00540314271916e01ac7674257942a0bca126c29d058904d61388134844707a41df40c18a2603020dac591036901de1a7807682e318ac12b416d84c205c205ec389017a05b4245836306c201ac111416d817a10fc1c48d6d015e0586004812d80661e4a05ec0bd0712122c0968363142a026c22e84030e0a0bcc1e9412d817a36b42288160817b10fc245841106c60d8431483d706ca02f41c483391ada35f4057800908c63af460b40bd8d9a0d841cf80bd025a006425b4165849a0b4c0b341498642052417b827a82c3161c6d8406b891603ec15f82f5068e03f429d806a8137122c50a845d080615340b283d307de260a035c16d09a610e201ec591007a026c016858502c22644035409b81360cb41d5c0af001109f6057827c82f305e427c439781e60d72132c0a90011026e2c88265086a09941cb843f01360fa2132c58b02c200f41328ddd1b923784370839d8b02378a132c39d02c209921cec05902c302cc2c8816086bf0acc004416186be05821b7c02d0f250d7e199803d065a0d7a0b0c0ad02c10d7e766825082c300f4196835f073a0dbc1cb8495142a0bcc058816100110e761af832d0a4609421afc03d04c600b475881b4869716441ce430d8b2207da172c0b3015632aa16bc1870b221a92158c2b1196e02ac6e942b1815a02cc64b4263865a094605880088403056428c8250835702ec5fe416382c60b1a01ec03d065a098c00480b30066161405d859100d502ee019830c80d73ac470e403d8b0a00f40d5832d04c600240358ddd067218b427388b90b6200cc15984c3024a0f8c05d406b807a06ac6f3832d1baa098c00481870b620acc12781fb038e0814158862704021b8c0b788830d72370436182db015a0b5c0ee806b19361114120876e8403093c0fd8205056600cc2d8820103f20bf416382d1815a326a01ec1ab065a098c004803d0b0a37744dd85910916372a01ec5850756189c21881ab007a168c19682630012061c159824f03f619dc61186a90dc60c141af86b909ae370436882d10b9617441d38deb05ca0d2c22383351052121c23543ab83560c262c282b18b1e37b20d5c263065a04e4004403d865a0c2419685910b0a3854360842f007a163c0d58e4082df16a431386e30c660eaa0a2c0330566093c3b681fa818b163c2c58df2813726ec27381450f1a3b4c15880c502de0a0412686d50135102e1ef838e87f7162c6eb43eb8b1e3862131c0af0b22098c21a83ea87df122c18c43eb84c603e41cb83e9865a01dc0da43cf8b0a32b21d8c1e50d3605521d5c6e30c4e16a418286b90a161b721cbc5851b95098e2c88262861316146ea42638162098c02c82658b0a0c241328700832b16147224193830e064c0ca43738c4e) (q (ReplayFast.packedGroup 6 0x25646df402b80ea022419c8ed5008600aa044c0750126029c03ac08900560cec044802b065a02c403a8008817f0ef467a408984fa00ac0598642810b0b446ee4075806606ec0de40558b1a012e2c18e4a808b00ac10c82e680870d5c10c80848057012c01580431a6e02cc6a280750089012e015804312123342021c02b0086012c07d8273017d012e01580c90087005402a802b811200ac02180ff06723b54025835081ff0224053c3390f09022601580431b9221fc01981bb0581010e0218079865a024a026c787137a138a021c02b01660132015c02b0422315c044801518aa15fc053402b8422005411880431bba00ac01481bb032100ae07d801504222fdc6e98ddd0056308414b8dbf00f237841cf810f054101e600a82b6808708441188335058a010c03c80ff1bd20e7c1c340ff8232048c14b80ff1849048e6eb839f079101e62bf8dd518460f7c2318365143a01e2021c04301ee03fc6e1411981f603fc5fc4043808603de058816081c700dc3c940c99a76096c2bf8d3c8113096c20f40878786119c280407b8716038a026c00f1c39010e2bf8dc0805700ac03d80870112372419c8c531a6e36f410e80c917ea114c60f81b71b8e02ec0548c95008601346e640c9836e371c064816d183d032614b8dca811302c4678824f03da0b02043c02b00f6021c6e48dcb036e02ec02585811ba1021e015807b016204b4678407b8056021c00a823100f6315404480a781fe3162044c0fb0b0e032462d407b846203ec00a833500f636fc1be8ddd1ba62fdc14b8453184101ee11880fb019208c40588009073e01ea043c02b002a021c69c8d3b0afe34f41cf8382810f005407b80fb014e37746e9808701120e72043c015066a114c04381191bbe0dcc6f14119802a048a053c0f7014e03fe1cf8250814f03dc07d80a700f503de17a818880ab02cc1be402b842200ac1bc82e4805700ac1bc82aa80570de4015821100aa02cc6fb8c5f18562ff40618e1301ee388c07f8e2107be04643d283711c3904661d083a50e8e387a07fc1d903da17a207bc453018618d40578009049e07ec159813b03d20aec1b5878880ab02cc615815901d6096407b402b86f202bc05982111a0a37dc62f8055049e07ec70981ed038e0e9c710840b00861dc401581aa81131b8c0f68136809b07b40c581190a0616c40fa819701fe068c02681bf04863a8a021c0eb074e0f7c12584630ee20d94388875d003a0d1404484450252010a10ec0bb036e0022049c0bb0755000e0168003064226440254003800600b400a835105ce000e049838900060eaa049c093005a005410e43958672188c3424085872a021210ec399043a38621ccc58d0b063902042c0851ba10e562c685871b990e361088dbe810f37845fb8c21010e37721c3c0b108790dfe6a685871a910d862c08e1c86a337442c08dca85cf160c17342c1858237321a3c347120638d2160c57f1b9506f62c185891bd102162c48df2805b00b40de80850e4e1cb41088360837b00b4001809300120b04393872d06a206f214dc0af05350dd608b8350805b000c0498250800700b41ba800286fb084469c43758ae217da1b5c0cf0a0e10121b1c50900b90d1e2c4834686c337842c38de286a702ac0578c7286a316342c48e54869f257c4be43478b0e15fc717433b8b063772194c0b319350c9e14f8d5885ff00cc15682610f5a06340f4814c85eb0dec206416d8672114a08ec58905ea0474259816c82cb00cc156838d13e205920b6c5891a7a0bfc2c482f50b12047403a816c856b0ce473941dd8b660772135c1cf038107763da826104f627dc15d850481d328a40ee81e7062e0ad2053c26b028e16c41998ea70af2126c05381af03f600cc1598797063a0eda053c26b01d2126c0a381eb0531015602a80a686230c4428f837486430ce44bc4219891a03a411a8477043108e611c89c2823b04742c482f5022e05b62c68d5e823b162469e858902390456130811701d605b450983b505a9013e234804f047e1dbc08a42ff815e335a17ac5911a610bce2c68d5885db02b463d42e383ca0e8a146c3b3051900d601a8792804718c424680230885032650e849504d60322162cebd04a10afe2c38da880d728740358a2084fb0e7c13e42ab825a09f214bc3a706d509ce135849b028e07ac44342718b0e382a07dc0fb04cf087c004407386fa01ca116c5811c71084610f801504f907f62c08da8834302ac644419581663392094c129163906462bf8de0827f1b141944133832a368a07dc0af01f602c400a8d6b026603e400a80a9064e3262099c01505fd03ee05780b101f2043c00a80fa824716046ee4105911a392c2c28da881ff0aac0f68190803300646ac40fd81de34bc2c08d3481f70e746ee40f784ce06840aa40c18afe392a05fcd3f0b0234ea03dc21100f3161c2bf8dec8033161c6ab4015887e122c00a83f1003201e403d827280330064245801506a60d8c1b08a1507f212f407b815680f700542288079091617bc099401980f2005419a8ecd00f609cc00a801900f2122c2f7807b04ae02bc1fd407b89160fc400a4079802a122c22880790bde0a9203cc015091617bc22880bf00c60cec1c480c100330cd4001848b06c20d8c00a807900f6036c00c818a817f02fc1c48015066a03ec4c8800307ce122c00a8363057e) (ReplayFast.packedGroup 6 0x6c14489a507020d74251840900be01742e681d7036206940e6808f0b220cf4270803b1036204c3ef8817101e2074255851d0d4e0af41ff808880c303c413780130ae60cd42b68001000a027c0ab8141024a06c4030850f0a2a005e58e89f304920a5400b85910076204440d80911031065e199833505220a4c34b82c8832b00040c8814106c5064619c8573066e13ac210852b0d05023e40a8829106a20c42db836c804b00042b8819903a600940e14083902e200c0bf880a802706442b98013010609540ca8224802715cc0008571011e08a4113825f0026070a047c191000215c4153829d02aa02740e785c9038203ac047419585160a2430d419380020bdc17c807e832315cc2b88148831f081c04e82050036007c02f84bd06b906360c78c4d063606440c6818f189a19b405882ad188106460c8829f0b8506460c7857c81c70054071818f05f611ca071c01501c5063e00a833f189506361e88c4a83170bc410381f8831302ac6b3417d896a11b20adc0ad190504362198d70811b0a7411d808c81070c54041403782b600da041c25501e2037c47c80d8806f070c0e281d503c900c6017803103e60fd401b8083060e0434146825508fd0436086835503aa06640f3410d8f66043435a417b9b1e072460941759ad2095c059821d1b31051612e829880a301440a241719ae202cc057821d1b4902de124802d0c36006c029803d0f5220543f287f500a202dc640416d80061c9c0034161816635a2054c0a919c1057e127814282b70a7415382e2829f082c197403183e60674018414d990602b46bd41478f22362a0a2c92d1ad5050e13c80af032904fe6c581378b063682099c6a30c7e3632005cd930016365a098c277084d024e0ec80290b5a05c404981c3038a3abc0f88048810f01dc0434025859e0092095c58f075d04a61598687028900de26c803681f702ac07d4025804a183a091c125017d048614f8e16823b0a7c61540ff8b22161407f8e1c8233131c0a94115855a2532088c2ad00660492087c58f0b2237f2085c58f199902e62c580b8820f163c21140ff815a03ee2c883ce81ef02b42c7858519910396059894e817f103c1a980be80db005419c8dd100da3732053c015067206d40368a2480f7131c0b940738b1e056c12d8e0080b300f402c8015036a09fc02cc32d00b203dc0a8405980b203dc1a640598b2201642bd83330e7e013c07d405980f603dc039805880f703dc02c807b014e064c0c380e50f6216140998e49027e30ca072c43b1806394463487b101ca30ea039ceb1005201ca07ec04504a103961d480e481f706d41088308810f16441f5407b8af2021c482807b13321982077c5850b223872071c1870759029e199801912f2029c06480090b220c3a064c36f0031029e0c380fd00320ccc766829f07c2029a060c5850b22372a05ec0b3020902d600a838c814f00541be40938c560932031c2a500c5022e0168d2c8007000c003402d805a001a044c6ef125501d6014815e8057111c73f401980ea00ac00c80071a5a35141be858f064d01d603a80070e6a006400380751a560a7c07e4075803216146a380b30b0a03bc14f8d3a80e3050c1e0849c80df0a8c16e404b898213241af8304808b18ac0a4403787e61d2201ac5b1076100ae00a8007024200662e980078056001c01b81170069001e0498019000e00dc39540198056045c01580070862006402580450b063572022c0451a9a350c12d8d51066a1e8c0fa82611ac6051c26382391ac2111c0b98ebd1819012e21880190056029c21882510b1a001c00c825b120d00d60038035009631140038348806b001c025803505e6351201ac04b000e00ac03a8d4d011200d46a883db0216358c26383930ee61c5c1308797031e30340ef806f00e202b4045814f18fe05d45f64089800e011403ac04b0032001c0158075016a045404440b584c2041c0c681af05120a3c28182210222031c044c58d05d901d602580070b1a2212025c0070e5600ac00380190246012c03a80b4809700ac00380190246012c03ac90504c204c4083818d041206bc1bd8289051e0462025c0ad0b0231f200cc007023a0dfc01582ff000e00640448250808b02c466c4007800e00de259802a800f038c015800700961634003c02b055e00ac08b80e3000e030472a400781c60d84087802b000e00ac022803701c601d411680bd01f60324015803701c600242c382610f5a051c0f48299057205541118221015208ec66040bd866a1b6c3cd80bc81f7161c72640bd8b0e395c72980bd08a6072461b40e3805600dc07d404b822e012a01bc02b055e038c015837501c600ac01b808901fd00de071802b0b0e00dc71040e3821e00ac08b80e3005604a405881dd0b1a3482094c58901c700ac08b8089068d029e0f685ad04f50116015811701c6011405340e38056045c053805501c603ec0154123826204aa08cc38500f5029e053810f855e00aa07fc1171c49029e04983470056045c044802b014e03ec1388e0681f70bfc12840c98b4e0ab401982e104f6070c0d481e9057605541298504814f00ac3d682ff04c204c40f08299031a04ac0f54093822e00aa044c02b006f1ed401b82ff02f605f41f689cd04c2140c0c68223029901d6085802a808b16342c18e0e805701141cf802a808b01d404480448087))) (q (ReplayFast.packedGroup 6 0x10c67080771b2a161c6c881d9043608a41538155046e112a02ec01d02c9015e3188227053a0894177838900ee09546ca81550b0e07646c840218042015c6b3401b81160054695400380360cd41ab8003027200f402e8d6d0b021aa424f82eb1ae9006e0018139007a016c00d860c80b704e402d8d66800704e4001401b802202cc02e85890b0636b46d084f9003501762d1805d066a017c313844880bf017402f80150179017e00a802c80bb016c0168991000d016e05980bb1b15015e00e89a280370d5c448801a80a71624646405180063202021c2d30596059a01ac73b026100763cb801c804f2894099401d932600740168050803b010c00e80c3132604ec01385a5094600d40e781d303ae05541408241078a151427a846a806b128c2d2801d01860d9c2f980350a1e0f2c1e385a7085a07bc14083c480a3010c09d80ed00a20a8c0aa81cf03b20d9c04c80750ae23af2028c0ed008604ec01382c305ba0554429845280870aa40b1403b802a0ce40538e99026500d61b384290be500962d680331226070c15181e4804333840578d66803f22446ca801b8b0636c200cc6931b2600546d380b31ae60a7c6dc85811b5d00160028452802f005c00c8d98802f005c0b0829f003500760028ebc80370a146cf4019802a005e6c485831b35004e7398005800a004c19c802d06660cd400b814301e2006425185a50512006c010809f112500664a181a11ad5005e19c802d002600140a180010ae2006400b81d903ca1ffc0aa4017803200140098339005a0ccc0008571021a005c0aa809d0b8a073c1b381c100be078c0c583a1031a007c01d804306ca0f7c3d24019867200b402b806e802f004c19c802d000a043400b80010ae20aa40e282f705fa047c16381270282250c0c882be802f00140098339005a0cd4000833702b2007400c818d002e00942008143021a05d409480f9049e07ec15983df0982071c0e78823072605543b887bd05ee207c09a8184804b05640ec8034802f00740028013067200b42b98325002e09740cb81cb0cfa00940dc815e802f03c400e801900a20a0c1438281002e008419c83330ada014c1bb84b503a1014e00d809f000a004c19c802d066615cc2b6865d0f5202dc40a880102fe201a028c0f1064a0c540028013067200b4199833501be03641dd83b50aaa12c4256816b033616940d282890f52014440a40258ae609740cb841a803b0094078801c804b00042b8802504d6080200ec00500260ce401680010c3600741a0820104ba0f140a140058026001401e805b03e6009402980f10039014e04b857300b6009412e80f1032e014c23c867c80b7025c0008571138a01f403f4057800215c418e80250e71007604b8339005a186c19180531342037c00e819304d9014e0008169082a0202002c013000a014c0598339066a0c32021c0e50085014e19a812a80770ce419b82b0803b03c4033401780260ce401680eb002e00ec02983b5133a0a0c00e809d034d014e19c802d066a268416a801d019a02742f6403b94261c9418c401781d60ccc19a832f0042153425784b50b4a12da002c013067200b41998335000a0c4c18a831704d2005c1228a130906069c1974017800a09a4009803b002e014a01dc339005a001418a8317034e004c1998573066a15b40a78052802f0ce4199857301d60334063832b08e1001601e8017000a00ec0098053866a03ec19a80c080770ce40168333066a15b40008571066e03ac25185a506ce17cc185809f0a1e0f2c03885d904ba13444598020800b001419c802d06660cd401d805300ae097407581a7096e1534164405780260ce405f40538ae603844ba868280770014009833900ad005e00280130672005c01d805300af124c241816b00ae03ac05f4057867200b419983350592036412e81a680a715cc02984b701b6153429e839a80a70cdc01e83390212002400c857301e203ac10181551d4619fc16c82cd01a20294080403b802e001401e8339005a0ccc2b9833500020cdc01d8155034e0b64166811f09b6049427585550d3e0b2406880d30cfd00ee19983390ae60cd412e80f1032e19fc24182c90512128c07f4017800a0ccc2b983350076055412e80f1032e19fc0e580d9090605ac00b82c88077001401d8057013e014c01e8013067200b41998573066a15b4000831d05a60b6c0ed82cd034e057432f869906060cbc0508507024500ee19c802d06660cd4000803b02aa069c254801b072e007a01dc57304ba03c40cb867f0396036400d801702d5001601e801306720ccc2b9856d063e0c9404e803b000a06b4106801b003e03ac4d2824502fa25aa002c005000215c40e0403b813a0c7c002803d066615cc2b680010ae20cdc01d820d0426017c02d85170d1217641e5854f0aba1074212859b0c0a0074373867d01aa19ea01dc09d003e006c07981cf06660cd4000803a800b0ccc19a8001031e001401e801900260ce4016833702aa01bc0e982dd00120424165805d034e020a02ec03d06720cdc14d403b86ba017a00bc32506720ccc2b9856d0512069425186590a221732002c573032e097433f8483007a19f42798339005a0c940fc85f901e203640a281cb04de198c00983350ada001401d8191032a044c2858507002d00ee19c832501e200f400c801306660cd40008061003a) (q (ReplayFast.packedGroup 6 0x397c15684c7041e054c72e4011853e01ac612400b800216142c8800b1b9602cc00085850b22001c70e400b8002001c0058011001e162c2c88013002a00f400b8dfb033e0b5c71981191c6d005e0038591001e18ac04d8095000e16142c880ef1bf238540a98e2c802b03740054013800e00442c8858b0016004c0cf8c2d003a0942009c0070b2216b4049804504a230aa008c00b0002001c2c885851c3a16142c882470f7d003e02c8000801b001c09f400b836a007a003c001002a0ce42c8800700f2003400780110b5a028c13a81f30aea0b34005803d0026371c0ff864707ea01044e280e88027002c00880010b22001c03c800f002a004c043400b8002005400581b48023000403c8187002a00d4011834a801f00540718c52801b01e4000858b0b22163c2b5863100d9002e1c480790002005403b80c0800f000400380010b0a16442c780151c5e0004032801502ee0302003c011014d00160558084800702b4000858b0002042c00080b9000a000c660829f01cd00162c580008007000400a80b8800305b40028007000618940028001001a0ab404d820f001500361318004801702b402940058002003409b4003801a000c09b80008007000c00080b100c1000e00180050191001e059860d0001000e0028d29065a005c0058019000200340a9858d0982131c02b8129000607ec1598139000d002e05680f90002160c01d8c8a800b0cb4128800502720acc0fd8003000200342c6858902e2001e0b7805a800b00041968017000a0f5c1ed818d01620024000858906ae003420381f300be1c7401a400580020cb400b801900ae001400580b1001200042c685830b1202b405980070b4e006c6b685a700660ab4022803708de3242003c0b3015a0cb400b8021066600042c68007001e27940c6400f800216341ab832d002e003c38e8d6f009a303a007cdb5009a0f32003c01d0ece0144648862b000d002e263844706d20d0c3c0876106b604ba002c32d002e015c26380190016003c015815317e6001460c4021809620ea007c32d04a2003c0598020801f0cb400b812d0095002e196801700ae131c00c800106ae169c005818d07b602c405983930ee21ddc004875d0f06003c0108045003d00860968d64801f19ac1ac84368017169c1968017098e000405880b30b12003c0a980090016006e0008357001a017c0228034801f003400d805f001e33aa00dc32d04ea0024156836f1ac9003e0178ead0291002e13a80a3055a019a000c32d00020024058800a8003087c000400b801a00040128da1053e07f2000c00d1b16251c00d8027004235e400e8c13065a005c1d3800f0c6a00346c58d2b00521d74272834502f61114005800100d100a61968771008d009e007800d1b1608fc41c4021801a362c007804f1071006e0068146801f00346c58791065a005c0068d8b0032006c609800f025a009a007c447001d006e021800d865a005c00a803100de0ba40068c1300520082006c0710c620cb400b803900de00c400a8431003601cc6c7817b07520034642811b1cda023418084c114360e4401f8e86801b0cb400b8015006201cc6c783a9007210c400d817b00de0ba400c82330cca003439e80570e2639d410e407380de01c4318849080e301bc01880151ace02bc0968ce0801b0724006406f806200540388c8503120054018832d00ee36543188071190a01bc00a80310b5a216a038c071098208d400a801e80e300540188d7900e2304c196801702e611142cf801e80e300c400a8021006200541968017062200a2037c1490151019e0eb8c0e8077305c00e8ce680630054196803100ee007a018c015003e160c3148d6d002200ea009c041002600c2030c58319cd009e0138d7880b70ee46ba405780ae365c00a805a80bf00b408640378b5a00da02ec073021d001e003816480b736ac6cb80b31aee0a7c6dd85811b65015e2c18db2804f009c00a8d7b10760a7c6c28017002a35ec02b80b119be00cc156804b08de169c01b85871b01015e00a814c809734a409c82ad1b0e056c6bf801d041e30444a88019039201a43628794804f00546bd883b004e0a7c6c240278b1a161c6bc825b1b01009600a82111ad5003e03d802680030e9c3b8875d068a11144ad87bd1b1a04cc448890f0b2e16846ca8bef004a362c0568447190a364c50882150002168401b800f1acd00962d08445007218a41ca80191a561134220818303023214115822f038e03d40678d67004a1434046814a804f0e9c6cb804b004e1dc43de875d12b60d14222800b088e362c6c68d2b0b2e060c115822f07ba359a013c05b19c20e3c20c83d71b16009c44881791b29012e1c480470ee21d744ad87bd1b1e36342cb89eb1a55011e00b83a7008e012c6c580691b2e189c10b404b808e18a410b4047802e0e9c02b8039009601746c580470aea16b40d98034808f363c2b48047039234aa025c017074e015c1c88731026622446ca805f1b1601a40258d9680bf0e9c1c783d70b4e05e46cb870319c200440a48d66808f0e9c02b8575072213041c780391b1e01746c5844105be111438a85cf008e179c6c880110206359c04d8ce080bb0e44260841900d233846cb81fb0566130c16d841280af0ce46c5841900d2338402d8d968087362c0588ce1003a251a014c2b5005218c41c4805700ba) (ReplayFast.packedGroup 4 0x3000a0004005858500120b42001c005000e16b40048002800f00040038005001203da003c32d01fa00160038001000a16140058ddc800b001c0008187020a001414f800d0012000400780ad0162041c38e8c70801f001c004834e801b001c0058dc9001a001c00081f7000e384c1238d05000e0024198400d800e00040058dc9071200242c7819f195638942d6804504c9002e0038005001208441724005800a160c2c880090f1600142c1858d0012002c66481170651002e0568005800e00242c18cbd0b220d5c0068055022e0012004c007005a001c005800f0002163c00480111c160a7c05a40118002162c00780130712096c008805c802702c4133401181660a7c6e1400980161ec4003800b0002163c1ab8009002230e4108811d18410046003800b00220024082800704b600042c2806b1c710046004800702a20002004c00b0162004412d85ad001200cc00982ad04f604540f8846f03ca012411e813d0a0a035c068811107aa032a009c25b016600042c2858f1bda37540358c22802302c4059800b00221aa4000858f0b16004c14f8d208027091c0314011816202cc000858b00160d5c00480111bae048437b401181660004005803d0b1e162c00880c507b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22474 : (runProg 6 (evenMask 217) (s22474,get4 s22474 0) p22474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h75 h82 h85 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s22474 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z4288,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z5744,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,Z6867,Z2026,Z2026⟩,⟨(R Z2834 u115 115),Z7746,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z4854,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1440 96),(R Z6008 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2224 75),Z7216,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3050 u115 115)⟩,⟨⟨(R u9 Z624 9),Z5185,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1608 96),Z6309,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),Z7451,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3331⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5479,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1865 u116 116),(R Z6546 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7593,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4512,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5792,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6985,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),Z7778,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z401,Z4917,Z401,Z401⟩,⟨Z1499,Z6084,Z1499,Z1499⟩,⟨(R u48 Z2253 48),Z7246,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3105⟩,⟨⟨(R Z666 u73 73),Z5260,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1650 96),Z6340,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z7484,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3397⟩,⟨⟨Z1021,Z5524,Z1021,Z1021⟩,⟨Z1924,Z6585,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z7612 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3827⟩⟩,⟨⟨⟨Z267,Z4740,Z267,Z267⟩,⟨Z1349,Z5845,Z1349,Z1349⟩,⟨(R Z2134 u73 73),Z7069,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2978,(R Z7806 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z498,Z5062,Z498,Z498⟩,⟨(R u32 Z1531 32),Z6153,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z7274,Z2295,Z2295⟩,Z3157⟩,⟨⟨Z706,Z5306,Z706,Z706⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6410,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z7524 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3515⟩,⟨⟨(R u85 (R Z1091 u81 81) 85),Z5579,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1966,Z6640,Z1966,Z1966⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7691 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3873⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4771,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u75 Z1400 75),Z5879,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2172,(R Z7139 u116 116),Z2172,Z2172⟩,Z2998⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5106,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z6208,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,Z7414,Z2336,Z2336⟩,Z3234⟩,⟨⟨(R u75 Z761 75),Z5410,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6500,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),(R Z7564 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3635⟩,⟨⟨(R u85 Z1175 85),Z5652,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1995,Z6705,Z1995,Z1995⟩,⟨Z2786,Z7714,Z2786,Z2786⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨Z159,Z4348,Z159,Z159⟩,⟨(R u96 Z1235 96),Z5749,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2030,(R Z6940 u116 116),Z2030,Z2030⟩,⟨(R Z2839 u115 115),Z7751,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z353,Z4875,Z353,Z353⟩,⟨(R u96 Z1450 96),Z6042,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z7220,Z2229,Z2229⟩,Z3056⟩,⟨⟨(R u9 Z631 9),Z5192,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1631 32),Z6318,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2376 112),Z7457,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3339⟩,⟨⟨Z967,Z5487,Z967,Z967⟩,⟨Z1871,Z6557,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7597,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3756⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4596,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5808,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),Z6994,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),(R Z7782 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4926,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u85 Z1506 85),Z6100,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2260 48),Z7257,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3121⟩,⟨⟨Z671,Z5266,Z671,Z671⟩,⟨(R u96 Z1654 96),(R Z6361 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),(R Z7491 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3436⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5531,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1934,Z6601,Z1934,Z1934⟩,⟨(R u113 Z2718 113),Z7616,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3831⟩⟩,⟨⟨⟨Z276,Z4749,Z276,Z276⟩,⟨(R Z1357 u82 82),Z5858,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2145,Z7096,Z2145,Z2145⟩,⟨Z2986,(R Z7820 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5066,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z6174,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,(R Z7281 u116 116),Z2313,Z2313⟩,Z3179⟩,⟨⟨Z720,Z5335,Z720,Z720⟩,⟨Z1750,Z6420,Z1750,Z1750⟩,⟨(R u48 Z2471 48),(R Z7535 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3566⟩,⟨⟨Z1114,Z5584,Z1114,Z1114⟩,⟨Z1970,Z6648,Z1970,Z1970⟩,⟨Z2774,Z7698,Z2774,Z2774⟩,Z3878⟩⟩,⟨⟨⟨Z309,Z4776,Z309,Z309⟩,⟨(R u75 Z1405 75),Z5964,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2182,Z7157,Z2182,Z2182⟩,Z3006⟩,⟨⟨Z591,Z5137,Z591,Z591⟩,⟨(R u32 Z1578 32),Z6216,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,Z7418,Z2341,Z2341⟩,Z3262⟩,⟨⟨(R u75 Z768 75),Z5414,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1822,Z6508,Z1822,Z1822⟩,⟨(R u113 Z2507 113),Z7580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3654⟩,⟨⟨(R u85 Z1185 85),Z5679,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2006,Z6791,Z2006,Z2006⟩,⟨(R u51 Z2794 51),(R Z7719 u116 116),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4432,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z5760,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z6961,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,Z7764,Z2865,Z2865⟩⟩,⟨⟨Z377,Z4902,Z377,Z377⟩,⟨(R u96 Z1457 96),Z6052,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2233 75),Z7225,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3077⟩,⟨⟨Z647,Z5213,Z647,Z647⟩,⟨(R u32 Z1642 32),(R Z6325 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R Z7462 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3372⟩,⟨⟨Z989,Z5505,Z989,Z989⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6568,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7601,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4660,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z5814,Z1317,Z1317⟩,⟨Z2083,Z7009,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z7789,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4933,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1511,Z6126,Z1511,Z1511⟩,⟨(R u112 Z2274 112),Z7261,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3147⟩,⟨⟨Z680,Z5277,Z680,Z680⟩,⟨(R u96 Z1658 96),(R (R Z6380 u82 82) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),(R Z7497 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3455⟩,⟨⟨(R u85 Z1070 85),Z5550,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1951,Z6613,Z1951,Z1951⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7621 u116 116),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3859⟩⟩,⟨⟨⟨Z283,Z4754,Z283,Z283⟩,⟨(R Z1381 u11 11),Z5865,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2159,Z7105,Z2159,Z2159⟩,⟨Z2990,Z7826,Z2990,Z2990⟩⟩,⟨⟨(R u75 Z544 75),Z5070,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1549 96),Z6192,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R Z7402 u82 82),Z2327,Z2327⟩,Z3189⟩,⟨⟨Z738,Z5362,Z738,Z738⟩,⟨(R Z1761 u66 66),(R Z6428 u116 116),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2475 112),(R Z7544 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩,⟨⟨(R u85 Z1125 85),Z5600,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1974,(R Z6664 u116 116),Z1974,Z1974⟩,⟨Z2778,Z7703,Z2778,Z2778⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4798,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),Z5986,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2186,Z7193,Z2186,Z2186⟩,Z3031⟩,⟨⟨(R u75 Z599 75),Z5145,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1600 96),Z6228,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z7435,Z2345,Z2345⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5423,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,Z6526,Z1834,Z1834⟩,⟨(R u113 Z2516 113),Z7584,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3661⟩,⟨⟨(R u85 Z1189 85),Z5704,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2016,Z6811,Z2016,Z2016⟩,⟨(R u51 Z2804 51),Z7725,(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨Z187,Z4456,Z187,Z187⟩,⟨Z1255,Z5785,Z1255,Z1255⟩,⟨(R u48 Z2048 48),Z6966,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2887 u116 116),Z7774,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z382,Z4910,Z382,Z382⟩,⟨Z1482,Z6070,Z1482,Z1482⟩,⟨Z2242,Z7241,Z2242,Z2242⟩,Z3094⟩,⟨⟨Z658,Z5236,Z658,Z658⟩,⟨(R u96 Z1646 96),Z6332,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z7470,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3392⟩,⟨⟨Z997,Z5518,Z997,Z997⟩,⟨Z1918,(R Z6578 u116 116),Z1918,Z1918⟩,⟨Z2645,Z7605,Z2645,Z2645⟩,Z3814⟩⟩,⟨⟨⟨Z247,Z4720,Z247,Z247⟩,⟨Z1337,Z5831,Z1337,Z1337⟩,⟨Z2110,Z7020,Z2110,Z2110⟩,⟨Z2959,(R Z7797 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z472,Z5056,Z472,Z472⟩,⟨(R u32 Z1520 32),Z6142,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R Z7266 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3153⟩,⟨⟨Z697,Z5298,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6398 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7515 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3488⟩,⟨⟨(R u85 Z1078 85),Z5570,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1956,Z6625,Z1956,Z1956⟩,⟨Z2749,Z7630,Z2749,Z2749⟩,Z3863⟩⟩,⟨⟨⟨Z293,Z4763,Z293,Z293⟩,⟨(R u75 Z1394 75),Z5869,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2167,Z7124,Z2167,Z2167⟩,⟨Z2994,(R Z7835 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5087,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1559 96),Z6200,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,(R Z7409 u82 82),Z2332,Z2332⟩,Z3207⟩,⟨⟨(R Z746 u11 11),Z5381,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u51 Z1773 51),Z6448,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2479 112),(R Z7550 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩,⟨⟨Z1137,Z5631,Z1137,Z1137⟩,⟨Z1989,Z6684,Z1989,Z1989⟩,⟨Z2782,Z7710,Z2782,Z2782⟩,Z4044⟩⟩,⟨⟨⟨Z341,Z4817,Z341,Z341⟩,⟨(R u32 Z1426 32),Z5996,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,(R Z7202 u82 82),Z2203,Z2203⟩,Z3044⟩,⟨⟨Z618,Z5164,Z618,Z618⟩,⟨(R u96 Z1604 96),Z6298,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z7440,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5453,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1845,Z6536,Z1845,Z1845⟩,⟨(R u113 Z2554 113),Z7588,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3668⟩,⟨⟨Z1199,Z5723,Z1199,Z1199⟩,⟨Z2021,Z6835,Z2021,Z2021⟩,⟨Z2822,(R Z7735 u116 116),Z2822,Z2822⟩,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4296,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1221 32),Z5745,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,Z6868,Z2027,Z2027⟩,⟨(R Z2835 u115 115),(R Z7748 u116 116),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z4860,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1444 96),Z6012,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2225 75),Z7217,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R Z3051 u115 115)⟩,⟨⟨(R u9 Z625 9),Z5186,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1627 32),Z6310,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z7453,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3333⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5480,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1866,(R Z6548 u116 116),Z1866,Z1866⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7594,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3703⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4524,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1302 u81 81),Z5794,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2065 112),(R Z6986 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),Z7779,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z403,Z4920,Z403,Z403⟩,⟨(R u85 Z1500 85),Z6088,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2254 48),Z7248,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3108⟩,⟨⟨(R Z667 u73 73),Z5263,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),Z6342,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),Z7486,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3399⟩,⟨⟨Z1023,Z5526,Z1023,Z1023⟩,⟨Z1929,Z6588,Z1929,Z1929⟩,⟨(R u113 Z2712 113),Z7613,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4742,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1352,Z5846,Z1352,Z1352⟩,⟨(R Z2135 u73 73),Z7080,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2982,Z7813,Z2982,Z2982⟩⟩,⟨⟨Z501,Z5063,Z501,Z501⟩,⟨(R u32 Z1532 32),Z6156,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,Z7276,Z2305,Z2305⟩,Z3158⟩,⟨⟨Z715,Z5309,Z715,Z715⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6412,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z7529 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3528⟩,⟨⟨(R u85 (R Z1093 u81 81) 85),Z5580,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1967,Z6641,Z1967,Z1967⟩,⟨Z2764,Z7693,Z2764,Z2764⟩,Z3874⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4773,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1401,Z5926,Z1401,Z1401⟩,⟨Z2177,Z7143,Z2177,Z2177⟩,Z2999⟩,⟨⟨Z565,Z5107,Z565,Z565⟩,⟨(R u32 Z1575 32),(R Z6209 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,Z7415,Z2338,Z2338⟩,Z3248⟩,⟨⟨(R u75 Z762 75),Z5411,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6502,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),(R Z7566 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3639⟩,⟨⟨(R u85 Z1177 85),Z5658,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1996,Z6708,Z1996,Z1996⟩,⟨Z2787,Z7716,Z2787,Z2787⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨Z160,Z4352,Z160,Z160⟩,⟨(R u96 Z1236 96),Z5750,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6944,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2841,Z7752,Z2841,Z2841⟩⟩,⟨⟨Z354,Z4878,Z354,Z354⟩,⟨(R u96 Z1451 96),Z6044,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2230 75),(R Z7221 u116 116),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3073⟩,⟨⟨Z634,Z5198,Z634,Z634⟩,⟨(R u32 Z1636 32),Z6320,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),Z7459,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3352⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5499,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1873,Z6560,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7598,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4604,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5809,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z7002,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2934 113),(R Z7783 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4928,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u85 Z1507 85),Z6102,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2261 48),Z7258,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3132⟩,⟨⟨Z676,Z5267,Z676,Z676⟩,⟨(R u96 Z1655 96),(R Z6362 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R Z7492 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5537,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1943,Z6604,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z7617,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3832⟩⟩,⟨⟨⟨Z277,Z4750,Z277,Z277⟩,⟨(R Z1358 u82 82),Z5859,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2146,Z7098,Z2146,Z2146⟩,⟨Z2987,(R Z7821 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R Z508 u73 73),Z5067,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1546 96),(R Z6180 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,Z7284,Z2314,Z2314⟩,Z3181⟩,⟨⟨Z721,Z5338,Z721,Z721⟩,⟨Z1752,Z6422,Z1752,Z1752⟩,⟨(R u112 Z2472 112),(R Z7536 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3574⟩,⟨⟨(R Z1119 u21 21),Z5585,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1971,Z6652,Z1971,Z1971⟩,⟨Z2775,(R Z7699 u116 116),Z2775,Z2775⟩,Z3879⟩⟩,⟨⟨⟨Z310,Z4777,Z310,Z310⟩,⟨(R u75 Z1406 75),Z5970,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2183,(R Z7161 u116 116),Z2183,Z2183⟩,Z3009⟩,⟨⟨(R u75 Z593 75),Z5140,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1580 32),Z6221,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,Z7419,Z2342,Z2342⟩,Z3264⟩,⟨⟨Z774,Z5416,Z774,Z774⟩,⟨Z1825,(R Z6512 u116 116),Z1825,Z1825⟩,⟨(R u113 Z2508 113),Z7581,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3656⟩,⟨⟨(R u85 Z1186 85),Z5686,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2009,(R Z6799 u82 82),Z2009,Z2009⟩,⟨Z2795,(R Z7720 u116 116),Z2795,Z2795⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨Z184,Z4440,Z184,Z184⟩,⟨(R u96 Z1245 96),Z5778,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z6962,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,Z7769,Z2866,Z2866⟩⟩,⟨⟨Z378,Z4903,Z378,Z378⟩,⟨(R u96 Z1458 96),Z6058,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2234 75),Z7238,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3078⟩,⟨⟨Z648,Z5217,Z648,Z648⟩,⟨(R u96 Z1643 96),(R Z6326 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z7466,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3378⟩,⟨⟨Z992,Z5508,Z992,Z992⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6572,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 Z2633 51),Z7602,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3764⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z4664,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1327,Z5815,Z1327,Z1327⟩,⟨Z2084,(R Z7016 u116 116),Z2084,Z2084⟩,⟨Z2942,Z7791,Z2942,Z2942⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5001,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u85 Z1512 85),Z6134,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2275 112),Z7262,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3150⟩,⟨⟨Z692,Z5280,Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6384 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2432 112),(R Z7498 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩,⟨⟨(R u85 Z1071 85),Z5555,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1953,Z6616,Z1953,Z1953⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7622 u116 116),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3860⟩⟩,⟨⟨⟨Z287,Z4757,Z287,Z287⟩,⟨Z1388,Z5866,Z1388,Z1388⟩,⟨Z2162,Z7119,Z2162,Z2162⟩,⟨Z2991,Z7827,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z545 75),Z5071,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1556 96),Z6193,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2328,(R Z7403 u82 82),Z2328,Z2328⟩,Z3190⟩,⟨⟨Z739,Z5368,Z739,Z739⟩,⟨(R Z1762 u66 66),Z6432,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2476 112),(R Z7545 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩,⟨⟨(R u85 Z1129 85),Z5603,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1975,(R Z6668 u116 116),Z1975,Z1975⟩,⟨Z2779,Z7705,Z2779,Z2779⟩,Z3976⟩⟩,⟨⟨⟨Z330,Z4799,Z330,Z330⟩,⟨(R u32 Z1419 32),Z5990,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2187,Z7195,Z2187,Z2187⟩,Z3032⟩,⟨⟨(R u75 Z600 75),Z5146,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1601 96),Z6232,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z7436,Z2346,Z2346⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5427,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1839,Z6528,Z1839,Z1839⟩,⟨(R u113 Z2518 113),Z7585,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3663⟩,⟨⟨(R u85 Z1190 85),Z5706,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2017,Z6813,Z2017,Z2017⟩,⟨(R u51 Z2805 51),Z7728,(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4460,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1281,Z5787,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6967,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2891 u116 116),Z7775,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z385,Z4912,Z385,Z385⟩,⟨(R Z1487 u21 21),Z6074,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2243 48),(R Z7242 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3101⟩,⟨⟨Z659,Z5242,Z659,Z659⟩,⟨(R u96 Z1647 96),Z6334,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z7472,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3393⟩,⟨⟨Z999,Z5519,Z999,Z999⟩,⟨Z1920,(R Z6580 u116 116),Z1920,Z1920⟩,⟨Z2646,(R Z7606 u116 116),Z2646,Z2646⟩,Z3816⟩⟩,⟨⟨⟨Z261,Z4732,Z261,Z261⟩,⟨Z1339,Z5833,Z1339,Z1339⟩,⟨Z2112,Z7021,Z2112,Z2112⟩,⟨Z2962,Z7798,Z2962,Z2962⟩⟩,⟨⟨Z475,Z5057,Z475,Z475⟩,⟨(R u32 Z1522 32),(R Z6148 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z7270,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3154⟩,⟨⟨Z702,Z5303,Z702,Z702⟩,⟨Z1712,(R Z6400 u82 82),Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R (R Z7516 u82 82) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3491⟩,⟨⟨(R u85 Z1082 85),Z5571,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1957,(R Z6630 u116 116),Z1957,Z1957⟩,⟨Z2750,Z7632,Z2750,Z2750⟩,Z3864⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4767,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1395,Z5870,Z1395,Z1395⟩,⟨Z2169,Z7126,Z2169,Z2169⟩,⟨Z2995,(R Z7838 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5093,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1560 96),Z6204,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,(R Z7410 u82 82),Z2333,Z2333⟩,Z3208⟩,⟨⟨(R Z747 u11 11),Z5389,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u51 Z1782 51),Z6493,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2480 112),(R Z7551 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩,⟨⟨Z1141,Z5633,Z1141,Z1141⟩,⟨Z1990,Z6688,Z1990,Z1990⟩,⟨Z2783,Z7711,Z2783,Z2783⟩,Z4052⟩⟩,⟨⟨⟨Z342,Z4821,Z342,Z342⟩,⟨(R u32 Z1430 32),Z6000,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,(R Z7206 u82 82),Z2217,Z2217⟩,(R Z3046 u115 115)⟩,⟨⟨(R u9 Z619 9),Z5167,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1605 96),Z6300,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),Z7442,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5455,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1846,Z6537,Z1846,Z1846⟩,⟨(R u113 Z2556 113),Z7590,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3670⟩,⟨⟨(R u32 Z1209 32),Z5727,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z6837,Z2022,Z2022⟩,⟨Z2827,Z7737,Z2827,Z2827⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4308,Z141,Z141⟩,⟨(R u96 Z1229 96),Z5746,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,(R Z6872 u116 116),Z2028,Z2028⟩,⟨(R Z2836 u115 115),Z7749,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z351 u67 67),Z4868,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1445 96),Z6022,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,Z7218,Z2226,Z2226⟩,Z3054⟩,⟨⟨Z628,Z5189,Z628,Z628⟩,⟨(R u32 Z1628 32),Z6314,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z7454,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3335⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5483,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1869 u116 116),Z6549,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7595,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5801,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z6988,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2928 113),Z7780,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z404,Z4921,Z404,Z404⟩,⟨(R u85 Z1501 85),Z6092,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2255 48),Z7250,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3109⟩,⟨⟨(R Z669 u73 73),Z5264,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1652 96),Z6346,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z7488,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3433⟩,⟨⟨(R Z1036 u82 82),Z5528,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1930,Z6594,Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z7614,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4743,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1354 u82 82),Z5849,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2136,(R Z7086 u82 82),Z2136,Z2136⟩,⟨Z2984,(R Z7818 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z504,Z5064,Z504,Z504⟩,⟨(R u32 Z1533 32),Z6160,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2311,(R Z7278 u116 116),Z2311,Z2311⟩,Z3163⟩,⟨⟨Z718,Z5312,Z718,Z718⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6414,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7532 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3531⟩,⟨⟨(R u85 (R Z1094 u81 81) 85),Z5582,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1968,Z6644,Z1968,Z1968⟩,⟨Z2771,Z7695,Z2771,Z2771⟩,Z3875⟩⟩,⟨⟨⟨Z300,Z4774,Z300,Z300⟩,⟨(R u75 Z1402 75),(R Z5930 u116 116),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2178,(R Z7152 u116 116),Z2178,Z2178⟩,(R u51 Z3004 51)⟩,⟨⟨(R Z588 u11 11),Z5116,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1576 32),(R Z6210 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,Z7416,Z2339,Z2339⟩,Z3260⟩,⟨⟨(R u75 Z763 75),Z5412,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1818,Z6504,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z7578,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3641⟩,⟨⟨(R u85 Z1178 85),Z5662,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1997,Z6712,Z1997,Z1997⟩,⟨(R u51 Z2792 51),Z7717,(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨Z161,Z4364,Z161,Z161⟩,⟨(R u96 Z1238 96),Z5751,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R Z6957 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2852,(R Z7755 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z357,Z4897,Z357,Z357⟩,⟨(R u96 Z1452 96),(R Z6048 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2231 75),Z7223,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3074⟩,⟨⟨(R u9 Z637 9),Z5203,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1637 32),Z6322,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2378 112),Z7460,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3353⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5501,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6561,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7599 u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4620,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1315,Z5812,Z1315,Z1315⟩,⟨(R u112 Z2074 112),Z7005,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),(R Z7784 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4929,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u85 Z1509 85),Z6110,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2269 112),(R Z7259 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3145⟩,⟨⟨Z677,Z5269,Z677,Z677⟩,⟨(R u96 Z1656 96),(R Z6366 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R Z7494 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩,⟨⟨(R Z1040 u116 116),Z5541,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1948,(R Z6608 u116 116),Z1948,Z1948⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7619 u116 116),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3847⟩⟩,⟨⟨⟨Z281,Z4751,Z281,Z281⟩,⟨(R Z1359 u82 82),Z5862,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2156,Z7100,Z2156,Z2156⟩,⟨Z2988,Z7823,Z2988,Z2988⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5068,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),Z6182,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,Z7288,Z2315,Z2315⟩,Z3182⟩,⟨⟨Z723,Z5339,Z723,Z723⟩,⟨Z1759,Z6424,Z1759,Z1759⟩,⟨(R u112 Z2473 112),(R Z7537 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3591⟩,⟨⟨Z1121,Z5586,Z1121,Z1121⟩,⟨Z1972,(R Z6656 u116 116),Z1972,Z1972⟩,⟨Z2776,Z7701,Z2776,Z2776⟩,Z3880⟩⟩,⟨⟨⟨Z320,Z4779,Z320,Z320⟩,⟨Z1408,Z5972,Z1408,Z1408⟩,⟨Z2184,Z7189,Z2184,Z2184⟩,Z3018⟩,⟨⟨(R u75 Z594 75),Z5143,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1582 32),Z6224,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z7421,Z2343,Z2343⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z777,Z5417,Z777,Z777⟩,⟨Z1827,Z6516,Z1827,Z1827⟩,⟨(R u113 Z2509 113),(R Z7582 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3658⟩,⟨⟨(R u85 Z1187 85),Z5692,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2014,(R Z6804 u82 82),Z2014,Z2014⟩,⟨Z2796,(R Z7721 u116 116),Z2796,Z2796⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨Z185,Z4444,Z185,Z185⟩,⟨(R u96 Z1247 96),Z5782,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z6964,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2869,(R Z7770 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z379,Z4904,Z379,Z379⟩,⟨Z1463,Z6061,Z1463,Z1463⟩,⟨(R u75 Z2235 75),Z7239,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3081⟩,⟨⟨Z652,Z5225,Z652,Z652⟩,⟨(R u96 Z1644 96),(R Z6328 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R Z7468 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3380⟩,⟨⟨Z993,Z5514,Z993,Z993⟩,⟨Z1901,Z6574,Z1901,Z1901⟩,⟨(R u51 Z2635 51),Z7603,(R u51 Z2635 51),(R u51 Z2635 51)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4668,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1330,Z5816,Z1330,Z1330⟩,⟨(R u9 Z2096 9),Z7017,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2946,Z7792,Z2946,Z2946⟩⟩,⟨⟨Z459,Z5007,Z459,Z459⟩,⟨Z1515,Z6136,Z1515,Z1515⟩,⟨(R u112 Z2279 112),Z7263,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3151⟩,⟨⟨Z694,Z5287,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6392 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2433 112),(R Z7499 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3460⟩,⟨⟨(R u85 Z1072 85),Z5561,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1954,Z6620,Z1954,Z1954⟩,⟨Z2734,Z7625,Z2734,Z2734⟩,Z3861⟩⟩,⟨⟨⟨Z288,Z4759,Z288,Z288⟩,⟨(R u75 Z1389 75),Z5867,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2164,Z7121,Z2164,Z2164⟩,⟨Z2992,Z7828,Z2992,Z2992⟩⟩,⟨⟨(R u75 Z548 75),Z5072,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1557 96),Z6194,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,(R Z7404 u82 82),Z2329,Z2329⟩,Z3193⟩,⟨⟨Z740,Z5371,Z740,Z740⟩,⟨(R Z1763 u66 66),Z6436,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2477 112),(R (R Z7546 u82 82) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩,⟨⟨(R u85 Z1130 85),Z5624,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1976,(R Z6672 u116 116),Z1976,Z1976⟩,⟨Z2780,(R Z7706 u116 116),Z2780,Z2780⟩,Z3984⟩⟩,⟨⟨⟨Z334,Z4805,Z334,Z334⟩,⟨(R u32 Z1420 32),Z5992,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2188,(R Z7196 u116 116),Z2188,Z2188⟩,Z3035⟩,⟨⟨Z605,Z5147,Z605,Z605⟩,⟨(R u96 Z1602 96),(R Z6294 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z7437,Z2347,Z2347⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5429,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,Z6532,Z1843,Z1843⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7586,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3665⟩,⟨⟨Z1192,Z5707,Z1192,Z1192⟩,⟨Z2019,Z6830,Z2019,Z2019⟩,⟨Z2807,Z7730,Z2807,Z2807⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4464,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1284,Z5788,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z6969,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2892 u116 116),(R Z7776 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z391,Z4913,Z391,Z391⟩,⟨(R u85 Z1497 85),Z6076,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2248 48),Z7243,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3103 u116 116)⟩,⟨⟨Z660,Z5253,Z660,Z660⟩,⟨(R u96 Z1648 96),Z6336,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),(R Z7475 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3394⟩,⟨⟨Z1005,Z5520,Z1005,Z1005⟩,⟨Z1922,Z6581,Z1922,Z1922⟩,⟨Z2647,Z7608,Z2647,Z2647⟩,Z3817⟩⟩,⟨⟨⟨Z262,Z4733,Z262,Z262⟩,⟨Z1340,Z5834,Z1340,Z1340⟩,⟨(R Z2131 u73 73),(R Z7025 u116 116),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2965,Z7801,Z2965,Z2965⟩⟩,⟨⟨Z478,Z5058,Z478,Z478⟩,⟨(R u32 Z1523 32),Z6149,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),(R Z7272 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3155⟩,⟨⟨Z703,Z5304,Z703,Z703⟩,⟨Z1723,Z6406,Z1723,Z1723⟩,⟨(R u112 Z2437 112),(R Z7518 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3495⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z5574,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1958,(R Z6632 u116 116),Z1958,Z1958⟩,⟨Z2754,Z7688,Z2754,Z2754⟩,Z3866⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4768,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u75 Z1396 75),Z5871,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2170,Z7130,Z2170,Z2170⟩,⟨Z2996,Z7849,Z2996,Z2996⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5101,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1561 96),Z6205,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,Z7412,Z2334,Z2334⟩,Z3210⟩,⟨⟨Z748,Z5398,Z748,Z748⟩,⟨Z1796,Z6496,Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R (R Z7555 u82 82) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩,⟨⟨(R Z1147 u82 82),Z5645,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1992,Z6696,Z1992,Z1992⟩,⟨Z2784,(R Z7712 u116 116),Z2784,Z2784⟩,Z4056⟩⟩,⟨⟨⟨Z346,Z4833,Z346,Z346⟩,⟨(R u32 Z1431 32),Z6002,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,(R (R Z7209 u82 82) u116 116),Z2218,Z2218⟩,(R Z3047 u115 115)⟩,⟨⟨Z621,Z5183,Z621,Z621⟩,⟨(R u96 Z1606 96),Z6306,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z7446,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5473,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1848,Z6541,Z1848,Z1848⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z7591 u116 116),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,Z3675⟩,⟨⟨(R u32 Z1215 32),Z5733,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,Z6849,Z2024,Z2024⟩,⟨Z2829,Z7739,Z2829,Z2829⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4344,Z158,Z158⟩,⟨(R u96 Z1232 96),Z5748,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,Z6939,Z2029,Z2029⟩,⟨(R Z2838 u115 115),Z7750,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4871,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1446 96),Z6024,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2228 75),Z7219,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3055⟩,⟨⟨(R u9 Z630 9),Z5191,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1629 32),Z6316,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),(R Z7455 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3337⟩,⟨⟨Z936,Z5484,Z936,Z936⟩,⟨(R Z1870 u116 116),Z6552,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7596,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4584,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5807,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z6990,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),Z7781,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z405,Z4922,Z405,Z405⟩,⟨(R u85 Z1503 85),Z6098,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2259 48),(R Z7251 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3115⟩,⟨⟨(R Z670 u73 73),Z5265,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1653 96),Z6348,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R Z7490 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3434⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5529,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1931,Z6596,Z1931,Z1931⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7615,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4746,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1355 u82 82),Z5852,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2144,(R (R Z7089 u82 82) u116 116),Z2144,Z2144⟩,⟨Z2985,(R Z7819 u116 116),Z2985,Z2985⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5065,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),Z6162,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,(R Z7280 u116 116),Z2312,Z2312⟩,Z3165⟩,⟨⟨Z719,Z5326,Z719,Z719⟩,⟨Z1749,Z6416,Z1749,Z1749⟩,⟨(R u48 Z2465 48),(R (R Z7533 u82 82) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3533⟩,⟨⟨Z1095,Z5583,Z1095,Z1095⟩,⟨Z1969,Z6646,Z1969,Z1969⟩,⟨Z2773,Z7697,Z2773,Z2773⟩,Z3876⟩⟩,⟨⟨⟨Z308,Z4775,Z308,Z308⟩,⟨(R u75 Z1403 75),Z5956,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2180,Z7156,Z2180,Z2180⟩,Z3005⟩,⟨⟨(R Z590 u11 11),Z5122,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1577 32),(R Z6212 u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,(R Z7417 u116 116),Z2340,Z2340⟩,Z3261⟩,⟨⟨(R u75 Z767 75),Z5413,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1821,Z6506,Z1821,Z1821⟩,⟨(R u112 Z2487 112),Z7579,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3652⟩,⟨⟨Z1181,Z5671,Z1181,Z1181⟩,⟨Z2004,Z6786,Z2004,Z2004⟩,⟨(R u51 Z2793 51),(R Z7718 u116 116),(R u51 Z2793 51),(R u51 Z2793 51)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4428,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z5752,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6960,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,(R Z7757 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z360,Z4900,Z360,Z360⟩,⟨(R u96 Z1456 96),Z6050,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,Z7224,Z2232,Z2232⟩,Z3075⟩,⟨⟨Z646,Z5211,Z646,Z646⟩,⟨(R u32 Z1638 32),Z6324,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2385 112),Z7461,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3359⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5504,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6564,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7600,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3762⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4644,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1316,Z5813,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z7007,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2937 113),(R Z7785 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4932,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u85 Z1510 85),Z6112,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2273 112),Z7260,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3146⟩,⟨⟨Z678,Z5272,Z678,Z678⟩,⟨(R u96 Z1657 96),(R Z6372 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),(R (R Z7495 u82 82) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3452⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5543,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1950,Z6609,Z1950,Z1950⟩,⟨(R u113 Z2724 113),(R Z7620 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3854⟩⟩,⟨⟨⟨Z282,Z4752,Z282,Z282⟩,⟨Z1375,Z5864,Z1375,Z1375⟩,⟨Z2158,(R Z7101 u116 116),Z2158,Z2158⟩,⟨Z2989,Z7824,Z2989,Z2989⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5069,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),Z6190,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,(R Z7400 u82 82),Z2326,Z2326⟩,Z3184⟩,⟨⟨Z724,Z5351,Z724,Z724⟩,⟨(R Z1760 u66 66),(R Z6426 u116 116),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2474 112),(R Z7539 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613⟩,⟨⟨(R u85 Z1124 85),Z5597,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1973,(R Z6660 u116 116),Z1973,Z1973⟩,⟨Z2777,Z7702,Z2777,Z2777⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4782,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1413,Z5978,Z1413,Z1413⟩,⟨Z2185,Z7191,Z2185,Z2185⟩,Z3029⟩,⟨⟨(R u75 Z595 75),Z5144,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1599 96),Z6226,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z7422,Z2344,Z2344⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5422,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1828,Z6520,Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z7583,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3660⟩,⟨⟨(R u85 Z1188 85),Z5701,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2015,Z6809,Z2015,Z2015⟩,⟨Z2797,Z7724,Z2797,Z2797⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨Z186,Z4452,Z186,Z186⟩,⟨Z1254,Z5784,Z1254,Z1254⟩,⟨(R u48 Z2047 48),(R Z6965 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2870,Z7772,Z2870,Z2870⟩⟩,⟨⟨Z380,Z4905,Z380,Z380⟩,⟨Z1476,Z6066,Z1476,Z1476⟩,⟨Z2236,Z7240,Z2236,Z2236⟩,Z3088⟩,⟨⟨Z653,Z5230,Z653,Z653⟩,⟨(R u96 Z1645 96),Z6330,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z7469,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3384⟩,⟨⟨Z995,Z5516,Z995,Z995⟩,⟨Z1906,Z6576,Z1906,Z1906⟩,⟨(R u51 Z2638 51),Z7604,(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3813⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z4688,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1336,Z5830,Z1336,Z1336⟩,⟨(R (R Z2104 u33 33) u57 57),Z7018,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2958,Z7793,Z2958,Z2958⟩⟩,⟨⟨Z471,Z5053,Z471,Z471⟩,⟨Z1519,Z6140,Z1519,Z1519⟩,⟨(R u112 Z2280 112),Z7265,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3152⟩,⟨⟨Z695,Z5293,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6396 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2434 112),(R Z7513 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3462⟩,⟨⟨(R u85 Z1076 85),Z5569,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1955,Z6624,Z1955,Z1955⟩,⟨Z2748,Z7628,Z2748,Z2748⟩,Z3862⟩⟩,⟨⟨⟨Z289,Z4760,Z289,Z289⟩,⟨Z1390,Z5868,Z1390,Z1390⟩,⟨Z2166,(R Z7122 u116 116),Z2166,Z2166⟩,⟨Z2993,Z7829,Z2993,Z2993⟩⟩,⟨⟨(R u75 Z557 75),Z5078,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1558 96),Z6198,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2331,(R Z7407 u82 82),Z2331,Z2331⟩,Z3206⟩,⟨⟨(R Z745 u11 11),Z5372,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1765,Z6444,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R Z7548 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩,⟨⟨(R u85 Z1131 85),Z5628,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1977,Z6676,Z1977,Z1977⟩,⟨Z2781,Z7708,Z2781,Z2781⟩,Z4028⟩⟩,⟨⟨⟨Z340,Z4816,Z340,Z340⟩,⟨(R u32 Z1425 32),Z5994,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2201,Z7200,Z2201,Z2201⟩,Z3041⟩,⟨⟨Z617,Z5160,Z617,Z617⟩,⟨(R u96 Z1603 96),(R Z6296 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,(R Z7438 u116 116),Z2348,Z2348⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5430,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1844,Z6534,Z1844,Z1844⟩,⟨(R u113 Z2553 113),Z7587,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3666⟩,⟨⟨Z1193,Z5720,Z1193,Z1193⟩,⟨Z2020,Z6832,Z2020,Z2020⟩,⟨Z2821,Z7734,Z2821,Z2821⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4484,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1287,Z5791,Z1287,Z1287⟩,⟨(R u112 Z2061 112),Z6983,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),Z7777,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z392,Z4916,Z392,Z392⟩,⟨Z1498,(R Z6080 u116 116),Z1498,Z1498⟩,⟨(R u48 Z2249 48),Z7244,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3104 u116 116)⟩,⟨⟨(R Z665 u73 73),Z5257,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1649 96),Z6338,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R Z7477 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3395⟩,⟨⟨Z1015,Z5522,Z1015,Z1015⟩,⟨Z1923,Z6584,Z1923,Z1923⟩,⟨Z2648,Z7610,Z2648,Z2648⟩,Z3823⟩⟩,⟨⟨⟨Z263,Z4734,Z263,Z263⟩,⟨Z1343,Z5837,Z1343,Z1343⟩,⟨(R Z2133 u73 73),Z7032,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7804 u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z497,Z5060,Z497,Z497⟩,⟨(R u32 Z1530 32),Z6152,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z7273,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3156⟩,⟨⟨Z704,Z5305,Z704,Z704⟩,⟨(R (R Z1733 u33 33) u50 50),Z6408,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z7520 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3496⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5576,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1959,Z6636,Z1959,Z1959⟩,⟨(R (R Z2757 u50 50) u53 53),Z7690,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3868⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4769,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u75 Z1398 75),Z5872,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2171,Z7138,Z2171,Z2171⟩,⟨Z2997,Z7851,Z2997,Z2997⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5104,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1573 32),Z6206,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,Z7413,Z2335,Z2335⟩,Z3222⟩,⟨⟨(R Z749 u11 11),Z5399,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6498,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2482 112),(R Z7562 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3633⟩,⟨⟨Z1148,Z5649,Z1148,Z1148⟩,⟨Z1993,Z6704,Z1993,Z1993⟩,⟨Z2785,Z7713,Z2785,Z2785⟩,Z4072⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4848,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1432 32),(R Z6006 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2219 75),(R Z7213 u82 82),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3049 u115 115)⟩,⟨⟨Z622,Z5184,Z622,Z622⟩,⟨(R u96 Z1607 96),Z6308,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),(R Z7447 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3328⟩,⟨⟨Z894,Z5476,Z894,Z894⟩,⟨Z1853,Z6544,Z1853,Z1853⟩,⟨(R u51 (R u49 Z2576 49) 51),Z7592,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,Z3677⟩,⟨⟨(R u32 Z1218 32),Z5743,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R Z6863 u116 116),Z2025,Z2025⟩,⟨Z2833,Z7741,Z2833,Z2833⟩,Z4236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22474 ok22474)

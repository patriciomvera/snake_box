import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s34091 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3326245) (lf 9224281855247157641254) (lf 1106053)) (node (lf 1342130966965370923) (lf 7822194189957278826520) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535120453701) (lf 7896161322331974303790) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 882783596853706764) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3539277) (lf 15972810802) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 6198817663272125448220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 990906280989769924) (lf 9298140897932261146678) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131957436039342) (lf 1098956382188765198) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 84628054252200188107194376) (lf 3244411) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 7600815249972386922526) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 90162369667092) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295481) (lf 11140382740) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 160532187643941) (lf 9150359758868735950864) (lf 160532187643941) (lf 160532187643941)) (node (lf 4228341807) (lf 7822338313941447966760) (lf 4228341807) (lf 4228341807)) (node (lf 1810525) (lf 74768132964360) (lf 1810525) (lf 1810525)) (node (lf 140204310388959) (lf 93468823470106) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1630343) (lf 3457325) (lf 7305793452179133595690) (lf 1630343)) (node (lf 59927477723179) (lf 7527082313574408159256) (lf 59927477723179) (lf 59927477723179)) (node (lf 110514274869385) (lf 8043618184630142189620) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033337000) (lf 765696601867108364) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 113811198828687) (lf 3375457) (lf 111063828348996) (lf 113811198828687)) (node (lf 11879702697) (lf 6420241642551826022428) (lf 11879702697) (lf 11879702697)) (node (lf 61028197523471) (lf 8043744288718243676218) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464107210014896) (lf 8781415869095107444750) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 120407060603019) (lf 3539327) (lf 120407060603019) (lf 120407060603019)) (node (lf 16711622825) (lf 7379481342685233922078) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 90168610930724) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 127550328553492) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 9298113855443775946768) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 9126969352) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 747687701452734500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454789) (lf 3522875) (lf 129753781469226) (lf 92918464454789)) (node (lf 1062946280693907620) (lf 7527109335172172431384) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 50033081294923) (lf 9371873829932193398836) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 107756703334412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 792721505079378056) (lf 3309929) (lf 137452242026566) (lf 792721505079378056)) (node (lf 33538661834789) (lf 9297969746852769595420) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439662223) (lf 9371909871923351961676) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980582645) (lf 8560181040999756775438) (lf 16980582645) (lf 16980582645))) (node (node (lf 85837127663781805736230924) (lf 5829873768000938803216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015911211163) (lf 7822338308443889827870) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 111055640870945) (lf 8120901705) (lf 8120901705)) (node (lf 17114816731) (lf 1044943972181000212) (lf 17114816731) (lf 17114816731))) (node (node (lf 57727649128485) (lf 9150287705672744402968) (lf 57727649128485) (lf 57727649128485)) (node (lf 1564849) (lf 7527109346167288709164) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 8781397851398063046664) (lf 14967070935) (lf 14967070935)) (node (lf 3162383) (lf 111061680865316) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11476787339) (lf 3227975) (lf 1126007667169984562) (lf 11476787339)) (node (lf 97318524510375) (lf 8043699234030272217112) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 7527172402059630149686) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856929871) (lf 15972810764) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801155093) (lf 3506545) (lf 130857453863016) (lf 46732801155093)) (node (lf 1499191) (lf 9371846795140289593372) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 84664610144268) (lf 7583965257) (lf 7583965257)) (node (lf 1684412239320891446) (lf 84665750994964) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12819095695) (lf 9297870661063897497616) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 7379508369780556333096) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185290) (lf 1044943972181000225) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445872513900345131196) (lf 16375513108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 128104984289445) (lf 9297870665461944008728) (lf 128104984289445) (lf 128104984289445)) (node (lf 112163609419908) (lf 9150539918246993887276) (lf 112163609419908) (lf 112163609419908)) (node (lf 761937) (lf 108860778528776) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 9224137740059081523238) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 11074084997) (lf 3309863) (lf 134151559610406) (lf 11074084997)) (node (lf 837765199746654346) (lf 9297933715856727310360) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57729796874311) (lf 9298122879135705120814) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 84664140333068) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1216014782356914191) (lf 3490127) (lf 1071984262045827122) (lf 1216014782356914191)) (node (lf 1450033) (lf 7379409283991684235292) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815684) (lf 7896107285733515526202) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856946281) (lf 90169483231246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007049) (lf 3391869) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120639541) (lf 6420241643651337650206) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400518164) (lf 1318932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955257345633878072) (lf 93461844148244) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99517145063557) (lf 7600869285471334072336) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 7896161319033439420456) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 639585917232857096) (lf 6241869853) (lf 6241869853)) (node (lf 9445881518900173848766) (lf 1044919782925025306) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 40133852274697) (lf 3195187) (lf 108863060230186) (lf 40133852274697)) (node (lf 59926403915789) (lf 9297969744653746339864) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255283307) (lf 1062934181702746124) (lf 8255283307) (lf 8255283307))) (node (node (lf 7600842271574581174406) (lf 3490145) (lf 129755526299716) (lf 7600842271574581174406)) (node (lf 11879686289) (lf 7527046286976412385308) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300615) (lf 9298113886230101524552) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023669) (lf 9529868302) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 6346364587667236257808) (lf 120409073901723) (lf 120409073901723)) (node (lf 67624193450035) (lf 7379508364282998194206) (lf 67624193450035) (lf 67624193450035)) (node (lf 14967038151) (lf 1062939679260966945) (lf 14967038151) (lf 14967038151)) (node (lf 68727731871803) (lf 135247849472020) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 819750800968704134) (lf 6346382606463792283672) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 516129) (lf 8043591158634331406380) (lf 516129) (lf 516129)) (node (lf 16980353181) (lf 1098953083653881864) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 93469494558756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111941) (lf 3440961) (lf 137450362978346) (lf 110512261111941)) (node (lf 1433647) (lf 8043618169236979400728) (lf 1433647) (lf 1433647)) (node (lf 1486246157188956235) (lf 9371900851529957670964) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13429734148749316948012) (lf 127550328553484) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 936845490254913672) (lf 3195245) (lf 9224444002425929318470) (lf 936845490254913672)) (node (lf 64324987297813) (lf 7527091322972686172188) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781587041621250719886) (lf 9372081009808703979598) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980549813) (lf 8781559984283183562766) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282853224602) (lf 6198817656675055681552) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 855787295844155546) (lf 9298113863140357341214) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384969) (lf 1056818) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 1107994367903711252) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 89464347826477860678582280) (lf 6346391613663047041048) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445588753034933305504) (lf 9297996777246626889772) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 882780298319118344) (lf 14967038159) (lf 14967038159)) (node (lf 3326223) (lf 129753378816036) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13624500363) (lf 3457353) (lf 1071965570347876402) (lf 13624500363)) (node (lf 131403519221927) (lf 9298086838244058185752) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388872717) (lf 9371846809433940754486) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 1126030756914511884) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429708441) (lf 3309941) (lf 134156257230956) (lf 14429708441)) (node (lf 11437512784544570728498) (lf 9298077833243826683932) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14027448521) (lf 107756703195148) (lf 14027448521) (lf 14027448521)) (node (lf 16712130743) (lf 1044919782924828692) (lf 16712130743) (lf 16712130743))) (node (node (lf 270367) (lf 7527028265980833103888) (lf 270367) (lf 270367)) (node (lf 12685107381) (lf 8043591156435308150824) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1062960569982205985) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 1126027458379579412) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160329) (lf 6715371531134182948888) (lf 128105521160329) (lf 128105521160329)) (node (lf 47834058006599) (lf 9298122878036193493036) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 9224281838754483224584) (lf 729121) (lf 729121)) (node (lf 3490077) (lf 11140481062) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 9597689991) (lf 3522857) (lf 9224443984833743274022) (lf 9597689991)) (node (lf 102266259726474) (lf 7527055291976643887128) (lf 102266259726474) (lf 102266259726474)) (node (lf 57729259970569) (lf 7527091336166825705524) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598065704) (lf 108856348934156) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 96216999387275) (lf 3539285) (lf 1126029657402867762) (lf 96216999387275)) (node (lf 7583703087) (lf 7895918118056491204636) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806791) (lf 7896125300132025040954) (lf 61028331806791) (lf 61028331806791)) (node (lf 111225898279994892218925104) (lf 7305658328797149446158) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 3506557) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 134155184308437) (lf 882790193923629082) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775456441) (lf 11408850964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 98967322140804) (lf 7379517363785671557136) (lf 98967322140804) (lf 98967322140804)) (node (lf 8523341855) (lf 9371909852132142661672) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 9076437670186895654920) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 108861986488346) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1188989885655154697) (lf 3473717) (lf 9002902914162754109482) (lf 1188989885655154697)) (node (lf 97318390292645) (lf 7527091320773662916632) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 7822338320538517733428) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960523) (lf 765703198936973324) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361882121) (lf 3195235) (lf 137452107808836) (lf 44531361882121)) (node (lf 16174686353) (lf 6862972507520915324956) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 9371927884122838220872) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 1098956382189010958) (lf 2007157) (lf 2007157))) (node (node (lf 981886983818403978) (lf 7526956208386795044880) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 67623924949035) (lf 7896017198347805163550) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 1125990074983677985) (lf 1777753) (lf 1777753)) (node (lf 13946306041455445884986) (lf 13153894420) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 100067236438150) (lf 6862891440528599253016) (lf 100067236438150) (lf 100067236438150)) (node (lf 466993) (lf 9371756731943835041836) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 9224065665972369047560) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 11006263332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 9224443987032766529578) (lf 110512261243017)) (node (lf 61026049810471) (lf 7822320290746845429784) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410282221707) (lf 9298140896832749518900) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057627309) (lf 135247849472012) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946361877) (lf 3285391) (lf 134153975529546) (lf 1946361877)) (node (lf 93091568025198314593222676) (lf 9371765730346996776988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 9298140914424935563348) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 130851414065166) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572614550798350) (lf 6862900443329807499280) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1126004372998013082) (lf 6715389554328785485864) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885013) (lf 13153894433) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245805) (lf 1062960569982205972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 92919941079177) (lf 7379409281792660979736) (lf 92919941079177) (lf 92919941079177)) (node (lf 178125984563269) (lf 8855337969871575646252) (lf 178125984563269) (lf 178125984563269)) (node (lf 14966972575) (lf 1044909887320375304) (lf 14966972575) (lf 14966972575)) (node (lf 3490065) (lf 137449960325156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217707533) (lf 3195211) (lf 13556596786) (lf 42334217707533)) (node (lf 105015105904783) (lf 9298113859841822457880) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114897932) (lf 9298077847537477845046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521126143666798638) (lf 78068681179150) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117658348617862) (lf 3375481) (lf 135255903092846) (lf 117658348617862)) (node (lf 12819292327) (lf 9298113862040845713436) (lf 12819292327) (lf 12819292327)) (node (lf 16174948557) (lf 127550328414220) (lf 16174948557) (lf 16174948557)) (node (lf 17114783959) (lf 765702099425329172) (lf 17114783959) (lf 17114783959))) (node (node (lf 1319071) (lf 9297915697060171284496) (lf 1319071) (lf 1319071)) (node (lf 12685058221) (lf 7527091329569755938856) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356763) (lf 15838576673) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227999) (lf 1108016358136594452) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8560118009301034123400) (lf 7895963151853741735960) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 118211393167559) (lf 9298276000423524368428) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 134149546344456) (lf 1827033) (lf 1827033)) (node (lf 3440927) (lf 1125991174495420454) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1171591) (lf 3309867) (lf 11408916522) (lf 1171591)) (node (lf 33538124898341) (lf 9297942723055982067736) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485861384) (lf 9297978767246163886132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 129749619998732) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198713999) (lf 3391835) (lf 7453376426261984362564) (lf 113811198713999)) (node (lf 3288670225) (lf 6346436651858344083484) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330891) (lf 7896161328929044070458) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507192074417) (lf 765690005334343694) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87421711769739) (lf 3408255) (lf 87421711769739) (lf 87421711769739)) (node (lf 12416622761) (lf 8043555122140730982430) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 909811792090505242) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 107756703334420) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1324087980348211239) (lf 7822338300747308433424) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 17114325179) (lf 9297942734051098345516) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 74770146295816) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 130852219371546) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454791) (lf 3522871) (lf 8560199070791429079082) (lf 92918464454791)) (node (lf 130304812884139) (lf 8043600154838469885976) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262138234951729288) (lf 9371864822732938641460) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 11140382732) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849055752) (lf 3342691) (lf 129755660517446) (lf 82209907429036952849055752)) (node (lf 3959873587) (lf 7527082315773431414812) (lf 3959873587) (lf 3959873587)) (node (lf 131406606491851) (lf 9298113888429124780108) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727329169461) (lf 8560172033800502018062) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85835946946058649289785356) (lf 8855121781696298680336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94905178124558541550600218) (lf 7527109338470707314718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 1125991174495322145) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140443) (lf 1107993268392067092) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 22542605918217) (lf 7822122132363240767512) (lf 22542605918217) (lf 22542605918217)) (node (lf 1056817) (lf 7896026213243641315372) (lf 1056817) (lf 1056817)) (node (lf 6376054815) (lf 747672308289945608) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 1125990074983792676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7379454317793297612932) (lf 3293509) (lf 1044942872669356082) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 9371846792941266337816) (lf 61026049777679) (lf 61026049777679)) (node (lf 119860459298954) (lf 7527109351664846848054) (lf 119860459298954) (lf 119860459298954)) (node (lf 131957301805228) (lf 13288128524) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 5704491029) (lf 3408241) (lf 8781713139655863271498) (lf 5704491029)) (node (lf 1098981675520925860) (lf 9371783744745506291740) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436465169) (lf 9372081014206750490710) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 8781695092272004923406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14966579355) (lf 7822131135164449013776) (lf 14966579355) (lf 14966579355)) (node (lf 4094124061) (lf 7895981175048344272936) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1107993268392067105) (lf 16711884953) (lf 16711884953)) (node (lf 139104664527037) (lf 1126010965704917012) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101716168335497) (lf 7895918115857467949080) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713432342661) (lf 9371864818334892130348) (lf 112713432342661) (lf 112713432342661)) (node (lf 778321) (lf 1107960283043086344) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 7305676356389798494246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1207006484530069517) (lf 3375437) (lf 1098989367538040882) (lf 1207006484530069517)) (node (lf 131404458746023) (lf 9371909843336049639448) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 9298113876334496874550) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507191861423) (lf 9529622542) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (node (lf 1107989974287311014) (lf 9372080982320913285148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16174948497) (lf 891790796242821134) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371592886) (lf 1125990074983677972) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1351717) (lf 7379472327789397770256) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 7822320299542938452008) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967399051418) (lf 1071984262045827105) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 115457138711701987074490430) (lf 8707601877799440515098) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1342104577880981547) (lf 6715389545532692463640) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 113263121064070) (lf 9297969756748374245422) (lf 113263121064070) (lf 113263121064070)) (node (lf 1777873) (lf 9224434961141814099976) (lf 1777873) (lf 1777873)) (node (lf 3178789) (lf 9224263840848648126502) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1138821) (lf 3162407) (lf 127554489745446) (lf 1138821)) (node (lf 102816082665643) (lf 7895981166252251250712) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964805) (lf 8043735274921919152174) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 9529573388) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863553039) (lf 3359055) (lf 16375513138) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 6346391615862070296604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027697860) (lf 9371927874227233570870) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1144046262788145326) (lf 1107963581577723918) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12416393353) (lf 3309947) (lf 12416393353) (lf 12416393353)) (node (lf 8120639543) (lf 7895963155152276619294) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230532) (lf 107756703195156) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955258445950943320) (lf 1044926379994693652) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 160532187676709) (lf 9297933711458680799248) (lf 160532187676709) (lf 160532187676709)) (node (lf 4228341791) (lf 7896125290236420390952) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 74770146230280) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099734106302) (lf 8707628899397204787226) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13356032135) (lf 3506477) (lf 7453367404769078444074) (lf 13356032135)) (node (lf 59926403964941) (lf 7822230218754297856024) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 9297996781644673400884) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355079848104) (lf 84665750994956) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 6420178585566483398790) (lf 3408225) (lf 8560199085085080240196) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 6641602571436743295004) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465414) (lf 9371927876426256826426) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107209818288) (lf 882783596854001678) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120409073885339) (lf 5756068777307456864272) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 7527055295275178770462) (lf 16711622809) (lf 16711622809)) (node (lf 14564384967) (lf 882795691481792545) (lf 14564384967) (lf 14564384967)) (node (lf 69827377979483) (lf 129749620244500) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 96218610196615) (lf 9371900831738748370960) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325167) (lf 7600869300864496861228) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 1044909887320129544) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 91270471270436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3350935) (lf 130853293113386) (lf 110510650499205)) (node (lf 1062952877965025450) (lf 7600896311467144855576) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 58829174317131) (lf 7896161325630509187124) (lf 58829174317131) (lf 58829174317131)) (node (lf 68726792233005) (lf 108856349179916) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936836693155233928) (lf 3342697) (lf 8781695123058330501190) (lf 936836693155233928)) (node (lf 29140480991253) (lf 9371756723147742019612) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532684431) (lf 9298140910026889052236) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114389) (lf 9224263827654508593166) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730843) (lf 7379400270195359711248) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001528610987) (lf 7896125284738862252062) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 111059332055090) (lf 5973286937) (lf 5973286937)) (node (lf 17114816699) (lf 1062958370958917652) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112224777) (lf 9297861658262689251352) (lf 57727112224777) (lf 57727112224777)) (node (lf 1548473) (lf 7896044227642150830124) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 765686706799460360) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 8781559996377811468324) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13624270987) (lf 3293511) (lf 909835981346619442) (lf 13624270987)) (node (lf 97318524510351) (lf 9298077831044803428376) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 7896107283534492270646) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929839) (lf 16375513100) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801187861) (lf 3539313) (lf 135255500439656) (lf 46732801187861)) (node (lf 34638307680295) (lf 7822338307344378200092) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436416017) (lf 90162369667084) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537855774774) (lf 882790193923571732) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14966579343) (lf 6641584550441164013584) (lf 14966579343) (lf 14966579343)) (node (lf 4094009373) (lf 7527082322370501181480) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185242) (lf 1062958370958917665) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 9445872513900345000124) (lf 16509747220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101716168319113) (lf 9371657641756916432920) (lf 101716168319113) (lf 101716168319113)) (node (lf 116561655931012) (lf 9298113870836938735660) (lf 116561655931012) (lf 116561655931012)) (node (lf 1056861) (lf 111059801817096) (lf 1056861) (lf 1056861)) (node (lf 3391773) (lf 882796790993535014) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 13221568645) (lf 3326247) (lf 137450094542886) (lf 13221568645)) (node (lf 102266259734699) (lf 6641611576436974796824) (lf 102266259734699) (lf 102266259734699)) (node (lf 57729259986953) (lf 9298140893534214635566) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098120) (lf 91262015406092) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1216014783430656015) (lf 3391829) (lf 1126027458379579442) (lf 1216014783430656015)) (node (lf 3288719405) (lf 7526983236581629083676) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 9298059835337991585850) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991999184976) (lf 6272640660667535507470) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 972878685320454280) (lf 3416479) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825541145) (lf 6641602572536254922782) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 1056788) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554793) (lf 882798990016725012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810742502202318980) (lf 7822230214356251344912) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8523341879) (lf 8043735271623384268840) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 7231763262812585050120) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 1062934181702942746) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 8560181056392919564330) (lf 40134926016521)) (node (lf 90673421238059478307651620) (lf 9371756720948718764056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 8043681235024925491252) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 747687700647411724) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 130855037943876) (lf 7600842271574514024582)) (node (lf 16174686381) (lf 7822194192156302082076) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967755) (lf 9371900862525073948744) (lf 131405666967755) (lf 131405666967755)) (node (lf 2056437) (lf 1044913185855258638) (lf 2056437) (lf 2056437))) (node (node (lf 837756402579759242) (lf 6420151563962208682000) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 34638576050203) (lf 7527082316872943042590) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716439) (lf 1071946878649925665) (lf 16577716439) (lf 16577716439)) (node (lf 69827243630651) (lf 137447141163028) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 100067236446375) (lf 6420169582758764707864) (lf 100067236446375) (lf 100067236446375)) (node (lf 499769) (lf 8855247897879028072492) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 1107960283042840584) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 882795691481907236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001391241) (lf 3473729) (lf 9224416965435002257450) (lf 92919001391241)) (node (lf 26941189349415) (lf 9297996766251510611992) (lf 26941189349415) (lf 26941189349415)) (node (lf 1486246157188972619) (lf 8043744285419708792884) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429788191944845393964) (lf 129749620244492) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 221205) (lf 3244397) (lf 127556905664586) (lf 221205)) (node (lf 93089501971846011145191444) (lf 7822239228152575868956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092566125297806) (lf 8043744303011894837332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028053) (lf 9224281842053018107918) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120958896832669) (lf 6346391609265000529936) (lf 120958896832669) (lf 120958896832669)) (node (lf 1126004373065261226) (lf 9371900839435329765406) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885015) (lf 2105394) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 1126008766681628692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89464347826477860678565896) (lf 6420178589958019465240) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1613893) (lf 9371783753541599313964) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 891787497708077064) (lf 17114587351) (lf 17114587351)) (node (lf 3408145) (lf 130852890460196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 909820593553129611) (lf 3490121) (lf 1098987168514752562) (lf 909820593553129611)) (node (lf 105015105904807) (lf 9371873814539030609944) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551661581) (lf 7600977392753112088630) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 693632409685622798) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14429905049) (lf 3211639) (lf 135255768875116) (lf 14429905049)) (node (lf 11437512784544570728486) (lf 9371864809538799108124) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948559) (lf 107760797122572) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 1062934181702746132) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270365) (lf 7822176171160722800656) (lf 270365) (lf 270365)) (node (lf 12685107373) (lf 9371756729744811786280) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 1071967769371164705) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243729007) (lf 1071986461069115412) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8560118009301034123428) (lf 6862945483724127797272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 179225630408775) (lf 9371909854331165917228) (lf 179225630408775) (lf 179225630408775)) (node (lf 663585) (lf 127552476479496) (lf 663585) (lf 663585)) (node (lf 3522845) (lf 1044926379994791974) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1122439) (lf 3162411) (lf 882798990016790570) (lf 1122439)) (node (lf 1417261) (lf 7822203197156533583896) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 7600878312461798129716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196226605859799080) (lf 111055640625164) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 113809185431691) (lf 3359063) (lf 1099009158747635762) (lf 113809185431691)) (node (lf 3288703017) (lf 8855148809891132719132) (lf 3288703017) (lf 3288703017)) (node (lf 44535523106831) (lf 9298077849736501100602) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107241) (lf 7453232281387094294542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959660571) (lf 3539325) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 7600833264370896437278) (lf 12416639145) (lf 12416639145)) (node (lf 134154915848388) (lf 882790198017556506) (lf 134154915848388) (lf 134154915848388)) (node (lf 136905641238745) (lf 1062942977795899412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 98967590576260) (lf 7527091316375616405520) (lf 98967590576260) (lf 98967590576260)) (node (lf 12819325111) (lf 9371927866530652176424) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 738665108095533064) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 111061009776666) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188989886728896521) (lf 3506485) (lf 9076689890457726533674) (lf 1188989886728896521)) (node (lf 130304007577771) (lf 7600878297068635340824) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 7896125296833490157620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 91262820859916) (lf 7449960491) (lf 7449960491))) (node (node (lf 82209907356971112272592904) (lf 3228003) (lf 111063962566726) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 6715425576528734748700) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439695047) (lf 9372081006510169096264) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867093) (lf 1107963581577969678) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981886983952621706) (lf 7822104113566684741648) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 67623924949019) (lf 8043591150937750011934) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 882796790993436705) (lf 5973401685) (lf 5973401685)) (node (lf 13946297033705294348346) (lf 1044942872669356052) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1384489) (lf 7379400274593406222360) (lf 1384489) (lf 1384489)) (node (lf 466977) (lf 7379517379178834346028) (lf 466977) (lf 466977)) (node (lf 6376087583) (lf 738665109035188232) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 1044925280483164196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 6198790635083801870468) (lf 3178821) (lf 891820483057057842) (lf 6198790635083801870468)) (node (lf 34637770743823) (lf 7896107267041817853976) (lf 34637770743823) (lf 34637770743823)) (node (lf 119860593524939) (lf 9371927873127721943092) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104127393965) (lf 137447141163020) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3556974613) (lf 3309935) (lf 137452510462026) (lf 3556974613)) (node (lf 134702591025317) (lf 7379535384781250838556) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465229) (lf 9371927890719907987540) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982617780) (lf 134149948997646) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10551960982613844549646) (lf 7379409277394614468624) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548349) (lf 7379472340983537303592) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 13154394180) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180253) (lf 1071967769371164692) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 128104447402149) (lf 7526983234382605828120) (lf 128104447402149) (lf 128104447402149)) (node (lf 178126521434181) (lf 9150485875051465343020) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587295) (lf 1062924286098292744) (lf 17114587295) (lf 17114587295)) (node (lf 3522833) (lf 9224443983734231646244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 1044946171204288562) (lf 42334217805837)) (node (lf 131404458746027) (lf 9371900836136794882072) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912724082885) (lf 9371864823832450269238) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538449985582) (lf 882783596853755918) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117659959279768) (lf 3408249) (lf 137454926381166) (lf 117659959279768)) (node (lf 135802505322663) (lf 9371900838335818137628) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432081) (lf 129749620105228) (lf 14027432081) (lf 14027432081)) (node (lf 17114783927) (lf 891802890870751252) (lf 17114783927) (lf 17114783927))) (node (node (lf 1319069) (lf 9371702673355143708688) (lf 1319069) (lf 1319069)) (node (lf 12685058205) (lf 7822239234749645635624) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 16375513121) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975227967) (lf 1126035154961088532) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8560118009301034107016) (lf 9371702677753190219800) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113812943986823) (lf 7527082325669036064814) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827025) (lf 135249057988616) (lf 1827025) (lf 1827025)) (node (lf 3473695) (lf 107763280150566) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 11208351879) (lf 3326251) (lf 1062942977795964970) (lf 11208351879)) (node (lf 24741897609229) (lf 6715425574329711493144) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 9371765743541136310324) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 130849265844236) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911371) (lf 3490139) (lf 108864805060676) (lf 96217938911371)) (node (lf 7583703081) (lf 6641584557038233780252) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 8043735281518988918842) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057856721) (lf 7231889366900686536718) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 8855211861385427648542) (lf 12416622745) (lf 12416622745)) (node (lf 1540282755513507910) (lf 909811795781828634) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 9445854497302812229816) (lf 108856349179924) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 161631296618535) (lf 8043699229632225706000) (lf 161631296618535) (lf 161631296618535)) (node (lf 12819292335) (lf 6715425585324827770924) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 882780298318872584) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 135250265948186) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 3359035) (lf 8781559999676346351658) (lf 110510650499207)) (node (lf 130304007577765) (lf 9297978751853001097240) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 7822347327737772490804) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 109412288176133265261412394) (lf 1125991174495322124) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 97316511015049) (lf 3178857) (lf 130855172161606) (lf 97316511015049)) (node (lf 1378133375436881971) (lf 7822230220953321111580) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439694991) (lf 9371900864724097204300) (lf 122609439694991) (lf 122609439694991)) (node (lf 1675407239156768852) (lf 8781532962685419290638) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 85837127537679366701088780) (lf 9150269686876188377104) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 7822257243650597011486) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 11408850977) (lf 5973385289) (lf 5973385289)) (node (lf 16980599003) (lf 1126007667169984532) (lf 16980599003) (lf 16980599003))) (node (node (lf 57727112241189) (lf 7895909108658213191704) (lf 57727112241189) (lf 57727112241189)) (node (lf 96718788214909369626001440) (lf 8043600165833586163756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 7453232278088559411208) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 107763145932836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454317793767399558) (lf 3342661) (lf 1062957271447273522) (lf 7379454317793767399558)) (node (lf 91277957943850287122169894) (lf 7600977376260437671960) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119860593516682) (lf 7822257256844736544822) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554371571884) (lf 13556596748) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 5704687637) (lf 3441009) (lf 9224434997425697816650) (lf 5704687637)) (node (lf 134153036562613) (lf 7822320292945868685340) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436448841) (lf 9372081016405773746266) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 9076842997451894620174) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 105014032031887) (lf 7895918111459421437968) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107771) (lf 8855211866882985787432) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 1126007667169984545) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139104664395965) (lf 15570108436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128105521160359) (lf 8043492068447412797464) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747289221) (lf 8043708252224643252268) (lf 117111747289221) (lf 117111747289221)) (node (lf 1056863) (lf 1125974681821003784) (lf 1056863) (lf 1056863)) (node (lf 3473689) (lf 93469628776486) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1207006484530167821) (lf 3391821) (lf 1126010965704917042) (lf 1207006484530167821)) (node (lf 131403384938639) (lf 9298140881439586730008) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629963) (lf 9371900852629469298742) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203773255855) (lf 1044913185855012878) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330573015638421438472) (lf 3506553) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1515577) (lf 6420223629252828135454) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 9530515470) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 882796790993436692) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 7895981161854204739600) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 7896107275837910876200) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 1071986461069115425) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889967) (lf 91269800181786) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10994736881380318609451) (lf 7379472332187444281368) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 117661167575174) (lf 7822257252446690033710) (lf 117661167575174) (lf 117661167575174)) (node (lf 1777825) (lf 9224443968341068857352) (lf 1777825) (lf 1777825)) (node (lf 3195173) (lf 111061815083046) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1138823) (lf 3211559) (lf 129753513033766) (lf 1138823)) (node (lf 96218878664843) (lf 8043555118842196099096) (lf 96218878664843) (lf 96218878664843)) (node (lf 57729259987013) (lf 9298113871936450363438) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 1044913185854963724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 3440975) (lf 16509747250) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 6420178592157042720796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472298815690) (lf 9372080996614564446262) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139654017433774) (lf 1125977980355641358) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 14563877001) (lf 3342715) (lf 14563877001) (lf 14563877001)) (node (lf 3825639465) (lf 8043537107742221467678) (lf 3825639465) (lf 3825639465)) (node (lf 12544200349672429617172) (lf 108856349040660) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 113643749955258445950812216) (lf 1062940778772611092) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99517413531813) (lf 7379508356586416799760) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 8043699242826365239336) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 9126903816) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 909811792090644506) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3359023) (lf 107763548586026) (lf 1122313)) (node (lf 26941055082509) (lf 7896017195049270280216) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 9371783757939645825076) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621220008) (lf 10334978060) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7600770206283894702214) (lf 3440993) (lf 9224281871739832057924) (lf 7600770206283894702214)) (node (lf 16174686383) (lf 6715389547731715719196) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644900102929465358) (lf 7896161336625625464904) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464106941382832) (lf 891790796242960398) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102815008776331) (lf 5829855753602429288464) (lf 102815008776331) (lf 102815008776331)) (node (lf 1531963) (lf 7822203200455068467230) (lf 1531963) (lf 1531963)) (node (lf 16577667287) (lf 891802890870751265) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979451) (lf 130849266090004) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 100616656707719) (lf 5829873772398985314328) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325151) (lf 7822230229749414133804) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 1062924286098046984) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 8781397866791225835556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001325701) (lf 3375425) (lf 134151828045866) (lf 92919001325701)) (node (lf 1062952877763674276) (lf 7822257240352062128152) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1486237360290627659) (lf 8043735278220454035508) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 13429788193594314408012) (lf 111055640870924) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 936845490254913678) (lf 3359083) (lf 9224416980828165046342) (lf 936845490254913678)) (node (lf 64324987412517) (lf 6863008536317934354460) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297862) (lf 9372081008709192351820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114357) (lf 111060204470286) (lf 16712114357) (lf 16712114357))) (node (node (lf 103364831715482) (lf 7526974222785304559632) (lf 103364831715482) (lf 103364831715482)) (node (lf 138001528610971) (lf 9298077834343338311710) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 409633) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 1071965570347876372) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 57728185999369) (lf 9371648634557661675544) (lf 57728185999369) (lf 57728185999369)) (node (lf 1548465) (lf 8043618180232095678508) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 93467615510536) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 9224281854147646013476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11476885643) (lf 3342663) (lf 13288128562) (lf 11476885643)) (node (lf 131403519221931) (lf 9371864807339775852568) (lf 131403519221931) (lf 131403519221931)) (node (lf 59929625469003) (lf 8043681236124437119030) (lf 59929625469003) (lf 59929625469003)) (node (lf 69826572574799) (lf 16509747212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562887) (lf 3178869) (lf 137454523727976) (lf 10671562887)) (node (lf 65424633258023) (lf 7896125283639350624284) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965201) (lf 3355713548) (lf 7583965201) (lf 7583965201)) (node (lf 17114800375) (lf 891797393312530452) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843104910) (lf 6862945479326081286160) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389107757) (lf 7822230227550390878248) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 1071965570347876385) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 16778215444) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128105521160357) (lf 6346436649659320827928) (lf 128105521160357) (lf 128105521160357)) (node (lf 116561924366468) (lf 9371900847131911159852) (lf 116561924366468) (lf 116561924366468)) (node (lf 761889) (lf 8707773004689676255240) (lf 761889) (lf 761889)) (node (lf 3440925) (lf 891803990382493734) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13221798021) (lf 3408169) (lf 9224416963235979001894) (lf 13221798021)) (node (lf 95669055742090) (lf 6862972505321892069400) (lf 95669055742090) (lf 95669055742090)) (node (lf 57729796874309) (lf 6863008549512073887796) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621361844068098088) (lf 3355607052) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1216014783430770703) (lf 3424597) (lf 1071986461069115442) (lf 1216014783430770703)) (node (lf 3288719401) (lf 7600770212876601507868) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139655) (lf 9371846811632964010042) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991998988336) (lf 747675606824828942) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 6862963501421172195358) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 2105364) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554777) (lf 891806189405683732) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98967590600869) (lf 8043591143241168617488) (lf 98967590600869) (lf 98967590600869)) (node (lf 4228243487) (lf 9371900844932887904296) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 78074452492296) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 1125984577425653786) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 8707755008982864412714) (lf 40134926082057)) (node (lf 90673421238059478307651596) (lf 6863008534118911098904) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906181) (lf 9298059832039456702516) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 11006148620) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3539297) (lf 134153572876356) (lf 1187857)) (node (lf 11879653521) (lf 7895981168451274506268) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300559) (lf 9298122893429356281928) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056439) (lf 1062927584633176078) (lf 2056439) (lf 2056439))) (node (node (lf 981871590655615114) (lf 6641512492847125954576) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 67624193450027) (lf 7600869293167915466782) (lf 67624193450027) (lf 67624193450027)) (node (lf 16577650887) (lf 1098968476816801825) (lf 16577650887) (lf 16577650887)) (node (lf 69827243499579) (lf 891820483057057812) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 95668787273862) (lf 6641530511643681980440) (lf 95668787273862) (lf 95668787273862)) (node (lf 499761) (lf 9150395803058917769260) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 6125012661583527231496) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 891802890870865956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187435657) (lf 3506497) (lf 8781713122063677227050) (lf 110511187435657)) (node (lf 61026184060971) (lf 9371783742546483036184) (lf 61026184060971) (lf 61026184060971)) (node (lf 120410416455883) (lf 9298122882434240004148) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 130849266089996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 417813) (lf 3211631) (lf 129755928952906) (lf 417813)) (node (lf 93091568025198314593337380) (lf 7896026204447548293148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092566125265038) (lf 9298122900026426048596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028021) (lf 127552879132686) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 6420178585559972954128) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261210) (lf 9371927861033094037534) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 135247849472033) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 13556596756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97318121824421) (lf 6641539518842936737816) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412161093) (lf 7896107278036934131756) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 909801896485994504) (lf 14967038111) (lf 14967038111)) (node (lf 3440913) (lf 134151425392676) (lf 3440913) (lf 3440913)))) (node (node (node (lf 24740957921293) (lf 3539273) (lf 1107994367903711282) (lf 24740957921293)) (node (lf 96218744414351) (lf 7896161310237346398232) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 7822338321638029361206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584177088541573198) (lf 747675606019375118) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14429905055) (lf 3252619) (lf 137454792163436) (lf 14429905055)) (node (lf 12416639143) (lf 7896161312436369653788) (lf 12416639143) (lf 12416639143)) (node (lf 14027448465) (lf 108856349040652) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 1071941381091704852) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270361) (lf 8043537100045640073232) (lf 270361) (lf 270361)) (node (lf 12685107357) (lf 6863008542915004121128) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 1098989367538040865) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243728991) (lf 1126029657402867732) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 8560081976655523119240) (lf 7527028270378879615000) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 179226167279687) (lf 8855419034664868462636) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 129751499767816) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359007) (lf 1062940778772709414) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 11208302727) (lf 3195179) (lf 891806189405749290) (lf 11208302727)) (node (lf 26941055131685) (lf 7895990173451506008088) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 7822239241346715402292) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803273) (lf 163852) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 3424599) (lf 1126030756914511922) (lf 96217938927759)) (node (lf 3288702993) (lf 9150296715071022415900) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556295) (lf 9371864826031473524794) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107217) (lf 91268994875406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639129) (lf 7822194193255813709854) (lf 12416639129) (lf 12416639129)) (node (lf 134155184283844) (lf 891797393312587802) (lf 134155184283844) (lf 134155184283844)) (node (lf 136905641238713) (lf 1071950177184858132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368103) (lf 7822320286348798918672) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 6641611587432091074604) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 747672307484491784) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 127553684439066) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989886728962057) (lf 3359031) (lf 9224263843047671382058) (lf 1188989886728962057)) (node (lf 103915460059301) (lf 7822239225953552613400) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 8043699249423435006004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255266891) (lf 882796790993436684) (lf 8255266891) (lf 8255266891))) (node (node (lf 82209907429036952849072140) (lf 3260771) (lf 8560199086184591867974) (lf 82209907429036952849072140)) (node (lf 3691421747) (lf 6862999529118679597084) (lf 3691421747) (lf 3691421747)) (node (lf 131405532717255) (lf 7896161338824648720460) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 1125977980355887118) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 7895891089861657165840) (lf 1286173) (lf 1286173)) (node (lf 67623924883483) (lf 7527091324072197799966) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 1062940778772611105) (lf 5973401673) (lf 5973401673)) (node (lf 13946306040904549089338) (lf 1062957271447273492) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 26940786663461) (lf 7526974227183351070744) (lf 26940786663461) (lf 26940786663461)) (node (lf 1056825) (lf 7527091331768779194412) (lf 1056825) (lf 1056825)) (node (lf 6376054863) (lf 90169080578056) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 1071946878650040356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7379382255801213173892) (lf 3195205) (lf 909834881834975282) (lf 7379382255801213173892)) (node (lf 61027123585067) (lf 8043681219631762702360) (lf 61027123585067) (lf 61027123585067)) (node (lf 981897982156300426) (lf 9372080995515052818484) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 138554573168844) (lf 13153894412) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 5704458261) (lf 3342703) (lf 8781695125257353756746) (lf 5704458261)) (node (lf 134702859460773) (lf 7822257242551085383708) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465225) (lf 9372081013107238862932) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 135249460641806) (lf 2023543) (lf 2023543))) (node (node (lf 10671579279) (lf 7526983229984559317008) (lf 10671579279) (lf 10671579279)) (node (lf 4094124085) (lf 7527046293573482151976) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1062957271447273505) (lf 16711885001) (lf 16711885001)) (node (lf 139105067180221) (lf 1098989367538040852) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 97318121824393) (lf 7600770210677578252312) (lf 97318121824393) (lf 97318121824393)) (node (lf 178126521466949) (lf 9371846803936382615596) (lf 178126521466949) (lf 178126521466949)) (node (lf 778333) (lf 1071931485487251464) (lf 778333) (lf 778333)) (node (lf 3375385) (lf 765703199473877030) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1206988891270283277) (lf 3293515) (lf 1062960569982206002) (lf 1206988891270283277)) (node (lf 131403384971407) (lf 8043744270026546003992) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 9298086854736732602422) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735759) (lf 891790796242714638) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117659959230598) (lf 3424633) (lf 137455329034356) (lf 117659959230598)) (node (lf 16577454263) (lf 9298122869240100470812) (lf 16577454263) (lf 16577454263)) (node (lf 16174948553) (lf 130849265950732) (lf 16174948553) (lf 16174948553)) (node (lf 16577650871) (lf 11006148628) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319065) (lf 6641602564839673528336) (lf 1319065) (lf 1319065)) (node (lf 16980091061) (lf 7896026211044618059816) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051466) (lf 16509837430) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 115457138711704186634616894) (lf 6272631660065350516762) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1400875) (lf 6420241640352802766872) (lf 1400875) (lf 1400875)) (node (lf 117661570236615) (lf 7896017207143898185774) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810649) (lf 137448081276936) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 8560172046994641551398) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 13355835527) (lf 3391789) (lf 1071950177184923690) (lf 13355835527)) (node (lf 59926403964965) (lf 6862999526919656341528) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 7379535397975390371892) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355549880520) (lf 135247849226252) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 113810124955787) (lf 3539291) (lf 8781541999571487998020) (lf 113810124955787)) (node (lf 7583703057) (lf 7527028272577902870556) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330887) (lf 9298113878533520130106) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057856689) (lf 7305676343195658960910) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120407194837147) (lf 3473791) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 9297933719155262193694) (lf 16711622837) (lf 16711622837)) (node (lf 1540295950055702615) (lf 1044919782924886042) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 9445854497302006923448) (lf 111055640870932) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 161631833489447) (lf 7896161305839299887120) (lf 161631833489447) (lf 161631833489447)) (node (lf 12819292319) (lf 6862999537914772619308) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 891787497707831304) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 137449289236506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187370119) (lf 3391803) (lf 9224281857446180896810) (lf 110511187370119)) (node (lf 130304812884133) (lf 9371765728147973521432) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 7896134304032744914996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 93461844148236) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 3211625) (lf 134153707094086) (lf 114908697059465)) (node (lf 1482805) (lf 7896017197248293535772) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 8043744298613848326220) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675405039931916340) (lf 9224254820455253835790) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 85837127663781805736280084) (lf 9297843639466133225488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 9371783745845017919518) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 107756703334433) (lf 8120901717) (lf 8120901717)) (node (lf 16980598971) (lf 909835981346619412) (lf 16980598971) (lf 16980598971))) (node (node (lf 31338833174537) (lf 8043483061248158040088) (lf 31338833174537) (lf 31338833174537)) (node (lf 1564861) (lf 9371765739143089799212) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 91268592222216) (lf 6375989279) (lf 6375989279)) (node (lf 3293453) (lf 108862657576996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379454317793767399556) (lf 3162439) (lf 1071964470836232242) (lf 7379454317793767399556)) (node (lf 91277957943850287122169870) (lf 7822338305145354944536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 7896044233139708969014) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 15570108428) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 29139004497941) (lf 3457393) (lf 9224444004624952574026) (lf 29139004497941)) (node (lf 134152768102564) (lf 7896107269240841109532) (lf 134152768102564) (lf 134152768102564)) (node (lf 7583965261) (lf 74775447896072) (lf 7583965261) (lf 7583965261)) (node (lf 69826975031351) (lf 8781713106670514438158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 122606218076303) (lf 8043492064049366286352) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094074925) (lf 9371720700947792756776) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 909835981346619425) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 15838576660) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 128104447402121) (lf 8855148807692109463576) (lf 128104447402121) (lf 128104447402121)) (node (lf 116561924391109) (lf 7896161321232462676012) (lf 116561924391109) (lf 116561924391109)) (node (lf 778273) (lf 7453367386077380771848) (lf 778273) (lf 778273)) (node (lf 3490073) (lf 8560054953404329705510) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1171471) (lf 3457357) (lf 15570108466) (lf 1171471)) (node (lf 131404458745999) (lf 9371927857734559154200) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 8043744286519220420662) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654084813006) (lf 1062927584632930318) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 10330573028833030774804) (lf 3187075) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 3825655861) (lf 6862945487022662680606) (lf 3825655861) (lf 3825655861)) (node (lf 64327403610181) (lf 1062927584633036814) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393833) (lf 891803990382395412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1315079681447624741) (lf 8043555114444149587984) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 1126020867820175514) (lf 1126029657402867745) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 140204578824415) (lf 8707610884998695272474) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1342130966160048171) (lf 7527046284777389129752) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 117661570228358) (lf 7822338317239982850094) (lf 117661570228358) (lf 117661570228358)) (node (lf 9445732885817342951584) (lf 78066667864076) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3227941) (lf 8707773021182350671910) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 9262121092) (lf 3227943) (lf 130853024677926) (lf 9262121092)) (node (lf 102816082649227) (lf 8855211858086892765208) (lf 102816082649227) (lf 102816082649227)) (node (lf 40136939708425) (lf 9371900848231422787630) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 1071934784021839884) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1215997190170869775) (lf 3457359) (lf 16778215474) (lf 1215997190170869775)) (node (lf 8781505959233624260750) (lf 6641539521041959993372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 7822320309438543102010) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 84671925010446) (lf 1974385) (lf 1974385))) (node (node (lf 14564139161) (lf 3375485) (lf 14564139161) (lf 14564139161)) (node (lf 3825639449) (lf 9297915704756752678942) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230484) (lf 270356) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955258445145505848) (lf 1125991174495322132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 95119098552453) (lf 7527082309176361648144) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 9371864816135868874792) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 1044909887320064008) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099197104318) (lf 10335174682) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 22541666230281) (lf 3506479) (lf 9224254835848416624682) (lf 22541666230281)) (node (lf 33538124849165) (lf 8043591147639215128600) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502125705) (lf 7822320306140008218676) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 1044919782924828684) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 127556503011396) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 7379472334386467536924) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929432590) (lf 8043735289215570313288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818463007429755056) (lf 909805195020877838) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120407194820747) (lf 6198790635077291409424) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638576115755) (lf 6862999530218191224862) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653068487) (lf 11006148641) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732002875) (lf 134148203626516) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 100617059360903) (lf 6198808653873847435288) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371806279240076607646) (lf 7896017206044386557996) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 1071931485487005704) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 765702099962249252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370117) (lf 3408193) (lf 135251339690026) (lf 110511187370117)) (node (lf 1062952877965025444) (lf 7896044216647034552344) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1486246156383649867) (lf 9298113875234985246772) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13429788193594314407980) (lf 409612) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7674638256168252850312) (lf 3178861) (lf 8781713137456840015942) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 7379517370382741323804) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 9298122896727891165262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549845) (lf 8560199055398266290190) (lf 16980549845) (lf 16980549845))) (node (node (lf 120957017759898) (lf 7822122127965194256400) (lf 120957017759898) (lf 120957017759898)) (node (lf 138001260044443) (lf 7896161313535881281566) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384981) (lf 1318962) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 1098987168514752532) (lf 2072701) (lf 2072701))) (node (node (lf 89462576903014139050622984) (lf 6198817661073102192664) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1515697) (lf 8855274919476792344620) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 8560054936911655288840) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 127554355527716) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13624369291) (lf 3424585) (lf 1044943972181000242) (lf 13624369291)) (node (lf 97318524477583) (lf 7896134288639582126104) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710733) (lf 9298059833138968330294) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 16778215436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282224793) (lf 3277173) (lf 130857722298476) (lf 12282224793)) (node (lf 93696104730989123407855654) (lf 8043699236229295472668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027448525) (lf 8657453068) (lf 14027448525) (lf 14027448525)) (node (lf 16712130775) (lf 10334978068) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 7379454313390888255504) (lf 1318945) (lf 1318945)) (node (lf 8389107741) (lf 7896017203845363302440) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 13556596769) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872510601273245884) (lf 1108013059601661972) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128104447385737) (lf 6641584554839210524696) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 8043744281021662281772) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 8781559980984648679432) (lf 729169) (lf 729169)) (node (lf 3473693) (lf 909818389160411174) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 107763146489989) (lf 3424553) (lf 8781713119864653971494) (lf 107763146489989)) (node (lf 102266125508746) (lf 7379481339386699038744) (lf 102266125508746) (lf 102266125508746)) (node (lf 44535120437257) (lf 7379517383576880857140) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551554600) (lf 107756703088652) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 87420906365067) (lf 3490133) (lf 1108015258624950322) (lf 87420906365067)) (node (lf 3288719377) (lf 7822131141761518780444) (lf 3288719377) (lf 3288719377)) (node (lf 61028331806795) (lf 7822338323837052616762) (lf 61028331806795) (lf 61028331806795)) (node (lf 111225898279995991730552880) (lf 7231871352502177021966) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 3473789) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 7379472335485979164702) (lf 8120639513) (lf 8120639513)) (node (lf 120960776315076) (lf 127550328414228) (lf 120960776315076) (lf 120960776315076)) (node (lf 136905775456473) (lf 909820588183601172) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 94569275629700) (lf 9371756716550672252944) (lf 94569275629700) (lf 94569275629700)) (node (lf 8523341871) (lf 8043744278822639026216) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 8781289765007005958152) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 107762474844186) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1188972293469110281) (lf 3424565) (lf 8781541985277836836906) (lf 1188972293469110281)) (node (lf 90673421238059478307602444) (lf 7379517368183718068248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 9371846808334429126708) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 1044925280483049484) (lf 8255299691) (lf 8255299691))) (node (node (lf 9346855575561) (lf 3162467) (lf 135253084520516) (lf 9346855575561)) (node (lf 16174686377) (lf 9371720694350722990108) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967751) (lf 9371909869724328706120) (lf 131405666967751) (lf 131405666967751)) (node (lf 16779231476) (lf 1071934784022134798) (lf 16779231476) (lf 16779231476))) (node (node (lf 981886983952629915) (lf 6862873421732043227152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32439015923739) (lf 7822230222052832739358) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568621101254) (lf 1107975676205760545) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 67627146502203) (lf 909834881834975252) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 100066833784966) (lf 6715317487938654404632) (lf 100066833784966) (lf 100066833784966)) (node (lf 499745) (lf 9297969755648862617644) (lf 499745) (lf 499745)) (node (lf 6376087631) (lf 84671522357256) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 909817289648783396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261177481) (lf 3522881) (lf 9224434979833511772202) (lf 110512261177481)) (node (lf 25841409253391) (lf 7527172385566955733016) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813212455051) (lf 9371909858729212428340) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091565) (lf 134148203626508) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 417819) (lf 3244399) (lf 130855440597066) (lf 417819)) (node (lf 93091568025198314593337364) (lf 9297978754052024352796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092016033906830) (lf 9371909876321398472788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641074869) (lf 129751902421006) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613844549658) (lf 6641539514444890226704) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1126003273486385306) (lf 6641602578033813061672) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564368585) (lf 909834881834975265) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792886373586534460) (lf 1044946171204288532) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101716168335525) (lf 6862900447727854010392) (lf 101716168335525) (lf 101716168335525)) (node (lf 1459212463857270853) (lf 8043681230626878980140) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 9127215112) (lf 17114587343) (lf 17114587343)) (node (lf 3457297) (lf 135250937036836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42333143965709) (lf 3162443) (lf 1126008766681628722) (lf 42333143965709)) (node (lf 131403384971431) (lf 8043735262827291246616) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 7896125297933001785398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584177088541573166) (lf 765690004797292558) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 100066162573446) (lf 3277175) (lf 134156391448686) (lf 100066162573446)) (node (lf 135802102669479) (lf 8043735265026314502172) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432137) (lf 270348) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 747687700647411732) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270353) (lf 8855193839290336739344) (lf 270353) (lf 270353)) (node (lf 16980091067) (lf 7379517376979811090472) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 15570108449) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243663455) (lf 1099009158747635732) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8560118005452542083208) (lf 7822176175558769311768) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 179226167328839) (lf 9298140892434703007788) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 130851011411976) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 1071947978161668134) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13355786375) (lf 3244331) (lf 909820588183666730) (lf 13355786375)) (node (lf 59926672416811) (lf 8043564126041450856472) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877768) (lf 7896026217641687826484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803241) (lf 127550328307724) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 3359067) (lf 1126034055449444402) (lf 113810124972175)) (node (lf 7583703085) (lf 9371657643955939688476) (lf 7583703085) (lf 7583703085)) (node (lf 43435743043599) (lf 7822347331036307374138) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107185) (lf 9224119712466432475150) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 7895981169550786134046) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716100) (lf 891797397272313882) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302812360920) (lf 1125993373518610452) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 30239724216359) (lf 9298059812248247402512) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325087) (lf 7600842279266732589100) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 765686706262409224) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 129752707727386) (lf 2105593) (lf 2105593)))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 111062083518506) (lf 84122371432583)) (node (lf 130303739125925) (lf 7896026202248525037592) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 9298077846437966217268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255266859) (lf 891803990382395404) (lf 8255266859) (lf 8255266859))) (node (node (lf 82209907429036952849072136) (lf 3309923) (lf 127556637229126) (lf 82209907429036952849072136)) (node (lf 3959857203) (lf 7379508363183486566428) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 8043735291414593568844) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 107761669537806) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237020685) (lf 8043465042451602014224) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 7379535385880762466334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 1098969576328445985) (lf 8120901719) (lf 8120901719)) (node (lf 17114833147) (lf 1071964470836232212) (lf 17114833147) (lf 17114833147))) (node (node (lf 31338833174565) (lf 7600761203478323494936) (lf 31338833174565) (lf 31338833174565)) (node (lf 401441) (lf 7822239236948668891180) (lf 401441) (lf 401441)) (node (lf 8523604055) (lf 9002749773083725561864) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 1098968476816916516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379454313395251101828) (lf 3227973) (lf 13153894450) (lf 7379454313395251101828)) (node (lf 61026049810447) (lf 9298059816646293913624) (lf 61026049810447) (lf 61026049810447)) (node (lf 113263389532298) (lf 7379535399074901999670) (lf 113263389532298) (lf 113263389532298)) (node (lf 138554573168812) (lf 1126007667169984524) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 3557007381) (lf 3375473) (lf 9224416983027188301898) (lf 3557007381)) (node (lf 103366442524836) (lf 7896044218846057807900) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965263) (lf 9298140915524447191126) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 137448483930126) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12819095707) (lf 7600770206279531741200) (lf 12819095707) (lf 12819095707)) (node (lf 4094124077) (lf 7822194198753371848744) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1071964470836232225) (lf 14564270233) (lf 14564270233)) (node (lf 139105067049149) (lf 1107996566926999572) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 128104984289447) (lf 7822131139562495524888) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747322053) (lf 7896125292435443646508) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 1098953083654127624) (lf 778329) (lf 778329)) (node (lf 3408153) (lf 7231889380094826070054) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1207006483456327693) (lf 3342667) (lf 1071967769371164722) (lf 1207006483456327693)) (node (lf 105015105872015) (lf 9298122867041077215256) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 7896161326730020814902) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735727) (lf 909805195020632078) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117659959279750) (lf 3449251) (lf 9224444023316650246252) (lf 117659959279750)) (node (lf 16577388711) (lf 9371927859933582409756) (lf 16577388711) (lf 16577388711)) (node (lf 14027399313) (lf 882783596853862414) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 1044925280483049492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319057) (lf 6862963493724590800912) (lf 1319057) (lf 1319057)) (node (lf 12684992669) (lf 7379535391378320605224) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 16778215457) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 115457138711704186097745982) (lf 90170288537626) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 32438747504683) (lf 6641602569237720039448) (lf 32438747504683) (lf 32438747504683)) (node (lf 963883583378350214) (lf 8043591159733843034158) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810641) (lf 8781713103371979554824) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 108862791794726) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1368199) (lf 3440941) (lf 1125993373518676010) (lf 1368199)) (node (lf 33538124898317) (lf 7379508360984463310872) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147973) (lf 7896044232040197341236) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355549880488) (lf 738675003700232204) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 113811198697611) (lf 3318163) (lf 9224263857341322543172) (lf 113811198697611)) (node (lf 11879702701) (lf 7822176177757792567324) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 9371900854828492554298) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464107210014928) (lf 93468018163726) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 102814874558603) (lf 3506559) (lf 102814874558603) (lf 102814874558603)) (node (lf 12416524441) (lf 6641611579735509680158) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 90163309215777) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854496202495295672) (lf 409620) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 161631833538599) (lf 8043735258429244735504) (lf 161631833538599) (lf 161631833538599)) (node (lf 17114325175) (lf 7379508371979579588652) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 909801896485748744) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 8781713113267584204826) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432581) (lf 3473723) (lf 127554758180906) (lf 84122371432581)) (node (lf 846773498580123812) (lf 7379535382582227583000) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1663051) (lf 9298086853637220974644) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 11408850956) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114910844559497) (lf 3228009) (lf 135253218738246) (lf 114910844559497)) (node (lf 31339638579237) (lf 8043591149838238384156) (lf 31339638579237) (lf 31339638579237)) (node (lf 131406606491847) (lf 9298122895628379537484) (lf 131406606491847) (lf 131406606491847)) (node (lf 1675407238955171892) (lf 108861181181966) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85837127663781805736280076) (lf 9371630615761105649680) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393243) (lf 7896107270340352737310) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 108856349179937) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 13288128532) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 57727112241161) (lf 8855139800492854706200) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564857) (lf 7379535393577343860780) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 8707610875103090622472) (lf 8523603999) (lf 8523603999)) (node (lf 3326221) (lf 9002902910864219226148) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10403045515) (lf 3211591) (lf 1098986069003108402) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 7896125281440327368728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162635) (lf 8043618185729653817398) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 15838576652) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3482023) (lf 129757942218856) (lf 46731190542357)) (node (lf 134153036538020) (lf 9298059818845317169180) (lf 134153036538020) (lf 134153036538020)) (node (lf 5436448785) (lf 78067540279308) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537923154006) (lf 9224443971639603740686) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 122608365592731) (lf 8855148803294062952464) (lf 122608365592731) (lf 122608365592731)) (node (lf 4094074909) (lf 7527055300772736909352) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 13288128545) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131228) (lf 15972810772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 97318121808009) (lf 9150296712871999160344) (lf 97318121808009) (lf 97318121808009)) (node (lf 954875284611965060) (lf 8043735273822407524396) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 761945) (lf 107761266884616) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 8781415882289246978086) (lf 3522841) (lf 3522841)))) (node (node (node (lf 25840603766799) (lf 3490125) (lf 15838576690) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 9372080980121890029592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 9371909859828724056118) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654084812974) (lf 1071934784021889038) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 10330573028833030774792) (lf 3219847) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3825655849) (lf 7379454321087469649950) (lf 3825655849) (lf 3825655849)) (node (lf 64327672045637) (lf 1071934784021995534) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295513) (lf 909818389160312852) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 160531650773029) (lf 8855211853688846254096) (lf 160531650773029) (lf 160531650773029)) (node (lf 4228341815) (lf 7600977385056530694184) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967331803290) (lf 1108019656671526945) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140204578824383) (lf 765696602404110362) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1342130966965354539) (lf 7600833261072361553944) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1646665) (lf 8043699246124900122670) (lf 1646665) (lf 1646665)) (node (lf 2900074) (lf 78068681129996) (lf 2900074) (lf 2900074)) (node (lf 3309861) (lf 8781559997477323096102) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p34091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fa480c62f0ed62402927d10110a949368e183d4a497117432a52498c6a157c22549018e6a1e7e3cf8900a22718bc88952438032490a923c62f0ed6491647688cf0ce5490e0aa80f690b3227c202885907a122d645a85fea483002c89f523fa272067291ec01902aa02aa466c8ff119948ee8a6819e917322e42ff5239916217fa91bc51907dd444620283d080bb17fc88883ea80b70174000805aa46b05ac06f830b02011f36014829500da1f322fdc377244d0a6e3c8829b0c0e1a420a5c5fb0bea0dcc0a5523385520312469d12311a548c62e5852e83f70b94198819f220607ea21cc4f90562031a21bc4370bf210e2917c37b0ec9465e2739196a45b13bc2cc85fc8d1f1e44347522b89ee0312914c2910d191b4636885a10ec5489e0b9814aa44b0aa4121522386ce1d328f5c00b23d548862a485c909d217f2238c3cd09b611c28fbc019014502160b484d3010a054e2f691f702a5487e08b872905663e328fac16b06b2045409e47f7829e158c8fa87f6a43b14e407e521b82de01bc2c98140a4331e342c686b90e9d485e16282c91e35485618785450f9f17b43e780fc9017202c0ce521384da0842908c09b03611f4647088ab0fa1483e14e84e5016903fe0b680fea3f716548fd8b3d0e9d328e005842107c12d362ca83670e9e04f459ec9110fd322ac3f44af7967a2bdc56c8117152d2cf65a68b3d0222328a906c4b708b5482e1eb84888f571eac3fb4b4d822a043c5a65209866a07fa903c009000d480e0b59202a40b14f40b5830f01be480e08087d70279214e42983d4a403018400351ff80c6001a8f7c16d23dd21261dd80ff10921f6647b87d8911f21241dd47cd82da040405c87d911ee1f323d4c5070f52223a41cc7ab107120d648b8834a30b461409f47dd91561f728fec2910d21479e03191e6a3f70d9c0a051d58d6a47528fcc5ed016a1e9c45351f78fda22823e7c7d911ee22923d3c7a70f9d47d63d5889c8fdb245c3f651f38126001a3d6c5ed11421eb43f6814ea3e301a400351ef82021f5c0a048eb91fe23aa8f6c1d1032147268e483d2a3d710bc1f051e9a392060288cc06122311f4e3d587d2a2b744442ff481da2b62072895c5ff2256111a8f3c01b000d1f8e1e891c902fd1f5e3f1890b0fad23763d388dc90d3237c43451e590ce23dc46d51e380124462408c7ab102147860f3818ea3bf008400351dd80ce001a8edc3d323b3447c42e51d7853a139434851d586c21d3a8e9c8f31213242c48451d1a21207fa8e7d1cd07a91e6e2ff88af0f361fe40c151cd90b6451c0c151cb903606728e4c7ff22a3227c42c4801900245441ea47df8f561f7a8e3c05f223547161e891c38bfe214c8e0c8fd115d46fe02f8132a37b055409651bb8336452e01988030f5f23f43d7480b9016452c1f651b980420ff28dbc05f000d46d61648182a3671e4c2e785fca3630e5c0928164a35f185c38f43878a6e1e3c18183870db646b61dd87070f4a21228d5d185028146a608f8006911717b44458508a34b1e2c2c1872d0bda46943ba51a78bda457c8d2c82d1141245648a8917120d468e0b9836d07260f228d0c29f0485467e2a78510a31b13a42e19199231a17f4226919d8a9e0f92353c79909ea1a9a8cdc7990d4d46662cb859907c9465e22684c6908f211c1dd51078bfe441c0fe51958d1219c28c6c4e9231a17f28c9c44d09094646002806707f6131a8bfd17f0775463e0c281f2a31b1074263518b87e6001a8c4c82d0fc123d63d588ac8f4b1e9447a51858bda1f8c48588a2a2e7160c8c24139a2e604e28c3c90b103946162d6918485970dfc16551858a6617b4282888b9146242c44548a98f5222a42f651838be2131a43fc8ab10fd460617e86dd0776457c8bfc845105b245c48a42cb86aa0bf415983bb059620b44858846a2fb155438e517b8bea10f28bcc61b0e3d45de4f086b513bd45d616887e5105f23dc41751738fd20eec3d4884ca2e309e43bf8684a2df1dfc33f434987260d228b6c023000d240e44f8902a26f17fc89b819aa2d702348b4c7c510c1459e0469165900e1f1647687c48ef31e2c2db87789077245c41d516390fa237c3f351618f1616ec3bc515f8f161de28aec90b0fc5212e3c8868f0776237446f884aa2b7242c46c515991da24028abc41f07e9224e48b88929107245c44148c791fa231a431c89f10c545561278200a2a7066c0c0881ba262200a3d1c7a3103545463d1885aa24344841f5514f8f46202a8a6c80b07de452e3d188648f8723fc3e151498016001a894d1290bfd21ce4768872a28f1e8c4005145843a450e0c19141a262204a87fc63321fd44fe0098006a27b107c30e513b84a207f20ccc199227317fc89bc80511fe22c289ac4790ca944ce12c819e90534404414513191fa1fe23dbc8fd0f6d44be315912d8f421122895d10510e544a645b9127a246112a892c86f07a1448e44f88748f4321d42ff87a1116d448642f887090df21bc88fc8fd10a544760d9819a8f3b20543ce88050335446e00c8006a2330044003511788c20f5288ac21d0305444e2ff83ef222322c442fc8ff10bd443e2ff91070401443647688168f3f1e7c885c8b30bfd43fe87f91098bfe441e40b910591da22ca881c815220323fc40250ff84a2080287ec4e10536181c34750fb834207aa87cc3f10865) (ReplayFast.packedGroup 6 0x4be621783e2a5ef007c0d652f580464b5a979c3d100f21efc42d52f18d1248e42ff910b119a448c88688bb0cde112410086450ed2157419287470e894bbe91c910b116e233488688bb03894bb63d181fca5d7002c21083e2a5d30c3c42252e788360fe2972c41f07f14b8e322866f0e8e1da43a24773837205fa22fc25703f9093600583e2838b1a241268255042e088423281c484ab09543b9866e849b1a240ff81fd0c8e19241c0824d0b220d6c0e2c45f108a229438088690c1618340e28414a5c3111c3348648a5bf1fd41dd52dd8916133a96dc7a512354b66127819ea5af107c1fd515ba2b60fb296ac46122554b4e8e1927ea5a3152c38d48d98f261d2c48488d8a59f0b140c152cd837e44da965d10b049e44340fe52c9837244da963c40507d94b1612781fca58747f43bb52c188160fb295fc48b257b0fe41ff927ea573003410992b90366063a95dc2e1036606ba95cc45d0c820f841ff860ea56f07440c552b58dfa1af2959c15523ed4abe19f92aea5630b4c0e78190a55f0d141e452ad8b524aae1bd9226a55323cc484874aa54f09a4952c1cd03594a8e23392a1815e01e294fc21d25314a7693a913122164434914c21d24514a6e275929aa35f46bc1fc529b855e466a94cc1c302fd4a5e17081b0a52b0874885910d03fa092493a9131003e06b4949c1b302fd4a46886913124514a3e3de8818a51b09ec0d6528b87f20ffc1e8487583fa111c324824910e94a261bc8766a50306c40d78249036607f4938d14102fd48d612486870d0148ce3ff8819245148be2309125a24a111a915c7a3245305fc911c1fd243b06cc90ac2490359481637e923911d61b82042c38d010947f6454891ea3f700341f251d58446119c32551af8916111a8d5c00d0325469622383ff08ba0f828c8c467088d460634086870c9145e63b486de969b23744524917871646023fbc1690fed242e0b591aa827305ac09c48ff870a469247ec06724e11f3627187cc91ef05b490a48ed82d647ea473c58f240923960b58b4c91bf017c8c848d18a7e48d2465c791245123160b6921c88e3162c23848ab8f1a488a44fc78f23a9226e3c891fc8f2f1e5c8d748518f2e45e2384c78f0e111c1e3c787068e071e3c381413f82d604fa09ec16b027904ee0b5813a828305ac0a047758f161dd23bbc78b0eed02ce0b780b28e0b1e3c38240b982de02e205ac16f01691a2e3c8868a8d231e44348410182da040207dc16d01f503f60b680fc8e971e343a5474f8f1a1d3a3a6c78d0e991a363c8868c9083214442047eb90a21faa444c8ab113521ae4558888908722ac43547f591561fd23dfc8430f7d1ed642187b48f7b227c3de47b3913e1eca443c8df110d21f646f887c9043237c410489591ee2252446c8f71119219e47b8866906f23dc41b48999216226243dc90b10f520f6485883c8c77245c31d4897922e225a45ec8d111cd22ee47688ca8f7723b43dd48b791fe22f23d8c8ff0f6122b647e88e4914f23f445d463b918a18ea2ffc8b70bfd17b645685ec914b229c2f648a3914a17b2450c8a30bd9213645085ec877721341dd51978ed618bc339414f82d2053a0a8c16902a102de0b780b6919f18bc467429b89c20a6a3cac5c3232d1b463ca86d0a2fb1e5c8be52198f2a48ba907c177246547d60bb922aa3db00341f151d786c248628d8c16f241d44162c491f4a1fb1e448eb4799801247b20b9c171236103260bb80c8818705dc06140c182ee0302063c177018d03160bb80c4828f05cc0a3414582e605120a4c17302911a963cc86a48d471e6435146a18f321a8234fc7990d3d23d631c84488f271e4487e410b82ea042a3b3c7950ecd1c7e3cb871e8f131e4c3c4471d8f2e1c7238dc7970e351c663cb87188e2f1e5c38b416582e205923c3c7930f0d1e163c987848f071e4c3c147658f2a1d923b1c7950ec51d863ca87608ebf1e543af443982ee10e2458c06908b5203e47b880e90eb1a1c427c48b0d0121161dd85ed11ea213a0ccc19910ea41cc7d7884520e921d67e090cd2196087443a92808333066483f907d1f6221160dd821d24ed201642283ba83330b944028fc921be44140cc81f710eb0adc3cd41998376066240bc3bb10a2213a402c2e50ff2205c2ff88b111fe2014940832f1eee21d40cf48b382aa029243ac3250bfe22dc44f8875049e3a24459855d24cd4a1e261801d07f922ce22488af88ce38b240bcfc70ff308742ff88b3115e23b447e88170ff24a160ff82b703054a0e0dd819ca5030b94882c5ff116222cc47f88ed100a205c0ce81ff03763f24827c2231c59233e3198627209d133e02f923c899317fc88288ce850f133c2f984c885030a041e08286a4ff11841e8527d8c62111a412c917104949ee1f5927990be1fea93bd1c102fd49d645785fea4270184909527380d20842938c45b025202aa937c6312251240e005843a8e6b1cd44818874a4db007c07b526b84da006c0d8485391fa214a8edd1db07d549a68ec83d0a4cf05548df526580c2083a931c0af011505f6162817c8f93210c3e45167a2ce067a3e3c89f0f8d0f3e42e911f079d49860df819c91df2344477525f802a001a92ec1b3226d496e8849154a4b3217c40a5257843a07fa897c461225d47062ff91c10ff149561018656a48b4914430525391da233a928c8fd0ff2)) (q (ReplayFast.packedGroup 6 0x22829bbd1c307a5449e8938818a6eb23bc45a5373801a001a9b8c63122554dbe032834704214db622685749a9714b41fe4d0d9a960334686536b8c7244aa8e5d1cb02fd4da691c88b70c2102a607680a8a6cf12543189121a242111a883c251220d4a4610d9290a6cb07449af536388ba44aa9b0c4050fc54d7e00a81aca6bb086c93b5269880a49a28ecd1d907d549a693483eaa6b310148e2532d8cf61e22988c3170e394bee15180c4a5e305bc45288a30f4e1f6405b83b102014b8e0028003018a030c1568058a5c3168c95fc36d02914af60508874a57300341f0529786ee090a713c2a50d45380601181b0915f0a041418023054206ba43ac3a102c91b86028831f021518362a7854707e9126634487f90c91085e37e860c838b21d40cc8217038a12640e9932504921b84230910b0bfe443443988bb24a6454410088f5064a1574971868707a21dc61ff86208dc34c941248771092a1b8484d4771a2164434439925326b11b860e981af05c24c94124865f0c7a442c91c910d10e6494c9ad88eb03fa088c3b8848b07f20ff470084230a32099c37086a325f519b605580a50c170a8c064449990ea442c2ff910d22a2126496a848b092a182c12881fd04464af472c460ba57a3fda24cc8752216443410b8ff304a207f41118e54838b085c43a9297038a118496a84950c164bc424c460ba5aa1254230923911d6442c45d887325c2088c7138e5889334afc85b41c5a52e21d410b9239116e442c92988bb221a06648538d531aa21a24336867125e2122c24a8499038a182c84d466d9aa2354c2ff8863049219b484d8495265a07440d6466d849248e4475910b10e606c40d682e1036622bc3368446a52f21d410b910b117621cc886929708c24ae497881fd0446397295cc46104a24b841118e38a52f429c7f9825125e2119c72a4e27915e092494b4e058012064a380c495088d1bfe3df8876891f03dc07782218a9a042a10bc21710ea0664006848f0426088c0c781b303a6088471c448fa21622ec439910d03fa092412892e1264a4c42110c251226d085e10b822104ab088c7234221842e21d488588bb10e644340fe92e108ce391a10bc199001a001c43a935d0332442c00680cf26b648e445b9253117621cc1098217044608840c781b31c0a1a2495c860d04aa111c22486450f1e1c0437f8499091e161c67788449c0b381402f8e26a6bb21d4885910d019e22ec43981fd25c2119c7128875221622ec439910d03fa4b849ad846700be380a9add25310e6443424d825726b31dc40fe525d849e49729abc22323a14d56172819ca6a70f141e382daa6a33f940668efca69f0dc414f83c890eb21d49a5534d83a2063a9a5cf5f2693033484053479c2a140473153459e7e4d0e0669064a57f17fc8a892bf214d4d060668f5aa2df09e48b7533d8dfa184288ec1fd042644740c7525da4ba4cf299fc4f123354cf60c78213220d4cee23384611c814ce615586a2a66f03347984875a216443443988bb10ea4cd69898e46a667442c2ff887310c64692998c0ef0a9a14ba997c7a50e114cb696a8ddf08160faa995cf9901963d7a994c497088d4c9e27583f8a64b074c0d6517fa2fe1dda93fc41124fd4c8e18c81f0a643079498fc2d30321445e2809116a637088c03c52ef83ce10a4310464784464a820ccc6472636066491c9101003e3e8c128931f033d4bb697688768ee3111c32086708cdb118491c88b72216494c1f38689260218341ff854107f24bbc24587710cd922be245866b07fa1464371460b8dfe4c2c3054647a636066432388af1f79413e3d188d4915f12548858873115e111a323d31b0bfe4544992910b221a4c6c9908199247222dc98d93231f4609240d681b3264e14648278646a64f4b5c1fd8fc707fe4c02992cfbb257f4afc96a5323a636066412891092643413c0fe531f85ca3ec298dc199043a442c88681fd04a2095c98d801f00323a5298ec023003a3a5298dc199221621cc10e88bb221a07f4970846704a24a4471c5319885e093298bc4af25cd4c5618b871aa51712bc21183f88333066494a8fcb2216443443988bb2515469624b91a4a627033470a51a5a34a0faa987c7470d75066688588bb10e644340cc8fcb251738b443ac22308ce21d246cc46111b14a162d987f6a3ab107c1f048d9a5aa17fc245915125150666390821d11b206628d7c3ff235d2366230910b0bfe49d443988bb22a244c4224864b0c920f441ea818302fe160c1b086b911b1092e190871a8333092c0cc47f9918e49d23ddc1e90e35092e10e910b24ea1eec8868873117644c40ff81fd07021fe47f9824b23aa39523fcc21d221644340ff81fd070249d489888bb10e61eec3fc90070496475473047f9a4ea44c410e92850ee6442c8868873117621d422e91eb0ff2373a942c21d1fd2442c8869284a3ab0874233807b00f247540bf84470c9205ac1b384d9037606dc4254199a61e18f421f8199043a442c88688bb10e621d4988c4671c714c3e31e843f0332401a986d1310ee54c2e1ff83f8a613076c983c2ed035d4c1624a912aa60713c4351476989d61a8a323d10b2472443443988bb11d607f40ff8249064a06c417086e30ed219ac333844b0aba1d143a38646a6031a2430752ff84d2075c0d652fd8f8e206297dc6fb0c3d4a46885929124e9) (ReplayFast.packedGroup 6 0x1cec22948c1a2a22302a81c063096e115aa58c3f129624ae42cf91ecaa03520c99386a4a9ff1a9c993919aa9fb008ca4383fd0a9210f2a7dc909101953e615294312906521a946c01b251953dea4186a509f2015aa7ac4bd08ad53ce2a58716a9e31ebc01954ef803e0bc40d854ed802a00240e8934d26ca4a9c0c8827927563432a75c5c3099953a60e88009002a4c940c8934d29cf06bc1cd83111a194e7604587c527394eae00a800927560c6c0c853ab80a647d49d554e5887a0fea752cea529c7538c24d84a120c5538e83b849720d153861d285d302c9537e27680c8a9bb00040c481aca2f713bc8bd8488a9b7073c18d818ca9a308c4a68549fa9aa0984101949ea9b3083c10882350462535e135834e9d4b3abc75284951d4d53560e98003000a063c1029324a9a7074c18e831728eb51d40c854d1846a074c1019325035600041c9819106220d3aa4fc1d3041a083ca3b818d04d60c44a4f54cf89d650c41068231046e466aa66c2370cb1232646688c8a99717bc24454c987460e6493954c78aaa15448f654c587360e4c93954c387464cb23b3c7670e8953060068069291e064c0c7820f06d2525aa5fc36f041d52f62e794bb873e1e12a5cc5cf07321e12a5bc069295e51c2a5ac67d0d0a0a948cd54b38b820d442a4854723d952c68c685c923da151c1a854af801a0f9422c92b90a9e170c2cb84e906a152b6a3888b129570fe41fe945b8b82516aa54c4f30191529e3448648a94b118c1e854a3846e196aa50c5cd10e9527e1b4834ea93b0194107549ba6f21d2aa4cc249041952560028001041e08340c78193291e0da4a4a5497a7760834a4ac39505420d3aa49c5a7244d52462d19226a91f064c18c818ea91b00240f1818ea91700240f18190a91310441e8548780460fe2a42c0af0065520e27a86a4a90300240e8947aa8ff006c13d81b0a0b3419c2039058a8fb167c1a8547b831e0dc40c854798a5a03d2a3bc1d3031e51d600081aea8e7008c1fe542d846a0f141de820b041e000c0308193031e0a141ba81d3285951c60348456890f139c2654483890e17dc24152b780124adaa37c5cf0f0d51b63da885a8f831ebc3e0546b880e0f42996c5cf265951a618f80eea8930184136801b2892484aa33c379069d5196108836b0419518e13082af055651860d680050419517e137820ca8bb07749af545b8a92468aa2cc49b0895515e032834702655156137936ea88f008ca2354538dd24c42a28c239067a083aa27c5990901511e0d694470421513623b841d06a1512e034802324e651260d69447841a0e4c1899440a88b0844a20820ca88709bca229443072e05cc106801f036206b41769440a88709bca22942704220e74a2154458ba2174c342544380ca0592a20c2a706d60d3aa1fc50107a550f60e98622a873006ca1c417582ee05d400a800903a2014aa1dc17702e250e613680a2a61b4c344015437801a0dd432686d107c950d632b865906ea50ce2d28762a86313ac33c82a50d4950be202860f07d6218c460542d8cb650ae32b942989e21a92a13c26f042200140d854258b920d4294dc67f0d0a4a6c0d647b980f200cc3d887b8a7a3032406182a327a1508e3779314a843152c38e485186422142a0fc0dd11891c161bf82fd108d0c2618486b50e090a5e14b868c827701bc09d46f78b960e7c37b8784a83b0844106836b28370aa412354198c5a07f2a0bc47908ad50561bc86530ec9504e2ac83230215504615880c8a81f15242ab80f48ecf1aac3b34d4b8042352aa06c7d701f94a3e111931b251e07f2a05c5590e3d50264f38b6501be2a6aa03c42d0c454d3e34992af074619f2957c6930d0148b634986589a1b34349a752219a1a4aba8d1cd0d2459463668692208bfb34348c643c99a1a468a1a8cd0d0bf90d3e68683c885bf0d3c1de835085bb0b7c1e182dc8d3f1a9434f82a5280b08cc10654039a1a08340d681b104660c4c1e45259a4b20faaa00c45d27ff122c22b53fd988e28a406f8ac0a7f7334462880e114f54fe6264867291d3454447451e9a3d20f4a9fbd1c125314fd61c88776a7e748e445b9300a7e320b43bb41c58c5607129f7cbc11552043c58853ed95062c6408a8b0ca7d70d1c10753e9a3624f9e3d387e6a7cb0c3c2a287070d1e4f8e46e88f8a7c306fc0cd53df801a063a9eec33504014f6e198910e9167017c45953d9899246529ebc06502654f5611192eca7a747040c053d180c208329e7c7a511454f362649196a6eb008c0d746dfa6ea1b7a9e5d15107a54f26034820f08b20c942ae8732a78f06cc124935ea78b092497b53c3a27244ca9e0c011236d4efe3e3808ca77b4bf404653bb80d2083a9dcc62b22554ede24b9120a76b183c9d9c8b724714ec601183faa75f026497d518580de46129d5c01527554eb6478882d0ee94eae00481d100b14d36004934ca75300741fc53a78fc21fb40a753a580420fe236fc76b0dbd1fe63fc864aa74722b493a53a18376066a9cfc2c903014e7643083eaa737086c8da52ed8c724bb29ccc1bb02fe4e5e40d819aa5db4bb42235395880a01729c9d22702594e4631785fea71f18cc0fe51cda39a0f429c6c86307d54e2e22e83d0a71318cc02e538784b2066a9c2c01707f54e0e318938188c644aa9bfc25103354df60aa80a2a6f7010c06453799212))) (q (q (ReplayFast.packedGroup 6 0x589e151834ea05b589c86386332059589e313862d205d589622e9110ac4709bc0d856218a8e143ab0fc3ff0916521ab0ec3ff0a324ec2b0dc0b50c1d586600080f4a3d310448f45617a386572a8f4c1c323d154c613481aa91d323a4a9856158f661ffa399c7490e65584e0c1864b8c96584645d87fcab3b18cc45c4c2187260d3a599c3932c21045e6108117150e04545994117822e5672610cab5184204445935611872a380239fc73f06de1d8a969c62b080e4b4a982c62708c24c12a12c45b2aa25092a34c01f05da51a40d745178bde17c428b560f802a06bab06c1d9035d1afe31486beac17033473b56098c4e17fab03c4af0d2a1a02afec2f7035d3a06afe8e8105863ac2b02c3a30f0d580e2cd875eac0309bca3255ff84260c949dd55fd858a0b2473855fb9d4e18e474c55f984de06b2afbc4b508b652ac22b55f58c5e3a12af9c2511d3d57c601084250a460feaaf7c5970b3e1162aead5d51da5112e31c844aabdb03e401a55eb8492066aaf4c1b90ee6066ca4cc2132931579e00b842907f55796296851580420fea289c5150bea144a35fc8b51172493445e91470d7e190c0c155e387d244a2af0c40526ed577e1989256abbb0cc40ff5257843a450c92b55db9dae18a476755d9896a352aaebd45b08b557562808e78ab7717c42bc55b38c724972ad0c16f2b414ba60b692e8a7b3189c9ec46df8c5e1b7a48bc78b122d2d363c88b4cab4f05b4ad351ad82da46b2a95c16f2a5512663138498a7e7189c9f952d58c564b520fdc63703f523fe2d888feab530a54ad453cf82da4f3aab1c4d52ac54eae0e893aaa9db05d4a76470586aa1c12a4bc069292d513620d944ca83b01a4a0e5447a88e3802a57d4af08ad4d6e315935a833318ac0cc47cd8a861f3247bc78f11ed23b61b388ec8aff139c2bf40b5853a02d2763c2911d8d56461c49590aa230c4ca88553f88f254fa09dc5930275507e183941eab5709ac0d653d1aac24f42a25d44b1c0123963c688e48d9b1b34add558f864256caab5c5452b5554ce272958eaa531654a9441ef803655aa0f6c1ef078e07b2a4ac237292951260319532a8875124a3f543b80c250eaa0cc223283105c60b89442a8730184a1c55d384de1a12ae8c639088d22ae2ca88aa8f2f0c843cb55bf803e56faae7c3772925556e030955a82ef018c0bb554b874a552aa74c17529d121462aa8850a8170c8ca0554238a96508aa08c4f928214fae03293eaa82b1694a0a46e18aae1b82984c01f261157362d185faa43316a490c55cb88220f4aa6bc1af0362073c0e694d6ab93063c001820eab8f13b406255c580d21162ae1c6930c3d570616a818c8aff13a41f040b589ca02d43e8958e8afb15fc2f7857cab7f0bdc0d850fb87860f1487d55bd8a82180c38355bb86ea0c74adcc7630bea1c7aadbc59b0ec556d614f827eab6715443cb55b186de1cf43b155af85221a3a763c6690d1d3b067608ed9092a3b1aad6c2a10736068413f55ab861e1c1aad4c0710459569e2a2830f109156962ca874eab4722342844b4d89ca2d3487e55a189be01bc450887b08dd567e11b820aab3b043c55f559b84361e6a996d32d0e89441e3199106ab331a4caca87370ca9565e3fa814ea79b18bc9e655958d2619faac9c4bd08b5564618082eaab1f0a7434652e98a8a4ba2371c76b0dc556360148bbeaa570c2ca95558b8e1618729b0c1bb26c154be314952eab13093c97651ad861e15148d655878d521e12996c6ad26595616484874cab0723ec38453f58b7e4fd2954d2a90e115596ab2871aab031e243568786aa57009c14c952b020155fe41a82e8aafb228c44a851ca79f1e3c1878545279e1c1aabdc617233555e600f81ae8e6b18c4199855f24921dac39a5577aa160d42abac29f048d55ce10d817ea9cb555ca724a8982d605bc0b48941009a2a228adc40522b555c60b5816f00e955be18d956d8aa6042aab5c26d03594aae12b86330ce135362d092aa9a5f35341628d2eaad30474ab3c59d029155963558784aac714d42da85ecaac30aa4064555f8a1614341a8555d88f2116292bc62d24ad556e13a8210aab30bdca3f555787f613a41fe5555a41e13b427c8682aaa70de414f823eaaa31164273845aaa9f002c1ef554d89d61a92a1bc659286e196a9c2c421270946f600191bcaa97174c3c255498c6617faaa3c009223155161388263069d550e20e83e288870f4422183eaaa83189c93a553fa82e170c22c4767877a0d0ca648766aa7b107c310553b83a61882a9cc22902fd206e40d819eaa6f09248cb496b92d600a44f7553584de1a020bbc17702e254ce00e84b7014954c63a4850105921afa9cbc1b9272e1dca3f1c1b90fc554be3a487f8a74f4e9c09e552d81fa54ae3ec888e872316fc1c88150aa530d9c3a55527a81a0502a92c315035d4ebe27693ae82130764084805aaa470c6418881aeaa430dc41ba865aaa3f140420886fd07a62304308551d80be0554a8dd2672a3304aca8bc59d244d5456214801707f1544e30f831d0d8a0b6a122c05300b213dc907424184820f1412252f388c64bcaa88c31103211c063188700aa1f0a74272868eaa1b004c07b550b8a9e151c1fd55098bde17dc2655507847a08ec1a746d186ea1b42a82c00d08f24ae41f286550cb2107420d85a10d8e08f41a887630966) (ReplayFast.packedGroup 6 0x198e0b6816b137a270c39189c4859f06ec2029269285e5d441f591db09ba2174432885f2262229c8a781810c2206740cd835d06061adc15a80db059e20c446e88cb0cc648e2ba8d2690c8250ba610c31118414a9613392a4a8eb074ca3a574f84f253baba6c2f72af15d2e2cb85c506a1454e0dc915283af09a40eb81aaae1b09ccb8657499f1e42c42af90a0ae8f518c33f4f779eee3f467e8855f1f8155deabb84ccae8b007c0775743801a0642ba0c06929b1389e27586791c4d5cfe2cc844d0af55cf6001820cae7701a410653398ca24ce2b9cc0212bed20fe46e883e8f3f01943cf812aab77165cadd8510ae6f3fcc7808501201151860e69460ae630d54b985735803606a241cc83912415cce2d38148ae630c14402572f85620312a30c23104c25182b96c39b054a0d3ab95c5550e2d5ca60108523021603bab93c6932e4b196432a972386f25c862d08762ae3f165c2a385c106a111262318448ae3b1724265547d87c60f842a3947c88871014221532788464c9c30e571b849e095c803571984b2498ab8bc4b72c8d5ba6aa885a709115ae602f96b8810b16f404249178b6e245a0bac01502e95b3e03396ce969b05bc5a6528f8c5a4a3a0edc06103b55ad600a96b4a7570f1c9d548ed8f1a23b2b06c0132c19482631b9208a07b18b481e53dd8c6e4f72763c4d71d8d5a0e0339682ac8f019cb23544380ca5ba2a1dd443003650eab8ac01d23fd5c4e09983a105095c4621291a2ae1f02342ae8325029a04caa67d4cf0cfd5c36132834eae170abca7f56a9804650ec03096a8ae1310440e19484ae0f4a640388032ae0b06ec8e55703896a0ff2b07c1dd2c1d5c060f3800903215bfe0348237041e196432b847b2b6105de03184b7003a05dab3ec01d2cf959de0319676adb75b6c3b856fd8ea2196ab7dc24903515be617292d8adef1a4c30e56f58c66566a5a3cc9915da043c5a356418ea2195a3b8c85f22020fac3b8819aa427116c3a0867c83b750ec136921303de08341a181db288156ae202903510c64544b204175a90205d40e8934d046256aab79c23727d5431e3168633218d5bc641d8338901710140dd880aaddf074c0d751e589c2105c8f2868aab5756ac1a754998c460abc3514ecb9dbe18c476553cb880a4f2c81a518992121d3a864d18922bd40d63ff8809293140be81790c90c6640d2817c6370c5e40bab76d14f29313ed67da862f1f713fbe7f8862f1fdd3f163a886549f873f143178fc2add718c431a9094add308e4b73c33b041d1aee37e86baadcb1a4c310477183661dc2b71c6391ff55b86318863920855b7e1d28788adbb1d6436946e38c5e1b8ab6dc6870ce102a605486932d555b661098658a2670b9489956d784924aba7f0c1d3031d3f7e7f0862f1fbd5b5611b945eada75b4c824862f20855b4e31b863321e543de87b90370c6a412287bc6370c72434a86dc59b0ca940f631b863321ed40ee81e862f2075436686c86350c6243da86cd0db0c5e4362b68c62f0c6a3d4a100c25704015b3e25484b306a211ecb66c56908b15b2e22e8658ad9311ec2b495c4ad8f3c1c31a8efead8b1d1c32b5115a28e4452b08d61102fd5b0e109824927315b0631390dcad7f1094389861c82ef0fe40bb83fcad7b0b14aef48ef8fbe2482371c8b511de1b8ab5ac1752d69575e137944682ef05dc25b95d72a055aee2458d4aa23b094488e56b9869e55141a08208ad6f15a422a56b5a9024d940e8934d035e064414f839b2a460d3ab59c4c32a29539e99281d30322539c0c756b189de53f2b57d5231a195ab62d28488ad57130c13d8680ad5309b4a23538b87fe4e2a7dfc2c71f7d48a63169228ad4f0e8c33d946eac1b0bb4b0656a590fa1f6ab51c8b70c1d5a861b482daad3f58a4876569d8c4e43cab4dc36d028946563139194ad2318e4b489232ad3308740fe56978c6222e2b4ac5011e215a4e230862b235d59160e19644acdf18acb37569188c246bab47c7eb11215a36b358182ad171ffc8d7d151224646bc1e856898a4e5a1e25f83fcad0b18c42ff56838ae61162a4cc1bb293156862c995a0ac7718b480b52878c5a189c78a40a9a50e130c13d947f251a5a04b1d80a8ad034a1c261827b28fe4a34054804f07f159fe1cd827eacef05dcb3b567d896e05dca56567b88b6115c226948728b651cab3cc52107f559dea8184b7290e575ca39567586860842b39c87d114959c624580aaacdf189c7ff566d911a141ab35c7bd0ffd59a63148f58accf122c91b5665900644c4b22566388d608a403d56618b4e051ab2fc2f7250159760a2965b86da1e7e1bb820e8e671e7c399565980a647d402c48fdaab609d425e88fcacaf222448856558556466ab29c7df122559460e488e39022238ab27c46b2221593648388970ac9592e13795bea2d745ac1f556498c5a07fa35fc50105921afab23c57308b559161618180a3b3101c8ec5233843a48ca9ffc45d27fe0faab21c40510ca216cb20c3eb28024442b1fc2c32bbd52660bf9499274144561619114ac7b06c418981acac770ab47d9563983a24a32b1bc2ef036147668ec946a9f6706b40d8831303e53e867d981bf1f4158d620383eaac2358443245633880e50fab18c5ef0bee13126d7cf97253e36bab17c6270c664102b16c40723b558ae0dd81c31b7958a6314862f21cd)) (q (ReplayFast.packedGroup 6 0x8ae103839d1a7608ac119816704720d3c1898317184208dc01e816d02d626b44e089a70e1203b44878011012e001c0b5816d136e26ec2f585e90766009402189b307ee18241f48d05082e349416488432b051c26103839d1a7608ac119816704720d3c189803d062e44fc000804302aa0c260b5816d1382269c4d9860901da353cae389bb0c4a26dc1fb8a8a845734ec31e8207073a00f41db83b3075e05b40b58167004a08343848783012a0c244d4890f288630841a789ad062e0c4c4e089a702f608ac40f880f039618244d980430076001a487c39d02ca227e2f980c4861302541ce8308907f05942f792268f0718f401e85e5076e0ebc0b6816b02ce05bc491892902360db41e48c21062e0c4c496893b124e05ec1158821121e227c49e85a902911c260b6816b02de0a8c13189230613046c0b285ef257d081e01e8d3b02da05bc0b4892506121e0c103863d02da00f40b58169134a0db40b789251a76059c1e48c21062e0c4c4e689df138e20fc4e48203046e272c4f187090c02182430281bb13a22774021803b23ea520c32791a9251a45dc97086d31a6d1c260b6816913be273431e85e90bca0ecc69e89e122ee227c8e987089a7b18f40b6816b02d226942f585e9076e0ecc2d4864f029227749b786910ec6236c358932e93c705b40b489df139a18f42f585e5076e0ecc01289e303962034407890911b6227c44d89e10c9e27724f1c16d02d2277c0b7892502d62694304860513a22774021803b0c9e46a48bb92e10da634b241fc16d02d605a44d2836d02de24942f283b707660ebc012817b0456207c410880f121e072c44f860913c227442d48043007646a40a4478382da00f40b58169134a0c241b68d3b0f0616a490c834702911e0e0b6803d02d605a44d2830906da1e0ca4989d28f0700f4184816902da05ac4d2836d02de24940b3878313920aa4a0d83c91842522a3c1c45d007a0c240b4816d13c205ac4d2816f124a34ec1098643041a4ebca388d6919e6118c6aa800b07c20f9401d91a925c10c2669e89e302de00f40b4816d124a059c69d816b134a347410882a3139e17a42f283b3075e18f41078205062e0c4418989df138e0c24390883f13c245dc95486010c1218144e889dd008600ec33b94f6861305a40b689cd13be05ac4d285e90bca0ecc6a689e122ee227c48687a50e120c2430286d513ba19dc3c14d4d86ee34e62d4922693c705bc01e816902da24940b38d3b02d6269468e89cf0bd617a41db83b313c634f431e820f040a0ddc11b831706220c4c4ef89cd138e353469c85a90c9e1d8c4ee86b10c0a1a449f187089a7305a40b68313138e0c5c4ef83110bd217941d983af13c245dc39292a91a6206ec1768d389a9b05b40b58169134a0ddc31e89cf0bca0ebc1d48721107e27843a2889f2ace241c08696f0907f05b40b58169134a0ddc31e85eb076e0ebc1d485a90c9e05244ee810d0c0a1a4441f83389a7b05b40b4803d02ce34ec0b589a502de249468e820f040a0ddca0d8d338622522a68ec39b0726084201ec03d1a75343e31f87291af933e61e69748840f0aa4151820c840b084410782a306ee0d3a01ec0e701d605ac0b48025007a154c0098d3323e23534025804d1a7a2a445448a812232001c032820519f2081c6a78a930c0e343c68e8d150bde17dc1f484c71519353e27c972e9a1f579c6874d1d82d205ac0b38d1507d22a3427691b30cfe0a1a687cd0f0196347268acd0501963452545c3e91ac108160b58169152217a410282a9241e2a14ae384f309f20fdc5468a8b15260fa433486071aba33b423391e499f305ac0b48a910bd22a0c10582a3275e03141fb8a8d09e613e41f48a8b152633e46ae86070c82126c8f24d4d82d605bc0b489411a7b001c2d197569a6705bc0b4800b0012011401f8831129257346a685a312962584913814711960db4a21894f2776120c0bd89550c8634a201ec16f02d200f4023803f12a605bc0b489591062002c67b80032cb6489a67bc16f02d2169c4aa8371879a354201ec16f02d200f467b8959006e0134003806500c20dc267bcd03007a2a1c1f183e507fe5984544437182d605bc0b483710bee051c4a08a8f09e60f7c543437186e20f8c543cd511a0e14046b9437182d605bc0b48959151e03141e28144807b00f40b5816f02d25d6467b8d33128200dc003816b02d22a3c5458a89079a05bc4a083c500d201845438d4f19d203141b8837508ce13e432e8d549a6733dc1e283bd062a05bc0b4837706e60db41bd819327761b4c35486ab0ab24c4410782f903ba0194030857d028e17dc062894f129225744a5817b1eed33debac803d19ee2a1c0a28d0380ca44fa543c16b02de05a44a08a89151e2a2c543804b079a06446818d23058634f267bc1672eb200f418a816b02de05a416b975b03be0d3c610839b073e4f5c4a08a89151e2a2c542804b22320f340c7955519ee34cc12c8d56a7af0514a8b93d683bf08c40ef818eaeb70bc4a30834eaeb300f400991f109065d6427984810b4a4464907972f0cad5d660b5816f02d25d644a0403d87c60f941ff803d15125d662d380072eaf01940a3575386ee0d3c1539752a52f0a9c94b575582360db41a457538552014aba8c377028945de0b6816922ee2732465c373244d20c60b6816b02de05a44d2803f1281) (q (ReplayFast.packedGroup 6 0x59c0c79225241e541c1c9951c823f011c025803f062a084c08f8373031e0b5a08fc213008e0134025803f006e03ac04f803d02d2062c08f836d0ac22ca45988b2703ee2c7c9d78b2d07ee1c2208fc047009600fc109818b009a00dc04f803d02d2489ca4985f70b46553c25283df023e017c97d868306120f3419745618426062c12e81690ac21d2c583456186da084c0c5825d02d2158457e874b82f6081a2b0c2130316097408685e5075e0ea40fb85610e9a241c41d83370e9605ec6808d31058e1aac696474b82d22bfc57d8b03275e0fdc580870987d233b410d8d248ac3084c0c5825d02d21ca4103817b02422c12103c36d1a52195c09091bf1a9d011e18a809f007a05bc0b480250026011c4a68207078a050c1bb836d06f60dcc4a5895112c215842a987090016143a384c16902de253c4a5839b03ea17941db83b3075e04848e3895d2b5a09fc3948949031606540bd825d0c87071ca7d874c8ac305a40b7894f12c204342f283af12b21ae42b0812112ba1ca411596570e95048609080068ac305a40b7894f001201144a4824582f6349a115c5e50bba1ca42b14207873605a40b78167244e524cb96834f0b5225544af829f12c218fc10340478026027c01e816f02d215841228953008e08aa122d2270b46524c1ff954f048915861bb836d129607dc4a8424582d205bc91385a319ee2562115c16902de04342f283af0bba46a44a881f7000e252c033812106ee573c4ae922712aa16a44b0872919de359c2b18467112e241c3a6409f8456004404f82450ac205bc0b4814506ee0f7c4a54561848a05b40b49751139109161228373028909160a385a3048a027c115801102de05a41ef8959000e002c0238cf712a50f7e01f8006848b027c115803d02da05bc0b48925139a02ecb4d89cf03ee272c1cd93af048a051c2d185a713ae274c0b4816d06f6278432191d7120e225c0a3816902da0dec4f089d50bca17742ce89db08821ca42b0424582d205b44ea81672e66559c0a4834f13a611544ed85a30b520c5c22086d322ee35b204fc22b007a05b40b78169048a027c4928091139607dcb4d89ce813f0914109822b000600f40b48315013e02ec048804b009a0f24b308309028a051c1b985a303160f7c19784a5079a1a0e59b81f716411296674821b1a450cbe59d81f716490c2659181f71671097610e822319c5027e0b78169013e59844aa409f82d205bc1158245007a05141b6895103ee253404f895700c6051c2ce895d0882359a122c16f02d20914ba8894a848b5d441158093017605b40b489c9062a01341e4966102d22c345878b1302da272411580630006004401e8b11048a0cbc0758b1707ee0fa469f424599c2346423183e11a2108ae1158145028e0f142fb80c4845705bc0b48145028e0db41bd83730b4616744a88961129e25644ae86b90e5235dc3558d72840f19746b842059a6a093c67e40bd83ee272a01ec16d02de05a469d803d017a0014034806500c208141038925045613b4ae392e3078a05242f784c707e203c2115c16902da05bc4928d4f13ba001400189d504564b8c2fb84f30292274c1bb837b139219743208cfd1ad2125c1fc8d62845705a40b6816f124a353c4ee804f23ea09141e289c92ace05244ed85a70b52274c32e84410c8235a2103c2051a7602f40308065073a207a102cd3b017a01840328069007a05b40b5816f02d22694491839d29c205946a789c50bde17cc2e385d1137e031497189bd136e1994151868319fe35ac24b84411aca26d42108480817b00f469d85eb076e0ea42ee816d02d605bc103822b040a248c487830900fa025404b80bb017a551c88c870926de26aca0e89b70016010c02086f7090626cc4d389c5136a19ac12e8827104a21ac46b84a50f2611044df89bd0d4604a4aad4309921e05ac0b6816f007a0814491822b040e34ec07689bb0026001c0058009008626cc4e0893909e613b44da9471136e0fdc18449c182d605b40b7892302520ceca0d89c1275e08324e0c16b02da26cc4dd89b711620fdc1f4848319da358c6ae8467136924e6062920f05460822487c20701da05ac0b6816f007a0814491822b073a34ec38494e102ca353c4878013138a17444df82a90546001c4db866513521a0c0048d7b19ea08a4695470982d605b44dd816f1246004404a80972a8e4464a0e89b70016010c24189b307ee26d4184c3e919da358c2338d5c840b081c1ce8d3b0612081440f8145012a0db41084205840e0c240b38d3b073a046c1088095054603142fb922707860812184c22b040e00f469d816d02de0c2449c893b126e270488c800b0e112706b2e8d3a927704742ce8146927334ec01e8207073a0c24009816d02de08ac003800b103e04743848936903f05942f781468e1305b40b7892927d6046c90c892f277624f424187291262190c6be43098456081c1ce803d1a76059c184801300a60c4cba9430982da05bc1bb9569126e00249139575048e0514ae785a926de0aac08d8931127a24e4687892e845700f40b6816f040e0e7469d822b0422083c11c829f02ce0d3c189831706121c24188801300a6489c00595cd0b521e0e3698a8712651c2604a920f0bee489a184c29f02da05ac0b78923012a47d40098308845734ec103803d02da05ac0b787090456248a384c11b2cb9) (ReplayFast.packedGroup 6 0x2a0c08d880f11b61e4c34882570446337a08dc3b7076607240e5824f0436337a08cc60702de05a40b5894103ea17ac2f4811b152e0e7c08c8ec70f262a1432f82a30505046e303816902d617ac2f483b70cca1a3c08cc8e11086105c04fc3e9013d03ae3008609152a1564a2940bd8f8a442a04fc0eb1521026e3008609152a1bbca10404781ce00ee01e8037007605ac0b68169134a03b44dd8047073a05bc4918013000e026c4d482a9018a571c8fa85f309e626dc1fb89b302ca26d41f48067024e357422089bc8137004c0b6816b006e05a44d2803d007603b44dd8047000e05bc49181f5013613dc06283c5054626ac0fb89b1024a0d2204dc01302da05ac01b8169134a00f401d80ed1376011c003816f124607d402c82ad2b5a26ac0fb89b1113e05ca023c16b02da05bc49181f50bd617a401280090082010c6a789a7136626fc30380471352097408f821b0c4233c2023cd4f137e181c15482412b8e18f44db829b07d223844218416807705ac0b6803702de248c0b489a50022025c04789b701da055400389bb008626cc1fb83e91a2900de01b839d00760dcc0b38311069e026c05d883f0232004c02380068137026c090803706e605b40b7803d03ea5d541ce816706220d3c04f82a10026014a04fc22b040d026e1b98311008f002416b403b824200dc01e85e5076e0ecc1d7816d02de00940c58047032a4adc04d836d06f602f401d892d125224bc493893d04ba05ec49d81c7126e203439495848077027c04d836d006e03b40aa803a817b027c04d836d008e004c0c58121006e00f40b6816f0342081c0478041000d027e04d837b06da0f140c58047256e06540098121006e0e7401e81f502da05bc04f95ad040e031402085f3000e04640b2409f806e03b4090803d0bca0edc1d983af02da05bc0129659000624ec05e892d125224bc49b8927127a09740bd87290c85026e0238013024200dc1ce81672ad2046c0a2811905da0d3c0ea80070016489c2b085f50b4616a417b83df26220ac40218620808f00dc023832f008e004c0c58121006e00f40b6816f06da0dec07681550076081c04d893b000e002c0a385a307bd00ee009818b024200dc01e8095012e023c003800b001201040a380430b46169c1fb803b1276115404f403b82da00ec17a8a0c808f004c0c58121006e0e7401e81f502da05bc0768047078a0db41bd967f040e03142f981650232047490380bd9a9e03148fa95c709e611541fb865d017a027a023c037094a004c0c58121073a00f40b681672ad2046c0a2834f0232001c0058009244e524c2d185a907be011c158865d017a27d44fe8a09040a281a1efc16d02de24dc497893307be24f22b0c0370242046c0c5803d02da059c0b7800b0012489ca4985a30b521b4c543893314022914023804305e912960098121006e05b40b783c707860c5c189832f2cb2002c91385f70b4616a40628782865f05540a2411b8236051217ac16d094a07dc5088a0f079a284a103c92b125207dc497418b824200dc1ce803d03ea059c1bb818b040e08ae0099752840f059c01e81f5006e0e740908377031655a40b6816f069e0aa449b85e5075e00249138241028a16a431e810d023624f449787290e9a241c44b822a83170f1c699823e8243039c01b40bd84ba34a410d8cf2813f05b450289ff140627f44fd844107d2357201dc16d03ee28fc4f58a1d148e290c0bd8682806f05bc0b4816d006e249404f803d03ea00ec0bc80092a2202f44e48377244a0aa431e83c9103e05b40b4803700760024a88816f124a02f44e482a902ce0ddc1a7839f008e272c04f8039009e079c4e891c705ea03c46a795c72aaa50844ee89d513be19a43018d78817b00ec004816f02d205b401b8925013e00f40fa818b007246a44e781210179062e109803b001200f4a88816f02d205b401b8925013e059c0c58373008e272c0fb832f139d00ee0b7816902da00dc492809f007a07d42b087091392097431f882706da0dec1b989cf139a07dc4e58121138e05ec3a589d10076081a090c039024256b23a5c1b302f61d2a413c03d013e00dc0b4816d03ea158438489c90c7e09740b7892502ce209c1e48c2123520c4c4e6803b138e05ec3a589d0904f00f404f803702d205b40fa85610e12272431f825d02de24940b389cf03ee272c0238311062627344e3817b103f1d2c4e8803b23ea048609091be8e9705a40b689c702de249401283ff023e01644ee80111a9d1c261bb823e8c7f05a40b6816f124a01044e3800b094a18fc1b9824513991a0e1f48d248c7f05b40b4816f124a010c4e89227292618fa2b0c16f02d205b401b8925007a0f1415482a31392272c0fb89cf0ac2002c0219227094a524c4e8863f8b46274c1e689d68ac3027c197c01323510c26153823e823f0edc1d986070536238c0e540478736589a01bd2ad008e0134025803f006e027c08f83090ac20644197456181d605a42d19227078a0ddc0038b17163a2c3c02f80c51a9e571c2798b1b0cba2c4c1fb8b110c7e0fa46b1432f823e011c026803f006e027c01e81f507c605a4197922706ee0db458e8b15161a048458c83df950e1ca43558d76865f169c0a1832f055208fa197c169161e2c441b88b148613011c025803f062a027c01e81f506e6232c2fb830905ad081631f82048613))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6eb23936f0ae60d1c99643f387e613a421d4bd3833e440c22a4bd189da0482304c4a104b218225e7c55509d20d425e3c15501dd2f167d081b903863faa5cbceef037e3bda5adc52906a12cf66e484051b952ce60dd8d94966f4164596c40b0822414a1acc359021e4e9a594c0df24052c9e1ac836306be2e72591cb890b162e0a590c21d25d92c7eb32819c895f12bc1a840b5849e094405a4b1da392060a58dcd5322e503ae075816496333eec7e685011de92c5e59e813c962b5a548124b13a1062c460668f60961f033409e4b0d8fb203fa196c0e102010cae193832b065a3e32584c65f0eed2c1e1dd87e902792c160aa812a96072a047c04b01960208a410d8f82960338a410e8e2095fb16b4299966d11452bee2d784d3007525f629c88a092f3031c4bbc977012e02645844977962602545cb43b58a6217e40b68519076a037406f8ba9174a2eac2d685510f2217b45d687df061e25e407f43b58bf20ed4012897701922bf24bbc0250a6217e40b685ad12fa17b43f580c9220a56344bb497d804a17e43c88bd1005a00a45ad812112fd0ed6298816d12fa16b457d85ed0f220ed45e38aff822a480a57dc7eb0fbe44140808307173925f629885f102da2f145d48bcf17da0c1c3c892030202043408787db0fbe4fb43d3956302ca2f6c03e809712fa260614e80b692f300940648afb12f22bf42c485ad130223dc06e8b9f005225d24c0cbd30052260257ecbcf005225f24bccafd17a213944bc4afd805213844bf4afb979a00a44bd417184de50ec0b88211041a06b4a77946912a12a5e00c815501e1221600c8884952b3c140668fec9527086c0c14a8d825a0db41a5404985ee14b4024479f86761e7a414c62f27850126a3993b1004606c49ba8007009220a4a72861b0d5a5a9c37c48298be2155435686f90cf658120ecc2e5033e20a415d41d583aa07641a74a8b8b520dec0a44a89951236cc6db82c71b252a265448dd705923662544c2c5058636a2215c4e708560f82542c429002e015a541c5470a5d2a067ce83311f0d15862b096ae94871584b864a3f8ac251f20e5c561039504662b0811894271584b964a0f8ac25092506c5612e81281e2b0974a93ff1584b8f49f58ac230820c5c561031527ae2b0973893c71584abb41c78ac2071a4efc5612e2127762b094e693b71584aeb49d58ac25b3a4e9c5612d7127462b0967a939f1584afb49cb8ac2557a4e4c5612955271e2b094d693831584a6c49bf8ac2541a4dbc561292926ae2b09544934b1584a2d49618ac252c24afc56129a125762b0949e92b31584a8249578ac251124aac561292d25462b09440929f1584a59494d8ac253024a5c561296d25262b0944c92831584a56493d8ac2512a49dc561288d24e62b094ae926f1584a01492f8ac23432496c561244124ae2b091a2925315848c645fd8ac217f2493c56123650d462b08350869f15841a7492588e62494487c00308ad0f6e2b083db124a4b948ab8005121d249620d847307c1243eb8f845a91eb11e40028001282e462c1f048e38ac211e41f283dd0006000420f841d083654fcafb955d06a2166c32a865b11b70aaca4143db80060f6c22b48d780c6564a447c78b0716223a465ccd119a61c9464d489f801a063c95c86510c412266031953e82bb017c0ae866c910b0554921887781e20c54085486d830621aeb3592a0907f11e4a0b800307c120ee31485fe840f002c1034831800a0152413c4952491207e00491e09023018ca7a480f88c623d2406c6790cb1200643b95d08f0708dc0c7474b8c564642377c62b21b11bb612c93cc8d2344c49cf46838372452c0ce466b80020f8a334c00923e10f7e1ef91548ac315846a3465d954626a40708aaa8c8711e41f0463f833602bc8a54609811645940cd45e98372066a2eec41f07c515860668d08894f119c12793d4894b095c9e6445f83a606aa22ac63903f90f7e88192d8876f194434043af8c66117a1d4d12703f90d261279398865f0bdc29742f5a36a140440042b1805a24ca14dc24f03350976010947884570a9c0f84207802247fa102c59f0a21072e006974303260734a3341c9a98e1c720e3c14503620e841a7418b801a5d0ca20819282e7155498a416780c602aa0a3c1b1002a07ca0a2c1af054206c2093c1d504ce4d7a092c54921f1048615680c8823f1aa438f41198a8e16841a840eb873a03d204fc3750ec5026e00c80f4808f004c077403d89ce120424185a50cad00ee2208585114222642b240378076039c0238011006e05ac0b78169128220c401e8091000d00f60b5803702d200ec0b7894100962a040238a891062004401e85eb0bd20edc1d985dd004a2a1404d888501d6047c04f8118823f01f420b886d1022072412884a70231046e1f484a6813705a40b58037004a00ec023801110622a240b7894100962a042f585e907661e94433811f151a026c08d8a970daa1bb454a86090e0d047e0b5816902de47cc4a0409b90ce1e9401b816b02d22a1401d816f1282012c5408047151201f418a85eb0bd20ecc1d485dd004a19ac08d86d522be247444384a707d22a4404d86ef0e0e2a5208dc09f082e18043048a950ab24c4208cd1f31519011e01d8037007a17ac1db816b02de05a4012804712822a240258d4f15022a4c3038119151a571c9d782a9150a) (ReplayFast.packedGroup 6 0x2a8c1a885450b561f8441687ed112e20144628d35161523162d585c70ba617445d48bb117460e1469848058fc2225c3f68b9d154615142d5892b1616171c2e98ba917621cb42b140b186ea0de40278975009a0dec551836f173a0d4c1e283bd0a6215542ab8d29175a27dc187880500fa02c48f7810100de1f6c5d087a709ca2eac326919b085a1222402c38109bb503409e4381821a2012058c37506f2155c4fb8555175a0c3c2a48ba706f62a8c69485f106de2e741a984dd00de02c45d08381027a44140868ba911ee16d42db8ba317621ce4b9f47ef96162e540508ba289bb155c4fb8555175a0c3c69485312a4d013e1bd837906ea2a8c1b78b9d06a60f141de87ef13ee137429885551a522eb40278605804a03221c0c7e50fb22312027c30f0f1e480c086810f100a2c2c0648095009e2e545a78381051a569a26ec37506f21fbc4fb804d06f62a8c1b78353078a0d448fa80c900fa00940278b4f0616181426e8d188c0b2e745518545240604f429c87e1174e1fb46994545821e045458585c7175113761bc8375078a03240278b4f0fde27dc185804d06a216ac1bc8375078a143c8cf83d723d61ac43ac86cb1742466c5d68bab0f1e18142a284dd19ee560a69ac383029d130626084349a6716ac5ce85cd0b822c2c08b892b87060542260c4c107f91fbe1e185570fdd01361bd837906ea2a8c1b78b9d07860d4c1e285f50b4a16842cd8ba1175204543f887e50fce1f643d3804d0fde2a8c5d289f70192009402788d1169d01365518ba1009a25d40378e14809b346408586e1004a01345a7897500de137c14c80b88fe304fc09e806f1a3225d43f7c04d021509362ef837906ea24ac0a98ba306de2e741c1837b1546043c0b583530fde1fd48ae891f027e04f469987f1173e34a41a885a50b422e845d2806f049a25d2694c54f0aae34623f8c5df06f20dd41bd8aa30f5624ac0a98ba30f1e05ac1e285410bda138c26d84e112ea2e845d580c50b4a193435184bd0909177e1bc83751256054c5d1836f173a0e0c1bd8aa3021e0f142c085df0b1e16245d28ba90b860d442a9854f13ee2e7c187814f0fe21f6407f8d13804a00a4064897492570de41b78375173a0e0c1bd8aa3021e0ef42f985f91a26164c2c48ba1175224ac27984f109ce2e7c4ba8bab1746180c04081510fe62374a87865f0cca2ec439c87869a2713441bc836f06ea2e741bd8aa3021e1e3c0b584d71a4a1fb44268541173e13bc6898ba089af1e3c0b58ba50a7a34d20a9c37906de0dd45ce838306f62a8c087878f02d60d4c1e284d7174e34a40a987e122ba20b43f6889702a201f40408975018e009469b8ba50a7a239c45089f709aa01345cf4d3786f20dbc1ba8b9d07060dec551810f13fe04645d485cb176234c6396877709361592694c37506f2135c5d3837b1546163c69b85471749054e1ba837906de2e741c1837b1546043c3c7816b06a604f46948ba50a7a3494126815312e934a61ba837909ae2e9c1b78b9d07060dec551810f07860d4c2d085471a61147e32686a289af0de41b78375173a0e0c1bd8aa3021e1e3c0b583c50a6e053c3f687ab0a3e558c4268b9f09b2135c269897517562e840648d290c9a1694905451f86ea0de41bd8aa306de2e740878383029e1fc444a8537077a163c2c48ba5175234dc2f8854f173e0fa428f86d50dae2ec439c87849a6f0de41ba837b154616245d4858106a20de41b78375173a0e0c1bd8aa3021e17042e28ba7176214dc36b8d3722c2565c48f4d3786f20dbc1ba837b15461e3c0b583c50cbe19945d586a30c9a2e842c984d31a6b21343f68d249a6716ac2e785c30b922ec45d48ba70e5a1b5c3ba4d31829e1fbc8ae87ed0f1e05ac09f850f1a6221342a08545173e27dc1eb810b1742013403789749a6313542698b9f07ae2e82696c6cb0e35344e1bc836f06ea2e741c1814f0fde45743f685f909a217dc1bd8aa302d60d4c2c9813f00de25d427c84f717562e7c3c8884d0a822eb43658510900b043c08a8b0b1752171c0b2424d86a61eac3f6837906ea038c27d8d1907860f14402810b009a00fc5cf853b1a5617b43c88bab09f2353c8e38d130b4a193412684889a570de41ba83c509a2136c2708ba1175634a62d2864d267e4c6424448058bf215642ab854d01922eb45cf8ba700961e3c5a79563061a2e8c40293af051a2e52692cb9d0706043c0a74d2389b622848ae813f00de03144ba4d139a32038c5d087ed01920134aa78b9f09b60f3429d8d131099346665b89f701be2e9265bc0e301ba2802580cb011c3e3dd41118f7880ff01fc14780b695cf32dc68c8ae30b062b9a68cc5850b162bba65bc58f0b26162465b4d15860203fa688c12b025e019c2ba415382d2136404085bd02a5343e2fc85f52ac21224a0886569a1b46f48e34d0989de0d42682c4f32ac134062ac83230e3533fe36e8774823716d408d4cfd8f1a161c2d88723293533de0b68545115133d61f4851e8dd71bac2a585cb2ac926068eb80e10b1a1ae4ad1890c89cb13944c0432d860e0cb2126c4fb07fe0932679c4e7232533c62c3874e99df3a54b8d8fda99db0da41ca834e99d318c411484670d125842671c26f0422588c1c9893699c3003401181ad26ea5d0c0c78cdf8736158264dc06513b53086349867c97db505caae85fd0c85)) (q (ReplayFast.packedGroup 6 0x23cc416915d22c244145d18cf317510c2e01d83b906a20c2c1bc837501022eb40268b9f06f62a8c22e83d70b7e16dc5858ba7023215345d28d19079a03b45cd86d907ba3ce21ebc37906ea01345cf84db00760dbc5ce838501022eb42a0829906f62a8c0b5884d105a0f5c32f915f0dae1b645d38b9b0232135c0768b0a87af145c1bd837906ea2a8c0b5803b053201345cf8081175a150426d884d105a11741dc835106de2e741c283c50d461a9431e86010826457c36b83d688270de41b78375173a1cac390837b154605ac01d8299009a2e7c2a084db114a21f44518867078a0d4c20a845d0ed64f3c22089f7174e154c5d283cd0826578c236451786f60de41ba8aa302d600ec14c804d173e02045d6854109b62134416845d07720d441b78b9d070a0f143ba87770dae197c5d386a3023215343aa8ba51a320f7426cc3cd1e75105626d816b022a1cb457d85b11a462e8c2f6807d0fd61eac495813f161601bc04b897487730de41b78375173a0e140268b9f01022eb42a0803b05320dec551816b078a16943ae859b17421a8c5d484db0cbe1cb41c8c5b125850c2e1bc8375009a2e7c0408bad0a8200ec1bd8aa302d60dbc5ce86d507220d442d285a10b360c2a1c8c081009a0e4420a86a9077110561c886010bea1b541bc836f06ea2e741c2804d173e02045d6854100760a641bd8aa302d60f14351863d0eaa19345d084db082a11045d385b7109a22949e7882d10fa27dc3ba85530e5a2e945d483cd0aea10fc236444186f20dd40268b9f1742136c01d837b154604642a68ba507ba27dc68c83cd279e1dbc79d441586f20dd40268b9f1742136c1b78b9d070a00ec14c837b154605ac8d385b707af2e9c08c854d174a0f7468c83cd1e6d0ee62fa96f70d5a1d7a1c8c6d506f20dbc1ba8b9d070a01345cf8081175a150401d829906f62a8c0b583c50d4a466c32f864d1742136c8d385b7016314945d3408180760a641bc8375009a2e7c1bd8aa302d60f0c1e28081233602c43ac864d17621c7ca058719174214c42a8854b13ee346437484db174e2e6c2db83010f9d0ce63ef80fc82a71c4c1a8408186f20dd401d80811762185c5a78299009a2e7c1bd8aa302d60dbc5ce86c102a61b5438786e706a22e9c2d285a10b3614d4185cba1174a2ea426d88fe82a70de41b78375173a0e141bd8aa302d60f0c1a992d10e3634045d385310aa227dc68c85b7005a0c2ca95810112ea1f64a088d2b114502061de815301010a661ba8379077a1e443c5878f17562ec45d680810162054e38787370f0902c61e283c323361d64372871881030ef41a8875700ff1b943c2403b86f20dd40268b9f06f62a8c1b78b9d06a60f142f785f10a8a01fc5d0808100761e2c5d885d3124e17145d18ba9025e11042298d1a810317c41bc8375078614ec2a08535174a2eb45d3852b1a5900ee26d85450b5605ac69185ed00fa1eac4958b0b0b8e174c2e88ba917622e8c396803a80ff0dd41bc836f173a0dec55185450be216ac2f7804d173e05ac1a983c500fe25d40408b0b070602c44908153053217b426a84e117462eac49385c30c9a2ec45d486a30e5a2c2214cc37506f20dbc5ce837b154615142f885ef173e1e2c5d889270b8a172c5d1812f174e0fa41fa8d1682a717c42d5837906de0dd45ce83c30a76150429a8ba5175a2e9c69685c10b961b545d48bb10e5a1dd2058c3c50f5624ac03e80c4810315140b585c70ba617442e68ba917622e8c5d3872d0f160e14ab188410fd62c3c19b407f88ba0dd41bc836f173a0dec55185450b5601345cf816b07860d4c271807f016204f40a989f70a86037c0408b0b0b8e174c2e885cd17522ec45d18ba70e5a1e2c1c283e92ac6228c426884110ce225c19c84150aca18e492640818be216ac2f78383053202045d1892717621e2c3d6429982a21fcc3f687a7109a0ee405b415386f60de41ba8aa306de2e740268b9f078601fc27185ab02d60f141c88b0b1a4a054c3f9824d0f4e2eb427280b717560a64326957b169d0e462d585c70ba617340738ba917622e9c5cd872d0f160e1429a91fd19fd054e27185f10b5617bc0b580811a4a2e8c3f689270b922ec45d3878b0a6a2132058c4e3173a2a8c2a285f10b5617bc0b587e10fd620144168897118a2c2c0408ba3124e17245d88ba70f1614d42f6407f8be2013e0128029021627da026c37b06f20dd4551836f173a0f0c1a9804d009e25d405883510a8a23dc09e813f00de2e8403f8025021634641eb85170eb2122203fc35306ea0de41b78b9d06f62a8c026804f12ea02c41a8854511ee04f409f806f17421fdc2d583c502a62ec42e9892716162e8c1c1815109b21fcc3d384e500fe2eac5ca86770a3d054e1a9837506f20dbc5ce837b154605ac026804f12ea02c41a8854511ee04f409f806f17421fdc2d5878b1112171c2e189a516162e8c5d3839102a613643f987ed175a21343d385330a7213945d289f717561b2c30a940a91130d4c1ba837906de2e741bd8aa3009a013c4ba80b106a2151447b813d027e01bc5d087f70b562ea4396856306f20dbc1ba8b9d070a0f1444e88890fa6247c27287771756197c28f47f786a216ac3fb8b0b0b8e174c5d48bb1070a1cb42b1889d1082033419b47f786a216ac1c180811746249c2e18bb117521cb43fb48f7973a) (q (ReplayFast.packedGroup 6 0x171439c87870f0a1b5432f858f174a178430195bd11f22374345863d009b1b1cb01403b86f60de41ba8aa306de2e741e183bd009a2e7c01d829901022eac0a88099176201fc1a887570b421d6c2cd87870e3e2ea432f8bad0c06104c08d8ba280ff0de41ba8099176201345cf80811756138401d837b15460dbc1a983c5077a02c42a58559174e27dc1da873900fd02c61bc83750a6202645d8804d173e02045d584e100760a641bd8aa302d60ef45d68603016222a442688fb11c2225c07387870f0a197c36a868f07621c1a073c37b06f20dd4551836f173a1c8439c8ba9022a158a058c37906ea02645d8803b077a039c32f87870f121ce405840e786f20dd40268b9f01022eac5d6860301f602645d8803b05320dec1b78353078a0ef40738ba70a9a046439c8ba90b5e0f5a08cc6f10f09039e1bc8375173e2eb4301837b154605ac1a983bd0a3216b42da85b90ab62ea45d18b0b0e721e1c33d8b9505220e1c0738b9a81f70de41ba8099176201345cf80811756138401d83bd023215441858553174e2eb439c89f70c061e1c3c2865f0daa4f949e782910b6a2e5433d8ba281330de41ba8081175600ec0268b9f082a0d4404c8551175a180c1264099807610541a8853102a20de41ba804d173e02045d584e105320dec55183c501f62eb430180990c7a1d541fa85b7174e15344fb8d191ed21db43b7956b27c61a2a1fac63d02d622a45a688e112ea1a2c44d8665172a4ebc5d140fb8a6205ac2a58559174e27dc68c85b711461f6468980fa82a30de41ba804d173e02045d584e100760a641bd8aa306de2e741a983c5077a18040a883f50c7a1d543ae878706a22ec430e85510a6205ac2a58559174e34642db88a90bda2d3447087eb12ea1a2c44d813d018a1994087897687eb05441bc8375009a2e7c0408bab09c200ec14c837b154605ac1b78b9d06a60ef41fa8bad082e2ec41c2841506a214c4389854b0ab215443af8ba71a321c842db88a90bda247c3f58777027a1994333810f0fde0e0220ac03b05320de41ba804d173e0dec551836f173a0d4c1e285a50b42166c5d08ba5175214ec20a4417877a1e1c3c487570e1e0d421fac1510c020de41ba803b077a02645d887370f0d02c65d485ad016102661bc8375009a2e7c2a0803b05320dec551836f173a0d4c1e2809906a216942cd8ba1082a2ea204cc37906ea09341b78b9d070a01345cf854101022eac270803b05320dec551816b06a60f141de85f507ea2e9c2a689f71a32105c2dd85bf17462c2c0768b9b0db246b4ab5829d052223cc4ba8b9522ba02641c0813c882f0c3c0b588a325d21f6414e81010c0a25d21fac5b70dae22a448f88fb0eea1c0c39086b10ebd09361bc8375009a2e7c0408bab09c200ec2d0811906a22e9c2a985b70dae4f3c4fb415186f20dd40268081175600ec14c824d0b360d440a885310cbe18041bc8375173e13841bd8aa302d60ef431e87552dee1a2c387854b11c21e145d388a90b6e2ec20a8c37506f2013401d8299010209342cd83510a62197c5cf8bab09c20dec551816b06de2e741de815117620e1430e87130a961d7c5d387210b6e4b0a126c24d0c020de41ba8ba907ea104e32f837906ea01345cf80811756138401d829906f62a8c1b78b9d07860d4c1e283510b4a16845d08ba5079a14ec20a8bb10cf62e54ad788e10fd2210c88284191a32009408543f586f20dbc1ba837b049a122c32f8601009a020401d829906a60f141de830b07ae156430e43d7974a14c45ce8aa3175204545cf8bab09c205ac4fb8d19076a44145d387e722ba152c46e88a1175a543cad785b311ce25d4186c02512f10c2e1bc8375009a2e7c0408bab09c200ec1bd8aa306de0d4c1e283bd02320c32126c65f0c020de41ba804d173e02045d584e100760a641bd8aa306de2e741a983c5077a2e8c185824d1752046c2d0811906a20c365d38553076a27da185c3bd0eaa308403f96f6849b19f40a8c59b0e721e14ac5875e82372e9429d84e102d616bc45485ed11c21fac3c9950f220a2d3c4ba8d1900960482040c03b05320de41ba804d173e0dec551816b06de2e741e283bd01022eb42a0815117620c2c32f86770cea082c5ca8ba309aa0934186919b0c02046c5d383b9175216bc26b85ed16161fac88280e91a310ee62cd87390f0a1aa43af411b89aa0fa42da88a3109a219c44184170236009403e808308250c361bc8375174a2e8c5cf836f173a0ef43aa864d0f0a2e841ee83cd0de22e9c1fa83e920a6427c1989020849b0de41ba804d173e05445d8803b061619d45d184d501022eb42a0829906f62a8c0b583c5077a04645d3824d233616d43aa88a30f0a225436a8cf486170f141de87870eaa1a8a126c5a10cee19d495786c70e6e1d7a0a8c37906ea02045d6803b06de2e741e2838507720d441858ba10c9a466c35186010cbe054408c8553174e27dc2db86d722be4b6cab54151878a0de41ba830b17421934351865f2336180401d83b906a20dbc5ce8385009a2e7c0408bad0a820a641bd8aa302d605445d3855b0b6e1b5c8d3915f09aa138c48d8ba312ea1e94383830d169e012c5e8415186f20dd45d2864d06de2e741c2837b15460d4c2a689f71a320f5c36c8b9b01da2c2c08785bf049a239c0a88025005201f4209c43912e90f5e1c2956b11e2) (ReplayFast.packedGroup 6 0x1b2e3e3808a8d7b521c9d884e712c11a8ea9081928d1f159c3a0835109ea19f2209c6590cb61d64209468ba81e5392333d1f717a202aa332d4ef05e20e84ba24433856a060205fc46b2499016610d95dc80a701640299659017e10ca303c2c51e8d181631693568c07125c9344601843647422f3c065041e083426bc3410676135a16cc3c5078e0b62187c1c3061d178e13a84ce8bc3033479f45df8c5611849ac45db88c24eda2ebc495271a5a122d5c46b0b551756b14969d2d3d16be3148f5c8b5708a48e645158a46109c28a457bac2a06022bbc0cd1de9159622e96828ac7218c8a883eb0a8b50041e8451f880a147a2a0d23926b2217c9ff453da1de0b147e5453783861ebc89897068a3f10446f0451784ae443a187c181061e4702282c0cd1e990c3e0e1840b03021fec42f87b1116e0fb41f580350066183c3088537061e03f4330953309f323743ed44e5ad763d8a26ec4972771135e130834e89a34e8c35e4441819a033c77144398336020c01944198bce1784a9344178fae050220ac36f0695104e15783f586260d3a1ebc0df0b1e13721dcc01323b90ed61b483930699043e087813c87631e2c1aa872d22fd0e1eb2890fc870316541b3813e861700a4180854301fd0c0e1de83c505050a66010841f25ca4b5caf885c90952272c1a8847707b90a461a682df072a0832126c76106f252fa0a8c3a30f0904e632a95530cb1046e2ee913d2a7a000419092d125ad04661f2890307b903ee1c9895081d30dbc1a740e780de03746c040b9aa1e1f4427240b386420d3a058c3672b4902662dd809589aa22a2047c16b0b2a4de44554081855e1864a41407f8a760f34445404f8c2a45f2026c42d07c500ee1bc837506de0dec1e18353077a2e74551816b007613442fc807f174a163c058804f12ea13e427b84ed09e62eac5cf8ba317421e441e680811a32042c0268025009622945a788690c0e1062040c37906ea00ec027897500fe2e9427984f917561e4427683bd06a60f0c1b78b9d06f62a8c058858f0be613442fb816b010217b43f5813d220a0434087838117522c2c04784570aed02061bc83750076013c4ba84ed174613dc5cf84f917560dec551807f174a163c2f984d102d60dbc5ce83c306a60ef42dd85b50b5e16f45d88ba717522c2c39c86eb0dee1e1c3c28bad1736197c36a83030c060dfcade884b11e60a448ae8b95027a02541c0404f80fe00ec1ba837906f62a8c1b78b9d07860d4c1de8099009e176c0408b9f09de13a427a8ba117462eac037921b0b7616d42d7829d0fce2ec45d38ba90f4e1ce437591b10dee2eb403e8b9b06060e041bf813881030ef41a983c306f60dd41bc836f173a00ec03f8099009e2a8c0588ba50b1e02041c0813d0fca1e9444680b3175602e45d184e717420f3428240b9807617cc1ba837907860ef42dd85b50b5e16f45d88ba717522c2c39c86eb01da1e145d68b9b0daa0c0cade40b386a60dec1bc8375154601fc5d2858f06de00ec04c83bd173a02041c0813d0fce21f43f2888d0786013c05884eb09e22e8c5d085bb0b5e01bc1e68bb1175211c428487390c7a1ac4b014081877a0d4c1e1837b06ea0de41b78b9d007601fc04c804f0bb617cc26885f7154605ac03e8081174616ec2da85af17622e9c5d487390dd61bdc3c38bad1736197c181837f01662eac2788677174220445ca806f0af60a3c086813881670a74301884a8103139c2758ba1175601bc9f4921a809f2a8c0588ba50b1e17e4040810b13ee013c3c88cdd175600a427a8b9e809f17e4268816b121617b403787eb174204f42778381173e01f402792f081032a8c5d2858f09a205ac01280b317561e4445285ed0f4e1fac2728081027902ce5d28aa309ea13c45cf954f17420f340378e0e81330ef41a983c3173a2a8c0588ba50b1e17e4268816b1a32042c01280b3175613d427584f1173e553c5d18ba1079a01340378ceb013217b2059cd19078617e40858025077a0d4c5ce80b1174a163c268816b0f2202cc0378ba109de139c5cf8ba3009a21343f688931a4a2c2c0748ba707d2146a026c5b50b7a01345d340b3853a1e445d2858f0be613442fb816b013202e42f687cb22ba04fc086810f022a0e045858ba901d22e9c2bb85b5095a2e8a058cba50b1e17e42eb853b0a7a14fc2998b9f175a27dc5d384ef09d213dc27a86eb17422e8c4ba8bab17620e1433280b10fe2043c02640b18fc21f9c41688dd22be543c36a86010e3902663f587d3027e02cc040c07d070101fe01d85f90bee1b1c288404d81d22c2a01dc37506f20dec551836f173a0f0c01d85810baa17842c785930b122e945d08ba900fe2ec41c2804d175a154436583511a5a1c7c2e186d50c022e8c04c8bab0cca457c48e88dd0d1618f404040998c9a02063569602809b0de41b78375173a01fc5d8838506f62a8c01d85891752163c5d289ff174e164c5d085e30baa16041a983c5077a177c36b8b0b0b8e0d442a7855313ee02045d5864d267e01343008721275a55aa040c30f173e2e9c36b8b9d070a180cade91ad11e20a74148882d12ea2e548af80950cbe0a0ca4e8164809b1934026407f86f20dd41bd8aa3007616245d485931742163c5d283bd0b8a281c2a785510aa62e7c5d689f700fe2eac32683b880ff0c3c1de837906ea0dec55185891752)))) (q (q (ReplayFast.packedGroup 6 0x37420c91a680db0b2c326864f2b6e1d8c2c085f50b4216a402982fb031a197c31e829300da1e2c09f835d02f608b40b58073045e208c8c387e9108e05041c580e301ba28d2116c17b06ba0a4c32f822d16322b2c4dc897515d908b6b0c83e4827f1b5409f8abf157a2aec55985b10a660e2c8af81c18e06147209fc78b05f60efc36a816b06c601cc0e0813f028204341a68979045a205c06f8921188a16c48af422d944e045450e41c18f160bec1df87e70fd220841dd822d12f207d420a406d80da314c6248c4f158628ac29985ad06c601cc06f8d0b032f1064485406d852605ec0368af3138a038477a406d86ba01cc11788230fd2050407180dd14e5014e0c68053170e2bac61c8bd9197605ec1eb405385f6063432f81c1072211642298811096a000c00294311a9e04640299637052a0c741d685e500da1b045f98c111862065cb9b46c182f62a2471781bf1c5517964cc898702f62c6214ac293052a25a20e0cba115522d5465b8bd7176a05ac1af89171dea07047ad439187220eb42f28ab915ca26d4564835d12e917960b583630bca30cc6088c311442223c29980df0bd71f6442545e586c605ac3c5817b0bca31bc65a8cbd0716038c7e88b068bcb05ac48b8c6d07af038c77a43ad97062d8c5b88a9d06ba05ac48b4391875a0a4c5c18b63170a2e0454e89ed01c614cc1eb8f4d0abe3d9218ecab9128a2b94564835d02de245a173c3c5078e56e2165d19b078a1d82122c2b305cd00b601686c10e3100b61e383c305f60c8c18e8321062e466c352864d0c9e197c0c686c12e561c5c2fa85310a9615443b195b107ba1c8439b873b114600b412282cb184a2dac6178c3918a6306c6248c4f06ae0dfc14984db0b0a0f342d68d5310890b2e1c882cb18d231cc6418c7b147a0cdc63f4391970e2e4c5c68b7d172227cc19bc4db079a038458d42cb852605ec1c882cb193e323464a83cd1f750b2e159837f1a423eac7db83370596140408680dd15162bca1c8ca5914ca293453982b3079a3eaa122c16d147a28ac4f98a4d02f60acc68f402d924e0e4401685e5048a1b746978d7e848b05b412289e88bcb0d742db878b0bca0a4c48b85eb18be316462d8a2d09b60f3407091728bd71e2c1c293f12e6117963c585e50eee247c4908817051617ac4b085850b162e2a4b0cb850b062e022f5c78b1152026426d8b7f28622d7a2f2c38507162db2016c5b70f1625e43bb891f0bca00b45b48b630b0a136c45445e582da17942f58a1b1442288c1e68976805b0a4c2db89790eee24843c5881706ae2874016896092f30e141c58c0c92c316dc3bb8b0d12350e463c58391052625846258c33144a307c2d8858509b605b41c2835710890e463c58b7517062c8c4f88b8f0716136c0b6839092c30d74149817b12c2317463e8a37070a16c40b683b092c31e2c1c589611942324452385b10b0a136c0b6884492c30acc7d849278f16249c6318c29194a294c6448b7b02da0384149817b0595249e3c585b7124e303c60e8b61143e0e2c1ab829302da45fa493c92716ee25845b7492786ba0a4c0bd892718ca29544bac16d122d249e2db8fcf1a4e1b7462b83850761228e4d28d3915ce249c4be8d19164e05ac4518a0316b22f9c5e1802d15fd228e3c585b712ea136c4bc88a314022d5c3ec802d020126965de8bb117b22f2c5ea8be505660f3482b497d97662e7c5e68961177d25e626d878b079a162c4bb89f9177605b48b949778b6e1e2c1c586dd1ab2469a4bacbb517822e844b0c6dd05664212495c4db150e11c42c59672924f2a945548aa7155e2b9c5568aab0716136c543878b0b6e1b748d34925801a2772481c5490a965bda47fc47306a123ee202943e91f31d64a9086d291ef12a449248999132018c4e584ad282d23ce0a281b12a4633b2478d3a32569239e0668d968bbb00342ee48dd89d213dc05248c587f60fe421587ec915713c451f45a39a1a168c45240778f6e01da452cd0d24ce0db491344af897e12ba44ec59f06a1226e0d78191035a069c0c7489784ee53ba44ac27925360e7c0d84893839e0bbc0d545db8c56176a445c0ef0a4a042a444c4cf2cce490a43ac49726c60f92434c5f92305015e0ee8056907b171c41e85790afa018c050859908ad219e3189458907b171c43a470580c6483219bc35505661c1441e8336909b155c2a985f90bea0f8c240484b860203f2088c1110279210e1ca8950908305b44be480586d227d23fbc4df2309146e2da853902da13541f4884d1126146a3ebc0dd06be507c3eb813c8fe7170c27383508fe308c41a78399074608423f7c5550e351fb62e48a3e8a8f002caf39319194654542a3859f0b9210ac1a843f78726064c0c8831312a1024629484b307ed015e9af8015085e002c8f5805709e6497c04892fa8fb70ef41e2827e8fa7125c1f547338c521cca3e8c133025a0db4a4947cf875e128492c47cb88d651aa3d6c6fd26d11eae10d84548f4f12d44a047a584a24e3a3c9c49b0c62118c22341a7834e337a3c7c0650f1308dc3c1820f041a064ca4782a119d91dd69d291b9083a2d6a3b7ca4326dd1d9e3b38bda8edb523c521820c8ebf102c93d92988eb74facb61936e8eaf06ec219d23924ea4404898843303391c1e12781bf0f3a4552381c89512351bae06786d9819a3b9a36bc0af251d) (ReplayFast.packedGroup 6 0x16a6001883089b307c40f993b128fe26fc13c8685036221a40028458845f1934117835f01c61b0409e85b7219108be11785a10b522882117c16b0c9e17ac6298c55131e16b43c683670fed031e157919b0ca20f74352865f0c7a15e42ba810d087e204403384572862031c19681f1047a26fc012920f06fa489c23880e7150e106432685e50cba1b0411784d88d8317b41af80e30b7629fa32ec78b0b6e17acad084db0c9e17b44cb45e58bca1682327c4db09b119363268c4d182e28941b38301165119362f6835f01c629dc2ddc307240510661eb84190a732af45728af5137604fc56e44198b6e17ac8af8919121210642d091d71571106626d84df12850f5e57589c515c22b0c57c813f879a2602073c47101ce04fc5718aed15e614e42f5413f88e204fc6668c4314da0d9c1eb413f81ce04fc1af830b07af0c1c06e9202861729cc4998a5109c617aa073c16f02d6251a063c63d032a06c400a81f3018e08f44df922706fa039c0b7816b150e251a073c471021a0c2c09485bb01ce0f5c20c8ccc87af09141eb82e915e90f5e1af80e3027a3c7c3f3887d05fa322c1598c6685fb136c1eb4245958230b41178c4c81cf039c12282fd09b2136c11785eb15851366617898509be17aa117c3cd09b611b42f588811456306c3ef822e85fb313c60f8abd144a30a439280df09b1091620c8c4281cf19341228a6d15da26740738ca4848b475c48388350bda2b3456b82fd048917b635c85ec8c9b106435c82e90bdb038c47244198a7217ac20c8caa8bd716dc1bd45bb88e216842f58c8f197632d44cc8c6d18622ff41ad85ba8bd7179455c82e915c917961b385a914ca297c5188a11126228842ddc28f122d16a61b380df11ca04f435c87e50bd630422d0cc3714c632fc3eb8ae888e311c42d0858d0b1e2ba22d0c47115c6165465c44718b1616442c98af086170c2c3c5841522be246448d891f121220dc3fa88a908e214fc2d084db09be2644ac889528b43053c5a291d7165514fe29c8b412b2231b229cc4db09be2652238c14f08e1147653184db14ad11c64f089cd23ae275a20bc16902da2a1c4eb44158b6e16fc4ec8b311686256c54880e7167d0c2e20a84170832136c185441995e629cc4d18c4901cf00a4073441794b232bc57087d7185d0c2e1eb888106161f7c6428af9045e29fa20aca65198230e43eb8aea87af0f34236430b910221fc3ef891123ae28ac60d830b131d0eb60f58ce3047d0dee3c591a686c712e4a5a432d855e07aa191c78b0b7617b218ec53f06590c366d18b391b250b9e07580f080ff136c2c5807e85971e2c8bf42b18ab20c8c38e4197864207c470281ea804f009c1588994804f00ac0138a5082234d4c0c64073823a03ca029cb15208900b601686ad005a1b5436686a90dce1b94374940b059618f4326864f05ce1a9432f805306a60f0c1b7837b0eba1c7c2f885310aa215541ee830d022201cc0cb80e301c226ea0cbcf1f032e0acc64481411921065e637814118c501ce54382e901c6065c0398141879a3cc2039c58f02822f5452c8c6900e6105c42541418b1e16dc18e8bb318ae01cc1c290c902810c762c7822d1232246c8ae87d9028208bc03989fa832f038c1b1831d149e065c630436394ca31cc64a830710960dfc159957f0fa90c762c780e30f1616dc18e8bb51462316418383850f9a469c1ac899309aa2cd463580971a9d0c763c5858f01c608b448b89191236247c8ae87d9013204f41178a5b021a27f452094310af20a2c8828bfe85d30ba418e8aeb136a2b24070819685d32b8456382e915a50c762c584db079a0a344e28ad115b203841598f18851b1e2c2db91a7070a0e2c5624111950e0dec1b7835300760c74088828d187228ac60d8c2f00e608bcb528470863b30cc55e8a251852162c03980df08e2458c0a0430d8cbe0c3409f8c42861b197c1868acb15da2bcc56a82e985fa08b41c582b3123620dc174430d8cbe0c341c880dd06c60c721c8c16b14a229cc52e8a4509b61e2c2db8593070a469a1b1c65f01ba0d8c65d819718d90d8e06e859300e605043f287d9283d0c365ee8cb514da329463b8c990b2601cc18380dd056647bc79084111e3104465618ab9156e1e2c2db897902210a362c7878b0b6e25e48af8919123645743ec828d01be08bc0a0807318210a365108a1f00e624aa117c0df109504fe5118c31157630546248c2702da164c1c5806d8f1616dc03641118b1601b626d91a680a70b9c352865f0596193c326940b0d9a1b543b195b70b0217d42d085a90f2e1c7c0c682fb00a601b4117811113520d8c4fb411182da04fc5f58aad174e2f745f38bb90f160e2c1af8d190a7e16c48af91a72a56246448d892109a625ec8ae87d9102e0444468828d061904fe29c839117622a8c5cd822d1a3204fa1c8c3630cba05ea1b1cd1902f50c765db819717c90a56477822c845f2d3c5ae8b5116b22a644f28b57196e14cc0cbc22d027f23bc425406d8596193432795b70ec616042fa85a10b52014c17d818d0daa01b409f8b6b15362d9c5b2940913ce1e2c1b180730b6e14cc0cb413f827e2a7c4d380e102f73bd47b082c51e3d04fe1ae865f00e604fc07181410fc21f9441687d902f627a44f889f3045b0e2c3bc417b8a7e03f209fc16b17162dcc5c48b8d13de16c41c585390f16)) (q (ReplayFast.packedGroup 6 0x1b464340eb84fa0ca41468c9f071e2fea063caf306160e1456a40558d861aac19080fb1086037ca5182df021a05e44a8837d072e0e64354871d0bea5084358865f01d6015407985fb08e20c2c0638a7314a229b40368a5c81e7311c6188b2f184e31242c885bf09b60dea075c32101f625441cc88430d621b5438e94210bea15442fd86ab08e2037c0bc94a305be043407580f3018e310c62486dd182903ce5398a6d0dba28d2075cacb15da1b7457940c7860e0d7c06e80ea80ff00e435882af2336194431e8321005a13ec1ee86ab0d520ac438e94210bea17c406385fb00fe25441cb80fb01e503ae8ba813c81bf051c0f5407f89f60abc23880eb00fe037c0918a4114c617b408681150af22982091c07f09f611c406f80ff1926168408681150af2330a06fc0df01fe038c1af81411916141c7b28f1f11220ccc3f5813c81bf038c06f814114ad037e071816b0f1a17b405888ed021a24342bc888d0a120f342348a5315fa295203fc4fb08e201fc5108a29143e02c41e6890d111a140a03fc4fb08e2037c03f812318aa552ca5d80f280ff037c0b584fb08e21e2c09a8c37185a31342db807e826b037c091c0b12cda2432075c4fb08e20abc29c80eb29760f5c3c585b702462ae45608ab7135a2ad426d835b23122102091c78b024605b407080ff15d201fc56f40ff81c20c1c8eb836101fe2434012882f03e605e416841238f1613ec23889b51366270c4d884db079a475c3928d5b26f103ae29c80eb0dba0f5caa580f281d72b2456389af159e04fc55940c7864200e401682af233613ec354871d0be217d4a1082b10d5619441ee86a5018e0df44df834f12a207ac0f98377002a04eca3f81b1024650c42d4811d0aea04c40758134827713ec157837d069e0ddc8cd89bf03d64ec42f8878512a219441ee863d0d4a06cc343828d0d0a122c122813b01c6037c505838f145504ee1eb8385071e2ac2063c321007200b4354871d0be217d4a1082b10d56031c0b494bb02760ddc0a4413b805a0abc8cd803909f61aa41909421018e1aac38e85f10bea0ac40b4857901f619441ee86a50cbe18f40d98687045e07041a7839d026b04d409d41c18c7a08f40f981c11ec50a36509823d21f508be196865f087e2044229845925c6122c25a80050b520914075822e82d303ec157919b0ca213ec1ee86a50cbe18f40d9868702d215d408e8067091650c433a84b504220a344df81f30e120704122428d81f60ef41ce92271a2108be11783d7082a457c48c890910f60a3407091d713850a3655c82fd156d08be0b5822e838313ec2388025006e0704117c0e301be08bc51241c189f611c41eb85390b6e17ac8af891b0fb20a3426d8ab901c226d20b4c1692a960e744df834f06ee43ec34288df026105a62fd812e818f0c8401c802d055e466c27d86a90e3a17c42fa942105621aac32883dd0d4a031c3c286752a960e641de811d0aea04d40b49227025d05a6190871d0bea17c42ba82b1029204ee7b1813b01c226f44da8cf9136504ee55c8abf19f22ada09ac135025e3d8c07180df1442289c67c8a1e823b114c22b80670af1031e2f885f5055e466c32884fb07ba1a9432f863d03661a1c06385790aea043421f881100ce115c2459431096a0474091824508e205a40b585e50276037c0e042459e723d24a178f66827705ac2c584df00de11bc44087eb070204ec0718244838305ac2c5893f0cba24d20b4c41902de05b44914123855e031208ec377024604741d3834e818f197c31e84d9004a0cb4063832b03820ba40b4837083830cdc0e085b123ae24548af433786e203fc19b8c2e86e3296419bc3cd215d0cae19680c7066e0cac53e8c53027e32c2195c1c123ae241c486882d0fb2457c18e832a866f0cb41748cda80730c84016940b0e321c7cac786d50bea152c35686e50dd217ec01c432d8b0616342c58cc2865716dc53a41c18382289450f8371045d07060b6832b0bb2136c8af81c118510cae3c585eb234e16c462542e9852a457c48d87d905d205b418e837b09b630b2174ca770a3a295c1b885ea852b16c42db8cd682d331546598cd902da0cda063c0c71872299407f8cc4818f031c61b8cbf14c631c414a831c818f031c61a8a6101ff0c74b2991d6818f16c4391915f1232246c48487d90e9a475c1d580ff144101560b4816d13ad00e6157919b0d4a19442fa85f1018e136401283dd0cbe18f4573803900aa25441cb837d082e0ba4185cae315da2bcc0368ada85d30f5c29c85b70bd6457c48d87d9051a136c5648d1513690a364d9831d156d015602a8a8707ae14e4174828d1572136c55b405584fa26e45718aed15e62b6c0b6806c80730abc8cd86a50ca217d42f880c709b20f7401c837d137e25440f5947f018a015413ec27d06fe0e1463d427d993e0e2c62d405586fa25444df81eb002a16a409881b104920d3c11c821303662c64029832b24e207e201cc2af233619442fa85f1018e1a9426c8055008200e4907947f065a26fc13e91f30d0908be5108a1f00da28aa073c35f0b7501560b5865115ce0abc26c80250be2197c2d4822f01ce04340098055001207ac1d6819528fe0dac0758af7168e0c2c2db85eb22be20e429f422f8ca20abc26c80250be2197c31e822f002604342d48055001207ac1d6947f06d603ac08b80e302f5) (q (ReplayFast.packedGroup 6 0x1a14533827b013205bc97d893480e70abc31e86b100da196c29885f10bea197c0478be9189a32b407080950d0a331c0d080b10b06163c66b8af500e615e2058c4d5060e05b419c8322812b0c1c070835d02da1e2c2989431013a302466b8295071e0a2c2c188170776211444887dd0a12103c18e408f82da1e2c29882af0b1a03fc5d38c2906ca031c4838911105a026461e9431013a2fd4625807f871e16c4391877680db336462780ff14f100de016832100720abc8cd86a500aa152c2a885590aaa1c340cb80290be21aac037865b08ba4ec40ca86b10a6217d432f863d0df61a1c01b9431034209e41a7835300da02c404780c5012a32cc66d8c55199215d407085b5087e01fc425409582da1e342c680c701fe037c4888c410b6a0252062cc1b01fe3212047c34f06a616dc04780c501ba306463a8c8101c20c1c2ba80fd087e01fe3ea888300fd03763c5816d0b1a031c07f89110132304a062cc6701fe303a047c6dd07160c04047883905d502c605880c5145e295c0478915018d03162db80c5120e031c51d8a7b011e15d448e843f110e01fc53440c78b1a1d3a062c5b7105a220c0478a3314720fa426a8575087e128a058ca7d14fe037c53585750b1a1d3c2da83e909aa10fc48388830945023e36e822c80db0d3c1a9858300da023c3c580b114ae28ec53486dd07d242fa058c0c5185a146c61f408f98aa031453f406d8b5a160c0d9878d19e224344888909111a140c06e80df01c622a44208d5f07d229aa01bc65b08ba0654298865f0c7a06cc342806d013a023c2c185ad0162031c3c68cf1121a2444446850301ba037c07188a9006e147c6b740e38802103485b40df985e03fc52c40dd8f1a16b43918d772182439445484090c26230488840c78b06031c6168c5514521e2c0b680dd07924ff406f40dd97f22ebc10580e71845031e06380b10b5a160c0628a7f14ae28643c580dd0766038c1e4820b1496039e0fb872d2091038e2c189c301c6037e57e8f5b08123cfa06ec583018a2864145838f0f1603741e489c302d6038c3d483ba81bb2864145838f0416292c0fb8d3b0761031e2c18a09018b0384183850706722242058c353069e0e4c05880c506ba0d545e440c581622ebc1ab8c2281630d941b0835b1739023e04780b106ca0d845d440b197de0d74628408f8a62023c9fd8c0b14f6336c5f78c51071e0a2c0b683070f1654b2047c5310c7a1e342c6874f120e24244168825011e30ac5138bf718a62ea40b6838f051616dc450825f09c601f4062898c811f03fc50b8a7d140a0e3c14585b70eee096c39281f514920b7c1e4810d0bda26f2014c2af0d4a17c48cd86ab00de4ec432d86b10cbe18f404781a1034a1a1404e80c701ba00a45ef8a6f19a231146698c0302da1e3418385b7071e0a2c40b82cb1226232c05883c915dd037606e8be306ba311a06ec36506c22e92014c0dd02da00a206eca7301ba29c2014c2af23361ac431e80df17ca33546248c070f1a33c4183828b1226205c1c680291695037e2d682af0d4a197c3c580dd17c6311c6028307071e0a2c1dd83b10fba32741e4941f15e103762d682af23361ac4352865f0c7a1c8c6788907105a4fd43bb838f00522c92063cccd17ba310c6678a6d1802332c1b2816d060e0e3c14585b10e460b2a04ec5f10bea4db2014c2af073a0d3c1a9919b0d4a1a1432d86b10a6217c42fa863d013a07cc8d58d0f090210fc22684bd02ca0434014816f02da24ca014c0c701ce16dc06f80eb01ba29bc6538029133d03ae6548a710052268204ec39d0bea00dc07584bd013a452424040eb804a14c42f8879510d2059421f8d4f021a031c06f80e799aa334c4d1878d0b5a161c67889091956138c45040df8f1616dc07380dd17be29bc06f8c0281cf1e2c5f18a71180a037e183838f0516212206ec5870e46593467840c7988e309c6248c451316138c67e408f855e01b4042c1a301e901fe1f484d5094501be1578677297601b606f81b10002064a02ac32100d900e61908055007214c4036c7970d521c7202ac321009e1aa44284039855e466c328863d0d4a0c8401680390d6201fc36186ab0d521c74a1085f50be20ac42fd805508e201b46238c311446309c6218abb0f1a0d9c3a7816d09b6244445485b70b6a312433a8c3a80db0abc8cd86510d4a18f4036808500de29cc5388a51137229b452e8a450f161c942db84db011d01be157919b0ca211c41ee86a50cbe18f4063835501ce32e46548cd515e2333426d878b070a1b742db80dd121631e41ac806f051a2d244d08685012e0312073c355060e1d3c483890d105a1f640738ccf15da329439280dd1ed23cec208810081cf507c57983850e4a16dc3bb40c788e22b5464f8c8f19323274643835f0f1616dc3a784db12122102042c471055e19d433b954b2976047406f857502f204bc06380e7191e327459d8c9717f61e3404240e786aa039c419882f0fd224343a78b4915e2037408740e786aa0c1c16882cd01ba0acc565406d8ca2197c03686752a9652ec08e8575025e3d8c06380dd15962bc45478ad5243e2bba063ca7113ae291451a921f14dd01b6328806d13720e44536406d8ca211c41ee863d02da031c06e8f391ee63d9c79480eb00da335464f833311c901b606e816d00da1c941998ca90822039a036cc8f1932) (ReplayFast.packedGroup 6 0xf6c033902521523adc8588e551f1e18dc11183352c92206440987bd118e191c2b38dde8c3712d423d91b90a4617ea2e5c47b08ea0d4229cc5392969159ea8a94b502a246021edc3db1292172c06e453982a21e1434083c1267d00b601086ab005a170c29c84b52c8e158229cc4b52c8e5c0c01683db0b860fe42a4928b0a72159c229845d07fe186c31691c50bd9190606690568c371e9c25a96470bd515867cb80cb1eb914e61a884890b82114a08bc501249900b625a83f92e06152408b8453005a0eae23d85fa805b12d41fc811708a613bc01694b50efa252208bc4b507f25c0c2a4856d0d1d00b63d384b507f203fc277917b005a0904b2a82ab063a14e2016c4b507f213bca5a874301fe591ca7084890b4a169c4e485610a265c0c35694f30f4e17640c98b1307562c0408b817b059200b22b0c7a7096a0fe42ec80ff05ba4d4c35386810cfa1dfc3a0856104fe114c0c781d12d61184e723901920fe11ac2e345618ac256d2304c1bf0c1d181e8e6821d0436397a2fdd3a5237214a468445ed8882415a2f5d0190bcb033c7c045d9800600044e745d3819e38922e3c5c7043647322e3cfc91d121b5c6da45c3896a4abc61086930b7e170c0a8873724261954002847508f60fe421283508b8712d461085c30de25c0a2e1c4b518421a4c2df800508b6115c4ef86e52ded16fe25a82b10b8a5c0c002845a87b712d420f83db0cd64b922ddc5bb1ec916f631688b88b77033484342aba342090c155868087b712d41ed45b18e2207a4ae140b9817219222d6c1cd039e0d3a2d4c2d5069d168610d91472455165620f830a8b2310142b1458d80c611e4087955d07ca466444c85108b0f02bc30443fba8460c5c3f783fa8aff1eb4b0e92048ab302bc3dc420587c608141f040b3854e02ca0b1c0631022235c25e8599099e02ac0b185788aa718c49fc432b8656436431496c08aa3098c138892f19da49922a1c5c9014915060dd824f226d14fea02834e8a731f6c34045318c6e49d2290c6f7297a0ff228ed2ad0261146e31b925a8a1318dc172833107bd140e10e862d24ed13f627e840307a5138e90e87aa89bf4f1c3d544d984921eaa260c7ff101257a2252c4632d1655ca074c39501d1128e2a584f3027d02ae00c80aa81fb150c07e44718096011a0a7c5bd029d11be1bc86532ae9115618d810a886b017c0554419808613dc064441788d608a44359538879b4abc916848b079907560ea935e882b44e496c440f88225212206c7550cad1026aa8845908f60d421ebc4bb06a10f3622e95d0877706fc9bf43b380761d821d8c4b906a10eb697e808a87570eac1d68be10d722fc21d6c6b70d6a2f8a1d5cbaf175a1acc5d243a9883a59e21d3c31f2a490e5e31b863921490e46245824927b101b624d806c871f451cb76438da9921e1a1c5d4990c390e16148820e80a71aac0294363858a0d8a1c0c0212e5203da08fc483090a466c2cf92f8809f0f0c0278615023d0df632095a886f70bdc936437183a64dd21b3c02300160d969c2842106ca1fb41fc43658afe4b9a1b1c1c303010d6e00c866686b317cc2604357846a1fc21aac63727b50d4e5968b3c82bb17cc0ae4343803a480219cd437235507de1b381f6866f18b4b4c4333ac02338a054c01b01510c66b1c94ec82d30c640b4409d813a0c02014c61700510cb600596b48123008404842018c660802195c43f0ddd0ca600d92a486470984ba3412589d204920efc00903bd076e00d81da863b0024b5a430d80365a0207dc31301f50c2e26193a8860316643f942fd8b361cfa177c5d32dbd0bae319911c85d318b491942d784c25012168d59d0f460eba166d4f901890b2e00b8668858f08a43b941f383e607b41898e00856717242e58684856317242e5867c852b033c704428d89d6132a145c639075109f6290835084bf3c7c280905684b7086c6c14245877a0efc16b422f8aa603d20f5c1eb20d6485c7d6422d897a591a04ac21b012907dea948595162d07ae0f582c30c0d07ae7df8ef2838303347b141a58ae20d420cbd139250505962e38397025205920b3c01102cd05ae1ca892e82d30a9c8c741539dea3d6c0e18da0806f0c3401b8b96829317d42fc8480828f0aac352414182a61a9209fc5990b820d4209dc5c30ace12a41a8413589421292091c4a12225046e31394a6813357946a5852d00420bdcadf95fd01ee186c1d086f90cf6026208ac2f305de0d3a087c479233a190a080c4f1267103fe031801d139d03ce1ff93f281d759f403488f511ee5574a9f941711c61e9c2cb89e281cf10142a040e386860d3a02ec40b00b903862a8804c81bf09d4030820d1a0a029a06ec5f306c5031e127879d2589031601181ac8163007c4ee40999a9614b4356946f0df102569bf91030f49023e20f861d2d7e1c3c2a8811a810b13bc2aa843480ff083c3a285a5251101ce20f88c480df1d441f096fd11b61952036c257075e413c8ca405584524a8a01cc21d08a900de0dc81c31e0500b67e682c71f6100a601c80550a961564014802d006e06840424037805a0c84adf8718805b0abc0cb4029855e466c35280550aaa15642a8854b0a6217c401c865f0c7a0c8401686b10e1a1aac0cb865b00de00a401b806d00e628945298a7723ae16344838911105a023ca18809d142a01fc53a408f8f16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41f47238ea906924062448ce6120860d24768456d896615b445847dda08e1f746e2488f8c660944964488d80422502443c5211c8d220e11491068c2741fc6e781b90c2522060668e788fd718cc10d87eb030521fe0658f3e90fb18b405f434984360d2243dc06104ea083243bc49524dd214616296f49097102c2eb47af8c7217fc4319275114e44c43d781c308164a7c01985d726ba1f4cb0d48498016446a423c259232d210e172841490830e2494245218436441a215d43b08560004290427d80ae008c35492f500e64b94293800304fa276c41c950883e7008c0f99622907f09bc3ec92af2b2a52e4a13483983de49ac258812101da50e241bc1ef24d609b403082ed05e2255a275c023011e4bd403992e509d6000c2e489db09951bc6adf82f7003e352c37885d1257920d607488338d26195a418c01f2cbd09fe011830b2d5609fc946482f8b925bdc265482b803e09b403094ef28ca24da15dc7ff1056060495d82ba905b125cb1a482580465a42411c62b11b11f7e34992ff04de1f7c8b7963d041608e41a745218a42588a1b1d1c106c520868a39696902f007403947f780c2446a325c2290c9605fa3fac2c527a51fce46696da8fe311748f5424b837e48fa047d53d227a023c12543658016005c1b247ed88161eb23ddd6e50f765bda3f5d14122751fa661092af23720ac40a8472d88c646ba2a9c49504a218d488791290e5a154a230c46126511f9e24593808e53118410e912f0ff21ca48e847e5a48e201a3f0c4630c051de624587788f9b11743e647df8d261d0c39e92552b291b6636c8f868fbb06e4172923e8fb706e491f452184de1f620f9c26f00460d9c29080c5064607ca3ecd595009e4aba3ebc0ef294203d235ec6bd25711e0607a81b32bd910ae349826f2a6a1e0421584c68f9b084c9164173adca05ccae147818f0256523dcc41f2bc91ea600687a7804201ca3d2d1c1058d024e00481e72a2a4bbc54280931a9d1e762d284808f2f470cb19479583665d323c6c85f25811e2e93c81828f0f572c92793e08ef35bdc61086fb22f1176e20285da8b7f122c2df47778c5a4b2a3b2c4592aa25ab23b1c4e711391d869dd81651161025e04b80c28ea33b043a890d5092e430a3a8c4a1093642d23a7c0cd1de11d3624a93808e83595433f473f951a04ca392c3c1078a0d2a391c3690695146e198851a8e3f45340ce471d843a086c72547199f0a032c78e47178abe3e1a027c5cf009d1c3611b9264818f086c06347098cd24752381c7c101151bce6de8deb037636d2378c52d01ed1bbe1e28284876312ac1d846e589d613d441f4379a26a55741bc865887af12b41eb46dda57247ec19689250a9e10ea36bc6590caa0de61bc95b68d9b197c36646a1aa9a20fc35046cd99de0964af946c18bde17c428846b7a8e217f4ae246b590ee03da359c00d0f1d1a9e00c88b28d1f002c9e04041855a13cc02080c88c2b1dac30a868921c919f6a0a876506ea46aa33bd4c92b0d19ae005925e81c34b5c2ec800101c119a600092d68cbb46aca4796a08ca7255c10694650782091a327c64f1cbe086c7e4464f844619347164615a1d61dac87645278bee17e42934613843a031a293c51108360f8c1ee800109ce4b9a13ec52704f9181e87590f10d12438a2ecc41f0715152e47b854b06a217042e48527141e53cc00292e48ba711dc47f45c7a8e204ecae245c380ce04fc2cec06713aa115a09fc47b08ea04fc50744b591c611e447b89ff2aba114c00183f10c8511461ee83e509d2243a1efd68f02790f6e8e3805f099e0294151937a870708dc8d5423fac1212849c641fb8c72093c96c83df22ce20241c19123089657442c29284823b019c2b4845a81ff376c3148dd2809f1bcca5d402d823a12d402788b108b600141fc97030a920ffc229802d08ba0f448a885ff0a52172c2f6404f823a0f2c01684b501fe27ac002806700d211441fc97030b8215242bc85f70b36013c11f85c3087a196c18e82132bb207ec2f542df81963d92155c0cb1ec507ee1228f9d1d0e3dec7c38f9b049e07ea122c0cf01963c7a11fc04f13d6001425a83f900d2176411f824504ff1864b854245831e51ec155423fabb20f6a027c02d009e5764357404f805a27ac03380052e0617042bc859b0b2e12d41fc854908a201a412286550cb61a5c11f804f11f1091607f802d023a27ac0028069048a5c0c25a80670b8215e42fb94b50dee09fca7082410bda167422885c705be1bac7d842df85be19342e9846b17824fbc58145d39c0638e472e85411c7d171e07f802d023a27ac00282452e0612d403385c10af217dca5a86f729c20f2c1fc8549087a4dd4028804684ff17b47678e5f21be3f24820854104364a048024245805a27ac033811d000a5c0c2e085790b36165c25a83f907fe01a407f85c32a2a1aa41ed86990c2a186436982bd048a031412485c6848b091413f45c78c26171c303846b0ba5181e0678f968b8f17ac2e386071c591936114821d1c7d186e8248749208917b62f690ed0c6e41022f6c6290c5a412206ec5c501b916fe9f092350c11159e927948887b700b425a86810cfa16fc0a8427f8f0a09fc342411d896a0f6c229802d08ae0014b8185c1023a165c03385ed0bb20f921edc4b52372186c22e802d096a03fc01093a513d6576429487a709de) (ReplayFast.packedGroup 6 0x3346d04583922e1ce499a875b266e043444180cd0b051d6e82b90191e3e118c10d82f50d56420a287c59f0a1d1ce60fb86d59e9a1a6606690708a8f440489895e889931a6412344458bfe218cb1a42b9a6ba391a145c87f0db107ee6f386271bc905f639c828b03ee0914390817d057207ec28242b98516091436c84c902fa0ae414581f7048a1b6406684450d5a411c032936f27d649041248213272e37ca222cf4d092e1b541f38445049209649b7904312364104315912b0fe21f72222c49705ca067c8b388091006053489191311e2201941a393eb0266084c2ae844508ba1dcc8f58da082fb0ae4145817d0a8e07dc0668f4d0c7215047ad454783ee1d6c2a380cd0f723d8a3adc547019a1ab47a44547819a3d3431c884282fb0a2c12286d909920ae414582450db205f435681c082fb0b940be854726de4fac35582490426067c4019131019a4b3c7b045478a8e37140dc8b1f1e2105f6172875b00ca4dbc9f582490426067c40191312482378435581b902fa42f23adc0cd1e19160e31c88b90bfe1efc8a391512246160a15cc2b90e73220414544c991061d6c9a04321892e132215cc28b019a0c820fdc49703f618e412782b9221d1c76401819a8643385414581f7048a0c841278f4d0f56206440987bd22a2448c8988f310b07086c231880f030601ec1ea83d10b060b14160813d0a765a3c28343218516091419086d889934b547ae43219e224dbc9f5824904261aac356817b1ec6060c172881a85170a2c0fb82450db20c84755875b1d5606ecafd927522621ce40c0432192320a2c12286d920fa1d6c83e90190c721502145c2450db22464190828b26de4fac124821309921c74756862b1172451c0c187398d563a0238ec213092e41fc9cb8dcf0c564b5489587f120ad13269b7824920fe419431592c91b9e224400b882320ad0a2e1908919048a132438e8721092e41fc80c824f05151326190891909921c7674c8ead03321ab475944c986422464832907f2032231410e84c9102644c43b98dce88cb1c74965428b918a0874590881517a60a2c23287c310820232274c7f3247113262a388c51032545400b848b2d26129c7204429899219c2190c91903ee091436c892108520f9c7548571203201941a3936f27d6510c12482730d9a0ffc35584e918421ab41904571892e1a4c12786390ee22054438857086431a4c24b916b0642053443881330aba1ce492584448ae307f43e695d088533aa412286d91232248434986ad20ca1aac0479057124640649b793eb288609cc1098e470d9a118c1ff84290fc6373a274c4e9098e15c42e89456924718e434992cb1246084c24586570e6e3082491c63925961f349b5492192423abc31886ab1d6222e48a389231d324fac10991b51ce1248e31888b90f4609443d58dfe9243420444381950c62126c80c8065068e4dbc9f59129053e1574b89491faa3204ca48ed1450071246eaca92af2b321df427384c6923307dc838490f893649f2450c2590c6244da448c54720c921a65219675069d0c8624b885f06420ffc3e9432187ce5b94b7b869306421c6c3b888692dad1186315846090d7128412c87f28fd7032c7a647a189161d2a3c9c63125911bce0ca81b90de51dde1ff80328d9b5b9405996f68c271e4c31887a086930f544378792858f5c24a369488845b102c0df91ba83ef07dc1164281801647720fbc1f70aed08b60fb8fb08023004406f41f7845a15ccb41890f03ed08b637581f7122a11bc80c822d2102391c35587eb21060b2478f41f783ee245cb41806708de0b1c1408eb708f23b3c920862d1c061e946c6428183ee245c23782c705025a0c12783491caa11e472f8337102a4404b7c85b98d5a39921a4c1f7122e11bc16382812d06019c10d80cd1e6211e44868777248237b2163d68308ba019c74f8e3f204a11e482082c724823712163c22910d60b1a140d68300ce406482b8ea908f241fc31692410c2507de0fb89172d0611bc0fc82811102093cb23848b2d06117435686ab2626086c0668f61058a47340c191cf080610043fd87ff09fe217c3e191010f7a0fbc04696f92ae216e46ba957c850311741e58e470d56086c8418f1f04be0b248e741f9910640620fbc3cb048a1c840ca89172c8e5a0c2b9806708de122c27383491232224432782410eca12242d38131025a0c940a681f91d7e3b3c01692571da20a0416282c30d9a2e640fb8aa083f3093c9de81f89123245c23789192c8e246c01689d52be224740dd88a11121247672e852121c1246e48b846f0bc20d2248cc349110703347884349ac8e40641a490651c8e57c401689d52102220c83f49178dd624561228f868ab70f441ea83ff09f6156a489c1b92395037e00c80de922315ccb41890f80c605543e8490d843606e4986829a921753c442e446f8ae65a0c1a3936f27d611bc5ed83a30e89242647686ab01c1037e25e80df102123b62b688ec920f06fc20748ff880e158a47ac1bf114123be3168223259523b62e985c691bf18b47ae40b5816a00ca46dce510d52393a46ccf6f0d523dc2468c5910ffd232e701846b1d9d10e60dc9635080e10e22a5c0cf1d5103862fc85f5005a03ac2ec854b01c1231612783369183189c45c48b38d2604e4acc48a387fe4cf2450c2510c6644da44cc89907b922760058bec8693)) (q (ReplayFast.packedGroup 6 0xd9c96b92e510ce10fc17a827d0e1607bc258812102aa50e2385d2d725ca172420f8487051a132c1ee913d0d86149a13ec43f10ce13ac24582f50db209f441c8ed51da21cd476b44eb83b61ab435584ea8dbf277c03e836704fe107c21f92f5290e14642e4828d099644f429386fb0e161aac0668f631eca1b7c7af44a58d261e74916436786ce05f441090e50c6a1292410c36702fa27b43ab46b78c6a3d92252c43f05ea1adc219436793be219c1b38c9b0dd50d9e43396a9104212947668ed106ce39e2252c867019a1bac0328e151ebe02bcb4b849b0f9226ec045427f84fe277a163c463058d09fe433827f10ce07d421f82f50dd6129499b48678aee219c49988210c7203343b88f009267219c7ed843f02fa43dc17a87711b89219e441863909b24c4a100c8670936095cb878200904310fc17a87388fcf05541ad45b986760822284c0cd1eb9129639c8023019a12944118f5c894b326c032944305ae24ec124826b069e12944f08463058e4c2487044a5893651a40a693bf2d090d9e410964484ff0334b548e78815302a413f43658a1241c400bc36506ce0c3428482450012005c0038f8700ca017c80c95b31d510d9e284830d20ae005c7d8817d210e18d43c98e46861b0c3428483671fd10c362848fe920ae0c742848e470a12118c2528ea9061a42043188932894b14247d880170b72406431c84a48b7314241228f871936420424d850927064202284c50505eb0d943f3933705ea091400b85090012001c2dc89e51c4a399c02f851b1c0516e62dc89e5802e278a2dcc0170012001c31c8e2500be380c42185b88a131f9c31c933705ea005c1a189e31c5a399c19890ff1cc21d5c72e95e72d6614b470185091cc91f9e00b93370dd627943f38009000e01944f447e7a66e27944f387e713db18d44f5c0cd1ec91f9e0668f5b1c2a1f9ca8a49e99c7e43dc3c949e793ca0bd40668ef51eca06ec31a843293cb279437580170012001c032888293cb0d0c17a49e388c618e42ff936b22a2122c98594a485eb0bd44efc0cd1e01275e10d81fe9377092449d42f5a66e0c7412286d905ea38b449a86390c62275a17ad33713be091436c863905ea326c44142f58c7218c44f084632dc2271435593eb05ea26ea4f0ce3f193639824efc0cd126a385226cc8b926ba1e8c0d984d893b35794ba682f700a209724ebcfa31f52326c7e542f584260bd47af49cf869e09aca7749cd89364dc226cc4d90189272631c862b2081271631a863121e5270e0c9823700d526f6318862b21cd26ee8778631126a398a4dccde70c5e37a218ac061152e490c18a8d1d05f126d68879129049259c24d9c143026126c610e92088acf159c93049af9ffa18c480749ad89e612224a8c9511f8524864908fff0c5e40020a8d2af02a230824d4c223220d269e31c863720f5256e4ad9038934b18e44be40f3836603ca258c01d09611bbe6e893011ba50a46034973b27760e5437782909347189c05f49a181963e4a4cfc693136e08dca66928b0f3b1e7432b499d819e3e4a4cccfe7132f033477f497d92fa40ec31990dc92934ec4a3984b3129126560678fe6895312a42119486932703347424991819a3d624c7c93d1282092424593cc931b0b9441446018c6e18024c5c25706a9261e01091dc930b18dc94849818fde187a4bec637207525ee19890fe9033202440c82ea84570644115819292f308dc01e94cc92ef08dcb9e878292eb18d47b6496983224a5c0c949618c7218d4813495b8c6a412a4a9c6390c6218d48284947887e251a4a8c6310c6a3f4a3f2c49b04b21f9489949478c6a3b2a4a2c62b0c6a42420eac34f04d207524a1c4fb261d01b6111806c927f0b248f449378c6a3c5a49ac463126749d488f912b2c3e0f42498c2492799180619886008f27118c3c9492f858a23c2041c74b08ce5064041931a925718e480d49278c7218d480f47dd801a01ca049c0170012024c0034327864e4a140464039843a1ffc40c817f243a00e21c3c01907b5047e278811e853b0a741c346f387961f7235bc1790de50f8635b83e08c9f07d432746a188f25c921bcc47906f10d662f8835888a311cc228467da9061a822d2c5a50cf922ae23c865a812f13b404b417d82f205f2146c8ab00020a3497248ab883e22ac8ea4923811e17643b483c70e35248631a86312021138e2af833512011296252910909c5246e88487aa8e5318e439448c58dfe01e2304c463291102d60df841124fe4f8405a8608868705f4448430b8686130c185806104ea007434080a7041a13d40219560912315dc7d844b189624b9a05dc0bb23ed21fe34a84808fe31fc483e484190424e7a40dc0cb1ed5203e10d8e468fe306ec9ae47e39a02570a3c9d1af0bfd160e318862b1bed05f63c989170b064fac109817d068e556c0fb86ab0a0a03347af817b1042060a274c631092a13a23c9c9170b0605f40fb87e320e2017c424936f04920d1caad90810f26373a3f1c9170b064fac109817d068e556c0fb90710d561f8c78c905f20ba20848da47e39e3e420c723846305e91f7612f90828f9b003c0034771837210ca2c1c77102fa245c02f8583109207dc3e685050c721ce40dc80cd26ba38523e6c8830ee3160c80c817d122e017c42481f71b9e41c40dc875b8c720ae2252c63909490f6e0aa83da8e73) (q (ReplayFast.packedGroup 6 0xe4c05d411d90ee43ca08cc05f0036055444582f72e9a0dec238852b014a58c42ba88a4817705148db406384ce02ea025c155007e006c2f787231149011e00d827b2c7a4a34a3f8047024e017c0aa83c923ee17040258a96808f4a3413d805f00363ecc156937c808b4a3413d805f0d1e1f9a01fc03f051607e401f8891008e011403191e700825b4c35486eb0861018e03191e700825b4c08c814a808f07e401f804523ce0104b69811d23ce0104448801b00c64cac0a586a92aba11e4a0b83792b760f7424586870c3248542144045807e479c0208045112243048148f91217656743d1920904363962022c03f23ce0104995803f008a0aac7cd4045808e018c0228153207e409482484051401054e02291e70082011cb698891007e018c2ff815324ea447c885910d03d60cd490489010436157472e8e552c4a11620f5d10b221a389410d8a8103fd054e03190b10b224392022d1e70082011cb698891007e018c10381190bd6054c8859275008a443489881830586421c9048daf1f29054e327864d2081011e01f8047023b22448f380412da6006c08e414ba21644343758f87210e26c483f4141819e3b9a08ed10b221a22e4007871328ba03341248ee71eca4f7478840c9a12a18dc80e4047807e479c06480411122006c08e804702824a7480e80cd1e29050640d8f9e823b224400d88cf0ac24a740fc40c9840e018c00d955d2a7e11e42bc866d0b36165c41e913507ba18640d64047a07a011c82640a79302188201fd1e7008200fc840803f00b703347af4047a07a18a4828404180c612f413d8041102101160a98f5d0a063c4201fc05b065e224432f806323ce05544a4856f0ad20324022804705da0bc4484803f07ae04140a58a971506508443396dd03d6029c72c403f80c6055432f91e70192011402382f112120bb402d8207129215a42b786a70282047401f84a2814f5bd4814405b8cbe018c8f381551292029c093805a814f4c248f3801b001e222c05384bb089a10b433988990d5d219e83290c120523cfcb1f90b88e27391c2d09018823b018c08e845b0ade15ea285c50b07b919ce1c587128977018c33984bb07ae174cb66467380c605742e984568c2b41f482b907f2c9e391a1c5c5f90e1e10b41c546078bee17e4288432f8cbe018c8f38155129215bc2b480c9008a051417682f112120f1402d832f0af60414251c14b152e2a0ca1096dd0d5d10c683e90570de6578220cd07d26b2415a197c2070ad2233c0a0848b07ae48e4082885f246e2a5a02dc56900c651740ee805b0d4e115c20c803f152e128c311405b87ae4ebc218805a8283018c35389ad08ad03260318155129215a42b7865f23ce003c445886705da0bc4053832f1212122c256844d078a03248fb824903420504a188139119e48e446686710ce618543034141885a1884a0381410d5d029e445860b0bf20cba020c01b014e01040d649d1937e19624a4c7d108b10f2609983c9025924261a5951a8cdb17bc2bc80630be612ec33647238b8215d42f888848d6b4e547ad414b82961c8c09545ef8bde17d429786b491a7465c46995d089d7242427542cd80460b3415795009117006c0aa82f706f651a44454763aa161d8a213c27f1f810426a218065127a274416b826b275e27541a7842702110e9e01183a70a460bb407a427d80ca09f409947b98046250425988f70f7257142b483511247107429193b08f73252429185d2853323dc96b92e505321ee4af884b512450f660118067000e23dca3994870a4614a41ec96b706a1182e30584ce80b7041402d4a05880e280e23193668abf157c43b4a018ac64e424fec161069927eea61807e93f318bc9ca49f7a88627d2498c93112ad1a2e203868a93eb0b5c4f449f38be217242e886b493e357144589551299613324abd30900d253bc4ab92f693df05341bd49e9a612273a03fc6ab00fd279e032866a93cb11bc37549e1a82e54fc1bc86e50999276e03483bd078a0a14a3247338e6657fca9745c18b8215d42fa852e8e271c4c35749bba8e222c42b785d29277003c8e3421f843e4b7a2a1c40709424e220a2c155008f004c023950d020a00fc2a1852e808b004c17b95bf2e9a24ec0a280450cca0554141493b85ee5d3402280469267019cb4185730fa115962b283d08f030bdc3c0974c90e3591cb41848b08ba4762433c01902aa4cc49214847880e02bc2508257273920e61109242860313cc18086a69043006c8db481da2d2022a3e1c7c50f86218443891a48b47168c0aa805f0fa222941ee85f72c620e1a389c5f9085a1c4c1c5432f82aa007c08586b5065e12ec297432f803e0554442815d065e5d123cec4a1108d1dc625092aa8e6b0194920453f948614fa08cc4792aba54fc2bc85f50bee57bc08c45bf881616fa17ec2fd0cb51c2e031911a8b7f16fc1f546ed80d244fa36fc45d2a5d182e30586a68d6f019c920468b8ac617fa2bdc06307ae15de2e5845687e700040029417021e0fcc321452d89421bb212ec2f704b9108eaf2852d05ee1a2a1bec26f2bf23ecc15383230e86082a1b3c423070d0bd60e1841125325224019860f06fa2074a99427f824215da13ec33b27250486090843f05ea03346d0817d0d6e1dc20f7c57b006504861b3886704fe04844ef80738046276c0018072824309fc36f931d13be) (ReplayFast.packedGroup 6 0x42044c780992109012607580c30092052c1b280c31b9e41c483e80391c8e0b1c82b80bd2102326c37881f2817b41f40e1865f19d20b3483f9697139a451c22e96d925310126011802d20324204317898f210a008c4a0848b127a09240348e47017a373c335804881d700e484380c391020fa4061803901d600b402d40eb931627aa061c039018603ac13f8ec481d700b476880eb1d3e0f2c01180691dae263c0248ed481d700b401181091dbe3a8475d8299005a03ac76e8e07045218a4034866b1b1e4fdc76c4109805a008c74f8ed71d6e24f44a080eb11ee09242458ecf27b2263c7668ed525ea1b9c2ec40c387d200e401680c30236410c0118941096624f41308069095200b406781091f31046e441802313d6263c0118941096624f413080690952033c04c8f9b021357c44f4835102860cec2b481308187220c01680c300720d8c02d9313089a046c28481090dd5046e0118941091624f4124846b04524d048ca88c90235113601180692162263c02490ae86c700b4251844d1cc2008c72e8e67131e18bc73283630d52398a226c023128224f4130826b005a12bc375844d0ba912be0118941091624f412480bd815e02f404544a3805a008c6fa8def131e0f646f9444da88627541d3834e8187030c1f443918c5e18c46f440c3804600b414c802d00720b3422680c309464102061c0230186002c8f891dd0bc9030e47b802d01860e4425784a3208512be01682cd089a128c71f864d048240fc057868912fd128e3dc86ea872300b40118dc51bd60e446f7444d88f2238c89a86c72e490e4649e839112810db631486271bf500e6448836d00724192211c2f71d65049e4ec842280731aac1b68ea9089a10fc093863900460db4841803903f6209483f84af20fa1ab4af893090e364c9c25183ff0de64dda257c023087e07ec1b28dcf0c72070c20887ad07b2421201cc43f095e41f409d86ad011e00e4349907e895f10fc1b28dcf03861d6a251d3b1105e521a238c4af0ee900e621f83650046066401c8dd91ca21ef402a444d86da049c8388ea9005a4204ace87a3101e0eba21ac9d52c8d109e0ee81732c1d0db61b685e0882f11e4b41436d824e0fa444886ab005a0db21f8c5732d06019cb74813086fb06cc451413b80464bd497285272e39049e1f8906507e20df480c8ea902760d94011842720ae049c8388dcf086a4204afc87df036641fc20b8e46886b415c24d86312702391a213c13b06ca415c093907d1b9e3c7c35582ad127e420a211c02307b104ee237893d0046250437894c30276008c00791f086fb0fc480c889109d6008c211836520e20df421344318c5641fa213c6ab210613ac840907d1b9e070c4208f1e8847248c476413b8ada14542e385cb02750fc644189e507e104ee49e826104d601a401189410a2a583409d834f0eca0cf43a243f18bc20fa6066827f1e990f6604c84228693118c1a443c98cfe013c3404393892a465a1c3c0cd1e950d6e722821b24464d72197c1190c6e425215cc6870c4100fe01f8177024e5aa40a580a90daa09fcb70827b89b2391a0ffd1c3291107ee850827f20ad07162b5892d136500fe41b803e808f26f486786272199011683e8dcf0ebe4192021cf5f1eb612647ae40418b0607ea01fc041008600fc80c90710c723ec494681b3057100fe0218041007e40a481b8fa9251a06cc13d8045204a0cbc82282c503021fec3ff9131019e217c8a892750db2110c02f8155207e51741ad403f807e010c94681b3008e0cbc31c87f526ba398a01fc04300823ef4aac8fc10c7200fc00d8fcf038a3f240228fbb24ea447c91c88eb1c5a118ca52935922560ffc1f487791f8d011602286ea80c716842318800808f010428240439122010c80c9081008e00fa021c5e10082010c82190370c62018c812874d1c7d018e0218041206e410c43b855d0b461baa021c891008200fc1c396e100860cbc45c914707261bac2ff886300be398472a849510ee58d42ae8d8502aa018c0ff43938436060c162853d0e9a42b2021c04111220e1cb7086eb0d1e010c124891b26250e1e8678e5b065e2144868432f8d5600fa0ffc15503fe499a020c891065e0102023c6ab008e420a020d01923ce0104840863300361c4c45c40479e3e011c723436d819a3d7c19ace1502f65bd20a3c8ab028e44d2197c03f12221baa0a9d04302a6439a186c62d21cd0ab635586f2855741743199012840f4a1c78986331ed507fea34892c83d7032c7914153a22a16f20a5d01904fe40da0a2c04123cd04b64e290d30c5e433a093c4271f61047649389a7202d04663178633203d02ee2fb860a80870554021404b92a625f2021c05f003610d40518bd1035900fe41b803f0152010c99585eb008600fc3788043007e05dc36c86d504fe421c2719084808700fc0258ef51e3e04840218f4c80970654025843f007e0c3405d893a8097012c34c40bb807e0d9425880bb007e521c9d884b100be0d940aa8897121251a41e28381079202744ff83dc817710741c383f11109012e01f8043896e521cb8a86a7008612dc1ec893a807f00fc9a2404785925bd201fc91703f202ecaac80bb009609eca2e803f008d012e05d9559009502ee01f89a500be006c0aa811900961b5405d855d10ee26d48408331023902ee0aa805f0036499c096836d0696)))) (q (q (ReplayFast.packedGroup 6 0x2bc10d80450d26075c984834f0eb2195422e88c52651080603281708107020c49341359b9e1aacb7582012101046601c8135005700e448b803b009e00ac355811920e2019c23c953f2aba505c5f68569095600044e5835107ba155447c974f281e0bb41a782690d2e0f2208cd07107ce019ca9f9417099a114437286c72269032608c80c883f741dc317907a80bb0cbc02e402b807607ec015907f252a40620fdc1fb00760cbc015805da03e18a480d402b83f600e448b803b009e020c3548dcf00ba41fc840802b203101762ea805d043b1284840405d80ba41f48389081210a24c484341fb8d56013a08dc48b2c8e538a027c0390076245c1f3804f087e125c0fd8dcf210e18d408d820121021abc1209019043a391a0ebc2690fb2075a120c0650856517c10980448403212c885933320fa1f148868873000608044fb90188237373c01c84970235087610d883083f700e402784970076245c0fd9083043a406431c88b9228e3c7c9cd8e46843b0f9c03293eb05ae510c10989e9008907ee01c804f026b125c01d8dcf023741fc08d8e46809f00ec48b803907ce013c09a907100ce09ea09ac41720e1013e01d804f20fd048e02685d2809f048c0fd803b20e2421c314804f026a4062027c91700ce517c1379601048e518c15383230d02013c0d54135843a20c4357412383f600e401d8dcf0482094c848908d024604d4250954904ae146484787c713de0232129c02b2101090601c89170076373c0fd9019210641fc8389081210e090411f907d1c8e0ffc33982290dbe57141ee85690a21090620581c3047e42548498e4d0c521d2493a85370c9507ee01d8917033251546e7901920fe41c4316968308ba090472341ef8b7a140c3d181b3278a0cda0ccc03b122e00e40cc81ef210200ac83f41efa03211bc83841999b9a374c6ea846f1182370c3d1825b075d00ee01d88808297102c851405584ae18e424b912b117221dc28b87c90b0a0c9a01dc055007603347b286011c2901560668f11019a245c01c80650296066409d80cd0e7201942ff87bd1ebe385402a884b1eba27dc7ad403b8d5600ea0ccc91700ca18c40cc813b1389066648b936f04de3d7a0a5c91700ca00e40a5813b019a1ce47a68e15015e17fc43187c7033212847af419987d6022c205824912ae3d6a0a5c065029604ec066805b0c5e3d920a5c0cd08de3d3205ec8e92c6500ee01d88808133101c2eb408380ca04ea01dc0390076245c0868099019a2c447a68639092e0b1419a808306c617fc3e391232ba2112c2c28e15015e07ec05e40838c720b142ff80830e4218e424b81f50f8e448cae8844b08ba161405e814b2b36361473087af116639720a5ce5f015e37b205ec08b0112094c9424083843a066448e818304921ffc3fe87bd2246443404195bf1cc90266588803b019a3d347888039092e033448b80650e72385408d80af1eba0b5c060813b0072125c16283e7050e0b744c4403b9102026448b806700720b6458880bd019a3cc40fa82c503de0d8c203830f0a8600ec31b83310296397c72e8e61003e1a4c15d86af0f6656fc3c08139120604fa01dd0ed1cce4394879821b0666007c984974f0d264bfc22e834f007619521b1cd851bea07ee31b814a83df0b14b5e8e671bea11ac19940bd96220b1416c8099122e00e40668f31017a38fc6e280af080e1abcba681b303dd02f606680671b42101c1b1830f03f602f487389f721c107ee03381fb21da27dc87243638b5608fc05e8e6085b3026448b803916220b64162968308ba591c24580cd1b420ccc8ec8e548667086c43642d9ad061174b23848b08de40948ec8dc48133220404c81f50072245c39c806707ce0b6413d85ed06660b141b190ed0296397a1b1d6bd13d50cce01c83e7122e019c39c809905b209ec87a90e92bbe58fc0bd42d980ce15ccb41955d08ba193c16c82c503061ffc89887bd2542397c316927485b343a4731862d0483191c3db9274813300e448b873900ce0f9c199827b04823a7c76995db1d9e3b5c16287491c0608a40c19613228e117446083e11da2000404c424180720f9c48b80670e720ccc13d85090072245c39c833307ce019c13d8b11058a0d8c30d82411c7e193405783b313062ebc16c80c086c70b1403380cd1c2a08a40c187ff228e1ef446092a108ba0f8400080fb1ebd0cce2378e9f00ce15ccaae968308ba410471f90450c9a4a84162968c84f709ec4f0432f8c6e18b484842c7892e101c917402b843a0ebc3e78299102600ac92842998942095c1d683ae851b101c432885b0a8a58d213dcbed282e0de400086970d2619e47d94261894258d202cc63700b107ee47f939083e723fcb044109a516129201cc89100720424832414b80b2086c8a1413b803e05c208dc74b0dfe0152084c0390bc103ee137945f2c4657e407d927281d708a4235807881871a4c26640bd803e0266034826f2bf20cccb1e865280e758344e7404980d2227201cc0c300e6012401c89a704f641c2039c049018600e4016908103ea0cbc01187132b3901260618ea90186406404c804901d60d940618dcf20e218d401180391c8e02bc03981fb0e5a118c9c8908119364a2c2be871727a2266c241964b107d01ce011841f25ea4b94039813b0b92121c14683dd0d8644f204cc04901d6030c011802d2032) (ReplayFast.packedGroup 6 0x17b492e429fa47249748808d891d5e0eec755429d80424c5c238950b2a850a66198860485270964966428d948601943b68211050308c41a0834e838b0f0c0e2427b8c621d32134c00313850986006865c84b717e4180425393b20f62090c179024109064158014847f4eac00a4017887e005a054c0a90029087e01f801482df05bc8fc41bd8d261fa20a7c0af049e1ed43e4914f0f4600cc045808725b24b1414981bd0712087c0a7421d8c5202fa103c02d11c612d423c86a10e1219f402283c52e4107ee10286e70cd107560ee81d483e718a434541ef8be212e44dd41eb892e44a20eec4b90d26570cb728555179e172c86d840883af58d4057881c83ab22c40a885c51841051e23c86932e4e0de400183e482734abcaca84b929921e1206ec6950cf253f2039c43b0dca5c92031c84b1d990166b17830d2085015649b8f0e80a7116c22b80dd08e614e2027d40f0875011689a86e5028d005600a88908073466ca9a4015802a3aa400a88808057251c765862f1d910056029804f00720114015801500aa01cc1009057203201648388199092e018c7234059a0ae0054100806700b2216cb21907d03ba517434996e5271604e202cd0191c8e3c7c8a38713273618dc84186ab210d0156029803907ce015475280450056415c84090710c6217fc9ca886320fa0fac0ee945d07fe09243108687085101560398053009e18f4022802b004a00e40ca905700b2019c02a407380a6245202cd0812032075c7234055a8860b5c0394053807200ac022804f00b2033406786d900aa3d3424b801504023cc402981dd2c1e517434996e52b860e6c1ff831703aa07cc3ac865508ba449435590f680a703347a68f31002a08047ad8405272a476c87b863900a5015601c802b009e016406786d90a0a125c0f581ef2dc24e5402a81dd2c1e51741cd8283054a0a7c31083ff2d96449202ad03f00aa43820f7c065288627d40668f5f0c621ad202ac98b00a901660278039005607bc0f580cd002a016437580671e22385410d81fb0d5626147b241fb83e605ec7ad88d1030507ce0ee960f084e1ba4ae141ef83de07ac027863d0056009401c8195019a38547888f5f03af086c0eb41ef83d6013c01c806905ae03343758f5f08de510c4f484a11eca27e47ad41eb808a4cda0ebc3af05321f3c40a8813080a23348988771030605fc182829c82e307ac7c54057892e1d2a027c04f008a00ac0b8801520ae41fc02b90191c8e11ac38982e910b61ef41ea966301b23c7a0b8c045009e00ac00a803920ae41fc0eb90710bb64c1483e81712101075e00a805921021284313823f22164e541ff925320fa0774a2e8249057219c20b8c1dd2bf1054e4e490370c5a4332027c04f008a00e40668f3106423d32027c02b002a013c02c8015019a04d478892911c2904d646f8f1080b301a40b8404f808a00e43758059009e58bc0a9820680b311bc2ea804fa4ea231c89880cd1ebe3d747988e15094208fc114953908d61ad41ff81b305721922022c04f1d52013c02c802b0016011401d803913ce005409a8199a03203ee31c9070808b0164027802b0016005401c804513ce03ec09ad333221644341ad9016808b00ac022805882373c7431a8f2a823341e431a909681f703ec315892a81f758ec83a40bdadd607ea02cc04f1229015e83f862d2031013e0158039009e02f402b80591d3e18e488580cd221a385426f935c80b3005410086ea80af015c74f8ed10c62442c8868e032dea01641628ed700df1aac769405781f63b4424a8057001601bc4f386d880df3b347688631221621cc924912b1dae117435683e500de3b5427d892f1da503ee7688ecf0c62125488588730e96380a05ec04f005600e405e86eb002a080400593330c72220a05ec0390056013c00586eb0cd60194b70933281073d5c3548f54809f1bac0158505008b0054140403b80ce2fb2015c03b1d5200e402284970056245c01d80bd009e373c0418444809f00ac01c8045092e00ec0278dce805700ac01d9056817b00e401d802b008a373c82b80bd2dd6125c22240bd892e013e20382ad23b50116015803b009e373c05e905720e2011401d89170072019c43886a9210e0a3434587b50c6e406441f8e472e1241f205ec03b0056013c6e7905720e200e448b803b008a02f44388067051a1a2c3da914701f6045420380af0f2a00ca08ace530c6e38f207dc2d72886517c137811504264a4c0d540bd90e21aba027c02b0076245c01c8dcf009e415c2ff886301790176033868a809f00e402e804e817b0984840405d80ba4204317908680bb101c1f3811b2c6a217488f856520e1013e82a905d055618bc2379060808b00ac01c803b008a373c83f862b058e415a022c03b20e202f4022802b007600e448b80670d56046407d805d008a013c48b40fb9ba603fc93a910b2262443400f80fb2452370a08cd05b009e07bc80940bd8072245c01d802b008a373c08c813520f2415483a907b017a3c7209ad057009e019c02ec05d0d15046683880392c8e5a0c245845d23b2515480981ef20b5013e033813a808b00ac01d89170072066410e8dcf008a373c2ff88632c6a415a022c32b00ce0114317862921190116830909103e64252015c0390076245c027802b0232125c1f381350d56373c8438635003e5d3c1008e472032)) (q (ReplayFast.packedGroup 6 0x4d61f683ef0ea210149608d8b089a377207dc10f01f60154087813520c9096e02a800904b60a7e1dc891684b7043c723810f0532043c832811d00aa04d682b800920e20bac84084631e3e245c20c82ad20fe15c409a8ea884a3033c0668e75238e3b92048c0911395043e08781f8826b017c8f1410f80aa0334004805d2b66030a064c0cd00b9030e48b801323ba3d3202ac0551b9e015439c405d8192245a02ac05d00aa030c087802d20ae096c0fc9081001a1e9c319829e821f030c02e905720e207e4006850c8187015402e80c3005a0c8c0fc40c380aa017406681f91e9a245c79883310d5a18e400691c71ec6210c73c405584a201540878135001a0aac153858d01850aae0fc8135021e0a66006850d20e104d61b3810f80aa094402e9337001a0aac14c80c3019a07e409a925d1cf1030e23c810f0c860f9428886c10bee46643a9843b08a6030c89a42ab80ba4cdc14c80cd03f23d3400684f28533017499b8073801a13b202ac25100ba0154039905704b60a64153c4e503f10a66006843480e707e402e933704b603340678073053200341534299819a37f474282991cf901ce00684790c8601cc01d833907fe3bb47358ee504261f3a12dc00d0e15015602e825b00aa04748098f09202a00340658f7f238e0b1a02ac0cd0bca3c2c7868f0f00aa00348e393331cdd096e12d85090a060474155825b0a061436ad984148a13140c03e84148a070174006905684b7096c06684ed1e9a13cead98e7889db471c48b425b819a01740068f30828f12f440888d704b6182a039c479021e051c321807307c913aea0996f70dc2570a191c0cd2626245c7988f5f001a261c8e38f4d064639e2198c0cd122e3cc47b2800d0c6e0cc43d391c71eb61c1c73c44e388fe14341f2425184a2138c00681f909ca033498989171eba471c4778e7889cb003420a824f2b6641c4723800d082a02bc48b907f00ce4a3c22e893882c709240b144e380ba0f3e99b905684a309441e784c3801a07e420a807d2b6641c421ac03b122d105648b91c71d510f3e128836780ba415a128c6ab04a10b5e23c893884a3220c02e80cd1e62245c7b2800d0a3603268e38e78817702ec452405d80ba373c39c805d83f2032402e825120ca0b5c723802d06ce41f447a908086cf1aacaf886f310fa245c21a907e85af0944723805d04a241941e7907084a3032412882d70d5a00b406689171ec63d7cb8b82e50c66105473c42d789c64c4a128c05d0bc106f60a4850e81934cd40fc805d019213944d3906520e2118c0ff8f1f20e2118c4d383cb055a421c48b907d20fe0b5c84186a9210a06f4840825111a6122c24d93a506ce3aa20dec021251606f4252848b0986084cac48ea889cb1784271c0cd079e3d3226fc2e509c90f3e01089e281930f3c832802d0192420448b825113524b3483f83ab20f90f3e2f080cd005a3d944bd8f5e875757c42ce89d507550b5e298850110a50ab605f85bd044603643df807a83330334709415d81963e3202ec05d029f1ce46e7405d83f2053c02e863902ba14140cc415d90e2245a02ec40707ce0f2c02e815d019a1e5c0658e4720e2420c2158f8708c64d9c9db9121083242041568ea882bb101c1f38e151e3e3d3426c80cf08c64d9c9db8f5d1dce4d648908f5f1cf23d6c2458c210c161dec2fc92311109017602e80cd019605747c3405d9e3e033c02e8ee6855b122c34986a70c1613cc7e2415d855a101cb239683091611741e79634829f0f2c0fc82d7210e391c6e78637080e245426c907f029e41c42318419276e4d9c8908ea902ba42020a7ce471b9e421c31b84d920fe3c7c3cb9083122a019c073907d0d5242140a7908104a21dac0eb8ea90976122c92296348977019c25d8456829f043420390870c6e35246a284b3091612f4b1a8ea9029e2192259c067096513668e187ca85af07e416b84b18c6e27aa16bc0cd019e3b9c16b80cf09623b9a25dc4750c1512d60658f8685af38546d08f4d080e4b4c2318f5d26b24edc9b391211eb639e47af815d8916055400c860b269e05742fb857505ad12ce22d856f02a112c6033868b1b410f2620283c8891f0d3c000800302ae247c402848e895f394c31a8e4489531da4981947086db0db46fc862f1bed0e5e4b083972045128e0df83b289073e4c31a8db088e3125c228c46323b1113624b849b2139112e843862920fd10ae832907f1b9e4b4c83844299b1a1a2c75f4291805a0a42213c06514860a02204c06523bd05864d5834f02c202aa1f8c065046a5b9a1f4c94520ea18a483d43e1a86a0f6635294290bee027ca5140ab80c202ac8fb84ed27a10a06108828104190f262038dc6877700843c943b38822103ca3694a4875b185483242938c4e0a4a1d4c3651b990e26b7287ef2b85075e25081d686c7054c016805886b70d1c1f84337ad46215219ac155003203ba199d1dd0dd50cbe3bf8737137e195a175c63305d50c9e07e84f90d190c8e057824f1032126c3654321a05218b485c42ab8556405a175d10b2472443488082ea862f06fc205863e85b3102c16c430f94861a120f0c23103c20442186d083210e1ccc83f430594861d04b9d430187525a2498b835085d34abc2e7959485b302bc48587d285af017c39f42c79d324ccc80b42bb8492222215cc39b137d0aae92e8ea6854f) (q (ReplayFast.packedGroup 6 0x36840168f5f032a18f4235862724ea07fc88f8f5b00420f440f0817723e20ffc2548205030e1882047c05700ba00b42848069014a252c4a682d708ba0404109808f0085017604c850500ba02b402b80a50a123d747988237136e245c9f58f650c6a114a02ec0ad00ae0294284819500ba3d72056c057014a02641b28e151e9a3684233862b015a0c8c7988057014a008422940ad8c563d6c12584df2771017611b8365001a0c8c1c1822b27bd015e0528f3f014a02b402b850900ba030e00486ec80bb029478f80c300ae017412640c38a12029402b805d018601a40df8f311eba36847b2868b0a7218bc7af41bf8a12029402e80691e623d746d08f5b11fe08dc0df88092bd65cea061c20900ae002421f80a5018509460ef80092e764eeca468ced0325082602b805d014a082470a846b1e610826052805700ba3c7c104824d814a3cc46d088710dd5082628480a500ba3c7c31e8069049a3d9441d86290e9254bc3998863221648e4109855d11764564880973b27764f2445895510c8a0924192848909165a9c3c8819f226e1cc42c085f50b4e0fac1f782e5036616dc29a84e1031a55f422a866280bb029402e80ad96223c9a02ec50900d20b5c0528f5d0a1201a416b894b08ee2534944821308ba0294a978f1f1eca14ac375405780ba002428480570026001c032828a80af017400480a50a1202b402b8f1d019e340c7c940578012094402b80a50a1208247ae405784a2002405285090c5617fc8918261052a119c02b87011cfe033c9e08eec852b383c230843084c318ac2ff91230c7a02942848e151e62245c3a5805700ca122c24282752479094605285091c1a3c6423182511e4608dcaa3881f1ce2180c79042518a1218ac31e85ff2256454424b954709e502b602e80a50a1202b478e80cf0e6a3e4a056c05d0132142400480ad04131e3c37540ad815a029428480cf0e6a3baa05dce190f1e0a52056c009014a14243159333019e551c39a8e6a8133029478f405d814a0174104825101323d1479e8e111e5a18c42318613225644b473a828b0916157405d4099814a3d3405280ad04c20294284809908a213a62038a031ebd11462208f3700ca212c1068f33049213a204cce1b0132383a130cd811b3609ec6d34251814a3cfc02e8209014a3d34284887b014a38546d080a51cf2125c2288f3084130174052800d27be06cc2b382091e8a3cf478d88a104a10826130850923560034a4782db285a4f7c0d980a504123dac6d28e190b0e1fdc73e42098a1200349ef81b3014a08247098d9f1ea6161c3fb8e76841300349ef81b304c20294284862b2666442c89b843110e6092423387010412018473f456780ba46ac006948f05b60dd40ca935327be4c8c0d98261014a1424aad820b07e20924419828b033620243e385671ea2369470c8e7d092e498a2b3d1370c563d32056cf1d1c1a3c946cc8a051e3101762848237014a01741098f1f0ace3d4479a8da51c323d0c231840723b24bcc2458497015a033c73e86a71dd5159e79f8f4d1b424b4c79845658f865c6202ec509046e02947ae800d014a3d3479f862b2666017229bc62b2cd110c63fb8dfc814b14242188195014a00b429b8561846e59f410245378a6e2c4a102d73b27760e5414282a10221023e102808e8a2f41f483f8499210109c603483472c8e15cc9b7876513e209c4996430d863e0632052c5170a1210c40348195061a078429b82d7046e26dcb9d93bb103e0e5429c82850c82140406690651b9e58b424594711162245c23a812927a202922a2c3d5223e1c7229cc6932dfd14de29b85010a1210c429c80cd1c8e41fc4d190810a7b01fc48b45398a02033410e4011802223f210ece4720fe087484345378a1210c4066905720fe252c4a6847708ba084c944952f210e032c2958f86861b0c3428dc0cd20f90c36186851b0a1210c4066806920ae252c4a682d708ba084c24c907e8a6318bc966451b8a360c369a18501086210148ed848b019a1424458855d28e2117403489172c8e0c3411b87892e76002412487871b9d146e28d864080ff01a4b4196470ae60d1c9b7867b00fd146e28d93488a5715cc3b3451b8862142403482d7129a252c23b9289046208d4109845d019a146a293c49f2af9146e034907f2a5e421c43483bf17b6245a28bc0cd210510c634c8b130862142428b82370a2a0334284825f20ae245c23193eb249a18d4843451788621454066825f20ae118c83f862b249914560668e4688631a640668509001a10c4287c9170812419200bd065002e373a218c0cd086114363c78916886300342848917082a1e3c2189332871709d496e4205801a0e2c20f82048a130a6402a8009053d140e2828f1c845708ac99144f39d4639c475891171d5908ae1e3935304550a660fc8299021e41c214cc299002e015214cc4f3021e0a6407d44f3821e391a175c2eb1c99129e24b84a689db0d3c34b89d089cb38fc231903687eb53141fa44879f0218b47cb4485abaa232c92644539e9a1e4c70a444d8b5e3d9221ad56f021621341f24419844203da1dcc479008a0f94b91833886cf055c48f415b88c6159a051c15b01450cc623f83388647149c0068817083e17748ea82050d82167ca63860d090a5bdc24342c7801a471a156c7eb1f250aae006896906e60a9ea48949307c9) (ReplayFast.packedGroup 6 0x5dc12689410522276c142895513aa1a74212862080ef015c02e80430a121aac026802d046e5cec12482511b9e41f484385312101014e11b825127761c14a81808f025211d49e89448809b015c355804300ae017428482372e764eec1248251009a01dc126809100a6024e13288348123142402e8043046e5cec9dd805700ee0934026824904c626ac2a880e92b82528c32b81b30c2e1174b6e84fb0a8901de02e80430a1208dcb9d824904a2419403b8e471b9e41f418b8ea880ef065402b805d0086142402ac2372e7609444db808f04c6510c4e982d3031a0c7c1898bc680a741947238dcf2102075c754404d80ba010c2848237129a415a021c0570d56014c021807700ae017402686a9005a59f47b18f651ebe263473c404d821e01da021c0b3021e01340298f5d00ee010c02980570d56178402e805500d23d940f98da080ef014c78f404d81860172021c04300120a7c02e404380a60404798805d00a6015402b800d0d56252c4a6804d08ba573c1098231046a02ec0214053819a01da026c94d046a252c23b847300d20034029932106ae0132029c94b0b4a253411a847708e601a402984b90762272c33b94c70da60b4c182407780ba015c059802d01221424b3e80cb01261aac7239057210241fc7548dcf043a11acaa080af01b201da065c05d01661424b3e802d05964204754907d20fe0a4c6e7409180ae01740488055001a0f9c287409191ee4bac21080908167015c355906500ba14240598e4720ae112c83f80c309b2373a059c05700ba14244a6894b2b9e08d411880b3001a02ee990834f019602ec48b40cb88e6272c091404d861e12e41d889cb009902ce284805d0166032c0738271122d039e06580b30baa17fc8a883ac811f01a4b9d838504c6023a065c50900ba2534109894b08ba02cc28b40bb8ade057c1a0812e81674194284805701661aac02e806920ae41f422580e68167142402b86ab00ae01744a585a5122e253411a894b08e6003414681ef077e0b4c98f89cb01661b4a02ec05d0a0603ec02e8057032a02ec1b2812d0d56056c35480cb03ce098478f8f631eca3d7c3f28e7882b708ac05d412d81760d9407d805d00ae065402a86a901963c7c096830b037e0b9498987391eb6056c79841bf84b63ce2096c05d0176065402b836501f601543558f1f046e0784001820d049204b205dc1bf0bc2017407d8299046e02ec40f81bf00ae082435581e726261ce42748f3084c308dc126870d00c2083413189ab0aa203a4ae094a30cae06f430b96dc8177017479f805d00ae0a6407d8209046e06fc05d80030012083412482610d5221ec125825b05ca4c4c39c815b1eb509860df8057053203ec35582370176000c1068249001204b602e87391eb604b4966425b9c3a3d9c6d584a31d05092e7078f331ce60c5c6cd40bb80ba0a6407d8209037e18f43c7878900c2033c05d84411dd21f84735420981f60a64006850c81f70174281805d1eba03ec10481bf00ba18ac98983bb1e61082607d81bf001a043c20486ea81f701747ae8209037e178402e81bf1c2a092c08780571e62096c6d0800901f64c147af40fb81f6245a12dc62b09b1092e1258467021e3cc47ad84050bb649a49b38e790dd6122c2f18f5e8497383c2ef8e16841301747ae81bf0bc206fc9898467001a137406441bf9e3e017602e8698819726dc00687dd03c1017602e836500ae06fc10486ab049626dc3ee81e7019a032a126c2d303ca0632065c0570d565bac02b86a9046e421c84290810ed6032c7c3878f00ca510c107820d064a0924126914f033606cc0c682d3091e1a74a89424d91aa241433787310d0e5b12125c05d04570d9402a4209819a01740df87a920ae41fc0108822837f146c0df805d06ca015c0ca8055046e0784001800d041a09240668dcf27c220248a88e470c12415a0f0c2370f061e3c0c99323055e0b541e082a12c820d34acf41bf819a01741b283e700aa391c287801720fa41fc006862b08ce07fc82b41018d52015a056c2d523550266496836680bb033483280cd00b9023e1e181f12b81017683880cd0132015c056810100ba08dc35596eb011e118c9ac907d103e420450184071b9d023eb75823700ae1ac47268e53092a4e54724881f1b0658d4430887324a6209c7118065041a09241c988da80bb040402e808f00aa00241758e3c820302b402e809900ae040411b887b0d56079c7238463037e07820f3c2370d2648b425289790be613bcac5815083c3422c755863501964edc7c484070f1e00246e841bf88c649a49ac8497023f18d475a410180ae1aac12d9018815b017482b4099819a41fc02e8099267602b482b9305210102b602b9057122e02b483e80fb001210aa07dd32107e2109a056c5db24d20e2c754409980ba391c047c0fb03f10176066808f00ba0034286907e811f033402e84c320fd0176066906500ba18f40068057013202b40ef808e815b0264723805d0d3218ac0068dcf015a420424a8565082902b600680572642032c7c383f10519026602e8099014b1cd448b40999c8e1a64233862b001a41f46e7840b276e1052047c1e72e0247ac98c842f0d9e047c312405d819a003480c90651c8e41c4253841480af023c0ca850900ae017405680a51c2a3cc404c8f5c815b00b42b0409980ae0294284805d0596))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c28c86f705c2565406f81e303de18d406680b883df087c4cb8fc1019a3d3c79e880b1e5d078e0f186351f5e41cc7f39063101641520f1cfb920de3fc484581bb0e3d037e0088013095e087c00981990c6a044c71d40bb8176033406f415d9fe218d47f340df81760044009815d0c6a268205dc011043e004cb63811b02262672008c0fb00c2004c06f81df0022556c13a946513fa02ea0efc1df00b642040efc0130c5e421c009862f13d5037e06f862f03b7004c6fa40df81f6037c6f741d78a6e25d47a840b99eb23c1c77c8f3b1e963da423193608083004c1c889b90c6a37ea009c041043e010407d8013020a073c05c8977136e08dc13693eb29b6063418887d68173010400f80fb002602e41ad8916820b51840718a0c817301a49b940418026012402080b9012b012404a40b980260124020853d01f501fe03494cf0d09014e03f80b88093010c0fb404181f6004c020846f0171002e0058048808303ec11b93eb0171004e02980410026010c07d81050012078c3c1805102e7010c7f38043132d04160208013008636f2029c0410026010c07d81d702e604146dd862b1b7e014c11b959f0006063c1328a4303e21d5441941058086076c0f7876f03be04140218994820b010c315810503bd07be02183f103be2654315810483bf3df43158f9283b70024021878f017105ce00980fb03ae0104021817303b608dca16800903261aac16d41d781f6004c07181df0026010407d8347008636e40678dac8083004c07d946103ae010407189c08083075c07d813b0026073c07d831d008226dc11b81ebaa4606320ebc0fb00260c74001800503ae073c3c195f90081075e07d801329aa001418e946101c6075c105959f046a010444a834e83af03eca30826b04de0d3ca16804081c70cf4071401380260d0c0eb821f1331075e318821f03ae3e92009c3430025014ea28853f078221a2009c0fb0202004c02980b90d5604041b281ef03d63fa20f7c10126a107ae08093eb04262664448900920060b140c187fb0ffe217c8a8873508863fca029c0fb0202014c6dc4101a8760052029c0fb020200546de401381f6014c00983431b79076e6dd86311b81004e029889102fa26640298013112218c40ebc17d200d05ceb3789ae820b033c7f6401380a6004c448817d00a205f44cc405383b60052028c62b1529004e35583650d5a014c1208013020a01443dd4013802603c407a839d02e607a417c405180a21f8a07dc1d70086079c0be80fb0c723ea207dc0fb03ae010c48c81e681f7075c0f380fb0c7205f402181f71f81079e0fc86371eca033431b908683c318b431b90ec83b30c7400a41d78196087c0eb80cb0632373c06581d706321ce20ebc0cb063a37bc31988e71b85057e356815e837f54440dac2f1137d059e18e821e82c75d3c0068ce1053a073c23f8753137e196a0afc1d30d56570ca69838882b7105c7f9413d9fb604b63199006815b003427192b10d7a008c98b841d254e0d44b4382b304f226fc056834e8247074cba1889f2b86534c36287ee822727b4087c17d00a9040613a936f0dd503ee0be80430e9d03ae42c903481cf20cca19922c81c30ba43c2959481b3431431a90b481af12e4033856f08b5032e4ef8fe8818f36f4b1582d88017002c2c640c392b618e44ad863721ad02ee25e816681733fa40678f7a816f1164a758456816b1aa447b841f0bb203840fd40b38976055424595370155025680386272009023e803862f2015015e47b82072a7e272c471404da55e13243404017811e013400b9071005a221c8404017811e015c93a88a71172453c8a385ff224645443d9817d009a421c1f380170e5206e4447877320fe4d7489b9081042602d412483cd20f901de70187931d89015e82b8e47009a0f9c03b80171b9e015c8384077811e01340dc80c7012a3aa484085950fe10136026906480bb11ac05c80ea809b0134047805d1c8e086c9658ea880bb0174885910d02fa391c10d852103fa058c840405da4ea44c42ff87bd20e2391c03b805c811b0f7c2834077a4724404885910d0bfe448c3e38863049e4b2c24b81eb0fa64ca48aa92d905361eac10c8215011a16142d9840308020dfc17f8ce719ca211202ec05d00ed023e0218fb080ef49d4898910b221a17fc89187bd04364d749c0846300f201ec22489d70ee6060c0da848d016e044c2c4835f27ce04f202ec21b08c601ec06b8182809b415c832804d0086224402e89171c8e1adc4868dce80bb010c448804d0a8205f402e907120fa15c48408553210d017602184651121015e005829e809b3aa402a905720ca245c347804d1b9d0156021889080a71a4c48182b10a5d01360dc92390fb644dc42f82e10575010e02e8057032a010c28482372e764eec1248325072a1aac0268055005a1aa40478053050a0a840c682bd00ee07647b14055809a01742848043046e4eec192973b0492015c128894d0d62065402a86a9049a024c03b8f310166276c4aa818d057a07647a488d91c3a36ac0eb8e828167142402e8057008608dc02a973b277609344d5833b122d0156026805700ba010c2848195046e5cec124825100ee01542f093130e7239e4057822d1eb5015635580548123092c7964077819a013602b805d008614240ca86ab009a01dc047c02d046e5cec9dd8395136e) (ReplayFast.packedGroup 6 0xf140e287550cae196c2788007001a1202025c095003e010400380950156012cba78013003e4a9c1a78011137e002c006839701d20da41b7818d0cae196c41981b30d0e11740618411066e5222074c0ab0096004400980952e9e26fc00f92a7069e03a4020812b0262056407d89d10b3215d207dc0410156012c0088013012a5d3c4df801f254e0d3c074812b02b204c40068695289e196c3ae857481d3003400892ad0286195c43f865a8157025400880ab01d2079a055c041012a007c00880130ae6591c04b89332aa205540ac8157015613341d582cd0cae4ab439e813081570044953892d069e1d5432b86750e89025604a8013015603ec07f804301c503fe0168011008603ae0ad80eb001503ee00980ab008604f202cc0591fbd02ae0088043288608dc2138099a7d6023a04ac0130086004404a9443046e109c9f58920812f08ec11e8099137d0106032806703f218e436a40138026073c020401380260194033809580860142029c31b063e064201ccfe70c723f52009c0430016004c0d981cf0626079418f8335012a00e402981730c7238c47ee83b31fae0034003802105b23f6201cc011008608dc9f58038812b0254b41845d2c8e122c008801306260c7c0e7804301f6000407a813f0a46025c05540fb839e010c0058987015603ae43893508157056c00840958026073c0218313063e025405580e39fb618dc80540ab805a004416b8335008626dc11b80ef041e1d840b2848b2b8a11747f98097801647649a840958022004c189831f066a073c1e383bf00860a1402c8fdb046e5cea02cc6330c6e4042009c0110086004c02c82d700823f6c31986372016004400580250ae6591cb4189332aa211ec0ac809706a2041c80380278022002c012802d03ba1aac21b85132e6e009c4b58b7880b3010c009804100a1014e74586391d250146b718fda808f133ca6f92b28083007c983401387860f1c00889b7046e25dc9f5818d05a60c4418d9435178e03bc00980412daa27a41ec4041808600e6b6380cd02b9004e008823701d21d8433c82048023004400980690072010410f8105039e245c9b783470ae6591cb41974d13f5010601c80410022004c0298011012a00e2020c043002207dc01cc44b019a1132009c039002618b454a80130022010c0fb81e0807301642f68011001600e4009862d20fe01048548871019e121a020d07f028a007c00a800d066500e6009803906c6431a01cc011005a0c82009c01300720d8c81640398022004c0169028802717b400580110026409443885ea8027004c00f821f002200348ee85ea802700440248fda8023054c0088041008e00e40098999002201040288047007309bc05580390e860842055c26f28c20014a6a963d112a038c1a7823504150146315801320090106009821f00a2087c4cc8013821e00460eb80cd07d1002e009800b0082004431490d280230104008800b2199010631a8011002618ac87640118026004431a80410226421a020c0410026004431a900a80ff0334b634011802201040058ffa8023002c02180ff00fe03ec008820f0426084412488912732432a008c10307860efc07f81010086077c32f8011112202ac03f863d0016004c07d8119041a09241b28d431a823a9c8319073069a4e84404880310c644c4453813903764f2c202817f059e03ac96385330b16183c24f84931152238414b41198016010c07d821302060f0c1df80ff0202004444880ab00fe004c1b28d431a823a9c8319073069a391408c81398e6a415208cc38f118640d44319705037610149e59361258e18441f585330b1611a436d8526820704040ef807f001603ec08c81030a7e0d0438c41038202002c07d94430e3103fe0ef80ab00fe004c07d8103023203fc11c836f106503fe52180fe8233083c10882391485040e009800b0086077c05581e92dca570c38a83c301ce084c21783ff0202224482a81191e3a0b242808b1c8203002c28240ff81720842055c00b03b618d46f1407f80fe18d400580fb00ca0ab203fc0fb00ca1b6400982de8083002c00980fb043e01fc4db8237269a0104a1d826f2daa588c100959f076a09a203fc0fb043e002c009832b04de4d9403f80650906033c07f407f81f6004c005813b065500e610f945f04de08444af94cf2ba5002e01c800b019500e607d80690026087ca3080e9020202aca2f826f00fe49cc2f984b912be00e2080c1d102ea00240c8823f062209b4b9a40e9a8c201a4b6a82372e764eec4ae810101d2073c0c682d307c1040611b942b294503860668f0680ff01a4080945f04de49cc4af807f29920d5c44987848157004c1b6400b815618a4005907f019a002c2d780aa8017053c07d800b01c2415c07d80690086224408195ab01c2004c0ef814f012641f2081c0e103be00b483240e181c203ec02181df029e002c016889100d2033479f95ab1e61038607d801303be053c049934081bf0edca38409380d2037c2d8809324e6519405c40df80d204e404981e903a9024e13980690a7e08e404993ba81770ec4a3840ab802616ea008c21f002600440558921017a044c4c88013017a0334b6840b9ab2a0e6429f81e92b861c4407040ab81f621ec109806104ea5194aad830b0022087c009801901760d0495984cf02aa0aa4245834f048e02ac39a8103152e)) (q (ReplayFast.packedGroup 6 0x87c008803f1d163a7401088ff05c200ec74d403f800e087c0718011003200e4b698013042600dc01082e1007605fc01690250ff644043d8885f001610e4814403b80ce505c23c955d007612ac2b480010762503c1ee89ff045d00e601b8019000e087c0098213002200fc01c805900420b8419a9243008e15342e1902e808f002c01b801304261dcc3fd885f00420b8415d93968073006401f803700160094003821f0026084c008944304665b240b084bb07ae041c19a82e1011e0086489800a803300dc010801902fa43da015c05f008e0aa49594021803200dc0be8021095e044c0cc40218056004400982332886019400c800b006e06e410987730ff644040cd824904220d040128047018213043de87b3239605f4003821f021a18f401c802f006600841ff86cd03da012c3588051013a0264950896300ea117406888e507ba1b444b84051801606e48e5811305ca0334041404b801606e43d9802f02fa0b744b182b5013100e60be800b015e0274089960a804300ac0088013001600940328019006e06e410987730ff644040cd824904220d0426087b302fa510c003803307fe1b3401c80210f9900e60058b37022600e40a590988073002c208840701b100ae00880130466019400c800b006e06e410987730ff644040cd8249004a011c0be80bd0056044c06693872da2437201bc007112100660038891000e087c00c807f000e087c4cc8019000e087c3189007000e087cb7180130242002c01280371fb64dbc13a8e391fee3a540639002806f3f6c008821328864dbc13a82730d561b341ff8e951fee40243e982c50f150066003821f1fd1004e0038013006e087c02880190c7200dc003803902fa3f0201cc039003300640098882806f004c01b8883003100de0038011006e00b410f8039009203aa01cc4b1003100de00380370092087c096403780265b4a00cc0070026006401b96d3000e006401f8891002600dc10f803903f204540058637121a3ad201fc00b004a051a01ccfd50c6e3fc201bc0110016012420b821f1fc63f54438812d005a3f9200cc013000e047400c803702fa00fc01c40379f4e18e47d74019823a0054448817d0071004e003801100160194a21821f27d60834107834100260f1c00c8891006e012c34980e7245a1c5430f861d08ba06cc1ff86a90116057426087b322a200cc1e8809681170044916845d00160194106824927d600b4259848b0116024404b91ba8117002c1e891d922a213047f2404b841a09d4448865f0492087c005802503da2f1404583cb012a012c0168437166e2d4c05584c11d1a02bc71940ab8016454447f83d100e2390a025c1f5002218f4005815d22a613040cd87b322a2200c89888a70ee60d7417a804a812b0f2c005809502ba13043d980330822012a04ac00b004a00b40608437166e259a045c00b041a092404891530982218c3d9808b012e00bc04c802d012a414a04cc0d30235025e10682750016025c04e80af095d022e10682750492002c04591bb012e026404ec11f1d4d026600580af0fa6391204bc20d04ea002c04a8ea3015e3902048c15d012a3f8a045c3e700162cdc20580950097422c31a9072806f019410693eb041e0d040098019000e012c0458065041a025413a83c70016009400880c101ae00b4b64821f012210dc066802503da39b47058efb006e3c0c057841112cd0246032820d04ea09249f5801128861a4c073922d0e2a1aa40a8861d091602741ff827d019a0534736916b1df9022e032820d27d6083c1a080130032012c04a80d7005a09d400896c9000e224432f8249288607d4005802522a6130416182c110c64544045869301ce13ac91687150d52054430e845d0b96122c49483ff0ab60fac796408b801606e40cd8803114e44c4012808b012102560088479101a505a045d1510f66004431e800b11fe0bd47a0404b800e012c31a85048097224410f800b00ca083412493eb01c2454c1618f6480330f1c1248007043e00440058025050a00640aa804b012a022c31880972d9212ec1eb848b096e041c07883350a320b84070923b070d025e003821f00162544490915305863d62045c0950096001c10f90110116044c86e40958096001c10f800b0c5e022c4a8892122a60b0cb68408b82aa0064003821f0022002c01296c909760f5c803848b096e041c44880f1066a06e428c82e10e3e42ea025c1550032001c10f80110016009405e8fef1f6a5b2425d81b907ae122c25b819b020e201c078833524a6146429282e10e3e41b483780b320d1004e032820f0682083412493eb000e087c00894430016290c4d5834f11220a2415082a50546004c7f79153098206e43e38041009618bc72980af011619844b7404b8f8e1ecc00580110c7a3934057808b005e25bc01984d501a60c1c19340419d5e18bc75a40138022001c10f944300ca083452193eb049226ac448820f06820d3c15082a50546002c04c915300820b0c00995f51da1004e005801309810106730862f1ccd004e00581b90336200c89887730f8e1ecc8a982bf0586004431e80af056a022c341802f12de135407e866109f20a5a003c0110026025400382370bcd001e02080130022012c04b80950026002c01280070156073435581108157007c1a782f102ae1064ba240078156025400f80410022) (q (ReplayFast.packedGroup 6 0x442014c023002a074c0178371264a0fec1cd8036801300f475f80292b7e001c014801500b6074c0d9831d00123b6c6c8840b2472016442f8687109e0faa004c015063a3634003800900ea3b4c02d81b30fda001c00a807500b6074c7698e7b0f2e3ae4006974f004d002603a8009002a016c0e98ed303660c740b494350d0e3b3400393b3042d01d600a8075001a017203ac01500b6074c01e8ebf1d9a3adc003802900b6005400f800b2e9e06c49ac823d08ba104a014c01500b6073c18e81a304f206842d689bf00ea46ac03b87590cb6195c34a80292dba55b42cf962101e901de00a805b039e09e44df807503a600f48d5826f049200247698ecd1d7e001c93a911f1cf223ec7518ebd06aa3a6a03ac01500b6062402ec0c90829016eba680150012016c11e95c10d5d016e005801480b3001c9da403d802a004c01e404b84a61aba023c007238900f600a8047004600b4004831d007a0314700960729fa12fc02c804b02921d8ca2994e50dea002c35782d52db901660c381be809700f40048e01018a196c02593b10dea1abcba78412809700f4b038015008e002418e843d0bea012c0c986c9013d012e0168009002a011c18e8023007a581ca7e84bf087a17d42ba8557024a000c956800b06de04c4173403d802a011c18e804b007a037432c403d805a014c33c803c80a75ac4a434051839e07aa025c015047a002a023c02d0046074c492928b264a570c252827929a626fa009c00d053a11fc0094009800e00540af831d1d9a36340258ebf0d5a102c76a80091d6e00343558ed30f5a442c0d9910d008d012e003801502be3b343558023005a1ab47698ed5247222dc02580771d6d012e35e837d19c10106003923880773afc35680410013001c00a8ed500763b34025800300124d642148e0308c63b12025c00700763b3420292752216229c886804703661eb43078ed30d0e4d6422e8fc4808f001c00f80150f06063c74f8213037e5bec0fe403b800e00ec3558d8d1da601163cb8e7880833b4400a8eb71daa003405880070d563b4c00a8ecd0dfa22d445e80411d8a11e4022894323f5010600a884b1b1a1e64a40823f05b500fe003822900b900eea7480148073152c743403785061a7430f402f83a6518411b95c928ee20140c640278322064c11e85ac804b1aacb9b40218d7a087a00cc0530215004e005823d0d45004607780f704420c6c186400b803e4a9cba7834f05da002a007c2ed0369001e003891680175d3c2d681ae800f004c005802500320084b418d05002211ec03385732aa2001c2379647082e012410f88a5001e573c3e891dd130e04c40ac80e5099a0cfc1848026804300dc00c8013007200fc0258051008e0084017803b019a01047a5862f1e89010601083cb0032002c0038025001e261a01dc013003200dc01c803f009601440238021005e002c109817f0ff644040cd87b10022010412c8e4d20d2241c1d59088805f00b4109817f0ff644040cd824924e60d043d88011288600ec0178ebe807700b472c402f805a002c0088907015e00cc1ff86cd216d00860238013042600dc028802105c2004401c8019005e00b401d909a805f00bc31780470032019c008805920d2015c82e4059805e18bc02d40478032012c0058013042600dc0bf87ff00ce23fc017862f2696004400c803f0072004c109803700a20084170803b0016012c0bf87ff00ce23fc3fd9101033609249398341116e217ca21800b0022037c2df848b07d60ffc36690a6805f012c01c802f008e264c020402f8022004c01f8233288600640258051042600dc0bf87fb2202066c124927306820d3c17d802105c21ffc3de87b103ea00e421f863d04b218ec3ea8879005e39a401d8e56805f004431e800b015e4a84017803309b611b403a813701f901460098213001600dc025817f0ffe1ef43fd87b1002200fc0fa801900ce10fc003821f0c7a023c32f802d00a2011c71d863b1ff202bc950807510f223fc01984db0b2611b2028c019000e004c109800b043e00dc01c8011009605fc3ff808f005a1ef4033935111fe014422e847900b201e471a40518016004c1098037009605fc3ff801900ce0094003821f002200fc3fd808f005a4d4447f96c901ae0144a21807f24e60d0429f810710be51c4ae2848b02521d7c1f783eb0a320ffc07886cd07e63fd203fc007043e00e400c8013042600dc01f8011009605fc3ff87fb011e00b4b6480d700a2217c033807f00b2505c23c955d091619e436b850b07fe0fac9a8407f807e09cc00982030022510c00c80d70426002c01b804b02fe1fec3d88039004a08cc0608007043e01fc0f687770d9901fe4b2872f0e4e1cac4b6897112e619dcadb40598016016447f8e91015e38da02cce8f015e38d2028c5cb0175012e00580370032001c10f81c30372012c028862f01c23fba028c037001606e4003821f0032070c803804b8366019c06b804b200500fe01b801900ce002c003821f2da6035c01f81b3038606e40258fdd0c6e4032025c0110d265b9430f81dd0aaa15da01fd6d3006e001c10f8013042605fc3fd9101007e18dc023829b01c5011e0098213001600dc0bf87fb22021ffc00c802d0072019c003821f00223b0c74b88ff033a3af4170803a807f004c109800b006e05fc3ff80192da600b401c8067000e) (ReplayFast.packedGroup 6 0x247f4905729d2057c0148dcf2102391c5029070801f0f9c01396f300160024007815f0d5a1aac014806303a60f9c05e803b00a65bbc02585f90d36020a029c00128f6034a025d4e92dde0e6c3058282807753a4143805f00360284b77803b098a17c42e48359262a50f201dc01b0d362374a9d402980161aac03181d329d200242b996472d06113c0428651031e0634000952329ba33b40834027821e087c4ef821f021e3fa2012c10f003a3fa2005c10f00163fa4005800f821e277a005c00b043e1aac03186ad2d06591c227857301221474086400b8d56012c10f831d043e009411e800b001e218c02d4025843e1aac0318024801f087c031800f004b0244012400f832a087c0138063043e08f4b798009003e0244051800f026a146407b81570b5a0a0c0d44027801200740144025804a009c10f934d2de6002401d805307ce087c051800b008a010442f80d11bc637ac28f87d281a3010442f8543105a433a029c21f269a00940138009001642848558ddf1096429a01dd02507921394023402f8016087a013c21f269a0654004801d004e196401482cd00465d3c02884ec8053419c721905320c60d4c07e4027832a0074004845d005e419c8298353008d009610f934d0d5a018c00483c30eaa195c32d802f2852009c001818f036600942f0803b20ce41ac83690532a3e3c6a012c21f0786018c3aa865b004a00a422e8053012e21cc0689070821b1d1409982ef00160f0c11e832f004e19d4b2340a38012499c02f81550ae62c1448f92ad047a044a048c01f125a0bb40e781ae80c708ec0e6811080a7087c0128045001211740668505079e180c7ad4025a69a52a4004801b01460d3c3aa811324cd007600483cf0012018c2f08365009626640128053003a122c71c846307aa21bc048401d803a1a9c1fc84f707b5014e4cc8121004a2244029810d0d2638e423183d510ae21cc048848b269e308434087371066267cada410d821a3a52031c5e100960024012968308ba027c2f0804b02b5014e02d91511c7236f430490028097045c017c21f0d5a1aac011800900a6074c0af8371005e0fec02f97170652187c99384810ca20714028804a80a7087c0b3800900a6139c03183c5047a1d5419f8657285219d4016944f0e89018e004821f0046059c02980630d56524c08f80670ae605dc01689d5026200dc1d381cd1259047e02984e7043e008c0a4944f29ca002c686971c822f087c35686ab004600e4028865b0cb21d54956873d0e76012c09782cd022e13b201cc21f047a059c011800f26ea073c01c408583a654ec042861e820f1f4409885d1255a195c08387450cea5602083c3450e8a0e7c1d283a3020e06c207ec463008d034e000801b03220a0c1df82da817b074c97b40278012044c3a2865b0cae009c098877d029213c41a7814306a1009e1e0865b0cae044ca14877f0e89002601380090685009e0048017843e032a004c0090027010c0654009802e058c00984fb002e1ab43558123001a105c30386c1058e131c8b88027057a00242f0906b20da034c8334009802e0b1c20b800d001200f607e86d48027005c35686ab0246003420b91c70016004c004947b03661b541f183ff017a1784835906d0182419a01dcd9d019a372a00bc00d0162007c20b800d1136073c0e6892d007611f423f9429007a0ef408b82a7025e005c4a7884d01e100ee006803b0d560f9c1f2811d8c0e1b7208dc2cd00e900ee006803b00460084670841d083602040e781cd002e00f449683bd022e0a9c09741199ca203047244117877a0e740e340a380be09dc051403b882e42cc359800d217600ec4ee8fe10036084c02282d1205100ee00686b30d5a42ec18e86ab0132027404b88ad0f4621cc410803b121e11741f292b909f6153c21d84f50cb219541098747075e40c481586bb2065045602f8b048227196c32b84f1289d04367f98e390692401a083c005026504160dc80dc802f46640d24007800e005a081c00703fd0406003879281ff001c08b40fd800e4cca07dc0070d1503be003961681d7001c4eb40e9800e21aa073c007032d03960038934817f001c05f40e3800e4dda070c0070fe5037e00384d081bb001c21940d9800e1e9206bc0070afd034e00388f081a3001c99440c9800e4e52063c0072701030e00387568183001c3d640bd800e21d205dc007221d02ce00393588157001c8ad40a7800e1fe204fc0072499027600388b88133001c93a4097800e442a04ac0070c9102460038446811f001c0fe408b800e1112041d3150c3d01fe003879a80f3001c8e14077805a0d92025c02303a60dc4025932480df50848be93b080c708dc02885e6805300a4037404591023aa2014c02907ce002401d81d9002a011400680b10d6200341dc8ea92c163b440318d8c808b005418e80451d6d016e00385fe8097284c0534045800e00a40228d8c80533afc011802900b61ac4025402f802a074c0178037806e4dd202dc01500b63aa203ac01519c2073c35e841b083a0c7401186e10cca26fc32c847f0bf627cc1a8405b801a032201cc1c7070100a600486b1002a1ab401482cd063a00e49ba8e01039e00f402cc3a1070100e600a86b10012016401b823727d600e202cc0090d6200543568029059a0bc401ec1cf0b5a26fc2064037802a03141cd82830476)))) (q (q (ReplayFast.packedGroup 6 0xae48f89168037004c448801b00be0c7448b88390669006e02f801b00560b5404b807d29ba0172015c01b00be0b6c1b4802a80c303bc83e402b86e6045448b401b80560c7448b8155003606340c981a10006199a015c91700560dac1bb81148057017c18e80970056245a02fc2ed0036073c1e181a90492005c05d83252a3a245a02bd34701420f4a02ac017011e095483f404d824e4d12025c0330e4a074c99296ef072a201405e834a80934ac42d440138026224201fc02d01f64d12019c1f5002f091400b83cf009207e40198f8700ca039c0528dce806707e40248057019a368439a8ee6802f00cc0fc8055002e013402580610132231c02d91510f7a197c021827f268a033402f806901ba06cc70a94a5013600fc1ff8ecd2dca3b3a034c04b002e033443d821300fe02a41608213008609fc9a280cf1c2a016c8a887bd08c6529403d809f08060232030c04d0096018403b934500be026402d80cd0a0a01a42b183ff118e44c47ad801702fa024c70a8f5d2a7206cc00b817d0126188434393131eba08a4235809480c31ce4026c01700862244053887b2ab60dac13a8061002e05f4021805b013a448c1c780791b9e41f405c8e47009a1e8483f40a7818a01e600b8079268a05f46e79071210e01a4ad5907d012641fc723822908d654bc02d80bf00fe029c02387bd048a036c29d8361011a598a062c079268a3aa4723809b892e031a03cc0771b9d00ce01981f88093012c0fc403380664d1403c802d009101e60258033268a015c0739071000a04047234033802e010c448808b0082122c2038017018a01e41e8845d28e2162c26981b910be1ec488083ed087200d401985e9033a146429985b501f205b414782e1013655f40b7935508c641c204dc09b19f5031620380e280a705dc016828306061a7411d95130319009667080210dc2073c20d8023018a19940e485ad05aa46ac0e580531396009429480f0812333840e781cd00460034599809111e6062a068c9bf2b8103264df86ad06610316af2974d0dc20972028c21f0046074c0628195002e0f0c02894d32b864682061c21f03a60314a438e272a7502f611e818c816f3aa472384711b9d005613c8014816b0cb410f40ad815e52143e08086802b51fc00a85ad2a620d3a051c4a1019102362c7808c8033153400c40a1880e10146c3409784ce09dc1a74085a28e1e8c54982b701d5017e061801680af041400b4055879602b402a934900bd015602a80f720ca03dc024907101ee015c24a80c71c8d015e07b905680ab01241b2804b002e010404e9101228e57a46f181211b9d012e02a80168093005c0218891122e015cb3e8049016a4d12024c08500ae005c034804900965574a0b953f08f212b41c686a906f2028434f869d0472025c2bd8569122d025e23c80692aba10b438783dd280e27fc1fa86f880971aa407b805f01b2420c02d91510592097c06f804b0df606cc31183ff287e0f3a02bc05f002e025c07b805701a2010446680e101fa420202bc0170092021404b806900ae0f3c04b86a901ee1bccaf283ff01c5025e9a28097002e012407b9081210e42142968ea8812f01a404280970d52005c02480a3016e11744f0805f268a033402080bd01fe41740748ea2817b424c0748ed2812f036402f4085817a4d1407b8085002e010c448809d00d2034c00b408581ee017c07980852696005c04b92530d52034407080fd81fa096475440fda32e122c44640e1802e01248434085802e012407b805f01c2021435740e1802e010c448804901c103de066805e81e702f402f81772685039e00b80990a8e010205ec917017a005c02188910092017c05a86a9019a0386841907f210e1afc82b40d9802e01a404e80cd01a70e3c83e40b5802e012402f809724a603340689081210e1e7405a8ea881a3033484240bd80be145402f80cd002e010c448907f002e029406c8dce816b0554034879f123e0c94480855d1291017e06880b5002e010c4488f5b1ebe3d3402f86a9002e3d84020910100d2026489895e91b42447c6858d0700863c7c0bd80cf1dce49047988e150306060405e8213044e08940db8f5d2e760eac05082491e7e1174070819f09fa027c24e849105c613fc422405f802e010c4488f5f002e3d8c78f82e502fa3d9402188290dc639e428c805f028103467af80170086224406880d3016a3d6c00b855f1dce02640208065226244040738f3101d239e442495e91b41039e13d8e1481a7005c02188911e7e048478f40d1802e010c448817d1ec902f604c9131045211ac05f81830d72029a05ac017008622440dd8099013a039c122913103020ad47708065071d024640283f680a7014c36940639bc6016c8a88d851bd65294072851e803b0ff4aab89f30995005e00b80cb122e0194048806309ae0072056c065122d02a6162807e814711d434d86d72aa10286ae2806905fa083a048c3c3003e0bb44e34085805a02d200ec01d0501020e05680a880c7270410f401d80ca007202fc21f0629014e0c281af034e06b2025c691013100ee08c8e4e80530f1c1e18243291d009e9ad88be804b17442e69472803b08d42dc400f804203cc670400b9b4203fc6f84009821e002c00480272de6003c00e802503a6057c355906520ae00dc72380232cee0404838400f801e0f9c013810f0016) (ReplayFast.packedGroup 5 0xffc048831d0d02122c2fe82ab025e053401282f7003202bca4287c1011100666e88dd70182376200ac033043e0034001916d000a01ac67081cf039a008c4928009002a540404186af06020bcc06440138066087c006800322da00140358ce103420734010841b083a008c49282130026002419c847f06a20054a1482b32d0d005603a80028027005c10f82132356004c111907e802700cc0018023043e249467081cd29fe00348b6800500d606840d9802107fe024472686810bfa0aac097839d0092003e17b803a800b005c10f8ce1036600841ff8023124a00348b6831d005a019c0408959001e00140b882231c9a005c11193f31c91003e10f8ce1004200b40408959004624947568eab001e3aba002c01721020ebc40a87b1116e1bbca428e4b26023922001d345043e003402e8917003e477401e40019122004c1e7801b00024d1418e8045000a03346e78017000a245c0668e47016e211c36a80032695001600b8da10a86022c48b934b092e1b54001c067007d00064488013079e006c0009335003a000c7ae80cd20fd000e0228003000a3d843558f65002e3c7c4c580e51ebe00b436a400580060c740a786b1000a3d6c01980451e3e039400c8505036600b401b40058066074c0028015006d000e18e814f008a0334057802b000a005400184b4805741f4208806100b603543d98030803b005c18e863d003a0ffc061802b044611ac0178deb093237bc0168062805f1044005402b863a007431e83ff018636142088e5c803b4cd42358046800700cc011800913ba4c9402580030606247c076801c802b008c992805105720422002c0330046074c992839b00a50006019801b079e2244009831d000255e40d981cf03a600147008381074222bc01680151c020924005809d0f460154031801980b61ecc2079312802b3b346c688cb02050016abc934503a60c740a78407000a1464055800a800b007c0d980f501f200d43d88040800300041e181cf26ea0014017804c800b00cc0e783c7077e534c22f95c305050006000801926ea005402696ef28ee117ca3a8005047a26fc0b583a1005501369a2804d008900560d5827901a2005200cc03300020c740e98019268a380402b8059115d015e700802d0d5209e400a806f137e0b543ac96dd037a196a00cc1d3008a0064026d34b0146002a00cc1d300025d3c01789bf0eb2196c22e80b30017146c7ad4001aaf2074c022831d000226fc48b801f002200240d886af04920534026801700b602743e391510f46021c02b808f00e202bc0054001aaf20c741de80190002061c0e3801080330c7448b86650012055c00c837b0d5d)) (q (ReplayFast.packedGroup 4 0x1b84ab691ec800b087c18e80330006087c006801f01620014014800f257247ec1ff940f0c0e55b4004400f843e00448f686070b3e003a008c033043e003405880050052007c00183ff281e13bc085800988765d149ba8e0104ba05340d9824900ba053c05693130075001610f800d0162007c00180050072002423e847f001e013c8f6400f803e000c10f800d0d82467c2888a3f045d002610f801f023a47ea002c21f001a46aca47800506ea0b6a002c033043e0034a47801f000600448d59373115610d407a85cd242201ac004833908fe11f41a88549147d000e10f80730006087c0118925004a0014588821f0006008c492800505ee33840d982e10382035c0054005843e000c67081b300420ffc0118925000a3aac0078ed30182108a007c21f0046249401240058006001436a80170026000c0078257043e33840d9802107fe008c492849b002a00647258e49004e4c0200cc0af0e06521200ac21f0006003c32f8023124a046a009c21f00060014007865f0046249418e83a91ba2360c009811b1ba5004e0368016801f000c10f8ce1036600841ff8023124a004c012800e802700540098003000a087c67081b300420ffc18e8019211a375483b84670ab1006601980030046087c4928ce1039a53fc006916d000a01ac0d081b30042) (q (ReplayFast.packedGroup 2 0xc0008017010a4c4a001c003000e005a001c0cb043e05e4000c0011122010c065821f00064f7c00291ab05aa16b49a6800d256200243324003800a087c001800b268a0dc4012400b801e084c00b80b5043e003400292b10006007c05881af0362002412480f5011e146440a878d0015003e05a814e8013) (ReplayFast.packedGroup 0 0x13a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34091 : (runProg 6 (evenMask 217) (s34091,get4 s34091 0) p34091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h70 h74 h75 h89 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have good : Claims4 f s34091 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7611,(R u65 Z19 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4959,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1819,Z5566,Z1819,Z1819⟩,⟨Z2628,(R Z6891 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z309,Z3679,(R (R (R Z7714 u41 41) u89 89) u105 105),Z309⟩,⟨Z1197,Z5057,Z1197,Z1197⟩,⟨(R Z1972 u70 70),Z5700,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7050 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z591,Z3869,Z591,Z591⟩,⟨(R u32 Z1419 32),Z5200,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2156,(R Z6177 u74 74),Z2156,Z2156⟩,⟨Z3061,(R (R (R Z7220 u41 41) u74 74) u105 105),Z3061,Z3061⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4810,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1574 32),Z5383,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2348,(R (R Z6714 u70 70) u74 74),Z2348,Z2348⟩,⟨Z3254,(R (R Z7427 u41 41) u105 105),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3531,Z7643,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1104,Z4982,Z1104,Z1104⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6934 u70 70),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z346,Z3758,(R (R Z7741 u41 41) u105 105),Z346⟩,⟨(R u96 Z1232 96),Z5088,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨Z2888,Z7114,Z2888,Z2888⟩⟩,⟨⟨Z653,Z3886,Z653,Z653⟩,⟨(R u96 Z1457 96),Z5225,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,(R Z6359 u89 89),Z2223,Z2223⟩,⟨Z3105,(R (R Z7242 u74 74) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z967,Z4887,Z967,Z967⟩,⟨(R u96 Z1606 96),Z5434,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6757 u41 41) u74 74) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,(R Z7490 u89 89),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z179,Z3596,(R (R Z7668 u41 41) u105 105),Z179⟩,⟨(R Z1144 u70 70),Z5003,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1873,Z5631,Z1873,Z1873⟩,⟨Z2750,(R (R Z6982 u70 70) u89 89),Z2750,Z2750⟩⟩,⟨⟨(R Z400 u70 70),Z3799,(R (R Z7781 u41 41) u105 105),(R Z400 u70 70)⟩,⟨Z1312,Z5125,Z1312,Z1312⟩,⟨Z2021,Z5806,Z2021,Z2021⟩,⟨(R u121 Z2973 121),Z7139,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z697,Z4751,Z697,Z697⟩,⟨Z1506,Z5278,Z1506,Z1506⟩,⟨(R u48 Z2259 48),(R Z6501 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z3143 121),(R Z7259 u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z1002,Z4918,Z1002,Z1002⟩,⟨(R u96 Z1645 96),Z5455,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6814,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3382,(R (R Z7539 u41 41) u105 105),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3645,(R Z7696 u89 89),(R u65 Z232 65)⟩,⟨Z1175,Z5024,Z1175,Z1175⟩,⟨Z1930,Z5663,Z1930,Z1930⟩,⟨Z2790,(R (R (R Z7018 u41 41) u70 70) u105 105),Z2790,Z2790⟩⟩,⟨⟨Z475,Z3831,(R (R Z7819 u41 41) u105 105),Z475⟩,⟨Z1360,Z5156,Z1360,Z1360⟩,⟨(R u48 Z2047 48),(R Z6041 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7191 u74 74) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z767 75),Z4782,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1532 32),Z5342,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2316 u41 41),Z6577,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3206,(R (R (R Z7275 u41 41) u74 74) u105 105),Z3206,Z3206⟩⟩,⟨⟨Z1028,Z4935,Z1028,Z1028⟩,⟨(R (R Z1761 u97 97) u114 114),Z5491,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2462 48),(R (R Z6849 u41 41) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,Z7577,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3505,(R (R Z7615 u41 41) u105 105),(R u65 Z64 65)⟩,⟨(R Z1089 u81 81),Z4964,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1824,Z5575,Z1824,Z1824⟩,⟨Z2648,(R (R Z6902 u70 70) u74 74),Z2648,Z2648⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3686,(R Z7719 u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨Z1201,Z5063,Z1201,Z1201⟩,⟨(R Z1976 u70 70),Z5711,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2841,(R (R Z7088 u41 41) u105 105),Z2841,Z2841⟩⟩,⟨⟨Z611,Z3874,Z611,Z611⟩,⟨(R u32 Z1426 32),Z5208,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2162,(R (R (R Z6206 u41 41) u74 74) u105 105),Z2162,Z2162⟩,⟨Z3078,(R (R Z7227 u74 74) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z923,Z4830,Z923,Z923⟩,⟨(R u32 Z1578 32),Z5397,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z6737 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3262,(R Z7438 u89 89),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z159,Z3555,(R (R Z7653 u41 41) u105 105),Z159⟩,⟨Z1114,Z4989,Z1114,Z1114⟩,⟨Z1854,Z5611,Z1854,Z1854⟩,⟨(R u49 Z2686 49),(R Z6941 u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z351,Z3762,(R (R Z7749 u41 41) u105 105),Z351⟩,⟨(R u96 Z1241 96),Z5093,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2004,Z5772,Z2004,Z2004⟩,⟨(R u121 (R u113 Z2921 113) 121),(R (R (R Z7121 u41 41) u89 89) u105 105),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨Z660,Z4736,Z660,Z660⟩,⟨Z1479,Z5237,Z1479,Z1479⟩,⟨(R u75 Z2233 75),Z6381,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3115,(R (R Z7246 u74 74) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z983 u81 81),Z4906,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u32 Z1630 32),Z5438,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2390 112),(R Z6761 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R (R Z7505 u41 41) u105 105),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z183,Z3616,(R (R Z7672 u41 41) u105 105),Z183⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R (R Z1896 u5 5) u33 33),Z5637,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2757 u50 50),(R (R Z6986 u70 70) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z405 u70 70),Z3811,Z7793,(R Z405 u70 70)⟩,⟨Z1327,Z5129,Z1327,Z1327⟩,⟨Z2026,Z5837,Z2026,Z2026⟩,⟨(R u121 Z2979 121),Z7148,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4768,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1513 u89 89),Z5296,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2273 112),(R (R (R Z6507 u41 41) u89 89) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,(R Z7263 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z1014,Z4922,Z1014,Z1014⟩,⟨(R u96 Z1658 96),Z5462,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R Z6829 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3390,(R (R Z7547 u41 41) u105 105),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3656,(R Z7701 u89 89),(R u65 Z239 65)⟩,⟨Z1181,Z5034,Z1181,Z1181⟩,⟨Z1937,Z5671,Z1937,Z1937⟩,⟨Z2797,(R Z7033 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u75 Z545 75),Z3848,(R (R Z7824 u41 41) u105 105),(R u75 Z545 75)⟩,⟨(R Z1383 u11 11),Z5163,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2061 112),(R Z6061 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3029 121),(R Z7196 u74 74),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4790,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1546 96),Z5347,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,Z6609,Z2330,Z2330⟩,⟨Z3211,(R Z7282 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1035,Z4940,Z1035,Z1035⟩,⟨Z1770,Z5497,Z1770,Z1770⟩,⟨(R u48 Z2467 48),Z6862,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3456,(R (R (R Z7581 u41 41) u89 89) u105 105),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3515,Z7629,(R u65 Z115 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z4970,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1834,Z5589,Z1834,Z1834⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6908 u70 70) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z3715,(R Z7726 u89 89),Z329⟩,⟨(R u32 Z1210 32),Z5067,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1983,Z5719,Z1983,Z1983⟩,⟨Z2866,Z7098,Z2866,Z2866⟩⟩,⟨⟨Z622,Z3878,Z622,Z622⟩,⟨(R u96 Z1440 96),Z5213,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2185 u74 74) u105 105),Z6309,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3087,(R (R (R Z7231 u41 41) u74 74) u105 105),Z3087,Z3087⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4839,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u32 Z1582 32),Z5407,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),Z6746,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7454 u41 41) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3568,Z7657,(R (R Z163 u2 2) u3 3)⟩,⟨Z1122,Z4993,Z1122,Z1122⟩,⟨Z1864,Z5618,Z1864,Z1864⟩,⟨(R u49 Z2693 49),(R Z6959 u70 70),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z366,Z3767,(R (R Z7753 u41 41) u105 105),Z366⟩,⟨(R u96 Z1247 96),Z5104,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2010,Z5782,Z2010,Z2010⟩,⟨Z2946,(R Z7125 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R Z669 u73 73),Z4742,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1484,Z5241,Z1484,Z1484⟩,⟨Z2242,Z6397,Z2242,Z2242⟩,⟨(R Z3127 u57 57),(R (R (R Z7250 u41 41) u74 74) u105 105),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4910,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u32 Z1636 32),Z5442,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),Z6792,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3352,(R (R (R Z7515 u41 41) u89 89) u105 105),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z187,Z3620,Z7684,Z187⟩,⟨Z1161,Z5014,Z1161,Z1161⟩,⟨Z1906,Z5645,Z1906,Z1906⟩,⟨Z2776,(R (R Z6990 u70 70) u89 89),Z2776,Z2776⟩⟩,⟨⟨(R u9 Z460 9),Z3823,(R (R Z7800 u41 41) u105 105),(R u9 Z460 9)⟩,⟨Z1333,Z5137,Z1333,Z1333⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨Z2991,(R (R Z7154 u41 41) u105 105),Z2991,Z2991⟩⟩,⟨⟨Z748,Z4773,Z748,Z748⟩,⟨(R Z1518 u89 89),Z5315,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z6541 u41 41) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3189,(R Z7267 u74 74),Z3189,Z3189⟩⟩,⟨⟨Z1018,Z4927,Z1018,Z1018⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5469,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6833 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3397,(R (R Z7551 u41 41) u105 105),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z263,Z3663,(R (R (R Z7705 u41 41) u89 89) u105 105),Z263⟩,⟨Z1188,Z5040,Z1188,Z1188⟩,⟨Z1950,Z5678,Z1950,Z1950⟩,⟨(R Z2810 u51 51),(R (R Z7042 u74 74) u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3858,(R (R Z7828 u41 41) u105 105),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u75 Z1403 75),Z5176,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2070 112),(R Z6077 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z3037 121),(R Z7203 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4797,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1556 96),Z5354,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2337,(R (R Z6633 u41 41) u105 105),Z2337,Z2337⟩,⟨Z3228,(R Z7288 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z1040,Z4946,Z1040,Z1040⟩,⟨Z1796,Z5506,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R (R Z6866 u41 41) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3463,(R Z7587 u89 89),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3524,(R (R (R Z7636 u41 41) u89 89) u105 105),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1100,Z4977,Z1100,Z1100⟩,⟨Z1844,Z5596,Z1844,Z1844⟩,⟨Z2673,(R (R Z6912 u70 70) u74 74),Z2673,Z2673⟩⟩,⟨⟨Z336,Z3735,Z7733,Z336⟩,⟨(R u32 Z1218 32),Z5073,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1991,Z5732,Z1991,Z1991⟩,⟨Z2873,(R Z7107 u89 89),Z2873,Z2873⟩⟩,⟨⟨Z646,Z3882,Z646,Z646⟩,⟨(R u96 Z1450 96),Z5217,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6317,Z2189,Z2189⟩,⟨Z3100,(R (R Z7238 u74 74) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4869,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1602 96),Z5429,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7470 u41 41) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3579,Z7661,Z173⟩,⟨Z1130,Z4997,Z1130,Z1130⟩,⟨Z1868,Z5624,Z1868,Z1868⟩,⟨(R u49 Z2700 49),(R (R (R Z6964 u41 41) u70 70) u105 105),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z379,Z3774,(R (R Z7777 u41 41) u105 105),Z379⟩,⟨(R u9 Z1266 9),Z5118,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2017,Z5800,Z2017,Z2017⟩,⟨Z2965,Z7131,Z2965,Z2965⟩⟩,⟨⟨Z692,Z4747,Z692,Z692⟩,⟨Z1490,Z5259,Z1490,Z1490⟩,⟨(R u48 Z2249 48),Z6445,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3134,(R Z7255 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z992,Z4914,Z992,Z992⟩,⟨(R u32 Z1640 32),Z5448,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2408 48),(R Z6807 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3373,(R Z7521 u89 89),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z191,Z3639,(R Z7691 u89 89),Z191⟩,⟨Z1167,Z5020,Z1167,Z1167⟩,⟨(R (R Z1922 u97 97) u117 117),Z5654,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z7002 u41 41) u70 70) u105 105),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z466 9),Z3827,Z7808,(R u9 Z466 9)⟩,⟨(R Z1355 u89 89),Z5147,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2039 48),Z5862,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,Z7159,Z3006,Z3006⟩⟩,⟨⟨(R u75 Z763 75),Z4777,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1522 32),Z5321,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6561,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3202,(R Z7271 u74 74),Z3202,Z3202⟩⟩,⟨⟨Z1023,Z4931,Z1023,Z1023⟩,⟨Z1751,Z5480,Z1751,Z1751⟩,⟨(R u48 Z2458 48),(R Z6837 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,Z7569,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3671,(R Z7709 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨Z1192,Z5046,Z1192,Z1192⟩,⟨Z1956,Z5691,Z1956,Z1956⟩,⟨Z2823,(R (R (R Z7046 u41 41) u74 74) u105 105),Z2823,Z2823⟩⟩,⟨⟨Z565,Z3862,Z565,Z565⟩,⟨(R Z1408 u89 89),Z5192,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2076 112),Z6133,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3050 u115 115),(R Z7214 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z883,Z4803,Z883,Z883⟩,⟨(R u96 Z1560 96),Z5375,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2344 u105 105),Z6657,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3236,Z7406,Z3236,Z3236⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4954,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5519,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2481 112),Z6877,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3488,Z7604,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R (R Z7612 u41 41) u105 105),(R u65 Z20 65)⟩,⟨Z1070,Z4960,Z1070,Z1070⟩,⟨Z1820,Z5567,Z1820,Z1820⟩,⟨Z2645,(R (R (R Z6894 u41 41) u70 70) u105 105),Z2645,Z2645⟩⟩,⟨⟨Z310,Z3680,(R (R (R Z7715 u41 41) u89 89) u105 105),Z310⟩,⟨Z1198,Z5058,Z1198,Z1198⟩,⟨(R Z1973 u70 70),Z5701,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R Z2838 u115 115),(R Z7051 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u75 Z599 75),Z3871,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1420 32),Z5202,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2157 u41 41),(R Z6193 u74 74),(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3073,(R Z7221 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4811,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1575 32),Z5384,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R (R Z6720 u70 70) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3259,Z7429,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3533,Z7644,(R u65 Z130 65)⟩,⟨Z1105,Z4984,Z1105,Z1105⟩,⟨Z1850,Z5606,Z1850,Z1850⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6935 u70 70) u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z347,Z3759,Z7742,Z347⟩,⟨(R u96 Z1235 96),Z5089,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1998,Z5746,Z1998,Z1998⟩,⟨Z2890,(R Z7118 u89 89),Z2890,Z2890⟩⟩,⟨⟨Z654,Z4733,Z654,Z654⟩,⟨(R u96 Z1458 96),Z5226,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2224 75),Z6361,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3108,(R (R Z7243 u74 74) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z968,Z4888,Z968,Z968⟩,⟨(R u96 Z1607 96),Z5435,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z6758 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,(R (R Z7494 u41 41) u105 105),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z180,Z3613,(R (R Z7669 u41 41) u105 105),Z180⟩,⟨(R Z1145 u70 70),Z5004,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1874,Z5632,Z1874,Z1874⟩,⟨Z2754,(R (R Z6983 u70 70) u89 89),Z2754,Z2754⟩⟩,⟨⟨(R Z401 u70 70),Z3800,Z7783,(R Z401 u70 70)⟩,⟨Z1315,Z5126,Z1315,Z1315⟩,⟨Z2022,Z5809,Z2022,Z2022⟩,⟨(R u121 Z2975 121),Z7144,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z707,Z4758,Z707,Z707⟩,⟨Z1507,Z5279,Z1507,Z1507⟩,⟨(R u48 Z2260 48),(R Z6503 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u121 Z3144 121),(R Z7260 u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z1005,Z4919,Z1005,Z1005⟩,⟨(R u96 Z1648 96),Z5458,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R Z6818 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,Z7542,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3649,(R Z7697 u89 89),(R u65 Z233 65)⟩,⟨Z1177,Z5027,Z1177,Z1177⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨Z2791,(R (R (R Z7019 u41 41) u70 70) u105 105),Z2791,Z2791⟩⟩,⟨⟨Z478,Z3832,(R (R Z7821 u41 41) u105 105),Z478⟩,⟨Z1371,Z5158,Z1371,Z1371⟩,⟨(R u48 Z2048 48),(R Z6045 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7192 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z768 75),Z4786,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1533 32),Z5343,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2318 u41 41),Z6581,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3207,(R (R (R Z7276 u41 41) u74 74) u105 105),Z3207,Z3207⟩⟩,⟨⟨Z1029,Z4936,Z1029,Z1029⟩,⟨(R (R Z1762 u97 97) u114 114),Z5492,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2463 48),(R (R Z6856 u41 41) u105 105),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3452,(R Z7578 u89 89),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3506,(R (R Z7617 u41 41) u105 105),(R u65 Z65 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z4966,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1828,Z5579,Z1828,Z1828⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6904 u70 70) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3708,(R Z7722 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),Z5064,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z5715,Z1977,Z1977⟩,⟨Z2861,Z7095,Z2861,Z2861⟩⟩,⟨⟨(R Z617 u74 74),Z3875,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1430 32),Z5209,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,(R (R (R Z6207 u41 41) u74 74) u105 105),Z2176,Z2176⟩,⟨Z3080,(R Z7228 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R Z930 u81 81),Z4831,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1579 32),Z5398,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),Z6738,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7439 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3560,Z7654,Z160⟩,⟨Z1117,Z4990,Z1117,Z1117⟩,⟨Z1856,Z5612,Z1856,Z1856⟩,⟨(R u49 Z2687 49),(R Z6946 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z352,Z3763,(R (R Z7750 u41 41) u105 105),Z352⟩,⟨(R u96 Z1242 96),Z5095,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2006,Z5773,Z2006,Z2006⟩,⟨(R u121 (R u113 Z2924 113) 121),(R Z7122 u89 89),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R Z665 u73 73),Z4737,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1480,Z5238,Z1480,Z1480⟩,⟨(R u75 Z2234 75),Z6385,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3120,(R (R Z7247 u74 74) u89 89),Z3120,Z3120⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4907,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1632 32),Z5439,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2401,(R Z6762 u74 74),Z2401,Z2401⟩,⟨Z3339,(R Z7512 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z184,Z3617,Z7677,Z184⟩,⟨Z1149,Z5010,Z1149,Z1149⟩,⟨(R (R Z1897 u5 5) u33 33),Z5638,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2759 u50 50),(R (R Z6987 u70 70) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3813,(R (R Z7797 u41 41) u105 105),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1328,Z5131,Z1328,Z1328⟩,⟨Z2027,Z5838,Z2027,Z2027⟩,⟨Z2984,Z7151,Z2984,Z2984⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4769,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R Z1514 u89 89),Z5297,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2274 112),(R (R (R Z6508 u41 41) u89 89) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,(R Z7264 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z1015,Z4923,Z1015,Z1015⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨(R u112 Z2433 112),(R Z6830 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3393,(R (R Z7548 u41 41) u105 105),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3658,(R Z7702 u89 89),(R Z244 u70 70)⟩,⟨Z1185,Z5035,Z1185,Z1185⟩,⟨Z1943,Z5672,Z1943,Z1943⟩,⟨Z2807,(R Z7038 u74 74),Z2807,Z2807⟩⟩,⟨⟨(R u75 Z548 75),Z3852,(R (R Z7825 u41 41) u105 105),(R u75 Z548 75)⟩,⟨(R Z1385 u11 11),Z5164,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2064 112),(R Z6063 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R Z7197 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4792,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1547 96),Z5351,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,Z6613,Z2331,Z2331⟩,⟨Z3222,(R Z7283 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z1037,Z4941,Z1037,Z1037⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5498,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),(R (R Z6863 u41 41) u105 105),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3458,(R Z7582 u89 89),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3517,(R Z7633 u89 89),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1095,Z4972,Z1095,Z1095⟩,⟨Z1839,Z5590,Z1839,Z1839⟩,⟨(R Z2653 u51 51),(R (R Z6909 u70 70) u74 74),(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨Z330,Z3716,(R Z7727 u89 89),Z330⟩,⟨(R u32 Z1212 32),Z5069,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1984,Z5723,Z1984,Z1984⟩,⟨Z2867,Z7099,Z2867,Z2867⟩⟩,⟨⟨(R u9 Z624 9),Z3879,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1444 96),Z5214,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2186 u74 74) u105 105),Z6311,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3092,(R Z7233 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4840,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1599 96),Z5411,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R Z6750 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7461 u41 41) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3569,Z7658,(R (R Z164 u2 2) u3 3)⟩,⟨Z1125,Z4994,Z1125,Z1125⟩,⟨Z1865,Z5619,Z1865,Z1865⟩,⟨(R u49 Z2694 49),(R (R Z6960 u70 70) u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z375,Z3769,(R (R Z7769 u41 41) u105 105),Z375⟩,⟨Z1255,Z5115,Z1255,Z1255⟩,⟨Z2014,Z5788,Z2014,Z2014⟩,⟨Z2958,(R Z7126 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R Z670 u73 73),Z4744,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1485,Z5242,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z6409,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3130 u57 57),(R Z7251 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z989,Z4911,Z989,Z989⟩,⟨(R u32 Z1637 32),Z5444,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2405 48),(R Z6795 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3357,(R Z7516 u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z188,Z3632,(R Z7688 u89 89),Z188⟩,⟨Z1162,Z5015,Z1162,Z1162⟩,⟨(R (R Z1918 u97 97) u117 117),Z5646,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2780,(R (R Z6991 u70 70) u89 89),Z2780,Z2780⟩⟩,⟨⟨(R u9 Z462 9),Z3824,(R (R Z7802 u41 41) u105 105),(R u9 Z462 9)⟩,⟨Z1348,Z5138,Z1348,Z1348⟩,⟨(R u48 Z2032 48),Z5846,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2998 u114 114),(R (R Z7155 u41 41) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z749 u11 11),Z4774,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1519,Z5317,Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R (R Z6543 u41 41) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3192,(R Z7268 u74 74),Z3192,Z3192⟩⟩,⟨⟨Z1019,Z4928,Z1019,Z1019⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5470,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z6834 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3399,Z7563,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z267,Z3665,(R Z7706 u89 89),Z267⟩,⟨Z1189,Z5041,Z1189,Z1189⟩,⟨Z1951,Z5679,Z1951,Z1951⟩,⟨(R Z2813 u51 51),(R Z7043 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3859,(R (R Z7829 u41 41) u105 105),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1404,Z5177,Z1404,Z1404⟩,⟨(R u112 Z2071 112),(R Z6081 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3038 121),(R Z7206 u74 74),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4798,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1557 96),Z5356,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,(R (R Z6641 u41 41) u105 105),Z2341,Z2341⟩,⟨Z3229,(R Z7292 u74 74),Z3229,Z3229⟩⟩,⟨⟨Z1041,Z4951,Z1041,Z1041⟩,⟨Z1798,Z5512,Z1798,Z1798⟩,⟨(R u112 Z2474 112),(R (R Z6867 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3464,(R (R Z7590 u41 41) u105 105),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3525,(R Z7638 u89 89),(R u65 Z126 65)⟩,⟨Z1101,Z4979,Z1101,Z1101⟩,⟨Z1845,Z5597,Z1845,Z1845⟩,⟨Z2674,(R (R Z6913 u70 70) u74 74),Z2674,Z2674⟩⟩,⟨⟨Z340,Z3739,(R (R Z7734 u41 41) u105 105),Z340⟩,⟨(R u32 Z1219 32),Z5075,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,Z5733,Z1993,Z1993⟩,⟨Z2878,Z7108,Z2878,Z2878⟩⟩,⟨⟨Z647,Z3883,Z647,Z647⟩,⟨(R u96 Z1451 96),Z5218,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2211 u11 11) u41 41),Z6319,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3101,(R (R Z7239 u74 74) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4871,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1603 96),Z5431,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R Z6754 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,(R (R Z7472 u41 41) u105 105),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z174,Z3589,Z7663,Z174⟩,⟨Z1134,Z5000,Z1134,Z1134⟩,⟨Z1869,Z5625,Z1869,Z1869⟩,⟨Z2705,(R Z6970 u70 70),Z2705,Z2705⟩⟩,⟨⟨Z385,Z3793,(R (R Z7778 u41 41) u105 105),Z385⟩,⟨(R (R Z1276 u17 17) u57 57),Z5120,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2018,Z5801,Z2018,Z2018⟩,⟨(R (R Z2967 u50 50) u57 57),Z7133,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z693,Z4748,Z693,Z693⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨(R u48 Z2253 48),(R (R Z6465 u41 41) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u121 Z3137 121),(R Z7256 u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z993,Z4915,Z993,Z993⟩,⟨(R u32 Z1642 32),Z5449,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z6810,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,(R (R Z7524 u41 41) u105 105),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z192,Z3641,(R Z7692 u89 89),Z192⟩,⟨Z1170,Z5021,Z1170,Z1170⟩,⟨(R (R Z1923 u97 97) u117 117),Z5656,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z7009 u41 41) u70 70) u105 105),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z469 9),Z3828,Z7811,(R u9 Z469 9)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5150,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2041 48),Z5868,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,Z7161,Z3009,Z3009⟩⟩,⟨⟨Z764,Z4778,Z764,Z764⟩,⟨(R u32 Z1523 32),Z5323,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,Z6565,Z2292,Z2292⟩,⟨Z3203,(R (R (R Z7272 u41 41) u74 74) u105 105),Z3203,Z3203⟩⟩,⟨⟨Z1024,Z4932,Z1024,Z1024⟩,⟨Z1756,Z5483,Z1756,Z1756⟩,⟨(R u48 Z2459 48),(R Z6838 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3436,(R (R Z7571 u41 41) u105 105),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3672,(R Z7711 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1193,Z5049,Z1193,Z1193⟩,⟨Z1958,Z5692,Z1958,Z1958⟩,⟨Z2833,(R Z7047 u74 74),Z2833,Z2833⟩⟩,⟨⟨(R Z587 u11 11),Z3863,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨Z1413,Z5194,Z1413,Z1413⟩,⟨Z2136,(R (R Z6143 u41 41) u105 105),Z2136,Z2136⟩,⟨Z3052,(R Z7217 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z894,Z4807,Z894,Z894⟩,⟨(R u96 Z1561 96),Z5376,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,Z6673,Z2345,Z2345⟩,⟨Z3248,(R (R Z7416 u41 41) u105 105),Z3248,Z3248⟩⟩,⟨⟨(R Z1064 u17 17),Z4956,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5535,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),Z6880,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3489,(R (R Z7605 u41 41) u105 105),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z7613 u41 41) u105 105),(R u65 Z24 65)⟩,⟨Z1071,Z4961,Z1071,Z1071⟩,⟨Z1821,Z5570,Z1821,Z1821⟩,⟨Z2646,(R Z6895 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z320,Z3683,(R (R (R Z7716 u41 41) u89 89) u105 105),Z320⟩,⟨Z1199,Z5059,Z1199,Z1199⟩,⟨(R Z1974 u70 70),Z5707,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7052 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u75 Z600 75),Z3872,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1424 32),Z5203,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2158 u41 41),(R Z6197 u74 74),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3075,(R Z7222 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z920,Z4828,Z920,Z920⟩,⟨(R u32 Z1576 32),Z5385,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z6724 u41 41) u70 70) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,(R Z7436 u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3536,(R (R Z7645 u41 41) u105 105),Z141⟩,⟨Z1107,Z4985,Z1107,Z1107⟩,⟨Z1852,Z5607,Z1852,Z1852⟩,⟨(R Z2680 u114 114),(R (R (R Z6939 u41 41) u70 70) u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z348,Z3760,Z7747,Z348⟩,⟨(R u96 Z1236 96),Z5090,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2001,Z5768,Z2001,Z2001⟩,⟨Z2891,(R Z7119 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z658,Z4734,Z658,Z658⟩,⟨Z1466,Z5228,Z1466,Z1466⟩,⟨(R u75 Z2225 75),Z6365,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3109,(R (R Z7244 u74 74) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z970,Z4904,Z970,Z970⟩,⟨(R u96 Z1608 96),Z5436,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z6759 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z7497,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z181,Z3614,(R (R Z7670 u41 41) u105 105),Z181⟩,⟨(R Z1146 u70 70),Z5005,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5633,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2755 u50 50),(R (R Z6984 u70 70) u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z403 u70 70),Z3801,Z7786,(R Z403 u70 70)⟩,⟨Z1316,Z5127,Z1316,Z1316⟩,⟨Z2024,Z5816,Z2024,Z2024⟩,⟨(R u121 Z2976 121),(R (R Z7145 u41 41) u105 105),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4759,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1508,Z5283,Z1508,Z1508⟩,⟨(R u48 Z2261 48),(R (R (R Z6505 u41 41) u89 89) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),(R Z7261 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1009,Z4920,Z1009,Z1009⟩,⟨(R u96 Z1649 96),Z5459,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),(R (R Z6822 u41 41) u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,Z7545,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3651,(R (R (R Z7698 u41 41) u89 89) u105 105),(R u65 Z237 65)⟩,⟨Z1178,Z5028,Z1178,Z1178⟩,⟨Z1932,Z5667,Z1932,Z1932⟩,⟨Z2795,(R (R (R Z7020 u41 41) u70 70) u105 105),Z2795,Z2795⟩⟩,⟨⟨(R u75 Z543 75),Z3842,(R (R Z7822 u41 41) u105 105),(R u75 Z543 75)⟩,⟨Z1375,Z5159,Z1375,Z1375⟩,⟨(R u48 Z2050 48),(R (R Z6057 u70 70) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z3026 121),(R Z7193 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z774,Z4788,Z774,Z774⟩,⟨(R u32 Z1534 32),Z5345,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2319,Z6585,Z2319,Z2319⟩,⟨Z3208,(R (R (R Z7277 u41 41) u74 74) u105 105),Z3208,Z3208⟩⟩,⟨⟨Z1030,Z4937,Z1030,Z1030⟩,⟨(R (R Z1763 u97 97) u114 114),Z5493,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2464 48),Z6858,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3454,(R Z7579 u89 89),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3509,Z7622,(R u65 Z71 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z4968,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z6906 u70 70) u74 74) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3710,(R Z7723 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5065,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1978,Z5716,Z1978,Z1978⟩,⟨Z2864,(R Z7096 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨(R u32 Z1431 32),Z5211,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R (R (R Z6208 u41 41) u74 74) u105 105),Z2179,Z2179⟩,⟨Z3081,(R Z7229 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4833,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1580 32),Z5402,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R (R Z6741 u41 41) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7443 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3564,Z7655,Z161⟩,⟨Z1119,Z4991,Z1119,Z1119⟩,⟨Z1858,Z5615,Z1858,Z1858⟩,⟨(R u49 Z2688 49),(R (R (R Z6952 u41 41) u70 70) u105 105),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z3764,(R (R Z7751 u41 41) u105 105),Z353⟩,⟨(R u96 Z1244 96),Z5096,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2007,Z5777,Z2007,Z2007⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7123 u89 89),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R Z666 u73 73),Z4738,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1481,Z5239,Z1481,Z1481⟩,⟨(R u75 Z2235 75),Z6389,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3121,(R Z7248 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4908,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u32 Z1633 32),Z5440,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),Z6780,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,(R Z7513 u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z185,Z3618,Z7678,Z185⟩,⟨Z1152,Z5011,Z1152,Z1152⟩,⟨Z1899,Z5641,Z1899,Z1899⟩,⟨Z2774,(R (R Z6988 u70 70) u89 89),Z2774,Z2774⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3820,(R (R Z7798 u41 41) u105 105),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1329,Z5132,Z1329,Z1329⟩,⟨Z2028,Z5841,Z2028,Z2028⟩,⟨Z2985,(R (R Z7152 u41 41) u105 105),Z2985,Z2985⟩⟩,⟨⟨Z724,Z4770,Z724,Z724⟩,⟨(R Z1515 u89 89),Z5306,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),(R Z6525 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,(R (R (R Z7265 u41 41) u74 74) u105 105),Z3182,Z3182⟩⟩,⟨⟨Z1016,Z4924,Z1016,Z1016⟩,⟨Z1723,Z5467,Z1723,Z1723⟩,⟨(R u112 Z2434 112),(R Z6831 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3394,(R (R Z7549 u41 41) u105 105),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z261,Z3660,(R Z7703 u89 89),Z261⟩,⟨Z1186,Z5036,Z1186,Z1186⟩,⟨Z1945,Z5673,Z1945,Z1945⟩,⟨(R Z2808 u51 51),(R Z7040 u74 74),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u75 Z557 75),Z3854,(R (R Z7826 u41 41) u105 105),(R u75 Z557 75)⟩,⟨(R u75 Z1394 75),Z5172,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2065 112),(R Z6065 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R Z7198 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4794,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1548 96),Z5352,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,Z6617,Z2335,Z2335⟩,⟨Z3223,(R Z7286 u74 74),Z3223,Z3223⟩⟩,⟨⟨Z1038,Z4943,Z1038,Z1038⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5499,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6864 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3460,(R Z7583 u89 89),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3519,(R Z7634 u89 89),(R u65 Z117 65)⟩,⟨Z1096,Z4973,Z1096,Z1096⟩,⟨Z1840,Z5591,Z1840,Z1840⟩,⟨Z2671,(R (R (R (R Z6910 u41 41) u70 70) u74 74) u105 105),Z2671,Z2671⟩⟩,⟨⟨Z334,Z3719,(R Z7729 u89 89),Z334⟩,⟨(R u32 Z1215 32),Z5070,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1989,Z5724,Z1989,Z1989⟩,⟨Z2869,(R (R Z7100 u41 41) u105 105),Z2869,Z2869⟩⟩,⟨⟨Z628,Z3880,Z628,Z628⟩,⟨(R u96 Z1445 96),Z5215,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2187 u74 74) u105 105),Z6313,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3093,(R Z7234 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z936,Z4861,Z936,Z936⟩,⟨(R u96 Z1600 96),Z5418,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R Z6751 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7468 u41 41) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3572,Z7659,(R (R Z165 u2 2) u3 3)⟩,⟨Z1126,Z4995,Z1126,Z1126⟩,⟨Z1866,Z5620,Z1866,Z1866⟩,⟨(R u49 Z2698 49),(R Z6961 u70 70),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z377,Z3771,Z7770,Z377⟩,⟨(R u9 Z1257 9),Z5116,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2015,Z5796,Z2015,Z2015⟩,⟨Z2959,(R Z7127 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z671,Z4745,Z671,Z671⟩,⟨Z1486,Z5249,Z1486,Z1486⟩,⟨(R u48 Z2247 48),Z6429,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3131 u57 57),(R Z7252 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z990,Z4912,Z990,Z990⟩,⟨(R u32 Z1638 32),Z5445,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2406 48),(R (R Z6799 u41 41) u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3359,(R Z7518 u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z189,Z3633,(R Z7689 u89 89),Z189⟩,⟨Z1163,Z5016,Z1163,Z1163⟩,⟨(R Z1919 u97 97),Z5652,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z6994 u41 41) u70 70) u105 105),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z463 9),Z3825,Z7804,(R u9 Z463 9)⟩,⟨Z1351,Z5141,Z1351,Z1351⟩,⟨(R u48 Z2035 48),Z5852,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2999,(R (R Z7156 u41 41) u105 105),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z761 75),Z4775,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1520 32),Z5318,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6549,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3193,(R Z7269 u74 74),Z3193,Z3193⟩⟩,⟨⟨Z1021,Z4929,Z1021,Z1021⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5472,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6835 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3432,(R Z7567 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3668,(R Z7707 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨Z1190,Z5042,Z1190,Z1190⟩,⟨Z1953,Z5685,Z1953,Z1953⟩,⟨Z2821,(R Z7044 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3860,(R (R Z7831 u41 41) u105 105),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u75 Z1405 75),Z5181,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2073 112),(R Z6085 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z3041 121),(R (R (R Z7208 u41 41) u74 74) u105 105),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4800,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1558 96),Z5357,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2342 u105 105),(R (R Z6647 u41 41) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3234,Z7399,Z3234,Z3234⟩⟩,⟨⟨Z1042,Z4952,Z1042,Z1042⟩,⟨(R (R Z1812 u97 97) u115 115),Z5515,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z6868 u41 41) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,Z7591,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3528,(R Z7639 u89 89),(R u65 Z127 65)⟩,⟨Z1102,Z4980,Z1102,Z1102⟩,⟨Z1846,Z5598,Z1846,Z1846⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6915 u70 70) u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z341,Z3741,Z7737,Z341⟩,⟨(R u32 Z1221 32),Z5079,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1994,Z5736,Z1994,Z1994⟩,⟨Z2879,Z7109,Z2879,Z2879⟩⟩,⟨⟨Z648,Z3884,Z648,Z648⟩,⟨(R u96 Z1452 96),Z5220,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2212 u11 11) u41 41),Z6325,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3103,(R (R Z7240 u74 74) u89 89),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4883,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1604 96),Z5432,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R Z6755 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,(R (R Z7473 u41 41) u105 105),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z176,Z3591,Z7666,Z176⟩,⟨Z1139,Z5001,Z1139,Z1139⟩,⟨Z1870,Z5626,Z1870,Z1870⟩,⟨Z2734,(R (R Z6971 u70 70) u89 89),Z2734,Z2734⟩⟩,⟨⟨Z386,Z3794,(R (R Z7779 u41 41) u105 105),Z386⟩,⟨Z1307,Z5121,Z1307,Z1307⟩,⟨Z2019,Z5802,Z2019,Z2019⟩,⟨(R (R Z2970 u50 50) u57 57),Z7136,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z694,Z4749,Z694,Z694⟩,⟨Z1501,Z5267,Z1501,Z1501⟩,⟨(R u48 Z2254 48),(R Z6493 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u121 Z3138 121),(R Z7257 u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z997,Z4916,Z997,Z997⟩,⟨(R u96 Z1643 96),Z5453,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R (R Z6811 u41 41) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3378,(R (R Z7532 u41 41) u105 105),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z193,Z3642,(R Z7693 u89 89),Z193⟩,⟨Z1172,Z5022,Z1172,Z1172⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R (R (R Z7016 u41 41) u70 70) u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z471,Z3829,Z7814,Z471⟩,⟨(R (R Z1357 u74 74) u89 89),Z5151,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2044 48),(R Z5963 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,Z7163,Z3018,Z3018⟩⟩,⟨⟨Z765,Z4779,Z765,Z765⟩,⟨(R u32 Z1530 32),Z5326,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z6569,Z2295,Z2295⟩,⟨Z3204,(R (R (R Z7273 u41 41) u74 74) u105 105),Z3204,Z3204⟩⟩,⟨⟨Z1025,Z4933,Z1025,Z1025⟩,⟨(R (R Z1759 u97 97) u114 114),Z5488,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2460 48),Z6840,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3437,Z7572,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z300,Z3675,(R (R (R Z7712 u41 41) u89 89) u105 105),Z300⟩,⟨Z1194,Z5050,Z1194,Z1194⟩,⟨Z1962,Z5693,Z1962,Z1962⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7048 u74 74),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R Z588 u11 11),Z3866,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1414 32),Z5197,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2150,Z6149,Z2150,Z2150⟩,⟨Z3054,(R Z7218 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4808,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1572,Z5381,Z1572,Z1572⟩,⟨(R Z2346 u105 105),Z6685,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3251,Z7418,Z3251,Z3251⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4957,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5552,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R (R Z6884 u70 70) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3491,Z7607,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3501,(R (R Z7614 u41 41) u105 105),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1082,Z4962,Z1082,Z1082⟩,⟨Z1822,Z5571,Z1822,Z1822⟩,⟨Z2647,(R Z6897 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3684,(R (R (R Z7717 u41 41) u89 89) u105 105),(R (R Z321 u3 3) u5 5)⟩,⟨Z1200,Z5060,Z1200,Z1200⟩,⟨(R Z1975 u70 70),Z5710,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2840,(R (R Z7075 u41 41) u105 105),Z2840,Z2840⟩⟩,⟨⟨(R u75 Z601 75),Z3873,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1425 32),Z5206,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2159 u41 41),(R (R (R Z6205 u41 41) u74 74) u105 105),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3077,(R Z7226 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z921,Z4829,Z921,Z921⟩,⟨(R u32 Z1577 32),Z5389,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R Z6725 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3261,(R (R (R Z7437 u41 41) u89 89) u105 105),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z158,Z3542,Z7651,Z158⟩,⟨Z1112,Z4986,Z1112,Z1112⟩,⟨Z1853,Z5610,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z6940 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z349,Z3761,(R (R Z7748 u41 41) u105 105),Z349⟩,⟨(R u96 Z1238 96),Z5092,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2002,Z5769,Z2002,Z2002⟩,⟨Z2892,(R Z7120 u89 89),Z2892,Z2892⟩⟩,⟨⟨Z659,Z4735,Z659,Z659⟩,⟨Z1477,Z5236,Z1477,Z1477⟩,⟨Z2232,(R (R Z6373 u41 41) u105 105),Z2232,Z2232⟩,⟨Z3114,(R (R Z7245 u74 74) u89 89),Z3114,Z3114⟩⟩,⟨⟨Z979,Z4905,Z979,Z979⟩,⟨Z1624,Z5437,Z1624,Z1624⟩,⟨(R u112 Z2389 112),(R Z6760 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,(R Z7501 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z182,Z3615,(R (R Z7671 u41 41) u105 105),Z182⟩,⟨(R Z1147 u70 70),Z5006,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5636,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2756 u50 50),(R (R (R (R Z6985 u41 41) u70 70) u89 89) u105 105),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z404,Z3810,Z7787,Z404⟩,⟨Z1317,Z5128,Z1317,Z1317⟩,⟨Z2025,Z5826,Z2025,Z2025⟩,⟨(R u121 Z2978 121),Z7146,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4761,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1512,Z5292,Z1512,Z1512⟩,⟨(R u112 Z2269 112),(R (R (R Z6506 u41 41) u89 89) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R Z7262 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z1010,Z4921,Z1010,Z1010⟩,⟨(R u96 Z1652 96),Z5460,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z6823,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3388,(R (R Z7546 u41 41) u105 105),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3654,(R Z7699 u89 89),(R u65 Z238 65)⟩,⟨Z1180,Z5030,Z1180,Z1180⟩,⟨Z1934,Z5670,Z1934,Z1934⟩,⟨Z2796,(R (R (R Z7021 u41 41) u70 70) u105 105),Z2796,Z2796⟩⟩,⟨⟨(R u75 Z544 75),Z3847,(R (R Z7823 u41 41) u105 105),(R u75 Z544 75)⟩,⟨Z1382,Z5160,Z1382,Z1382⟩,⟨(R u112 Z2058 112),(R (R Z6059 u70 70) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z3028 121),(R (R (R Z7195 u41 41) u74 74) u105 105),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z777,Z4789,Z777,Z777⟩,⟨(R u32 Z1535 32),Z5346,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,(R (R Z6601 u41 41) u105 105),Z2329,Z2329⟩,⟨Z3210,(R Z7281 u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1031,Z4939,Z1031,Z1031⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z6859,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3455,(R Z7580 u89 89),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3510,Z7623,(R (R Z87 u70 70) u74 74)⟩,⟨(R (R Z1093 u81 81) u117 117),Z4969,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1831,Z5588,Z1831,Z1831⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6907 u70 70) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z328,Z3713,(R Z7725 u89 89),Z328⟩,⟨(R u32 Z1209 32),Z5066,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1980,Z5718,Z1980,Z1980⟩,⟨Z2865,Z7097,Z2865,Z2865⟩⟩,⟨⟨Z621,Z3877,Z621,Z621⟩,⟨(R u32 Z1432 32),Z5212,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6209 u74 74),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3086,(R Z7230 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4837,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u32 Z1581 32),Z5403,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z6744,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7446 u41 41) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3566,Z7656,(R (R Z162 u2 2) u3 3)⟩,⟨Z1121,Z4992,Z1121,Z1121⟩,⟨Z1860,Z5616,Z1860,Z1860⟩,⟨(R u49 Z2692 49),(R Z6953 u70 70),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z354,Z3765,(R (R Z7752 u41 41) u105 105),Z354⟩,⟨(R u96 Z1245 96),Z5101,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2009,Z5778,Z2009,Z2009⟩,⟨(R u121 (R (R Z2942 u89 89) u105 105) 121),(R Z7124 u89 89),(R u121 (R (R Z2942 u89 89) u105 105) 121),(R u121 (R (R Z2942 u89 89) u105 105) 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4740,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1483,Z5240,Z1483,Z1483⟩,⟨(R Z2236 u105 105),Z6393,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3125,(R Z7249 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4909,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u32 Z1634 32),Z5441,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2403 48),(R (R Z6786 u41 41) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,(R Z7514 u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z186,Z3619,Z7681,Z186⟩,⟨Z1160,Z5012,Z1160,Z1160⟩,⟨Z1901,Z5642,Z1901,Z1901⟩,⟨Z2775,(R (R Z6989 u70 70) u89 89),Z2775,Z2775⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3821,(R (R Z7799 u41 41) u105 105),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1330,Z5136,Z1330,Z1330⟩,⟨Z2029,Z5842,Z2029,Z2029⟩,⟨Z2988,(R (R Z7153 u41 41) u105 105),Z2988,Z2988⟩⟩,⟨⟨(R Z747 u11 11),Z4771,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1517 u89 89),Z5314,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2279 112),Z6537,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3184,(R Z7266 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z1017,Z4926,Z1017,Z1017⟩,⟨(R (R Z1733 u33 33) u50 50),Z5468,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R (R Z6832 u41 41) u89 89) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3395,(R (R Z7550 u41 41) u105 105),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z262,Z3661,(R Z7704 u89 89),Z262⟩,⟨Z1187,Z5037,Z1187,Z1187⟩,⟨Z1948,Z5674,Z1948,Z1948⟩,⟨(R Z2809 u51 51),(R Z7041 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3855,(R (R Z7827 u41 41) u105 105),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1395,Z5173,Z1395,Z1395⟩,⟨(R u112 Z2067 112),(R (R (R Z6073 u41 41) u70 70) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R Z7202 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4795,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1549 96),Z5353,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,(R (R Z6629 u41 41) u105 105),Z2336,Z2336⟩,⟨Z3225,(R Z7287 u74 74),Z3225,Z3225⟩⟩,⟨⟨Z1039,Z4945,Z1039,Z1039⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5501,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6865 u41 41) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3462,(R Z7584 u89 89),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3521,(R Z7635 u89 89),(R u65 Z118 65)⟩,⟨Z1099,Z4974,Z1099,Z1099⟩,⟨Z1843,Z5592,Z1843,Z1843⟩,⟨Z2672,(R (R Z6911 u70 70) u74 74),Z2672,Z2672⟩⟩,⟨⟨Z335,Z3733,(R Z7731 u89 89),Z335⟩,⟨(R u32 Z1216 32),Z5072,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1990,Z5725,Z1990,Z1990⟩,⟨Z2870,Z7106,Z2870,Z2870⟩⟩,⟨⟨Z634,Z3881,Z634,Z634⟩,⟨(R u96 Z1446 96),Z5216,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2188 u74 74),Z6315,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3099,(R Z7237 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z941,Z4866,Z941,Z941⟩,⟨(R u96 Z1601 96),Z5423,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R Z6752 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7469 u41 41) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z172,Z3575,(R (R Z7660 u41 41) u105 105),Z172⟩,⟨Z1128,Z4996,Z1128,Z1128⟩,⟨Z1867,Z5623,Z1867,Z1867⟩,⟨(R u49 Z2699 49),(R Z6962 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z378,Z3773,(R (R Z7776 u41 41) u105 105),Z378⟩,⟨(R u9 Z1260 9),Z5117,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2016,Z5797,Z2016,Z2016⟩,⟨Z2962,(R (R Z7130 u41 41) u105 105),Z2962,Z2962⟩⟩,⟨⟨Z689,Z4746,Z689,Z689⟩,⟨Z1489,Z5258,Z1489,Z1489⟩,⟨(R u48 Z2248 48),Z6437,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z3132 121),(R Z7253 u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z991,Z4913,Z991,Z991⟩,⟨(R u32 Z1639 32),Z5447,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2407 48),Z6803,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3372,(R Z7519 u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z190,Z3635,(R (R (R Z7690 u41 41) u89 89) u105 105),Z190⟩,⟨Z1164,Z5019,Z1164,Z1164⟩,⟨(R (R Z1920 u97 97) u117 117),Z5653,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7000 u70 70),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z465 9),Z3826,Z7807,(R u9 Z465 9)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5142,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2038 48),Z5855,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,(R (R Z7157 u41 41) u105 105),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z762 75),Z4776,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1521 32),Z5320,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6553,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3194,(R Z7270 u74 74),Z3194,Z3194⟩⟩,⟨⟨Z1022,Z4930,Z1022,Z1022⟩,⟨Z1749,Z5475,Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R Z6836 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3433,Z7568,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3670,(R Z7708 u89 89),(R (R Z269 u2 2) u5 5)⟩,⟨Z1191,Z5045,Z1191,Z1191⟩,⟨Z1955,Z5687,Z1955,Z1955⟩,⟨Z2822,(R Z7045 u74 74),Z2822,Z2822⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3861,Z7845,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u75 Z1406 75),Z5186,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2074 112),Z6129,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,(R Z7209 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4802,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1559 96),Z5363,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2343 u105 105),(R (R Z6649 u41 41) u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3235,(R (R Z7404 u41 41) u105 105),Z3235,Z3235⟩⟩,⟨⟨Z1044,Z4953,Z1044,Z1044⟩,⟨(R Z1813 u97 97),Z5516,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2478 112),Z6874,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,(R (R Z7598 u41 41) u105 105),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3530,(R Z7642 u89 89),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1103,Z4981,Z1103,Z1103⟩,⟨Z1847,Z5602,Z1847,Z1847⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6932 u70 70),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z342,Z3756,Z7740,Z342⟩,⟨(R u96 Z1229 96),Z5081,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1995,Z5737,Z1995,Z1995⟩,⟨Z2887,(R (R Z7111 u41 41) u105 105),Z2887,Z2887⟩⟩,⟨⟨Z652,Z3885,Z652,Z652⟩,⟨(R u96 Z1456 96),Z5222,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u11 11),(R Z6357 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3104,(R (R (R (R Z7241 u41 41) u74 74) u89 89) u105 105),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4884,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1605 96),Z5433,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R Z6756 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z7479,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z178,Z3594,(R (R Z7667 u41 41) u105 105),Z178⟩,⟨(R Z1142 u70 70),Z5002,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1871,Z5630,Z1871,Z1871⟩,⟨Z2748,(R (R (R Z6975 u41 41) u70 70) u105 105),Z2748,Z2748⟩⟩,⟨⟨Z398,Z3795,(R (R Z7780 u41 41) u105 105),Z398⟩,⟨Z1309,Z5122,Z1309,Z1309⟩,⟨Z2020,Z5805,Z2020,Z2020⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7138 u41 41) u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z695,Z4750,Z695,Z695⟩,⟨Z1502,Z5271,Z1502,Z1502⟩,⟨(R u48 Z2255 48),(R Z6497 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,(R (R (R Z7258 u41 41) u74 74) u105 105),Z3141,Z3141⟩⟩,⟨⟨Z999,Z4917,Z999,Z999⟩,⟨(R u96 Z1644 96),Z5454,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6813,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3380,Z7536,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3644,(R Z7694 u89 89),(R u65 Z231 65)⟩,⟨Z1173,Z5023,Z1173,Z1173⟩,⟨Z1927,Z5658,Z1927,Z1927⟩,⟨Z2787,(R (R (R Z7017 u41 41) u70 70) u105 105),Z2787,Z2787⟩⟩,⟨⟨Z472,Z3830,(R (R Z7818 u41 41) u105 105),Z472⟩,⟨(R (R Z1358 u74 74) u89 89),Z5155,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2045 48),(R Z6029 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7169,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z766,Z4780,Z766,Z766⟩,⟨(R u32 Z1531 32),Z5331,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,(R (R Z6573 u41 41) u105 105),Z2315,Z2315⟩,⟨Z3205,(R (R (R Z7274 u41 41) u74 74) u105 105),Z3205,Z3205⟩⟩,⟨⟨Z1027,Z4934,Z1027,Z1027⟩,⟨(R Z1760 u97 97),Z5489,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2461 48),(R (R Z6841 u41 41) u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,Z7574,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z308,Z3677,(R (R (R Z7713 u41 41) u89 89) u105 105),Z308⟩,⟨Z1195,Z5056,Z1195,Z1195⟩,⟨Z1967,Z5697,Z1967,Z1967⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7049 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R Z590 u11 11),Z3868,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1418 32),Z5198,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2153,Z6153,Z2153,Z2153⟩,⟨Z3060,(R Z7219 u74 74),Z3060,Z3060⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4809,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1573 32),Z5382,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2347 u105 105),Z6701,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3252,(R Z7423 u89 89),Z3252,Z3252⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4958,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6890 u70 70) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3495,Z7608,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34091 ok34091)
